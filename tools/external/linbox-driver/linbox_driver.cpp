// LinBox's Krylov pieces on one exported FGLM multiplication operator (#2003).
//
// Zeebra's own code, written against LinBox's installed headers; no LinBox source is copied.
// LinBox, Givaro and FFLAS-FFPACK are LGPL and are reached only by linking this separate
// executable. The file formats, the commands and what each clock covers are in README.md.

#include <linbox/linbox-config.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include <sys/resource.h>

#include <givaro/modular-integer.h>
#include <givaro/modular-ruint.h>
#include <givaro/modular.h>
#include <recint/recint.h>

#include <linbox/algorithms/blackbox-block-container.h>
#include <linbox/algorithms/blackbox-container.h>
#include <linbox/algorithms/block-coppersmith-domain.h>
#include <linbox/algorithms/block-massey-domain.h>
#include <linbox/algorithms/massey-domain.h>
#include <linbox/matrix/dense-matrix.h>
#include <linbox/matrix/matrix-domain.h>
#include <linbox/matrix/sparse-matrix.h>
#include <linbox/vector/blas-vector.h>

#ifndef DRIVER_CXX
#define DRIVER_CXX "unknown"
#endif
#ifndef DRIVER_CXXFLAGS
#define DRIVER_CXXFLAGS "unknown"
#endif

namespace {

using Clock = std::chrono::steady_clock;
using Words = std::vector<uint64_t>;

double seconds_since(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now() - start).count();
}

[[noreturn]] void fail(const std::string &message) {
    std::cerr << "linbox-driver: " << message << std::endl;
    std::exit(2);
}

// ---------------------------------------------------------------------------------------------
// The files Zeebra writes (examples/fglm_operator_export.rs, examples/matrix_generator.rs).

struct OperatorFile {
    std::string row, modulus_text, input_digest;
    uint64_t modulus = 0;
    size_t dimension = 0, block = 0;
    Words rows, cols, values; // entry k: values[k] at (rows[k], cols[k]), by column then row
    Words left, right;        // D x block, row-major; column 0 of `right` is the class of 1
};

struct BlockTerm {
    size_t width = 0;
    Words values; // width x width, row-major
};

struct ReferenceFile {
    std::string operator_sha256, conversion;
    Words forward, transpose, scalar, minpoly;
    std::vector<BlockTerm> block; // term k, at the widest width that needs it
};

struct SequenceFile {
    std::string modulus_text;
    uint64_t modulus = 0;
    size_t width = 0, dimension = 0, length = 0, slack = 0;
    Words terms;                 // (length + slack) terms of width x width, row-major
    Words points, zeebra, planted; // determinants at `points`
    Words degrees;               // Zeebra's row degrees
};

uint64_t parse_word(const std::string &text) {
    if (text.empty() || text.size() > 20) fail("not a 64-bit decimal: '" + text + "'");
    unsigned __int128 value = 0;
    for (char c : text) {
        if (c < '0' || c > '9') fail("not a decimal: '" + text + "'");
        value = value * 10 + static_cast<unsigned>(c - '0');
    }
    if (value >> 64) fail("does not fit 64 bits: '" + text + "'");
    return static_cast<uint64_t>(value);
}

std::string expect_key(std::istream &in, const std::string &key) {
    std::string line;
    if (!std::getline(in, line)) fail("the file ends before '" + key + "'");
    if (line.compare(0, key.size(), key) != 0 ||
        (line.size() > key.size() && line[key.size()] != ' '))
        fail("expected '" + key + "', found '" + line + "'");
    return line.size() > key.size() ? line.substr(key.size() + 1) : std::string();
}

void read_words(std::istream &in, Words &out, size_t count) {
    out.resize(count);
    std::string token;
    for (size_t i = 0; i < count; ++i) {
        if (!(in >> token)) fail("the file ends inside a list of values");
        out[i] = parse_word(token);
    }
    std::getline(in, token); // the rest of the last line
}

OperatorFile read_operator(const std::string &path) {
    std::ifstream in(path);
    if (!in) fail("cannot read " + path);
    OperatorFile f;
    expect_key(in, "zeebra-fglm-operator v1");
    f.row = expect_key(in, "row");
    f.input_digest = expect_key(in, "input_digest");
    f.modulus_text = expect_key(in, "modulus");
    f.modulus = parse_word(f.modulus_text);
    expect_key(in, "variables");
    expect_key(in, "variable");
    f.dimension = parse_word(expect_key(in, "dimension"));
    if (expect_key(in, "orientation") != "column") fail("only the column orientation is read");
    expect_key(in, "order");
    f.block = parse_word(expect_key(in, "block"));
    expect_key(in, "seed_scalar");
    expect_key(in, "seed_block");
    size_t staircase = parse_word(expect_key(in, "staircase"));
    std::string line;
    for (size_t i = 0; i < staircase; ++i) std::getline(in, line);
    size_t entries = parse_word(expect_key(in, "entries"));
    Words flat;
    read_words(in, flat, 3 * entries);
    f.rows.resize(entries), f.cols.resize(entries), f.values.resize(entries);
    for (size_t k = 0; k < entries; ++k) {
        f.rows[k] = flat[3 * k], f.cols[k] = flat[3 * k + 1], f.values[k] = flat[3 * k + 2];
        if (f.rows[k] >= f.dimension || f.cols[k] >= f.dimension || f.values[k] >= f.modulus)
            fail("entry out of range");
    }
    expect_key(in, "left");
    read_words(in, f.left, f.dimension * f.block);
    expect_key(in, "right");
    read_words(in, f.right, f.dimension * f.block);
    expect_key(in, "end");
    return f;
}

ReferenceFile read_reference(const std::string &path, size_t dimension) {
    std::ifstream in(path);
    if (!in) fail("cannot read " + path);
    ReferenceFile f;
    expect_key(in, "zeebra-fglm-reference v1");
    f.operator_sha256 = expect_key(in, "operator_sha256");
    expect_key(in, "modulus");
    if (parse_word(expect_key(in, "dimension")) != dimension) fail("reference of another operator");
    expect_key(in, "forward");
    read_words(in, f.forward, dimension);
    expect_key(in, "transpose");
    read_words(in, f.transpose, dimension);
    size_t n = parse_word(expect_key(in, "scalar"));
    read_words(in, f.scalar, n);
    n = parse_word(expect_key(in, "block"));
    f.block.resize(n);
    for (size_t k = 0; k < n; ++k) {
        size_t index, width;
        if (!(in >> index >> width) || index != k) fail("block terms out of order");
        f.block[k].width = width;
        read_words(in, f.block[k].values, width * width);
    }
    n = parse_word(expect_key(in, "minpoly"));
    read_words(in, f.minpoly, n);
    f.conversion = expect_key(in, "conversion");
    expect_key(in, "end");
    return f;
}

SequenceFile read_sequence(const std::string &path) {
    std::ifstream in(path);
    if (!in) fail("cannot read " + path);
    SequenceFile f;
    expect_key(in, "zeebra-matrix-sequence v1");
    f.modulus_text = expect_key(in, "modulus");
    f.modulus = parse_word(f.modulus_text);
    f.width = parse_word(expect_key(in, "width"));
    f.dimension = parse_word(expect_key(in, "dimension"));
    f.length = parse_word(expect_key(in, "length"));
    f.slack = parse_word(expect_key(in, "slack"));
    expect_key(in, "terms");
    read_words(in, f.terms, (f.length + f.slack) * f.width * f.width);
    expect_key(in, "degrees");
    read_words(in, f.degrees, f.width);
    size_t points = parse_word(expect_key(in, "determinants"));
    Words flat;
    read_words(in, flat, 3 * points);
    for (size_t i = 0; i < points; ++i) {
        f.points.push_back(flat[3 * i]);
        f.zeebra.push_back(flat[3 * i + 1]);
        f.planted.push_back(flat[3 * i + 2]);
    }
    expect_key(in, "end");
    return f;
}

// The Givaro fields the driver can run a row in. Which of them LinBox computes exactly in, stage
// by stage, is what `smoke.py` and every reply's verification flags establish (README, "Fields").
typedef Givaro::Modular<int64_t> Int64Field;                           // p < 2^32
typedef Givaro::Modular<uint64_t> Uint64Field;                         // p < 2^32
typedef Givaro::Modular<uint64_t, __uint128_t> Uint128Field;           // p < 2^64 in Givaro
typedef Givaro::Modular<RecInt::ruint128, RecInt::ruint256> RecIntField; // p < 2^127
typedef Givaro::Modular<Givaro::Integer> IntegerField;                 // any p

template <class Field>
struct Io {
    static Field make(uint64_t p) { return Field(Givaro::Integer(p)); }
    static void put(const Field &F, typename Field::Element &slot, uint64_t value) {
        F.init(slot, Givaro::Integer(value));
    }
    static uint64_t get(const Field &F, const typename Field::Element &value) {
        Givaro::Integer out;
        F.convert(out, value);
        return static_cast<uint64_t>(out);
    }
};
template <>
struct Io<Uint128Field> {
    static Uint128Field make(uint64_t p) { return Uint128Field(p); }
    static void put(const Uint128Field &F, uint64_t &slot, uint64_t value) { F.init(slot, value); }
    static uint64_t get(const Uint128Field &, const uint64_t &value) { return value; }
};

template <class Field>
std::string field_name();
template <>
std::string field_name<Int64Field>() {
    return "Givaro::Modular<int64_t>";
}
template <>
std::string field_name<Uint64Field>() {
    return "Givaro::Modular<uint64_t>";
}
template <>
std::string field_name<Uint128Field>() {
    return "Givaro::Modular<uint64_t,__uint128_t>";
}
template <>
std::string field_name<RecIntField>() {
    return "Givaro::Modular<RecInt::ruint128,RecInt::ruint256>";
}
template <>
std::string field_name<IntegerField>() {
    return "Givaro::Modular<Givaro::Integer>";
}

template <class Field>
void put(const Field &F, typename Field::Element &slot, uint64_t value) {
    Io<Field>::put(F, slot, value);
}

template <class Field>
uint64_t get(const Field &F, const typename Field::Element &value) {
    return Io<Field>::get(F, value);
}

// ---------------------------------------------------------------------------------------------
// A recorded sequence behind the interface LinBox's Massey domains read.

template <class Field>
struct RecordedScalars {
    typedef typename Field::Element Element;
    const Field *F;
    std::vector<Element> terms;
    long length; // what `size()` reports: the domain adds its own iterations to it
    size_t pulled = 0;
    struct const_iterator {
        RecordedScalars *c = nullptr;
        size_t k = 0;
        const_iterator &operator++() {
            ++k;
            return *this;
        }
        const Element &operator*() {
            if (k >= c->terms.size()) throw std::out_of_range("scalar sequence exhausted");
            c->pulled = std::max(c->pulled, k + 1);
            return c->terms[k];
        }
    };
    const_iterator begin() { return const_iterator{this, 0}; }
    long size() const { return length; }
    const Field &field() const { return *F; }
    const Field &getField() const { return *F; }
};

struct Shape {
    size_t n;
    size_t rowdim() const { return n; }
    size_t coldim() const { return n; }
};

template <class Field>
struct RecordedBlocks {
    typedef LinBox::BlasMatrix<Field> Value;
    const Field *F;
    std::vector<Value> terms;
    size_t length, rows, cols;
    Shape shape;
    size_t pulled = 0;
    struct const_iterator {
        RecordedBlocks *c = nullptr;
        size_t k = 0;
        const_iterator &operator++() {
            ++k;
            return *this;
        }
        const Value &operator*() {
            if (k >= c->terms.size()) throw std::out_of_range("block sequence exhausted");
            c->pulled = std::max(c->pulled, k + 1);
            return c->terms[k];
        }
    };
    const_iterator begin() { return const_iterator{this, 0}; }
    size_t size() const { return length; }
    size_t rowdim() const { return rows; }
    size_t coldim() const { return cols; }
    const Field &field() const { return *F; }
    const Field &getField() const { return *F; }
    const Shape *getBB() const { return &shape; }
};

// ---------------------------------------------------------------------------------------------
// The determinant of a matrix generator, by this file's own arithmetic over the field.

// `P[k]` is the coefficient of x^k. Evaluated at 0..bound and interpolated, so `bound` must be at
// least the determinant's degree; the caller passes the sum of the generator's degrees.
template <class Field>
std::vector<typename Field::Element> determinant_polynomial(
    const Field &F, const std::vector<LinBox::BlasMatrix<Field>> &P, size_t w, size_t bound) {
    typedef typename Field::Element Element;
    size_t points = bound + 1;
    std::vector<Element> y(points);
    std::vector<Element> m(w * w);
    for (size_t t = 0; t < points; ++t) {
        Element x;
        put(F, x, static_cast<uint64_t>(t));
        for (size_t i = 0; i < w * w; ++i) F.assign(m[i], F.zero);
        for (size_t k = P.size(); k-- > 0;) // Horner
            for (size_t i = 0; i < w; ++i)
                for (size_t j = 0; j < w; ++j) {
                    F.mulin(m[i * w + j], x);
                    F.addin(m[i * w + j], P[k].getEntry(i, j));
                }
        Element det;
        F.assign(det, F.one);
        for (size_t c = 0; c < w; ++c) {
            size_t pivot = c;
            while (pivot < w && F.isZero(m[pivot * w + c])) ++pivot;
            if (pivot == w) {
                F.assign(det, F.zero);
                break;
            }
            if (pivot != c) {
                for (size_t j = 0; j < w; ++j) std::swap(m[pivot * w + j], m[c * w + j]);
                F.negin(det);
            }
            F.mulin(det, m[c * w + c]);
            Element inverse;
            F.inv(inverse, m[c * w + c]);
            for (size_t r = c + 1; r < w; ++r) {
                if (F.isZero(m[r * w + c])) continue;
                Element factor;
                F.mul(factor, m[r * w + c], inverse);
                for (size_t j = c; j < w; ++j) F.maxpyin(m[r * w + j], factor, m[c * w + j]);
            }
        }
        F.assign(y[t], det);
    }
    // Newton's divided differences on the nodes 0, 1, ..., bound: every denominator is 1..bound.
    std::vector<Element> inverse(points);
    for (size_t k = 1; k < points; ++k) {
        Element e;
        put(F, e, static_cast<uint64_t>(k));
        F.inv(inverse[k], e);
    }
    for (size_t k = 1; k < points; ++k)
        for (size_t t = points - 1; t >= k; --t) {
            F.subin(y[t], y[t - 1]);
            F.mulin(y[t], inverse[k]);
        }
    // Newton form to the monomial basis.
    std::vector<Element> poly(points);
    for (size_t i = 0; i < points; ++i) F.assign(poly[i], F.zero);
    for (size_t t = points; t-- > 0;) {
        Element node;
        put(F, node, static_cast<uint64_t>(t));
        for (size_t i = points - 1; i > 0; --i) {
            F.mulin(poly[i], node);
            F.negin(poly[i]);
            F.addin(poly[i], poly[i - 1]);
        }
        F.mulin(poly[0], node);
        F.negin(poly[0]);
        F.addin(poly[0], y[t]);
    }
    while (poly.size() > 1 && F.isZero(poly.back())) poly.pop_back();
    return poly;
}

template <class Field>
typename Field::Element determinant_at(const Field &F,
                                       const std::vector<LinBox::BlasMatrix<Field>> &P, size_t w,
                                       uint64_t point) {
    typedef typename Field::Element Element;
    std::vector<Element> m(w * w);
    Element x;
    put(F, x, point);
    for (size_t i = 0; i < w * w; ++i) F.assign(m[i], F.zero);
    for (size_t k = P.size(); k-- > 0;)
        for (size_t i = 0; i < w; ++i)
            for (size_t j = 0; j < w; ++j) {
                F.mulin(m[i * w + j], x);
                F.addin(m[i * w + j], P[k].getEntry(i, j));
            }
    Element det;
    F.assign(det, F.one);
    for (size_t c = 0; c < w; ++c) {
        size_t pivot = c;
        while (pivot < w && F.isZero(m[pivot * w + c])) ++pivot;
        if (pivot == w) return F.zero;
        if (pivot != c) {
            for (size_t j = 0; j < w; ++j) std::swap(m[pivot * w + j], m[c * w + j]);
            F.negin(det);
        }
        F.mulin(det, m[c * w + c]);
        Element inverse;
        F.inv(inverse, m[c * w + c]);
        for (size_t r = c + 1; r < w; ++r) {
            Element factor;
            F.mul(factor, m[r * w + c], inverse);
            for (size_t j = c; j < w; ++j) F.maxpyin(m[r * w + j], factor, m[c * w + j]);
        }
    }
    return det;
}

// ---------------------------------------------------------------------------------------------
// JSON, by hand: the output is one object of numbers, strings, booleans and flat lists.

struct Json {
    std::ostringstream out;
    bool first = true;
    void key(const std::string &k) {
        out << (first ? "{" : ",") << "\"" << k << "\":";
        first = false;
    }
    void text(const std::string &k, const std::string &v) {
        key(k);
        out << "\"";
        for (char c : v) {
            if (c == '"' || c == '\\') out << '\\';
            out << c;
        }
        out << "\"";
    }
    void number(const std::string &k, double v) {
        key(k);
        char buffer[64];
        std::snprintf(buffer, sizeof buffer, "%.9g", v);
        out << buffer;
    }
    void count(const std::string &k, uint64_t v) {
        key(k);
        out << v;
    }
    void flag(const std::string &k, bool v) {
        key(k);
        out << (v ? "true" : "false");
    }
    void raw(const std::string &k, const std::string &v) {
        key(k);
        out << v;
    }
    std::string close() { return out.str() + (first ? "{}" : "}"); }
};

std::string list(const std::vector<size_t> &values) {
    std::ostringstream out;
    out << "[";
    for (size_t i = 0; i < values.size(); ++i) out << (i ? "," : "") << values[i];
    out << "]";
    return out.str();
}

uint64_t peak_rss_bytes() {
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
#ifdef __APPLE__
    return static_cast<uint64_t>(usage.ru_maxrss); // bytes
#else
    return static_cast<uint64_t>(usage.ru_maxrss) * 1024; // kilobytes
#endif
}

struct Options {
    std::string operator_path, reference_path, sequence_path, field = "auto";
    std::vector<size_t> widths{1, 2, 4, 8};
    std::vector<std::string> methods{"massey-rec", "coppersmith"};
    std::vector<std::string> lengths{"hnrs", "linbox"};
    size_t apply_repeats = 200, independent = 8, slack = 32;
    bool scalar = true;
};

// The terms each rule gives a block of width w on a quotient of dimension D.
//   hnrs:   d_l + d_r + 1 with d_l = d_r = ceil(D / w) (Hyun, Neiger, Rahkooy and Schost,
//           arXiv:1712.04177, Theorem 2.6 and its proof, Theorem 5.5)
//   linbox: floor(D / m) + floor(D / n) + 10, what BlackboxBlockContainerBase sets as its size
//           (blackbox-block-container-base.h, __BW_EXTRA_STEPS = 10)
//   even, short: 2 ceil(D / w) and one fewer, to see where the generator stops being determined
size_t block_length(const std::string &rule, size_t d, size_t w) {
    if (rule == "hnrs") return 2 * ((d + w - 1) / w) + 1;
    if (rule == "even") return 2 * ((d + w - 1) / w);      // #1964's planted sequences
    if (rule == "short") return 2 * ((d + w - 1) / w) - 1; // one fewer: expected to fail
    if (rule == "linbox") return 2 * std::max<size_t>(d / w, 1) + 10;
    fail("unknown length rule " + rule);
}

// One generator method on a recorded sequence. Returns false when LinBox threw.
template <class Field>
struct Generated {
    bool ran = false;
    std::string error;
    double seconds = 0;
    std::vector<size_t> degrees;
    size_t pulled = 0;
    bool right = false; // a right generator (Coppersmith's)
    std::vector<LinBox::BlasMatrix<Field>> P;
};

template <class Field>
Generated<Field> generate(const Field &F, const std::string &method, RecordedBlocks<Field> &seq) {
    Generated<Field> g;
    seq.pulled = 0;
    auto start = Clock::now();
    try {
        if (method == "massey-rec"
#ifdef DRIVER_ITERATIVE_MASSEY
            || method == "massey"
#endif
        ) {
            // An early-termination threshold above the length: the whole recorded sequence is read.
            LinBox::BlockMasseyDomain<Field, RecordedBlocks<Field>> domain(&seq, seq.length + 1);
#ifdef DRIVER_ITERATIVE_MASSEY
            // LinBox 1.7.1's iterative masseyblock_left does not compile against its own
            // TriangularBlasMatrix (README, "What does not work"); this arm is off by default.
            if (method == "massey")
                domain.left_minpoly(g.P, g.degrees);
            else
#endif
                domain.left_minpoly_rec(g.P, g.degrees);
        } else if (method == "coppersmith") {
            LinBox::MatrixDomain<Field> MD(F);
            LinBox::BlockCoppersmithDomain<LinBox::MatrixDomain<Field>, RecordedBlocks<Field>>
                domain(MD, &seq, DEFAULT_BLOCK_EARLY_TERM_THRESHOLD);
            g.degrees = domain.right_minpoly(g.P);
            g.right = true;
        } else {
            fail("unknown method " + method);
        }
        g.ran = true;
    } catch (const std::exception &e) {
        g.error = e.what();
    } catch (const LinBox::LinboxError &e) {
        std::ostringstream text;
        text << e;
        g.error = text.str();
    } catch (...) {
        g.error = "LinBox threw";
    }
    g.seconds = seconds_since(start);
    g.pulled = seq.pulled;
    return g;
}

// Whether the generator annihilates the recorded sequence at every offset from `from`.
template <class Field>
bool annihilates(const Field &F, const Generated<Field> &g, const RecordedBlocks<Field> &seq,
                 size_t w) {
    typedef typename Field::Element Element;
    if (g.P.empty()) return false;
    size_t degree = g.P.size() - 1;
    if (seq.terms.size() <= degree) return false;
    std::vector<Element> acc(w * w);
    for (size_t s = 0; s + degree < seq.terms.size(); ++s) {
        for (auto &a : acc) F.assign(a, F.zero);
        for (size_t k = 0; k <= degree; ++k)
            for (size_t i = 0; i < w; ++i)
                for (size_t j = 0; j < w; ++j)
                    for (size_t t = 0; t < w; ++t) {
                        if (g.right)
                            F.axpyin(acc[i * w + j], seq.terms[s + k].getEntry(i, t),
                                     g.P[k].getEntry(t, j));
                        else
                            F.axpyin(acc[i * w + j], g.P[k].getEntry(i, t),
                                     seq.terms[s + k].getEntry(t, j));
                    }
        for (auto &a : acc)
            if (!F.isZero(a)) return false;
    }
    return true;
}

template <class Field>
std::string generator_report(const Field &F, const std::string &method, const std::string &rule,
                             size_t w, size_t length, RecordedBlocks<Field> &seq,
                             const Words *minpoly, const SequenceFile *planted) {
    typedef typename Field::Element Element;
    Json j;
    j.text("method", method);
    j.text("length_rule", rule);
    j.count("width", w);
    j.count("length", length);
    seq.length = length;
    Generated<Field> g = generate(F, method, seq);
    j.flag("ran", g.ran);
    j.number("generator_s", g.seconds);
    j.count("terms_read", g.pulled);
    if (!g.ran) {
        j.text("error", g.error);
        return j.close();
    }
    j.text("side", g.right ? "right" : "left");
    j.raw("degrees", list(g.degrees));
    size_t sum = 0;
    for (size_t d : g.degrees) sum += d;
    j.count("degree_sum", sum);
    j.count("coefficients", g.P.size());
    j.flag("annihilates_recorded", annihilates(F, g, seq, w));
    auto start = Clock::now();
    size_t bound = std::max(sum, w * (g.P.empty() ? 0 : g.P.size() - 1));
    if (planted == nullptr) {
        std::vector<Element> det = determinant_polynomial(F, g.P, w, std::min(bound, sum + 2 * w));
        j.number("determinant_s", seconds_since(start));
        bool zero = det.size() == 1 && F.isZero(det[0]);
        j.count("determinant_degree", zero ? 0 : det.size() - 1);
        j.flag("determinant_zero", zero);
        if (minpoly != nullptr && !zero) {
            // Equal up to the leading coefficient.
            bool equal = det.size() == minpoly->size();
            Element lead;
            if (equal) F.inv(lead, det.back());
            for (size_t i = 0; equal && i < det.size(); ++i) {
                Element monic, want;
                F.mul(monic, det[i], lead);
                put(F, want, (*minpoly)[i]);
                equal = F.areEqual(monic, want);
            }
            j.flag("determinant_is_zeebra_minpoly", equal);
        }
    } else {
        // Against Zeebra's generator of the same planted sequence: one constant ratio at every
        // point, and the same for the planted matrix itself.
        bool zeebra = true, plant = true, nonzero = true;
        Element rz, rp;
        for (size_t i = 0; i < planted->points.size(); ++i) {
            Element mine = determinant_at(F, g.P, w, planted->points[i]);
            Element theirs, planted_value, q;
            put(F, theirs, planted->zeebra[i]);
            put(F, planted_value, planted->planted[i]);
            if (F.isZero(mine) || F.isZero(theirs) || F.isZero(planted_value)) {
                nonzero = false;
                break;
            }
            F.div(q, mine, theirs);
            if (i == 0) F.assign(rz, q);
            zeebra = zeebra && F.areEqual(q, rz);
            F.div(q, mine, planted_value);
            if (i == 0) F.assign(rp, q);
            plant = plant && F.areEqual(q, rp);
        }
        j.flag("determinant_points_nonzero", nonzero);
        j.flag("determinant_proportional_to_zeebra", nonzero && zeebra);
        j.flag("determinant_proportional_to_planted", nonzero && plant);
        std::vector<size_t> mine(g.degrees), theirs(planted->degrees.begin(), planted->degrees.end());
        std::sort(mine.begin(), mine.end());
        std::sort(theirs.begin(), theirs.end());
        j.flag("degrees_are_zeebra_degrees", mine == theirs);
    }
    return j.close();
}

// ---------------------------------------------------------------------------------------------

template <class Field>
int run_operator(const Options &options, const OperatorFile &file, double load_seconds) {
    typedef typename Field::Element Element;
    typedef LinBox::SparseMatrix<Field, LinBox::SparseMatrixFormat::CSR> Blackbox;
    typedef LinBox::BlasVector<Field> Vector;
    typedef LinBox::BlasMatrix<Field> Block;
    const size_t D = file.dimension;
    Field F = Io<Field>::make(file.modulus);
    Json j;
    j.text("instrument", "linbox-driver");
    j.text("command", "run");
    j.text("row", file.row);
    j.text("modulus", file.modulus_text);
    j.text("field", field_name<Field>());
    j.count("dimension", D);
    j.count("entries", file.values.size());
    j.number("load_s", load_seconds);

    // Format conversion: the triples into LinBox's CSR, for T and for its transpose. CSR's
    // setEntry inserts into the middle of its arrays unless the entries arrive row by row (the
    // file's column order took 49 s at 919,935 entries), so T's are counting-sorted by row first
    // and the sort is inside the clock. The transpose's arrive in order as they are.
    auto start = Clock::now();
    Blackbox A(F, D, D), At(F, D, D);
    {
        std::vector<size_t> first(D + 1, 0), order(file.values.size());
        for (size_t k = 0; k < file.values.size(); ++k) ++first[file.rows[k] + 1];
        for (size_t i = 0; i < D; ++i) first[i + 1] += first[i];
        for (size_t k = 0; k < file.values.size(); ++k) order[first[file.rows[k]]++] = k;
        for (size_t k : order) {
            Element e;
            put(F, e, file.values[k]);
            A.setEntry(file.rows[k], file.cols[k], e);
        }
    }
    A.finalize();
    double convert_seconds = seconds_since(start);
    start = Clock::now();
    for (size_t k = 0; k < file.values.size(); ++k) {
        Element e;
        put(F, e, file.values[k]);
        At.setEntry(file.cols[k], file.rows[k], e);
    }
    At.finalize();
    j.number("convert_s", convert_seconds);
    j.number("convert_transpose_s", seconds_since(start));
    j.count("peak_rss_after_convert", peak_rss_bytes());

    auto column = [&](const Words &block, size_t c) {
        Vector v(F, D);
        for (size_t i = 0; i < D; ++i) put(F, v[i], block[i * file.block + c]);
        return v;
    };

    ReferenceFile reference;
    bool have_reference = !options.reference_path.empty();
    if (have_reference) reference = read_reference(options.reference_path, D);
    bool all_match = true;

    // Products against Zeebra's direct evaluation: T x, and the transpose two ways.
    {
        Vector x = column(file.left, std::min<size_t>(1, file.block - 1));
        Vector y(F, D), z(F, D), zt(F, D);
        A.apply(y, x);
        At.apply(z, x);
        A.applyTranspose(zt, x);
        bool stored = true;
        for (size_t i = 0; i < D; ++i) stored = stored && F.areEqual(z[i], zt[i]);
        j.flag("transpose_stored_equals_apply_transpose", stored);
        if (have_reference) {
            bool forward = true, transpose = true;
            for (size_t i = 0; i < D; ++i) {
                forward = forward && get(F, y[i]) == reference.forward[i];
                transpose = transpose && get(F, z[i]) == reference.transpose[i];
            }
            j.flag("forward_product_matches", forward);
            j.flag("transpose_product_matches", transpose);
            all_match = all_match && forward && transpose && stored;
        }
    }

    // Operator applications alone: no projection, no dot product.
    if (options.apply_repeats > 0) {
        Vector x = column(file.left, 0), y(F, D);
        auto time = [&](auto &&step) {
            start = Clock::now();
            for (size_t r = 0; r < options.apply_repeats; ++r) {
                step(y, x);
                std::swap(x, y);
            }
            return seconds_since(start) / static_cast<double>(options.apply_repeats);
        };
        j.count("apply_repeats", options.apply_repeats);
        j.number("apply_s", time([&](Vector &out, const Vector &in) { A.apply(out, in); }));
        j.number("apply_stored_transpose_s",
                 time([&](Vector &out, const Vector &in) { At.apply(out, in); }));
        j.number("apply_transpose_s",
                 time([&](Vector &out, const Vector &in) { A.applyTranspose(out, in); }));
    }

    // The scalar sequence u^T T^k v, as BlackboxContainer generates it, then MasseyDomain.
    // MasseyDomain::minpoly reads size() + 2 terms (DEFAULT_ADDITIONAL_ITERATION), so 2D + 2.
    auto scalar = [&](const Vector &u, const Vector &v, size_t terms, std::vector<Element> &out) {
        LinBox::BlackboxContainer<Field, Blackbox> container(&A, F, u, v);
        auto it = container.begin();
        out.resize(terms);
        auto t0 = Clock::now();
        for (size_t k = 0; k < terms; ++k) {
            F.assign(out[k], *it);
            if (k + 1 < terms) ++it;
        }
        return seconds_since(t0);
    };
    auto massey = [&](const std::vector<Element> &terms, std::vector<Element> &phi, double &secs) {
        RecordedScalars<Field> recorded{&F, terms, static_cast<long>(2 * D)};
        LinBox::MasseyDomain<Field, RecordedScalars<Field>> domain(&recorded, 2 * D + 3);
        Vector poly(F);
        size_t rank = 0;
        auto t0 = Clock::now();
        domain.minpoly(poly, rank, true);
        secs = seconds_since(t0);
        phi.assign(poly.begin(), poly.end());
        return recorded.pulled;
    };
    if (options.scalar) {
        const size_t terms = 2 * D + 2;
        std::vector<Element> sequence, phi;
        double sequence_seconds = scalar(column(file.left, 0), column(file.right, 0), terms, sequence);
        j.count("scalar_terms", terms);
        j.count("scalar_applications", terms - 1);
        j.number("scalar_sequence_s", sequence_seconds);
        if (have_reference) {
            bool match = reference.scalar.size() >= terms;
            for (size_t k = 0; match && k < terms; ++k)
                match = get(F, sequence[k]) == reference.scalar[k];
            j.flag("scalar_sequence_matches", match);
            all_match = all_match && match;
        }
        double massey_seconds = 0;
        size_t read = massey(sequence, phi, massey_seconds);
        j.number("scalar_massey_s", massey_seconds);
        j.count("scalar_massey_terms_read", read);
        j.count("scalar_minpoly_degree", phi.empty() ? 0 : phi.size() - 1);
        if (have_reference) {
            bool equal = phi.size() == reference.minpoly.size();
            for (size_t i = 0; equal && i < phi.size(); ++i)
                equal = get(F, phi[i]) == reference.minpoly[i];
            j.flag("scalar_minpoly_is_zeebra_minpoly", equal);
            all_match = all_match && equal;
        }
    }

    // Independent scalar projections: column i of the left block against column i of the right.
    if (options.independent > 0) {
        std::ostringstream sequences, masseys, degrees;
        size_t n = std::min(options.independent, file.block);
        for (size_t i = 0; i < n; ++i) {
            std::vector<Element> sequence, phi;
            double s = scalar(column(file.left, i), column(file.right, i), 2 * D + 2, sequence);
            double m = 0;
            massey(sequence, phi, m);
            char buffer[64];
            std::snprintf(buffer, sizeof buffer, "%s%.9g", i ? "," : "", s);
            sequences << buffer;
            std::snprintf(buffer, sizeof buffer, "%s%.9g", i ? "," : "", m);
            masseys << buffer;
            degrees << (i ? "," : "") << (phi.empty() ? 0 : phi.size() - 1);
        }
        j.raw("independent_sequence_s", "[" + sequences.str() + "]");
        j.raw("independent_massey_s", "[" + masseys.str() + "]");
        j.raw("independent_minpoly_degree", "[" + degrees.str() + "]");
    }

    // Genuine block sequences U^T T^k V, as BlackboxBlockContainer generates them.
    std::ostringstream blocks;
    bool first_block = true;
    for (size_t w : options.widths) {
        if (w > file.block) fail("the export carries narrower blocks than the width asked");
        size_t longest = 0;
        for (const std::string &rule : options.lengths)
            longest = std::max(longest, block_length(rule, D, w));
        // Coppersmith's domain stops itself, later than either rule: the slack is for it.
        bool coppersmith = std::find(options.methods.begin(), options.methods.end(),
                                     "coppersmith") != options.methods.end();
        if (coppersmith) longest = 2 * ((D + w - 1) / w) + options.slack;
        Block U(F, w, D), V(F, D, w);
        for (size_t i = 0; i < D; ++i)
            for (size_t c = 0; c < w; ++c) {
                Element e;
                put(F, e, file.left[i * file.block + c]);
                U.setEntry(c, i, e);
                put(F, e, file.right[i * file.block + c]);
                V.setEntry(i, c, e);
            }
        RecordedBlocks<Field> recorded{&F, {}, longest, w, w, Shape{D}};
        std::vector<double> elapsed; // seconds until term k was available
        {
            LinBox::BlackboxBlockContainer<Field, Blackbox> container(&A, F, U, V);
            auto it = container.begin();
            start = Clock::now();
            for (size_t k = 0; k < longest; ++k) {
                recorded.terms.push_back(*it);
                elapsed.push_back(seconds_since(start));
                if (k + 1 < longest) ++it;
            }
        }
        Json b;
        b.count("width", w);
        b.count("terms", longest);
        b.count("applications", (longest - 1) * w);
        b.number("sequence_s", elapsed.back());
        if (have_reference) {
            bool match = true;
            size_t compared = 0;
            for (size_t k = 0; k < longest; ++k) {
                if (k >= reference.block.size() || reference.block[k].width < w) continue;
                const BlockTerm &term = reference.block[k];
                for (size_t r = 0; r < w; ++r)
                    for (size_t c = 0; c < w; ++c)
                        match = match && get(F, recorded.terms[k].getEntry(r, c)) ==
                                             term.values[r * term.width + c];
                ++compared;
            }
            b.count("terms_compared", compared);
            b.flag("sequence_matches", match && compared == longest);
            all_match = all_match && match && compared == longest;
        }
        std::ostringstream generators;
        bool first = true;
        for (const std::string &rule : options.lengths) {
            size_t length = block_length(rule, D, w);
            Json l;
            l.text("length_rule", rule);
            l.count("length", length);
            l.count("applications", (length - 1) * w);
            l.number("sequence_s", elapsed[length - 1]);
            generators << (first ? "" : ",") << l.close();
            first = false;
            for (const std::string &method : options.methods)
                if (method != "coppersmith")
                    generators << ","
                               << generator_report(F, method, rule, w, length, recorded,
                                                   have_reference ? &reference.minpoly : nullptr,
                                                   static_cast<const SequenceFile *>(nullptr));
        }
        if (coppersmith) {
            // It reads the sequence until its own early termination; `terms_read` is its length.
            std::string report =
                generator_report(F, "coppersmith", "own", w, longest, recorded,
                                 have_reference ? &reference.minpoly : nullptr,
                                 static_cast<const SequenceFile *>(nullptr));
            size_t read = recorded.pulled;
            char buffer[96];
            std::snprintf(buffer, sizeof buffer, ",\"applications\":%zu,\"sequence_s\":%.9g}",
                          (read ? read - 1 : 0) * w, read ? elapsed[read - 1] : 0.0);
            report.pop_back();
            generators << (first ? "" : ",") << report << buffer;
            first = false;
        }
        b.raw("results", "[" + generators.str() + "]");
        blocks << (first_block ? "" : ",") << b.close();
        first_block = false;
    }
    j.raw("blocks", "[" + blocks.str() + "]");
    if (have_reference) {
        j.text("reference_operator_sha256", reference.operator_sha256);
        j.flag("all_direct_evaluations_match", all_match);
    }
    j.count("peak_rss", peak_rss_bytes());
    std::cout << j.close() << std::endl;
    return have_reference && !all_match ? 1 : 0;
}

template <class Field>
int run_planted(const Options &options, const SequenceFile &file) {
    typedef typename Field::Element Element;
    Field F = Io<Field>::make(file.modulus);
    const size_t w = file.width;
    RecordedBlocks<Field> recorded{&F, {}, file.length, w, w, Shape{file.dimension}};
    for (size_t k = 0; k < file.length + file.slack; ++k) {
        LinBox::BlasMatrix<Field> term(F, w, w);
        for (size_t r = 0; r < w; ++r)
            for (size_t c = 0; c < w; ++c) {
                Element e;
                put(F, e, file.terms[(k * w + r) * w + c]);
                term.setEntry(r, c, e);
            }
        recorded.terms.push_back(term);
    }
    Json j;
    j.text("instrument", "linbox-driver");
    j.text("command", "planted");
    j.text("modulus", file.modulus_text);
    j.text("field", field_name<Field>());
    j.count("dimension", file.dimension);
    j.count("width", w);
    j.count("length", file.length);
    j.count("slack", file.slack);
    std::ostringstream results;
    bool first = true;
    for (const std::string &method : options.methods) {
        results << (first ? "" : ",")
                << generator_report(F, method, "zeebra", w, file.length, recorded,
                                    static_cast<const Words *>(nullptr), &file);
        first = false;
    }
    j.raw("results", "[" + results.str() + "]");
    std::cout << j.close() << std::endl;
    return 0;
}

std::vector<std::string> split(const std::string &text) {
    std::vector<std::string> out;
    std::stringstream in(text);
    std::string item;
    while (std::getline(in, item, ','))
        if (!item.empty()) out.push_back(item);
    return out;
}

int usage() {
    std::cerr << "usage: linbox-driver run --operator FILE [--reference FILE] [--field auto|int64|uint64|uint128|recint|integer]\n"
                 "           [--widths 1,2,4,8] [--methods massey-rec,coppersmith]\n"
                 "           [--lengths hnrs,linbox,even,short] [--slack 32] [--apply-repeats N] [--independent N]\n"
                 "           [--no-scalar]\n"
                 "       linbox-driver planted --sequence FILE [--field auto|int64|uint64|uint128|recint|integer] [--methods ...]\n"
                 "       linbox-driver --version\n";
    return 2;
}

// `auto` is the field LinBox was found exact in at that size: int64 below 2^32, recint above.
template <class Run>
int with_field(const std::string &choice, uint64_t modulus, Run &&run) {
    bool word = modulus < (uint64_t(1) << 32);
    std::string field = choice == "auto" ? (word ? "int64" : "integer") : choice;
    if ((field == "int64" || field == "uint64") && !word)
        fail("Givaro::Modular<int64_t> and <uint64_t> take a modulus below 2^32");
    if (field == "int64") return run(static_cast<Int64Field *>(nullptr));
    if (field == "uint64") return run(static_cast<Uint64Field *>(nullptr));
    if (field == "uint128") return run(static_cast<Uint128Field *>(nullptr));
    if (field == "recint") return run(static_cast<RecIntField *>(nullptr));
    if (field == "integer") return run(static_cast<IntegerField *>(nullptr));
    fail("unknown field " + choice);
}

template <class Field>
int dispatch_operator(Field *, const Options &options, const OperatorFile &file, double load) {
    return run_operator<Field>(options, file, load);
}

template <class Field>
int dispatch_planted(Field *, const Options &options, const SequenceFile &file) {
    return run_planted<Field>(options, file);
}

} // namespace

int main(int argc, char **argv) {
    std::vector<std::string> args(argv + 1, argv + argc);
    if (args.size() == 1 && args[0] == "--version") {
        Json j;
        j.text("instrument", "linbox-driver");
        j.text("linbox", __LINBOX_VERSION);
        j.text("givaro", std::to_string(GIVARO_MAJOR_VERSION) + "." +
                             std::to_string(GIVARO_MINOR_VERSION) + "." +
                             std::to_string(GIVARO_REVISION_VERSION));
        j.text("fflas_ffpack", __FFLASFFPACK_VERSION);
#ifdef __FFLASFFPACK_USE_OPENMP
        j.flag("fflas_ffpack_openmp", true);
#else
        j.flag("fflas_ffpack_openmp", false);
#endif
#ifdef _OPENMP
        j.flag("driver_openmp", true);
#else
        j.flag("driver_openmp", false);
#endif
        j.text("compiler", DRIVER_CXX);
        j.text("compiler_version", __VERSION__);
        j.text("flags", DRIVER_CXXFLAGS);
        std::cout << j.close() << std::endl;
        return 0;
    }
    if (args.empty()) return usage();
    Options options;
    std::string command = args[0];
    for (size_t i = 1; i < args.size(); ++i) {
        auto value = [&]() -> std::string {
            if (i + 1 >= args.size()) fail(args[i] + " takes a value");
            return args[++i];
        };
        if (args[i] == "--operator") options.operator_path = value();
        else if (args[i] == "--reference") options.reference_path = value();
        else if (args[i] == "--sequence") options.sequence_path = value();
        else if (args[i] == "--field") options.field = value();
        else if (args[i] == "--methods") options.methods = split(value());
        else if (args[i] == "--lengths") options.lengths = split(value());
        else if (args[i] == "--apply-repeats") options.apply_repeats = parse_word(value());
        else if (args[i] == "--independent") options.independent = parse_word(value());
        else if (args[i] == "--slack") options.slack = parse_word(value());
        else if (args[i] == "--no-scalar") options.scalar = false;
        else if (args[i] == "--widths") {
            options.widths.clear();
            for (const std::string &w : split(value())) options.widths.push_back(parse_word(w));
        } else return usage();
    }
    if (command == "run" && !options.operator_path.empty()) {
        auto start = Clock::now();
        OperatorFile file = read_operator(options.operator_path);
        double load = seconds_since(start);
        return with_field(options.field, file.modulus, [&](auto *field) {
            return dispatch_operator(field, options, file, load);
        });
    }
    if (command == "planted" && !options.sequence_path.empty()) {
        SequenceFile file = read_sequence(options.sequence_path);
        return with_field(options.field, file.modulus, [&](auto *field) {
            return dispatch_planted(field, options, file);
        });
    }
    return usage();
}
