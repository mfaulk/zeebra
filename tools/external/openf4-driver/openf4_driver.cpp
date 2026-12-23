// Runs OpenF4's library entry points on a system read from a file (#2006).
//
// Zeebra's own code against the three functions libopenf4.h declares; no OpenF4 source is copied.
// OpenF4 is GPL-3.0-or-later, so the executable this builds is too, and it is only ever run as a
// subprocess (src/grobner/external/openf4.rs).
//
// OpenF4's text parsers accept input they then misread: a variable name that is a prefix of another
// is dropped from a monomial, and so is a coefficient variable that occurs in a ring variable's
// name. This driver refuses both instead of passing them through. A repeated monomial inside one
// polynomial is also misread (the second term is dropped); the caller merges terms, since
// detecting that here would mean a second polynomial parser.
#include <libopenf4.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef USE_OPENMP
#include <omp.h>
#endif

namespace {

// The name OpenF4 is told the extension's generator has; coefficients are polynomials in it.
const char* const kGenerator = "t";

int usage() {
  std::cerr << "usage: openf4-driver [--threads <n>] <system> <basis>\n"
               "       openf4-driver --version\n";
  return 2;
}

int refuse(const std::string& why) {
  std::cerr << "openf4-driver: " << why << "\n";
  return 2;
}

std::string trimmed(const std::string& text) {
  const size_t first = text.find_first_not_of(" \t\r");
  if (first == std::string::npos) return "";
  const size_t last = text.find_last_not_of(" \t\r");
  return text.substr(first, last - first + 1);
}

}  // namespace

int main(int argc, char** argv) {
  int threads = 1;
  std::vector<std::string> paths;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "--version") {
#ifdef USE_OPENMP
      std::cout << "openf4-driver 1 openmp\n";
#else
      std::cout << "openf4-driver 1 serial\n";
#endif
      return 0;
    }
    if (arg == "--threads") {
      if (++i >= argc) return usage();
      threads = std::atoi(argv[i]);
      if (threads < 1) return usage();
    } else {
      paths.push_back(arg);
    }
  }
  if (paths.size() != 2) return usage();
#ifndef USE_OPENMP
  if (threads != 1) return refuse("built without OpenMP; only --threads 1 is served");
#endif

  std::ifstream in(paths[0]);
  if (!in) return refuse("cannot read " + paths[0]);
  std::string kind, modulus, line;
  std::vector<std::string> variables, polynomials;
  while (std::getline(in, line)) {
    line = trimmed(line);
    if (line.empty()) continue;
    std::istringstream words(line);
    std::string head;
    words >> head;
    if (head == "field") {
      words >> kind;
      std::getline(words, modulus);
      modulus = trimmed(modulus);
    } else if (head == "vars") {
      std::string name;
      while (words >> name) variables.push_back(name);
    } else {
      polynomials.push_back(line);
    }
  }
  if (variables.empty()) return refuse("no `vars` line");
  if (polynomials.empty()) return refuse("no polynomial");
  for (size_t i = 0; i < variables.size(); ++i) {
    for (size_t j = 0; j < variables.size(); ++j) {
      if (i != j && variables[j].find(variables[i]) != std::string::npos) {
        return refuse("variable " + variables[i] + " occurs inside " + variables[j] +
                      ", which OpenF4's monomial parser misreads");
      }
    }
    if (kind == "gf2ext" && variables[i].find(kGenerator) != std::string::npos) {
      return refuse("variable " + variables[i] + " contains the field generator's name");
    }
  }

  const int n = static_cast<int>(variables.size());
  std::vector<std::string> basis;
  const auto start = std::chrono::steady_clock::now();
  if (kind == "prime") {
    const long long p = std::atoll(modulus.c_str());
    if (p < 3 || p > 4294967291LL) return refuse("prime outside 3..4294967291: " + modulus);
    basis = groebnerBasisF4(p, n, variables, polynomials, threads, 0);
  } else if (kind == "gf2") {
    basis = groebnerBasisGF2F4(n, variables, polynomials, threads, 0);
  } else if (kind == "gf2ext") {
    if (modulus.empty()) return refuse("`field gf2ext` names no modulus");
    basis = groebnerBasisGF2ExtensionF4(modulus, n, variables, kGenerator, polynomials, threads, 0);
  } else {
    return refuse("unknown field kind: " + kind);
  }
  const auto elapsed = std::chrono::steady_clock::now() - start;
  if (basis.empty()) return refuse("OpenF4 returned no basis");

  std::ofstream out(paths[1]);
  if (!out) return refuse("cannot write " + paths[1]);
  for (const std::string& polynomial : basis) out << polynomial << "\n";
  out.close();
  if (!out) return refuse("cannot write " + paths[1]);

  int effective = 1;
#ifdef USE_OPENMP
  effective = std::min(threads, omp_get_num_procs());
#endif
  std::cout << "solve_ns "
            << std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count() << "\n"
            << "threads " << effective << "\n"
            << "polynomials " << basis.size() << "\n";
  return 0;
}
