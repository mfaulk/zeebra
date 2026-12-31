"""Exact small extension-field matrices using the existing Rust-backed ring elements."""

from ._extension_array import _element, _integer, _power, _ring


class ExtensionMatrix:
    """Matrix-shaped adapter for extension arrays; coefficients share the ring encoding."""

    def __init__(self, field, shape, entries, *, ring=None, converted=False):
        self.field = field
        self.shape = tuple(shape)
        self.ring = ring or _ring(field)
        if len(self.shape) != 2 or len(entries) != self.shape[0] * self.shape[1]:
            raise ValueError("matrix entries do not match its shape")
        self.data = list(entries) if converted else [
            _element(self.ring, field, value) for value in entries
        ]

    @property
    def _entries(self):
        return [_integer(value, self.field) for value in self.data]

    @classmethod
    def _from(cls, original, rows, columns, data):
        return cls(original.field, (rows, columns), data, ring=original.ring, converted=True)

    def _rows(self):
        rows, columns = self.shape
        return [self.data[index * columns:(index + 1) * columns]
                for index in range(rows)]

    def transpose(self):
        rows, columns = self.shape
        data = [self.data[i * columns + j] for j in range(columns) for i in range(rows)]
        return self._from(self, columns, rows, data)

    def _rref(self):
        rows = [list(row) for row in self._rows()]
        count, columns = self.shape
        pivots = []
        target = 0
        for column in range(columns):
            source = next((index for index in range(target, count)
                           if rows[index][column]), None)
            if source is None:
                continue
            rows[target], rows[source] = rows[source], rows[target]
            inverse = _power(rows[target][column], -1, self.field, self.ring)
            rows[target] = [entry * inverse for entry in rows[target]]
            for index in range(count):
                if index != target and rows[index][column]:
                    factor = rows[index][column]
                    rows[index] = [entry - factor * pivot
                                   for entry, pivot in zip(rows[index], rows[target])]
            pivots.append(column)
            target += 1
            if target == count:
                break
        return rows, pivots

    def rank(self):
        return len(self._rref()[1])

    def row_space(self):
        rows, pivots = self._rref()
        return self._from(self, len(pivots), self.shape[1],
                          [entry for row in rows[:len(pivots)] for entry in row])

    def column_space(self):
        return self.transpose().row_space()

    def kernel(self):
        rows, pivots = self._rref()
        columns = self.shape[1]
        free = [column for column in range(columns) if column not in pivots]
        basis = []
        for column in free:
            vector = [self.ring.zero for _ in range(columns)]
            vector[column] = self.ring.one
            for index, pivot in enumerate(pivots):
                vector[pivot] = -rows[index][column]
            basis.extend(vector)
        return self._from(self, len(free), columns, basis).row_space()

    def left_kernel(self):
        return self.transpose().kernel()

    def __mul__(self, other):
        rows, width = self.shape
        other_width, columns = other.shape
        if width != other_width or self.field != other.field:
            raise ValueError("matrix product dimensions or fields differ")
        left, right = self._rows(), other._rows()
        data = []
        for i in range(rows):
            for j in range(columns):
                value = self.ring.zero
                for k in range(width):
                    value = value + left[i][k] * right[k][j]
                data.append(value)
        return self._from(self, rows, columns, data)

    def det(self):
        size, columns = self.shape
        if size != columns:
            raise ValueError("determinant needs a square matrix")
        rows = [list(row) for row in self._rows()]
        determinant = self.ring.one
        for column in range(size):
            source = next((i for i in range(column, size) if rows[i][column]), None)
            if source is None:
                return 0
            if source != column:
                rows[column], rows[source] = rows[source], rows[column]
                determinant = -determinant
            pivot = rows[column][column]
            determinant = determinant * pivot
            inverse = _power(pivot, -1, self.field, self.ring)
            for i in range(column + 1, size):
                factor = rows[i][column] * inverse
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[column])]
        return _integer(determinant, self.field)

    def inverse(self):
        size, columns = self.shape
        if size != columns:
            raise ValueError("inverse needs a square matrix")
        rows = [row + [self.ring.one if i == j else self.ring.zero
                       for j in range(size)] for i, row in enumerate(self._rows())]
        for column in range(size):
            source = next((i for i in range(column, size) if rows[i][column]), None)
            if source is None:
                raise ZeroDivisionError("singular matrix")
            rows[column], rows[source] = rows[source], rows[column]
            inverse = _power(rows[column][column], -1, self.field, self.ring)
            rows[column] = [entry * inverse for entry in rows[column]]
            for i in range(size):
                if i != column and rows[i][column]:
                    factor = rows[i][column]
                    rows[i] = [a - factor * b for a, b in zip(rows[i], rows[column])]
        return self._from(self, size, size,
                          [entry for row in rows for entry in row[size:]])

    def solve(self, right):
        return self.inverse() * right

    def __pow__(self, exponent):
        size, columns = self.shape
        if size != columns or exponent < 0:
            raise ValueError("matrix power needs a square matrix and nonnegative exponent")
        result = self._from(self, size, size,
                            [self.ring.one if i == j else self.ring.zero
                             for i in range(size) for j in range(size)])
        factor = self
        while exponent:
            if exponent & 1:
                result = result * factor
            exponent >>= 1
            if exponent:
                factor = factor * factor
        return result
