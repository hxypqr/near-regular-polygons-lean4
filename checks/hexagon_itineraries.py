"""Section 7. Check all ordinary impacts of the 42 hexagon words exactly.

The coordinates of (X,Y) in the Euclidean plane are (sqrt(3)*X/2,Y/2).
No floating point arithmetic, modular reduction, or external modules are used.
This regression test is independent of the Lean kernel.
"""
V = [(1, -1), (1, 1), (0, 2), (-1, 1), (-1, -1), (0, -2)]
N = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
B = (17, 24, 45, 50, 56, 69, 71, 73, 84, 89, 104, 111, 119, 126)


def side(j, p):
    a, b = N[j]
    return a*p[0] + b*p[1] - 2


def reflect(j, p):
    a, b = N[j]
    u = side(j, p)
    assert u % 2 == 0
    return p[0] - a*(u//2), p[1] - 3*b*(u//2)


def verify(x, y, i, b):
    def height(j):
        t = (2*j-1-i) % 12
        return min(t, 12-t)
    u, v = height(x), height(y)
    labels = [((i+h)//2 + k*h) % 6
              for h in range(min(u, v)+1, max(u, v), 2)
              for k in range(24*b)]
    if u > v:
        labels.reverse()
    assert labels[0] == x and reflect(x, V[x]) == V[x]
    word = labels[1:]
    assert len(word) == (24 if y-x == 1 else 48)*b - 1
    a, q = V[x], V[y]
    for j in reversed(word):
        q = reflect(j, q)
    length4 = 3*(q[0]-a[0])**2 + (q[1]-a[1])**2
    assert length4 == 4*(1 if y-x == 1 else 3)*(1296*b*b+36*b+1)
    n0, d0 = 0, 1
    for j in word:
        n = -side(j, a)
        d = side(j, q) + n
        assert 0 < n < d and n0*d < n*d0
        for m in range(6):
            f = (d-n)*side(m, a) + n*side(m, q)
            assert (f == 0 if m == j else f < 0)
        a, q = reflect(j, a), reflect(j, q)
        n0, d0 = n, d
    assert q == V[y]
    return len(word)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertion checks require Python without -O")
    counts = [verify(x, y, i, b) for b in B
              for x, y, i in [(0, 1, 4), (1, 2, 0), (0, 2, 5)]]
    assert len(counts) == 42 and sum(counts) == 99606
    print("Verified 42 hexagon words with 99606 ordinary impacts using integers.")
