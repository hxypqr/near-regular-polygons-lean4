"""Compare closed reflection lists with independently traced billiards."""

from math import cos, hypot, pi, sin


def expected(n, span, a, b):
    m = 4 * n * a
    count = 2 * n * b

    def row(i, h, length):
        return ((i + h * j) % n for j in range(length))

    if span == 1:
        for t in range(count):
            if t:
                yield (2 * t) % n
            yield from row(2 * t + 1, 2, m + 1)
        return
    for t in range(count):
        i = 1 - 6 * t
        yield from row(i, 1, m - 1)
        yield from row(i, 3, m)
        yield from row(i + 1, 5, 1 if n == 5 else m - 1)
        yield from row(i - 5, 3, m)
    for t in range(count):
        i = 1 - 2 * t
        yield from row(i, 1, m + 1)
        yield from row(i + 2, 3, m - 1)


def trace(n, span, a, b):
    """Intersect the ray against all outward facing walls at each step."""
    t = pi / n
    radius = 0.5 / sin(t)
    points = [(radius * cos(2 * t * j), radius * sin(2 * t * j))
              for j in range(n)]
    edges = [(x, y, u - x, v - y) for (x, y), (u, v)
             in zip(points, points[1:] + points[:1])]
    q = sin(span * t) / sin(t)
    shear = 4 * n * cos(t) / sin(t)
    phi = -t if span == 1 else 2 * t
    horizontal = q * shear * b * sin(phi) ** 2
    vertical = q * (1 - shear * b * sin(phi) * cos(phi)) + shear * a * horizontal
    x, y = points[0]
    tx, ty = points[span]
    ex, ey = (tx - x) / q, (ty - y) / q
    sign = 1 if span == 1 else -1
    u = vertical * ex - sign * horizontal * ey
    v = vertical * ey + sign * horizontal * ex
    length = hypot(u, v)
    u, v = u / length, v / length
    elapsed, prev, phase, parity = 0.0, -1, 0, 1
    for _ in range(1_000_000):
        best = float("inf")
        hit = None
        for j, (ox, oy, dx, dy) in enumerate(edges):
            if j == prev:
                continue
            den = u * dy - v * dx
            if den <= 0:
                continue
            step = ((ox - x) * dy - (oy - y) * dx) / den
            if step < best:
                best, hit = step, j
        assert hit is not None and best > 0
        if elapsed + best >= length - 1e-6:
            error = hypot(x + u * (length - elapsed) - tx,
                          y + v * (length - elapsed) - ty)
            assert error < 1e-5, (n, span, a, b, error)
            assert (phase % n, parity) == (2 - span, -sign)
            return
        x += best * u
        y += best * v
        elapsed += best
        ox, oy, dx, dy = edges[hit]
        r = (x - ox) * dx + (y - oy) * dy
        assert 0 < r < 1
        phase += parity * (2 * hit + 1)
        parity *= -1
        prev = hit
        yield hit
        height = u * dy - v * dx
        u, v = u - 2 * height * dy, v + 2 * height * dx
        norm = hypot(u, v)
        u, v = u / norm, v / norm
    raise ArithmeticError("Exceeded reflection budget")


def check():
    cases = hits = 0
    for n in range(5, 14):
        for span in (1, 2):
            for a in range(1, 4):
                for b in range(1, 4):
                    args = n, span, a, b
                    for i, (actual, proposed) in enumerate(
                            zip(trace(*args), expected(*args), strict=True)):
                        assert actual == proposed, (args, i, actual, proposed)
                        hits += 1
                    cases += 1
    print(f"Matched {cases} paths with {hits} collisions.")


if __name__ == "__main__":
    check()
