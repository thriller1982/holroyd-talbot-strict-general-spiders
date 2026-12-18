"""Independent exact check of the coefficient certificate in Lemma 2.

This program uses elementary arithmetic in Z[r,N]. It first expands the
unscaled polynomials. It then applies each change of variables to individual
monomials using the binomial theorem. No interpolation or sampling is used.
"""
from functools import lru_cache
from math import comb


class Poly(dict):
    """Sparse integer coefficients indexed by the two exponents."""
    def __init__(self, value=0):
        if isinstance(value, int):
            value = {(0, 0): value}
        super().__init__((ij, v) for ij, v in value.items() if v)

    def __add__(self, other):
        out = self.copy()
        for ij, v in Poly(other).items():
            out[ij] = out.get(ij, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({ij: -v for ij, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        rhs = Poly(other)
        for (i, j), v in self.items():
            for (p, q), w in rhs.items():
                key = (i+p, j+q)
                out[key] = out.get(key, 0) + v*w
        return Poly(out)

    __rmul__ = __mul__


def polynomials(region):
    r = Poly({(1, 0): 1})
    N = Poly({(0, 1): 1})
    m = r + N
    if region == 1:
        U, V = 2*r, 5*N - 4*r + 6
    else:
        U, V = r, N + 2*r + 1
    J = (m-1)*(m-2)*(m-3)*(m-4)
    H = N*(N-1)*((m-3)*(m-4)+(r-1)*(N-2))
    g = N-r
    u = r*(r-1)*(r-2)
    a = g*(N-1)*(N-2)+2*u
    v = r*g*(m-3)
    e = (r-1)*(m-4)
    z = N*(N-1)
    f = z+2*r*(r-1)
    P = 9*a*e*f + 9*z*v*e - 2*v*f*g*(m-3)
    Q = 9*u*e*f + 3*z*v*e
    R0 = 6*e*(r*(m-2)+f)
    R = v*R0
    L = U+V
    Z = V*J-L*H
    omega = (a+v)*U-u*L
    S = g*m*U*omega*V*J
    T = (m-2)*L*L*r*N*Z
    return (P,
            T*(P*U-Q*L) + R0*S*L,
            T*((m-2)*(P*(r*V*J-(r*V-U*N)*H)-Q*m*V*J)
               -R*g*(m-1)*Z) + R0*S*(m-2)*m*V*J)


@lru_cache(None)
def power(coeff, exponent):
    # coeff is an immutable list of monomial/coefficient pairs.
    p = Poly(dict(coeff))
    result = Poly(1)
    for _ in range(exponent):
        result = result * p
    return result


def transform(p, region, degree):
    # Substitute r=3+x, N=b/h. Each r^i N^j gets h^(degree-j).
    if max(i+j for i, j in p) != degree:
        raise ArithmeticError("Unexpected total degree")
    if region == 1:
        b = {(0, 0): 18, (1, 0): 6, (0, 1): 20, (1, 1): 8}
        h = {(0, 0): 3, (0, 1): 3}
    else:
        b = {(0, 0): 20, (1, 0): 8, (0, 1): 1}
        h = {(0, 0): 3}
    out = Poly()
    for j in range(degree+1):
        col = Poly()
        for (i, k), value in p.items():
            if k == j:
                col += Poly({(t, 0): value*comb(i, t)*3**(i-t)
                             for t in range(i+1)})
        if col:
            out += col*power(tuple(b.items()), j)*power(tuple(h.items()), degree-j)
    return out


def check():
    expected = {
        1: [(64, 2598156), (361, 4305983475308544),
            (625, 612117080932486072320)],
        2: [(35, 21), (179, 162), (314, 162)],
    }
    for region in (1, 2):
        for j, (poly, degree) in enumerate(zip(polynomials(region), (7, 18, 24)), 1):
            coef = transform(poly, region, degree)
            if coef.get((0, 0), 0) <= 0 or min(coef.values()) <= 0:
                raise ArithmeticError("Coefficient sign failure")
            if max(max(key) for key in coef) > degree:
                raise ArithmeticError("Unexpected partial degree")
            entry = len(coef), min(coef.values())
            if entry != expected[region][j-1]:
                raise ArithmeticError((region, j, entry))
            print(region, j, *entry)


if __name__ == "__main__":
    check()
