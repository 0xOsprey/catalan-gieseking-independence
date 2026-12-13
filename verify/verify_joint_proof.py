#!/usr/bin/env python3
"""
Independent symbolic, modular, and numerical verification for the joint
Catalan + Gieseking Kummer independence proof:
  - Mod-2917 witness (fixes zeta9, 2, 1-i, alphaI; moves alphaY)
  - Mod-3889 witness (fixes zeta9, 2, 1-i, alphaY; moves alphaI)
  - Exact algebraic identities for alphaI, alphaY, and (1-i)^{1/3^n}
  - 2x2 mod-3 Kummer cocycle determinant check
  - Figure-eight knot volume identity:
      V_8 = 2 * Cl_2(pi/3) = (3 * sqrt(3) / 2) * L(2, chi_{-3})
"""

import cmath
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True


def check_mod2917():
    print("=== Check 1: Mod-2917 Joint Witness ===")
    p = 2917
    assert is_prime(p)
    assert (p - 1) // 3 == 972

    i = 54
    z9 = 884
    z3 = 247
    a_cat = 1284
    a_gies = 683

    assert (i * i + 1) % p == 0
    assert pow(z9, 9, p) == 1
    assert pow(z9, 3, p) != 1
    assert (pow(z9, 6, p) + pow(z9, 3, p) + 1) % p == 0
    assert z3 == pow(z9, 3, p)
    assert (z3 * z3 + z3 + 1) % p == 0

    den_cat = (1 + i * z3 * z3) % p
    assert den_cat != 0
    assert (a_cat * den_cat) % p == (1 + i * z3) % p

    den_gies = (1 + pow(z9, 8, p)) % p
    assert den_gies != 0
    assert (a_gies * den_gies) % p == (1 + pow(z9, 5, p)) % p

    assert pow(z9, 972, p) == 1
    assert pow(2, 972, p) == 1
    assert pow(a_cat, 972, p) == 1
    assert pow((1 - i) % p, 972, p) == 1
    assert pow(a_gies, 972, p) != 1

    print(
        "  [PASS] p=2917: i=54, z9=884, z3=247, aCat=1284 (cube), "
        "aGies=683 (non-cube), 2 (cube), 1-i (cube)."
    )


def check_mod3889():
    print("=== Check 2: Mod-3889 Joint Witness ===")
    p = 3889
    assert is_prime(p)
    assert (p - 1) // 3 == 1296

    i = 454
    z9 = 238
    z3 = 1998
    a_cat = 1756
    a_gies = 3784

    assert (i * i + 1) % p == 0
    assert pow(z9, 9, p) == 1
    assert pow(z9, 3, p) != 1
    assert (pow(z9, 6, p) + pow(z9, 3, p) + 1) % p == 0
    assert z3 == pow(z9, 3, p)
    assert (z3 * z3 + z3 + 1) % p == 0

    den_cat = (1 + i * z3 * z3) % p
    assert den_cat != 0
    assert (a_cat * den_cat) % p == (1 + i * z3) % p

    den_gies = (1 + pow(z9, 8, p)) % p
    assert den_gies != 0
    assert (a_gies * den_gies) % p == (1 + pow(z9, 5, p)) % p

    assert pow(z9, 1296, p) == 1
    assert pow(2, 1296, p) == 1
    assert pow(a_gies, 1296, p) == 1
    assert pow(a_cat, 1296, p) != 1

    print(
        "  [PASS] p=3889: i=454, z9=238, z3=1998, aGies=3784 (cube), "
        "aCat=1756 (non-cube), 2 (cube)."
    )


def gaussian_pow(a: int, b: int, n: int):
    """Exact power (a + b*i)^n in Z[i]."""
    ra, rb = 1, 0
    ba, bb = a, b
    while n > 0:
        if n & 1:
            ra, rb = ra * ba - rb * bb, ra * bb + rb * ba
        ba, bb = ba * ba - bb * bb, 2 * ba * bb
        n >>= 1
    return ra, rb


def check_one_sub_i_roots():
    print("=== Check 3: (1 - i)^{1/3^n} Identity from 2^{1/3^n} and K0 ===")
    # (1 - i)^2 = -2i = 2 * (-i)
    assert (1 - 1j) ** 2 == 2 * (-1j)

    for n in range(0, 12):
        N = 3 ** n
        c_pair = (0, -1) if (N % 4 == 1) else (0, 1)
        assert gaussian_pow(c_pair[0], c_pair[1], N) == (0, -1)
        c = -1j if (N % 4 == 1) else 1j
        assert abs(c ** N - (-1j)) < 1e-10
        r2 = (2.0) ** (1.0 / N)
        for k in range(min(N, 9)):
            w = cmath.exp(cmath.log(1 - 1j) / N + 2j * math.pi * k / N)
            assert abs(w ** N - (1 - 1j)) < 1e-10
            zeta = (w ** 2) / (r2 * c)
            assert abs(zeta ** N - 1.0) < 1e-9
            # Recover w from w^2 and 1 - i using (3^n + 1) / 2:
            m = (N + 1) // 2
            w_rec = ((w ** 2) ** m) / (1 - 1j)
            assert abs(w_rec - w) < 1e-9

    print("  [PASS] (1 - i)^{1/3^n} is uniquely expressed via (1-i), c in {±i}, 2^{1/3^n}, and mu_{3^n}.")


def check_mod3_determinant():
    print("=== Check 4: 2x2 Mod-3 Kummer Determinant & Complex Fiber Checks ===")
    # sigma_1 fixes wCat (coord 0 mod 3) and maps wGies -> z3^a * wGies (a in {1,2} mod 3)
    # sigma_2 fixes wGies (coord 0 mod 3) and maps wCat -> z3^b * wCat (b in {1,2} mod 3)
    for a in (1, 2):
        for b in (1, 2):
            mat = [[a % 3, 0], [0, b % 3]]
            det = (mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]) % 3
            assert det != 0

    # Complex sanity checks for zeta3, alphaI, alphaY:
    z9 = cmath.exp(2j * math.pi / 9.0)
    z3_gies = z9 ** 3
    z3_cat = (-1.0 + math.sqrt(3.0) * 1j) / 2.0
    assert abs(z3_gies - z3_cat) < 1e-15

    alpha_i = (1.0 + 1j * z3_cat) / (1.0 + 1j * (z3_cat ** 2))
    alpha_i_unit = -(2.0 + 1j * (z3_cat - z3_cat ** 2)) * z3_cat
    assert abs(alpha_i - alpha_i_unit) < 1e-14

    alpha_y = (1.0 + z9 ** 5) / (1.0 + z9 ** 8)
    alpha_y_unit = z9 - z9 ** 2 + z9 ** 3 - z9 ** 4 + z9 ** 5
    assert abs(alpha_y - alpha_y_unit) < 1e-14

    print("  [PASS] 2x2 mod-3 Kummer matrix invertible for all nonzero (a, b); alphaI, alphaY identities match.")


def check_figure_eight_volume():
    print("=== Check 5: Figure-Eight Volume, Cl_2(pi/3), L(2, chi_{-3}) & Catalan Sanity ===")
    # Evaluate V_8 = -2 * int_0^{pi/3} log(2 * sin(t/2)) dt via composite Simpson on [eps, pi/3]
    # Note log(2*sin(t/2)) ~ log(t) near 0; integrate log(t) analytically and smooth remainder numerically:
    # int_0^a log(2*sin(t/2)) dt = int_0^a log(t) dt + int_0^a log(2*sin(t/2)/t) dt
    #                            = a*(log(a) - 1) + int_0^a log(sin(t/2)/(t/2)) dt
    a = math.pi / 3.0
    N = 10000
    h = a / N

    def g(t: float) -> float:
        if t == 0.0:
            return 0.0
        return math.log(math.sin(t / 2.0) / (t / 2.0))

    simpson_g = g(0.0) + g(a)
    for k in range(1, N):
        t = k * h
        simpson_g += (4.0 if k % 2 == 1 else 2.0) * g(t)
    simpson_g *= h / 3.0

    cl2_pi_3_int = -(a * (math.log(a) - 1.0) + simpson_g)
    v8_from_int = 2.0 * cl2_pi_3_int

    # L(2, chi_{-3}) = sum_{k=0}^\infty (1/(3k+1)^2 - 1/(3k+2)^2)
    # Use tail correction via Euler-Maclaurin / integral:
    # f(k) = 1/(3k+1)^2 - 1/(3k+2)^2 ~ 2 / (3k)^3 = 2/(27 k^3)
    M = 200000
    l2 = 0.0
    for k in range(M):
        l2 += 1.0 / ((3 * k + 1) ** 2) - 1.0 / ((3 * k + 2) ** 2)
    # Tail from M to inf: sum_{k>=M} (6k+3)/((3k+1)^2 (3k+2)^2) approx 1/(27 * M^2)
    l2 += 1.0 / (27.0 * (M ** 2))
    v8_from_L = (3.0 * math.sqrt(3.0) / 2.0) * l2

    # Direct series Cl_2(pi/3) = sum_{n=1}^\infty sin(n*pi/3)/n^2
    # sin(n*pi/3) has period 6: (0, sqrt(3)/2, sqrt(3)/2, 0, -sqrt(3)/2, -sqrt(3)/2)
    # Pairing positive and negative terms in blocks of 6:
    cl2_series = 0.0
    s3_2 = math.sqrt(3.0) / 2.0
    for m in range(100000):
        b = 6 * m
        cl2_series += s3_2 * (
            1.0 / ((b + 1) ** 2)
            + 1.0 / ((b + 2) ** 2)
            - 1.0 / ((b + 4) ** 2)
            - 1.0 / ((b + 5) ** 2)
        )
    v8_from_series = 2.0 * cl2_series

    # Check agreement:
    assert abs(v8_from_int - v8_from_L) < 1e-10, f"int vs L diff: {abs(v8_from_int - v8_from_L)}"
    assert abs(v8_from_int - v8_from_series) < 1e-10, f"int vs series diff: {abs(v8_from_int - v8_from_series)}"
    assert abs(v8_from_int - 2.02988321281930725) < 1e-10

    # Catalan's constant sanity check
    G = sum((-1) ** n / ((2 * n + 1) ** 2) for n in range(500000)) + 0.5 * (
        (-1) ** 500000 / (1000001 ** 2)
    )
    assert abs(G - 0.915965594177219015) < 1e-12

    print(
        f"  [PASS] V_8 = 2*Cl_2(pi/3) = (3*sqrt(3)/2)*L(2, chi_-3) = {v8_from_int:.15f}; "
        f"G = {G:.15f}."
    )


if __name__ == "__main__":
    check_mod2917()
    check_mod3889()
    check_one_sub_i_roots()
    check_mod3_determinant()
    check_figure_eight_volume()
    print("\nALL JOINT VERIFICATION CHECKS PASSED.")
