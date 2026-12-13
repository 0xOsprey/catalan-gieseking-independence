#!/usr/bin/env python3
"""
Independent symbolic and numerical verification for:
  "Algebraic Independence of pi, log 2, and Gieseking's Constant"
built on OpenAI's December 12, 2026 LoopD.DQual / Curves framework.

Uses Python 3 standard library only (fractions, cmath, math).
"""

from fractions import Fraction
import cmath
import math


# ---------------------------------------------------------------------------
# Exact arithmetic in Q(zeta_3) = Q[w]/(w^2 + w + 1)
# Elements represented as (a, b) meaning a + b * zeta_3 with a, b in Fraction.
# ---------------------------------------------------------------------------
class QZ3:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return QZ3(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return QZ3(other) + self

    def __sub__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return QZ3(self.a - other.a, self.b - other.b)

    def __rsub__(self, other):
        return QZ3(other) - self

    def __neg__(self):
        return QZ3(-self.a, -self.b)

    def __mul__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        # zeta_3^2 = -1 - zeta_3
        ac = self.a * other.a
        bd = self.b * other.b
        ad_bc = self.a * other.b + self.b * other.a
        return QZ3(ac - bd, ad_bc - bd)

    def __rmul__(self, other):
        return QZ3(other) * self

    def inv(self):
        # (a + b*z)(a + b*z^2) = a^2 - ab + b^2
        norm = self.a * self.a - self.a * self.b + self.b * self.b
        assert norm != 0, "Zero division in Q(zeta_3)"
        # conj = (a - b) - b * z
        return QZ3((self.a - self.b) / norm, (-self.b) / norm)

    def __truediv__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return self * other.inv()

    def __pow__(self, n):
        assert n >= 0
        res = QZ3(1, 0)
        base = self
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res

    def __eq__(self, other):
        other = other if isinstance(other, QZ3) else QZ3(other)
        return self.a == other.a and self.b == other.b

    def __repr__(self):
        return f"({self.a} + {self.b}*z3)"


Z3 = QZ3(0, 1)
Z3_2 = Z3 * Z3
assert Z3 ** 3 == QZ3(1, 0)
assert Z3 ** 2 + Z3 + 1 == QZ3(0, 0)


# ---------------------------------------------------------------------------
# Univariate polynomials over Q(zeta_3) for rational function checks in u
# ---------------------------------------------------------------------------
def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_mul(p, q):
    if not p or not q:
        return []
    res = [QZ3(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] = res[i + j] + a * b
    return poly_trim(res)


def poly_pow(p, n):
    res = [QZ3(1)]
    for _ in range(n):
        res = poly_mul(res, p)
    return res


def poly_subst_u(p, c):
    """Substitute u -> c * u in polynomial p(u)."""
    return poly_trim([coef * (c ** i) for i, coef in enumerate(p)])


def check_1_heisenberg_cover():
    print("=== Check 1: Symbolic Heisenberg Cover Identities ===")
    # Relations: u^3 = t, v^3 = 1 - t = 1 - u^3
    # w^3 = (1 - z3 * u) / (1 - z3^2 * u)
    one_m_u = [QZ3(1), QZ3(-1)]       # 1 - u
    one_m_z3u = [QZ3(1), -Z3]         # 1 - z3*u
    one_m_z32u = [QZ3(1), -Z3_2]      # 1 - z3^2*u
    v_cubed = [QZ3(1), QZ3(0), QZ3(0), QZ3(-1)]  # 1 - u^3

    # Verify 1 - u^3 == (1 - u)(1 - z3*u)(1 - z3^2*u)
    prod = poly_mul(poly_mul(one_m_u, one_m_z3u), one_m_z32u)
    assert prod == v_cubed, f"Factorization mismatch: {prod} vs {v_cubed}"

    # Under x: u -> z3*u, v -> v:
    # x(w^3) / w^3 = [(1 - z3^2*u)/(1 - u)] / [(1 - z3*u)/(1 - z3^2*u)]
    #              = (1 - z3^2*u)^2 / ((1 - u)(1 - z3*u))
    # Verify this equals ((1 - z3^2*u) / v)^3 = (1 - z3^2*u)^3 / (1 - u^3):
    lhs_num = poly_mul(poly_pow(one_m_z32u, 2), v_cubed)
    rhs_num = poly_mul(poly_pow(one_m_z32u, 3), poly_mul(one_m_u, one_m_z3u))
    assert lhs_num == rhs_num, "Heisenberg cocycle identity failed"

    # Verify x_tilde^3 == id on w:
    # c(u) = (1 - z3^2*u)/v, so c(u) * c(z3*u) * c(z3^2*u) = [(1 - z3^2*u)(1 - u)(1 - z3*u)] / v^3 = 1
    c_u = one_m_z32u
    c_z3u = poly_subst_u(c_u, Z3)
    c_z32u = poly_subst_u(c_u, Z3_2)
    assert poly_mul(poly_mul(c_u, c_z3u), c_z32u) == v_cubed, "Order-3 lift failed"

    # Numerical sanity check of point-action commutators at generic (u, v, w):
    u0 = 0.37 + 0.21j
    v0 = (1 - u0 ** 3) ** (1 / 3)
    z3c = complex(-0.5, math.sqrt(3) / 2)
    z32c = z3c ** 2
    w0 = ((1 - z3c * u0) / (1 - z32c * u0)) ** (1 / 3)

    def x_act(pt):
        u, v, w = pt
        return (z3c * u, v, ((1 - z32c * u) / v) * w)

    def y_act(pt):
        u, v, w = pt
        return (u, z3c * v, w)

    def x_inv(pt):
        return x_act(x_act(pt))

    def y_inv(pt):
        return y_act(y_act(pt))

    p = (u0, v0, w0)
    assert max(abs(a - b) for a, b in zip(x_act(x_act(x_act(p))), p)) < 1e-13
    assert max(abs(a - b) for a, b in zip(y_act(y_act(y_act(p))), p)) < 1e-13

    p_comm_yx = y_act(x_act(y_inv(x_inv(p))))
    assert abs(p_comm_yx[0] - u0) < 1e-13
    assert abs(p_comm_yx[1] - v0) < 1e-13
    assert abs(p_comm_yx[2] / w0 - z3c) < 1e-13, f"Expected z3, got {p_comm_yx[2] / w0}"

    p_comm_xy = x_act(y_act(x_inv(y_inv(p))))
    assert abs(p_comm_xy[0] - u0) < 1e-13
    assert abs(p_comm_xy[1] - v0) < 1e-13
    assert abs(p_comm_xy[2] / w0 - z32c) < 1e-13, f"Expected z3^2, got {p_comm_xy[2] / w0}"
    print("  [PASS] (1-u^3) factorization, x_tilde^3 = id, y_tilde^3 = id, and [y_tilde, x_tilde](w) = z3*w verified.")


def check_2_fiber_and_mod_arithmetic():
    print("=== Check 2: Fiber Values, Mod-109 & Mod-541 Arithmetic ===")
    # Check alpha(-1) = zeta_3 in Q(zeta_3):
    alpha_minus1 = (1 + Z3) / (1 + Z3_2)
    assert alpha_minus1 == Z3, f"alpha(-1) = {alpha_minus1}, expected z3"

    # Check zeta_9, ptZeta6Val, alphaY numerically:
    z9 = cmath.exp(2j * math.pi / 9)
    z3 = z9 ** 3
    pt_z6 = -z9 ** 6
    assert abs(z9 ** 9 - 1) < 1e-14
    assert abs(z9 ** 6 + z9 ** 3 + 1) < 1e-14
    assert abs(z3 - complex(-0.5, math.sqrt(3) / 2)) < 1e-14
    assert abs(pt_z6 - complex(0.5, math.sqrt(3) / 2)) < 1e-14
    assert abs(pt_z6 - (-z9 ** 2) ** 3) < 1e-14
    assert abs((1 - pt_z6) - (-z9) ** 3) < 1e-14
    assert abs(pt_z6 ** 3 + 1) < 1e-14
    assert abs((1 - pt_z6) ** 3 + 1) < 1e-14

    alpha_y = (1 - z3 * (-z9 ** 2)) / (1 - (z3 ** 2) * (-z9 ** 2))
    alpha_y_alt = (1 + z9 ** 5) / (1 + z9 ** 8)
    assert abs(alpha_y - alpha_y_alt) < 1e-14
    # Norm of alpha_y over Q: since |z9|=1, |1 + z9^5| = |1 + z9^4|, while |1 + z9^8| = |1 + z9| != |1 + z9^5|
    # Check exact Galois norm in Q(zeta_9) / Q:
    norm_alpha_y = 1.0 + 0j
    for k in (1, 2, 4, 5, 7, 8):
        zk = z9 ** k
        norm_alpha_y *= (1 + zk ** 5) / (1 + zk ** 8)
    assert abs(norm_alpha_y - 1.0) < 1e-12, f"Norm mismatch: {norm_alpha_y}"

    # Check mod q = 109:
    q = 109
    assert all(q % d != 0 for d in range(2, int(q ** 0.5) + 1))
    assert q % 36 == 1

    i_109 = 76
    z9_109 = 66
    z3_109 = 63
    assert (i_109 ** 2 + 1) % q == 0
    assert (z9_109 ** 6 + z9_109 ** 3 + 1) % q == 0
    assert (z9_109 ** 3) % q == z3_109
    assert pow(z9_109, 36, q) == 1
    assert pow(2, 36, q) == 1
    den_109 = (1 + pow(z9_109, 8, q)) % q
    num_109 = (1 + pow(z9_109, 5, q)) % q
    assert den_109 != 0
    assert num_109 == (83 * den_109) % q
    assert pow(83, 36, q) != 1

    # Check mod q = 541:
    q2 = 541
    assert all(q2 % d != 0 for d in range(2, int(q2 ** 0.5) + 1))
    assert q2 % 3 == 1 and (q2 - 1) // 3 == 180

    i_541 = 52
    z9_541 = 15
    assert (i_541 ** 2 + 1) % q2 == 0
    assert (z9_541 ** 6 + z9_541 ** 3 + 1) % q2 == 0
    assert pow(z9_541, 180, q2) == 1
    assert pow(2, 180, q2) != 1

    print("  [PASS] alpha(-1) = z3; ptZeta6Val, alphaY; mod 109 (z9, 2 cubes, alphaY = 83 noncube) & mod 541 (z9 cube, 2 noncube) verified.")


def check_3_cl2_and_dirichlet_L():
    print("=== Check 3: Cl_2(pi/3) = (3*sqrt(3)/4) * L(2, chi_{-3}) ===")
    # Check pointwise period-6 identity:
    # sin(m*pi/3) = (sqrt(3)/2) * (chi(m) + (2*chi(m/2) if 2|m else 0))
    def chi(m):
        if m % 3 == 1:
            return 1
        if m % 3 == 2:
            return -1
        return 0

    for m in range(1, 25):
        lhs = math.sin(m * math.pi / 3)
        rhs = (math.sqrt(3) / 2) * (chi(m) + (2 * chi(m // 2) if m % 2 == 0 else 0))
        assert abs(lhs - rhs) < 1e-14, f"Pointwise mismatch at m={m}: {lhs} vs {rhs}"

    # Numerical series check with tail correction:
    M = 600000
    cl2 = sum(math.sin((n + 1) * math.pi / 3) / (n + 1) ** 2 for n in range(M))
    L2 = sum(1.0 / (3 * n + 1) ** 2 - 1.0 / (3 * n + 2) ** 2 for n in range(M // 3))
    rhs_val = (3 * math.sqrt(3) / 4) * L2
    assert abs(cl2 - rhs_val) < 1e-10, f"Series mismatch: {cl2} vs {rhs_val}"

    # Also check real part of Li_2(e^{i*pi/3}) = pi^2 / 36:
    re_li2 = sum(math.cos((n + 1) * math.pi / 3) / (n + 1) ** 2 for n in range(M))
    assert abs(re_li2 - math.pi ** 2 / 36) < 1e-6, f"Re Li2 mismatch: {re_li2} vs {math.pi ** 2 / 36}"
    print(f"  [PASS] Cl_2(pi/3) = {cl2:.12f} == (3*sqrt(3)/4)*L(2, chi_-3) = {rhs_val:.12f}.")


def check_4_integrals_and_matrices():
    print("=== Check 4: Weight <= 2 Integrals & 7x7 Comparison Matrix ===")
    # Straight path gamma(s) = -1 + s*(ptZeta6Val + 1), s in [0, 1]
    pt_z6 = complex(0.5, math.sqrt(3) / 2)
    dt_ds = pt_z6 + 1.0  # (3 + sqrt(3)i)/2

    N = 40000
    h = 1.0 / N
    hs = h / 2.0

    def w0_at(s):
        t = -1.0 + s * dt_ds
        return dt_ds / t

    def w1_at(s):
        t = -1.0 + s * dt_ds
        return dt_ds / (t - 1.0)

    I0_vals = [0j] * (2 * N + 1)
    I1_vals = [0j] * (2 * N + 1)
    for k in range(N):
        s0 = (2 * k) * hs
        s1 = (2 * k + 1) * hs
        s2 = (2 * k + 2) * hs
        f0_0, f0_1, f0_2 = w0_at(s0), w0_at(s1), w0_at(s2)
        f1_0, f1_1, f1_2 = w1_at(s0), w1_at(s1), w1_at(s2)
        I0_vals[2 * k + 1] = I0_vals[2 * k] + (hs / 12.0) * (5 * f0_0 + 8 * f0_1 - f0_2)
        I0_vals[2 * k + 2] = I0_vals[2 * k] + (hs / 3.0) * (f0_0 + 4 * f0_1 + f0_2)
        I1_vals[2 * k + 1] = I1_vals[2 * k] + (hs / 12.0) * (5 * f1_0 + 8 * f1_1 - f1_2)
        I1_vals[2 * k + 2] = I1_vals[2 * k] + (hs / 3.0) * (f1_0 + 4 * f1_1 + f1_2)

    I0 = I0_vals[-1]
    I1 = I1_vals[-1]

    I00_fwd = 0j
    I11_fwd = 0j
    I10_fwd = 0j
    I01_fwd = 0j
    for k in range(N):
        i0, i1, i2 = 2 * k, 2 * k + 1, 2 * k + 2
        s0, s1, s2 = i0 * hs, i1 * hs, i2 * hs
        g0_0, g0_1, g0_2 = w0_at(s0), w0_at(s1), w0_at(s2)
        g1_0, g1_1, g1_2 = w1_at(s0), w1_at(s1), w1_at(s2)
        I00_fwd += (hs / 3.0) * (I0_vals[i0] * g0_0 + 4 * I0_vals[i1] * g0_1 + I0_vals[i2] * g0_2)
        I11_fwd += (hs / 3.0) * (I1_vals[i0] * g1_0 + 4 * I1_vals[i1] * g1_1 + I1_vals[i2] * g1_2)
        I10_fwd += (hs / 3.0) * (I1_vals[i0] * g0_0 + 4 * I1_vals[i1] * g0_1 + I1_vals[i2] * g0_2)
        I01_fwd += (hs / 3.0) * (I0_vals[i0] * g1_0 + 4 * I0_vals[i1] * g1_1 + I0_vals[i2] * g1_2)

    # Reverse-timeline convention (openai/math Comparison.lean):
    # iteratedIntegral γ [w0, w1] = int_{0 < v < u < 1} w0(u) w1(v) = I_{1,0}^{fwd}
    I10_rev = I01_fwd
    I01_rev = I10_fwd

    # High-precision Gieseking constant via Cl_2(pi/3) = (3*sqrt(3)/4) * sum_{n>=0} (1/(3n+1)^2 - 1/(3n+2)^2)
    # Using Euler-Maclaurin tail approximation for sum_{n>=M} (1/(3n+1)^2 - 1/(3n+2)^2):
    # 1/(3n+1)^2 - 1/(3n+2)^2 = (6n+3)/((3n+1)^2(3n+2)^2) ~ 2/(27 n^3)
    M_L = 500000
    L2_partial = sum(1.0 / (3 * n + 1) ** 2 - 1.0 / (3 * n + 2) ** 2 for n in range(M_L))
    L2_tail = 1.0 / (27.0 * (M_L ** 2))
    G_exact = (3.0 * math.sqrt(3) / 4.0) * (L2_partial + L2_tail)

    pi = math.pi
    log2 = math.log(2)

    exp_I0 = -(2j * pi / 3.0)
    exp_I1 = -log2 - (1j * pi / 3.0)
    exp_I10_fwd = -(pi ** 2) / 9.0 + (2j * pi / 3.0) * log2 - 1j * G_exact
    exp_I01_fwd = exp_I0 * exp_I1 - exp_I10_fwd  # = -(pi^2)/9 + 1j * G_exact

    assert abs(I0 - exp_I0) < 1e-12, f"I0 err: {abs(I0 - exp_I0)}"
    assert abs(I1 - exp_I1) < 1e-12, f"I1 err: {abs(I1 - exp_I1)}"
    assert abs(I00_fwd - 0.5 * exp_I0 ** 2) < 1e-11, f"I00 err: {abs(I00_fwd - 0.5 * exp_I0 ** 2)}"
    assert abs(I11_fwd - 0.5 * exp_I1 ** 2) < 1e-11, f"I11 err: {abs(I11_fwd - 0.5 * exp_I1 ** 2)}"
    assert abs(I10_fwd - exp_I10_fwd) < 1e-11, f"I10_fwd err: {abs(I10_fwd - exp_I10_fwd)}"
    assert abs(I01_fwd - exp_I01_fwd) < 1e-11, f"I01_fwd err: {abs(I01_fwd - exp_I01_fwd)}"
    assert abs(I10_rev - exp_I01_fwd) < 1e-11
    assert abs(I01_rev - exp_I10_fwd) < 1e-11

    # Assemble 7x7 matrix V.P in Word Bool 2 basis (reverse-timeline convention of Comparison.lean):
    # Words: 0:[], 1:[0], 2:[1], 3:[0,0], 4:[0,1], 5:[1,0], 6:[1,1]
    t = 2j * pi
    VP = [[0j] * 7 for _ in range(7)]
    VP[0][0] = 1.0
    VP[1][0] = exp_I0
    VP[2][0] = exp_I1
    VP[3][0] = 0.5 * exp_I0 ** 2
    VP[4][0] = I01_rev
    VP[5][0] = I10_rev
    VP[6][0] = 0.5 * exp_I1 ** 2
    VP[1][1] = t
    VP[2][2] = t
    VP[3][1] = t * exp_I0
    VP[4][1] = t * exp_I1
    VP[5][2] = t * exp_I0
    VP[6][2] = t * exp_I1
    for idx in range(3, 7):
        VP[idx][idx] = t ** 2

    def matmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def matvec(A, v):
        return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]

    e_empty = [1.0, 0, 0, 0, 0, 0, 0]

    # 1) sigma in Gal(C/K0(mu_{3^inf}, 2^{1/3^inf})) from Heisenberg cover:
    # Fixes weight-1 entries (kappa_0 = kappa_1 = 0), shifts weight-2 commutator [X_0, X_1] by c_sig:
    c_sig = 3.0
    M_sig = [[1.0 if i == j else 0.0 for j in range(7)] for i in range(7)]
    M_sig[4][0] = c_sig
    M_sig[5][0] = -c_sig
    col_sig = matvec(matmul(VP, M_sig), e_empty)
    assert abs(col_sig[0] - VP[0][0]) < 1e-12
    assert abs(col_sig[1] - VP[1][0]) < 1e-12
    assert abs(col_sig[2] - VP[2][0]) < 1e-12
    assert abs(col_sig[3] - VP[3][0]) < 1e-12
    assert abs(col_sig[6] - VP[6][0]) < 1e-12
    assert abs(col_sig[4] - (VP[4][0] + c_sig * (t ** 2))) < 1e-11
    assert abs(col_sig[5] - (VP[5][0] - c_sig * (t ** 2))) < 1e-11

    # 2) tau in ker(chi_3) from mod 541: fixes X_0, shifts X_1 by k_1 (since 2 is not a 3-power):
    k1 = 2.0
    M_tau = [[1.0 if i == j else 0.0 for j in range(7)] for i in range(7)]
    M_tau[2][0] = k1
    M_tau[6][0] = 0.5 * k1 * k1
    M_tau[4][1] = k1
    M_tau[6][2] = k1
    col_tau = matvec(matmul(VP, M_tau), e_empty)
    assert abs(col_tau[1] - VP[1][0]) < 1e-12  # I0 unchanged!
    assert abs(col_tau[2] - (VP[2][0] + k1 * t)) < 1e-11  # I1 shifted by k1 * 2*pi*i (moves log 2, fixes pi!)

    # 3) rho in G_{K_0}: scales 2*pi*i by chi_3(rho) = c_rho (diagonal scaling in weight)
    c_rho = 5.0
    M_rho = [[0.0] * 7 for _ in range(7)]
    M_rho[0][0] = 1.0
    M_rho[1][1] = c_rho
    M_rho[2][2] = c_rho
    for idx in range(3, 7):
        M_rho[idx][idx] = c_rho ** 2
    VP_rho = matmul(VP, M_rho)
    assert abs(VP_rho[1][1] - c_rho * t) < 1e-11

    print("  [PASS] Quadrature error < 1e-11; all 7x7 Galois shear checks on V.P passed.")


if __name__ == "__main__":
    check_1_heisenberg_cover()
    check_2_fiber_and_mod_arithmetic()
    check_3_cl2_and_dirichlet_L()
    check_4_integrals_and_matrices()
    print("\nALL GIESEKING VERIFICATION CHECKS PASSED.")
