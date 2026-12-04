"""Generate Lean code for the closed-form evaluation of the 4-fold L4 integral.

Usage: PYTHONUTF8=1 python gen_loss_primitives.py > out.lean  (prints the P1..P4, M1..M3
definitions and the *_deriv theorems used in ../LossFourClosed.lean; the value is on stderr).

Variables (index): x=0, a=1, u=2, c=3.  Monomial key: (exps, logs) tuples of length 4.
K4 x a u c = (((x+a+u+2c)^3-(x+2a)^3)/12-(u+2c-a))/(a u c^2).
Integration order: c in 1..u, u in 1..a, a in 1..x, then x in 1..2 with weight 1/x.
"""
from fractions import Fraction as Fr
from collections import defaultdict
from functools import lru_cache
import math, sys

V = ["x", "a", "u", "c"]
N = 4


@lru_cache(maxsize=None)
def gprim(k, e):
    out = defaultdict(Fr)
    if k == -1:
        out[(0, e + 1)] += Fr(1, e + 1)
        return tuple(out.items())
    out[(k + 1, e)] += Fr(1, k + 1)
    if e >= 1:
        for key, c in gprim(k, e - 1):
            out[key] += Fr(-e, k + 1) * c
    return tuple((kk, v) for kk, v in out.items() if v)


def clean(p):
    return {k: v for k, v in p.items() if v}


def add(p, q, s=1):
    r = defaultdict(Fr, p)
    for k, v in q.items():
        r[k] += s * v
    return clean(r)


def mul(p, q):
    r = defaultdict(Fr)
    for (e1, l1), c1 in p.items():
        for (e2, l2), c2 in q.items():
            r[(tuple(a + b for a, b in zip(e1, e2)), tuple(a + b for a, b in zip(l1, l2)))] += c1 * c2
    return clean(r)


def lin(coeffs, const=0):
    p = defaultdict(Fr)
    for i, c in enumerate(coeffs):
        if c:
            e = [0] * N
            e[i] = 1
            p[(tuple(e), (0,) * N)] += Fr(c)
    if const:
        p[((0,) * N, (0,) * N)] += Fr(const)
    return clean(p)


def shift(p, ex):
    return {(tuple(a + b for a, b in zip(e, ex)), l): c for (e, l), c in p.items()}


def primitive(p, v):
    out = defaultdict(Fr)
    for (ex, lg), c in p.items():
        for (k2, e2), g in gprim(ex[v], lg[v]):
            e = list(ex); l = list(lg)
            e[v] = k2; l[v] = e2
            out[(tuple(e), tuple(l))] += c * g
    return clean(out)


def subst(p, v, w):
    """Replace variable v by variable w (w=None means v:=1)."""
    out = defaultdict(Fr)
    for (ex, lg), c in p.items():
        e = list(ex); l = list(lg)
        k, m = e[v], l[v]
        e[v] = 0; l[v] = 0
        if w is None:
            if m > 0:
                continue
        else:
            e[w] += k; l[w] += m
        out[(tuple(e), tuple(l))] += c
    return clean(out)


def deriv(p, v):
    out = defaultdict(Fr)
    for (ex, lg), c in p.items():
        k, m = ex[v], lg[v]
        if k:
            e = list(ex); e[v] -= 1
            out[(tuple(e), lg)] += c * k
        if m:
            e = list(ex); e[v] -= 1
            l = list(lg); l[v] -= 1
            out[(tuple(e), tuple(l))] += c * m
    return clean(out)


def coef_str(c):
    if c.denominator == 1:
        return f"({c.numerator}:ℝ)"
    return f"(({c.numerator}:ℝ)/{c.denominator})"


def factor_str(v, k, m):
    s = []
    if k > 0:
        s.append(f"{V[v]}^{k}")
    elif k < 0:
        s.append(f"({V[v]}^{-k})⁻¹")
    if m > 0:
        s.append(f"(Real.log {V[v]})^{m}")
    return s


def mono_str(ex, lg, c, t=None):
    """Monomial as Lean; the variable t (if given) is printed last."""
    parts = [coef_str(c)]
    for v in range(N):
        if v == t:
            continue
        parts += factor_str(v, ex[v], lg[v])
    if t is not None:
        parts += factor_str(t, ex[t], lg[t])
    return " * ".join(parts)


def const_str(ex, lg, c, t):
    parts = [coef_str(c)]
    for v in range(N):
        if v == t:
            continue
        parts += factor_str(v, ex[v], lg[v])
    return " * ".join(parts)


def sorted_items(p):
    return sorted(p.items(), key=lambda kv: (kv[0][1], kv[0][0]))


def poly_str(p, t=None, indent="  "):
    items = sorted_items(p)
    if not items:
        return "0"
    return ("\n" + indent + "+ ").join("(" + mono_str(e, l, c, t) + ")" for (e, l), c in items)


def deriv_term(ex, lg, c, t):
    tv = V[t]
    k, m = ex[t], lg[t]
    s = f"(hasDerivAt_const {tv} ({const_str(ex, lg, c, t)}))"
    if k > 0:
        s = f"({s}.mul (hasDerivAt_pow {k} {tv}))"
    elif k < 0:
        s = f"({s}.mul ((hasDerivAt_pow {-k} {tv}).inv (pow_ne_zero {-k} h{tv}.ne')))"
    if m > 0:
        s = f"({s}.mul ((Real.hasDerivAt_log h{tv}.ne').pow {m}))"
    return s


def vars_of(p):
    used = set()
    for (e, l), _ in p.items():
        for v in range(N):
            if e[v] or l[v]:
                used.add(v)
    return used


def main():
    A4 = lin([1, 1, 1, 2]); A2 = lin([1, 2, 0, 0])
    cube = lambda q: mul(q, mul(q, q))
    num = {k: v / 12 for k, v in add(cube(A4), cube(A2), -1).items()}
    K = shift(add(num, lin([0, -1, 1, 2]), -1), (0, -1, -1, -2))
    P1 = primitive(K, 3)
    assert deriv(P1, 3) == K
    M1 = add(subst(P1, 3, 2), subst(P1, 3, None), -1)
    P2 = primitive(M1, 2)
    assert deriv(P2, 2) == M1
    M2 = add(subst(P2, 2, 1), subst(P2, 2, None), -1)
    P3 = primitive(M2, 1)
    assert deriv(P3, 1) == M2
    M3 = add(subst(P3, 1, 0), subst(P3, 1, None), -1)
    M3x = shift(M3, (-1, 0, 0, 0))
    P4 = primitive(M3x, 0)
    assert deriv(P4, 0) == M3x
    # value at 2 minus value at 1, as polynomial in log 2
    val = defaultdict(Fr)
    for (ex, lg), c in P4.items():
        k, m = ex[0], lg[0]
        val[m] += c * Fr(2) ** k
        if m == 0:
            val[0] -= c
    val = clean(val)
    lam = math.log(2)
    print("-- value:", {e: str(v) for e, v in sorted(val.items())},
          sum(float(v) * lam ** e for e, v in val.items()), file=sys.stderr)
    for name, p in [("K", K), ("P1", P1), ("M1", M1), ("P2", P2), ("M2", M2), ("P3", P3), ("M3", M3), ("P4", P4)]:
        print(f"-- {name}: {len(p)} terms, vars {sorted(vars_of(p))}", file=sys.stderr)

    out = []
    w = out.append
    w("noncomputable def P1 (x a u c : ℝ) : ℝ :=\n  " + poly_str(P1, 3))
    w("noncomputable def M1 (x a u : ℝ) : ℝ :=\n  " + poly_str(M1, 2))
    w("noncomputable def P2 (x a u : ℝ) : ℝ :=\n  " + poly_str(P2, 2))
    w("noncomputable def M2 (x a : ℝ) : ℝ :=\n  " + poly_str(M2, 1))
    w("noncomputable def P3 (x a : ℝ) : ℝ :=\n  " + poly_str(P3, 1))
    w("noncomputable def M3 (x : ℝ) : ℝ :=\n  " + poly_str(M3, 0))
    w("noncomputable def P4 (x : ℝ) : ℝ :=\n  " + poly_str(P4, 0))

    # derivative theorems written explicitly
    def emit_deriv(name, prim, t, fn_args, deriv_rhs, hyp_vars):
        tv = V[t]
        hyps = " ".join(f"(h{V[v]} : 0 < {V[v]})" for v in hyp_vars)
        args = " ".join(V[v] for v in range(N) if v in fn_args)
        terms = [deriv_term(e, l, c, t) for (e, l), c in sorted_items(prim)]
        s = [f"set_option maxHeartbeats 4000000 in",
             f"theorem {name}_deriv ({args} : ℝ) {hyps} :",
             f"    HasDerivAt (fun {tv} : ℝ => {name} {args}) ({deriv_rhs}) {tv} := by",
             f"  unfold {deriv_rhs.split()[0]}"]
        for i, tm in enumerate(terms):
            s.append(f"  have h{i} := {tm}")
        acc = "h0"
        for i in range(1, len(terms)):
            acc = f"({acc}.add h{i})"
        s.append(f"  have hd := {acc}")
        s.append("  refine hd.congr_deriv ?_")
        s.append("  simp only [Pi.mul_apply, Pi.pow_apply]")
        s.append("  field_simp")
        s.append("  ring")
        return "\n".join(s)

    w(emit_deriv("P1", P1, 3, {0, 1, 2, 3}, "K4 x a u c", [1, 2, 3]))
    w(emit_deriv("P2", P2, 2, {0, 1, 2}, "M1 x a u", [0, 1, 2]))
    w(emit_deriv("P3", P3, 1, {0, 1}, "M2 x a", [0, 1]))
    w(emit_deriv("P4", P4, 0, {0}, "M3 x / x", [0]))
    vstr = " + ".join(f"{coef_str(c)} * (Real.log 2)^{e}" if e else coef_str(c) for e, c in sorted(val.items()))
    w("-- closed form value: " + vstr)
    print("\n\n".join(out))


if __name__ == "__main__":
    main()
