# A fixed extra exponent of 1/32

The paper proof extends the initial cutoff $z$ to $x=z(\log z)^\kappa$. For a fixed $\kappa>0$, summing the progression losses costs at most

$$
(2\kappa+o(1))\,N\frac{\log\log z}{(\log z)^2},
\qquad N=\left\lfloor\frac{z^2}{(\log z)^2}\right\rfloor .
$$

This appendix uses the published reference calculation and error budget to show that the initial survivor count exceeds $0.0313\,N\log\log z/(\log z)^2$ for all sufficiently large $z$, uniformly in the residues. Thus $\kappa=1/64$ works. As $\log x\sim\log z$, the result is $Y(x)\ll x^2/(\log x)^{2+1/32}$. The onset is unspecified. The constants below can be checked by rational arithmetic with [verify_constants.py](verify_constants.py). The progression estimate is from Banks, Ford and Tao. [§2.3, p. 10](https://arxiv.org/pdf/1908.08613#page=10)

## Bound the reference margin

Write $\lambda=\log 2$ and $\gamma$ for Euler's constant. The reference proposition gives the normalized limiting margin

$$Q=-\tfrac1{100}+2I/M_g,\qquad 0<M_g\le4e^\gamma.$$

The source gives $I=8/3-1-L_2-L_3-\sum_{m\ge4} L_m$ with

$$
L_2=-35/36-\lambda^2+3\lambda,\qquad
L_3=623/432-19\lambda/12+\lambda^2/3 .
$$

It bounds the nonnegative tail by

$$
\frac12\sum_{m\ge4}(m+1)^2\frac{\lambda^m}{m!}
\left(\frac1{\lambda^2}+\frac1m\left(\frac3{2\lambda}-\frac1{\lambda^2}\right)\right).
$$

These are the published formulas for the loss series, its first terms and its tail. [Reference calculation, lines 343–433](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/reference.tex#L343-L433) · [Reference proposition, lines 453–485](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/reference.tex#L453-L485)

Since $\lambda>2/3$, the coefficient of $1/m$ is positive. Using $m=4$ in the parentheses therefore bounds every summand from above. The identity $\sum_{m\ge0}(m+1)^2 t^m/m!=e^t(t^2+3t+1)$ follows by differentiating the exponential series. Subtracting terms $m=0,1,2,3$ and using $e^\lambda=2$ gives

$$
\sum_{m\ge4}L_m\le\frac12
\left(\frac3{4\lambda^2}+\frac3{8\lambda}\right)
\left(1+2\lambda-\frac52\lambda^2-\frac83\lambda^3\right).
$$

Let $a=69314/100000$ and $b=69315/100000$. To verify $a<\lambda<b$, sum the first six terms of $\log 2=2\sum_{j\ge0}3^{-(2j+1)}/(2j+1)$. The remaining positive sum is at most $2\cdot 3^{-13}(9/8)/13$, by a geometric series. All bounds that follow use termwise monotonicity on $[a,b]$: positive powers increase with their argument, reciprocals decrease, and a negative sign exchanges the endpoints. Both factors of the tail bound are positive at $\lambda$ by their series representations.

| Term | Rational upper bound used | Strict decimal upper bound |
|---|---|---:|
| $L_2$ | $-35/36-a^2+3b$ | $0.626785$ |
| $L_3$ | $623/432-19a/12+b^2/3$ | $0.504811$ |
| $\sum_{m\ge4} L_m$ | $\frac12(\frac3{4a^2}+\frac3{8a})(1+2b-\frac52a^2-\frac83a^3)$ | $0.312321$ |

Subtracting even the decimal upper bounds yields $I>0.2227$. Also $\gamma\le H_{16}-\log16 < H_{16}-4a$, where $H_{16}=\sum_{j=1}^{16}1/j$. Set $r=17/57$. Exact rational comparison gives $H_{16}-4a<2r+2r^3/3<\log(37/20)$, using the positive terms of $\log((1+r)/(1-r))$. Thus $e^\gamma<37/20$. Substitution gives

$$
Q>-\tfrac1{100}+\frac{2(2227/10000)}{4(37/20)}
>\frac{501}{10000}.
$$

## Pass from the reference tree to the actual survivor count

Choose $c_L=(501/10000)e^\gamma$. By the strict limiting margin this is an admissible reference lower bound for sufficiently large $z$. Section 11.1 retains $(1-3/8)c_L\,NV_0/B^2$ for every assignment. The paper gives $V_0/B^2\sim e^{-\gamma}\log\log z/(\log z)^2$. The resulting survivor coefficient has lower limit at least $(5/8)(501/10000)=0.0313125$. The chosen eventual coefficient $0.0313$ therefore strictly exceeds the tail loss coefficient $2/64=1/32$. This proves the stated exponent on paper using the cited inputs. [Error budget and retained mass](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/assembly.tex#L112-L143) · [Mertens normalization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L130-L157)
