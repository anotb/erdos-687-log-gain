# A fixed extra exponent of 1/8

The paper proof extends the initial cutoff $z$ to $x=z(\log z)^\kappa$. For a fixed $\kappa>0$, summing the progression losses costs at most

$$
(2\kappa+o(1))\,N\frac{\log\log z}{(\log z)^2},
\qquad N=\left\lfloor\frac{z^2}{(\log z)^2}\right\rfloor .
$$

This appendix uses the published reference calculation and error budget to show that the initial survivor count exceeds $0.127\,N\log\log z/(\log z)^2$ for all sufficiently large $z$, uniformly in the residues. Thus $\kappa=1/16$ works. As $\log x\sim\log z$, the result is $Y(x)\ll x^2/(\log x)^{2+1/8}$. The onset is unspecified. The constants below can be checked by rational arithmetic with [verify_constants.py](verify_constants.py), which also recomputes $L_2$, $L_3$ and $L_4$ by exact integration. The progression estimate is from Banks, Ford and Tao. [§2.3, p. 10](https://arxiv.org/pdf/1908.08613#page=10)

## Bound the reference margin

Write $\lambda=\log 2$ and $\gamma$ for Euler's constant. The reference proposition gives the normalized limiting margin

$$Q=-\tfrac1{100}+2I/M_g .$$

### The signed integral $I$

The source gives $I=8/3-\sum_{m\ge1}L_m$ with $L_m\ge0$, $L_1=1$,

$$
L_2=-35/36-\lambda^2+3\lambda,\qquad
L_3=623/432-19\lambda/12+\lambda^2/3 ,
$$

and the general term

$$
L_m=2\int_{2\ge x_1\ge\cdots\ge x_m\ge1}\frac1{x_m}\Bigl\{\frac{A_m^3-A'^3}{24}-\mathbb 1_{2\mid m}\frac{A_m-A'}2\Bigr\}\prod_{j=1}^m\frac{dx_j}{x_j},
\qquad A_m=x_1+\cdots+x_{m-1}+2x_m,\quad A'=A_{m-2}\ (m\ge3).
$$

For $m=4$ the integrand is $\bigl(((x_1+x_2+x_3+2x_4)^3-(x_1+2x_2)^3)/12-(x_3+2x_4-x_2)\bigr)/(x_1x_2x_3x_4^2)$. Integrate $x_1$ from $x_2$ to $2$, then $x_2$ from $x_3$ to $2$, $x_3$ from $x_4$ to $2$ and $x_4$ from $1$ to $2$. With $\ell(x)=\log(2/x)$, every step uses only

$$
\int_y^2\frac{\ell(x)^e}{x}\,dx=\frac{\ell(y)^{e+1}}{e+1},\qquad
\int_y^2x^k\ell(x)^e\,dx=-\frac{y^{k+1}\ell(y)^e}{k+1}+\frac{e}{k+1}\int_y^2x^k\ell(x)^{e-1}\,dx\quad(k\ne-1),
$$

so each partial integral stays a polynomial in the remaining variables, their reciprocals and $\ell$. At the end $\ell(1)=\lambda$ and

$$
L_4=-\frac{323}{288}+\frac{443}{432}\lambda+\frac{71}{72}\lambda^2+\frac5{18}\lambda^3-\frac1{12}\lambda^4 .
$$

The script repeats this integration in exact rational arithmetic for $m=1,2,3,4$ and compares the result with the four closed forms. Lean proves the same value of $L_4$ ([LossFour.lean](lean434/LossFour.lean), [LossFourClosed.lean](lean434/LossFourClosed.lean)).

For the remaining terms the source bounds each $L_m$, $m\ge4$, by

$$
\frac12(m+1)^2\frac{\lambda^m}{m!}
\left(\frac1{\lambda^2}+\frac1m\left(\frac3{2\lambda}-\frac1{\lambda^2}\right)\right).
$$

These are the published formulas for the loss series, its first terms and its tail. [Reference calculation, lines 343–433](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/reference.tex#L343-L433) · [Reference proposition, lines 453–485](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/reference.tex#L453-L485)

Since $\lambda>2/3$, the coefficient of $1/m$ is positive. Using $m=5$ in the parentheses therefore bounds every summand with $m\ge5$ from above. The identity $\sum_{m\ge0}(m+1)^2 t^m/m!=e^t(t^2+3t+1)$ follows by differentiating the exponential series. Subtracting terms $m=0,\dots,4$ and using $e^\lambda=2$ gives

$$
\sum_{m\ge5}L_m\le\frac12
\left(\frac4{5\lambda^2}+\frac3{10\lambda}\right)
\left(1+2\lambda-\frac52\lambda^2-\frac83\lambda^3-\frac{25}{24}\lambda^4\right).
$$

Let $a=69314/100000$ and $b=69315/100000$. To verify $a<\lambda<b$, sum the first six terms of $\log 2=2\sum_{j\ge0}3^{-(2j+1)}/(2j+1)$. The remaining positive sum is at most $2\cdot 3^{-13}(9/8)/13$, by a geometric series. All bounds that follow use termwise monotonicity on $[a,b]$: positive powers increase with their argument, reciprocals decrease, and a negative sign exchanges the endpoints. Both factors of the tail bound are positive at $\lambda$, the second because it is a tail of a positive series.

| Term | Rational upper bound used | Strict decimal upper bound |
|---|---|---:|
| $L_2$ | $-35/36-a^2+3b$ | $0.626785$ |
| $L_3$ | $623/432-19a/12+b^2/3$ | $0.504811$ |
| $L_4$ | $-\frac{323}{288}+\frac{443}{432}b+\frac{71}{72}b^2+\frac5{18}b^3-\frac1{12}a^4$ | $0.136329$ |
| $\sum_{m\ge5} L_m$ | $\frac12(\frac4{5a^2}+\frac3{10a})(1+2b-\frac52a^2-\frac83a^3-\frac{25}{24}a^4)$ | $0.059489$ |

Subtracting even the decimal upper bounds yields $I>0.3392>0.339$.

### The cost mass $M_g$

By the source's Lemma 4.4,

$$
M_g=\int_2^\infty\phi_{\rm e}(s)g(s)\,ds+\int_1^\infty(1-s^{-2})\phi_{\rm o}(s)g(s)\,ds,\qquad g(s)=\log(1+1/s),
$$

with positive derivative weights $\phi_{\rm e},\phi_{\rm o}$. The source proves $M_g\le4e^\gamma$ by replacing $g(s)$ and $(1-s^{-2})g(s)$ with $1/s$ and showing

$$
\int_2^\infty\frac{\phi_{\rm e}(s)}s\,ds+\int_1^\infty\frac{\phi_{\rm o}(s)}s\,ds=(A-3)+2+2+(A-1)=2A=4e^\gamma,\qquad A=2e^\gamma.
$$

Put $d_1(s)=1/s-g(s)$ and $d_2(s)=1/s-(1-s^{-2})g(s)$. Since $\log(1+u)<u$, both are positive, and $d_1'(s)=-1/(s^2(s+1))<0$. Subtracting,

$$
M_g=4e^\gamma-\int_2^\infty\phi_{\rm e}d_1-\int_1^\infty\phi_{\rm o}d_2 .
$$

The source's explicit formulas give $\phi_{\rm o}=A$ on $[1,3]$ and $\phi_{\rm e}=A\psi$ on $[2,4]$, where $\psi(s)=s/(s-1)-\log(s-1)$. All integrands are nonnegative, so dropping everything outside these ranges, and replacing $d_1$ by $d_1(3)$ on $[2,3]$ and by $d_1(4)$ on $[3,4]$, gives $M_g\le A(2-K)$ with

$$
K=\int_1^3d_2+d_1(3)\int_2^3\psi+d_1(4)\int_3^4\psi .
$$

The primitives $1/s-(s+1)^2s^{-1}\log(1+1/s)$ of $d_2$ and $2s-1+(2-s)\log(s-1)$ of $\psi$ give

$$
K=\tfrac{16}3\log3-\tfrac{20}3\log2-\tfrac23+\Bigl(\tfrac13-\log\tfrac43\Bigr)(2-\log2)+\Bigl(\tfrac14-\log\tfrac54\Bigr)(2+\log2-2\log3).
$$

The script brackets $\log(3/2)$ and $\log(5/4)$ by the same series with $1/5$ and $1/9$ in place of $1/3$, uses the lower or upper endpoint of each logarithm according to its sign, and checks that each of the four pieces is positive. This yields $K>0.6445$.

For Euler's constant, $a_n=H_n-\log(n+1/2)$ decreases to $\gamma$: $a_n-a_{n+1}=\log\frac{1+u}{1-u}-2u>0$ with $u=1/(2n+2)$. So $\gamma<a_4=25/12-\log(9/2)$. Set $r=79/279$, so $(1+r)/(1-r)=179/100$. Exact comparison gives $25/12-\log(9/2)<2(r+r^3/3+r^5/5+r^7/7)<\log(179/100)$. Thus $e^\gamma<1.79$, and

$$
M_g<2(1.79)(2-0.6445)<4.853,\qquad
Q>-\tfrac1{100}+\frac{2(0.339)}{4.853}>0.129 .
$$

## Pass from the reference tree to the actual survivor count

Choose $c_L=0.129\,e^\gamma$. By the strict limiting margin this is an admissible reference lower bound for sufficiently large $z$. Section 11.1 bounds three absolute errors (the tail, the good compact nodes and the retained bad compact nodes) by $(c_L/8)NV_0/B^2$ each. Each bound is reached by fixing parameters after the target fraction is chosen, so the same argument works with $c_L/200$ in place of $c_L/8$, and it retains $(1-3/200)c_L\,NV_0/B^2$ for every assignment. The Lean proof formalizes this reallocation for an arbitrary fraction. The paper gives $V_0/B^2\sim e^{-\gamma}\log\log z/(\log z)^2$. The resulting survivor coefficient has lower limit at least $(197/200)(0.129)=0.127065$. The chosen eventual coefficient $0.127$ therefore strictly exceeds the tail loss coefficient $2/16=1/8$. This proves the stated exponent on paper using the cited inputs. [Error budget and retained mass](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/assembly.tex#L112-L143) · [Mertens normalization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L130-L157) · [Cost mass, Lemma 4.4](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/functions.tex#L504-L590)

## Sharper numerics

The argument gives every exponent $2+2\kappa$ with $2\kappa<Q$. Evaluating $L_m$ exactly for $m\le16$ gives $I=0.3593448\ldots$, and numerical solution of the delay equations gives $M_g=4.564586\ldots$, so $Q=0.14745\ldots$ and the method would reach every exponent below about $2.147$. That computation is unpublished, and its bound for $M_g$ relies on interval arithmetic that has not been independently verified, so it is not used here.
