# Rank sweeps and a pairwise entropy obstruction

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. The three tested ranks provide witness upper bounds. They do not establish a dimension-independent extremizer.

## 1. Threshold measurements

Each entry is the smallest **witness upper bound** found for the global-minimizer threshold $\eta_0$. The last column is a separately evaluated **lower bound** for the pairwise PFR constant, attained to the displayed precision in each rank. Natural logarithms throughout.

| $p$ | Rank 1 | Rank 2 | Rank 3 | $\eta_{\rm found}\log p$ | $C^*\ge$ (rounded down) |
|---:|---:|---:|---:|---:|---:|
| 5 | 1.000000 | 1.000000 | 1.000000 | 1.6094 | 2.4081 |
| 7 | 1.000000 | 1.000000 | 1.000000 | 1.9459 | 2.8190 |
| 11 | 0.685126 | 0.685126 | 0.685126 | 1.6429 | 3.4595 |
| 13 | 0.588077 | 0.588077 | 0.588077 | 1.5084 | 3.7004 |
| 17 | 0.479050 | 0.479050 | 0.479050 | 1.3573 | 4.0874 |

**Calibration.** Direct cyclic convolution and FFT both returned 0.8536661304 on the archived $\mathbb Z/9$ witness and 0.6852663701 on the cyclic marginal of the archived embedded $\mathbb Z/11$ Gaussian. Starting afresh gave 0.8536882912 and 0.6851256556, respectively. The order-three subgroup was included on $\mathbb Z/9$. numerical record

**Reading the verdict.** For $p=11,13,17$, the Gaussian benchmark $\log 2/\log(p/4)$ is 0.685198, 0.588083, 0.479050. For small primes the exact $(\delta_0,U_G)$ quartet already gives threshold 1. In particular the untruncated benchmark at $p=5$ is 3.1063, so the audit's literal two-sided factor-of-two comparison would miss even this elementary witness. The $p=5$ row shows no rank change. Rank 3 at $p=17$ gives 0.479305 from a tilted-Gaussian start after free optimization, compared with 0.479050 from the balanced product. No exponent can be inferred from five primes. Indeed §B-2 already gives $C^*(G)=O(n\log p)$, ruling out any fixed-rank asymptotic disproof. A disproof needs an unbounded normalized family as rank varies. Goal audit, §B

**What was optimized.** For references $(\nu_1,\nu_2)$ and a competing pair $(X,Y)$ put $k=d[X;Y]$, $D=d[\nu_1;X]+d[\nu_2;Y]$, and $A=\min_H\sum_i d[\nu_i;U_H]$. A positive denominator gives the crossover $k/(A-D)$. Above it the competitor beats every common-subgroup pair, including coset translates. This tests global minimization. For $C^*$ the witness ratio instead uses $\min_H(d[X;U_H]+d[Y;U_H])/k$. All subgroup costs use $d[Z;U_H]=H(Z\bmod H)+(\log|H|-H(Z))/2$.

- For each group the search used 55 starts per family of tilted Gaussian, axis-product Gaussian, subgroup/coset mixture, and random log-density. References and competitors could differ. The tilted laws use a real orthogonal frame, unequal widths and shifts on centered residue representatives. Additional starts included a Gaussian with entropy $\frac12\log|G|$ and tensor lifts. Free four-law logit gradients used three temperatures and a refreshed set of active subgroup constraints. The full subgroup minimum determined every reported score.
- Differential evolution added 18,900 proposals across ranks 2 and 3, targeting both ratios in a family of wrapped, sheared quadratic tubes mixed with a line. Point, whole-group and coordinate constraints screened proposals. Any possible improvement beyond the screening tolerance was checked against every subgroup. This second search gave no improvement at the reported precision. numerical record
- Independent verification used weighted shifts for differences, and explicit line representatives and plane normals for quotients. It checked all 16 saved winners, including all 616 subspaces of $\mathbb F_{17}^3$. The largest absolute discrepancy across $k,D,A,\eta$ was $1.87\times10^{-14}$. The global optimum over laws remains unknown. numerical record · [Winning probability arrays](witnesses.npz)

## 2. Where the powers of the exponent enter

**GGMT.** The torsion identity is $Z_1+Z_2+Z_3=0$ on a shared $m\times m$ array. Each cell has coefficients $i,j,(-i-j)\bmod m$ in the three forms. Independent copies of $X$ generally have a random sum even when there are exactly $m$ copies. Computing such a sum in logarithmic depth supplies no zero-sum identity. [GGMT, §5.2](https://arxiv.org/html/2404.02244v2#S5.SS2)

| Interface | GGMT | Shmalo, odd prime power $q$, as claimed |
|---|---|---|
| Information from the array | Prop. 5.1 charges $2\eta m(k+\sum_i d[X_i;X_i])$. Lemma 3.1(ii) gives $\sum_i d[X_i;X_i]\le2mk$. Thus the conditional mutual-information sum in (5.21) costs $O(m^2\eta k)$. | Row/diagonal information in (44) costs $q\eta k$. The coefficients $2i,-(i-j),-(i+j)$ cancel modulo $q$. |
| Returning a pairwise gain to the tuple | (5.22) produces a law with small self-distance. (5.23) pays $m$ to bound the multidistance of $m$ copies. The product is $O(m^3\eta k)$. The separate reference-distance term costs $O(\eta m^2\log m)k$. | (46) lifts a pairwise entropy gain back to the $q$-tuple at cost $q-1$, giving $3q(q-1)\eta k$. Independently, the $q$ reference terms in (47)–(48) multiply a weighted-sum bound of cost $\Lambda(q)=O(q)$. |
| Final extraction of the original pair | For identical inputs, $D_m(X)\le m d[X;X]$, while the left side of Prop. 2.2 is $m d[X;U_H]$. The factors cancel. | Equations (22)–(23) give $C_d=1/\eta^*+1$ for the single-law self-distance version. There is no further power of $q$ here. |

In Shmalo (49) the coefficient of $\eta$ is $3q(q-1)+q+q^2\Lambda(q)/(2(q-1))$. The coefficient of $\eta^2$ is $O(q^3)$. At $\eta\asymp q^{-2}$ the linear term dictates the scale. Improving only the directed tree leaves $3q(q-1)$ intact. Conditional on the preprint's self-distance theorem, choose its subgroup for $X$. The triangle inequality and $d[X;X]\le2d[X;Y]$ give a pairwise sum at most $(4C_d+1)d[X;Y]$, hence a pairwise threshold at least $1/(4C_d+1)$. This checks the implication to Goal 7(B). The preprint's theorem itself remains unverified here. [GGMT, §§3 and 5](https://arxiv.org/html/2404.02244v2) · Shmalo, supplied text, §4.1

**An obstruction to improving the unrestricted estimates.** On a group of size $N$ set $\mu_e=(1-e)\delta_0+eU_G$, and write $h_t=H(\mu_e^{*t})$. Its $t$-fold law is exactly $(1-e)^t\delta_0+[1-(1-e)^t]U_G$. For fixed $N,t$ and $e\downarrow0$,
$$
h_t=(1-N^{-1})t e\log(1/e)+O_{N,t}(e).
$$
Thus $D_q(\mu_e)/d[\mu_e;\mu_e]=(h_q-h_1)/(h_2-h_1)\to q-1$. For prime $q$, every nonzero scalar preserves this law. The weighted sum in (48), on $q-1$ independent nonzero-coefficient inputs, has entropy gain relative to one input asymptotic to $(q-2)d[\mu_e;\mu_e]$. Both linear losses are real.

More sharply, feed the **same** law to every cell of the actual prime array. A row has entropy $h_q$, the weighted form has entropy $h_{q(q-1)}$, and the original multidistance is $k=h_q-h_1$. With point reference the reference-distance change is exactly half the entropy change. Consequently
$$
\frac{q\{h_{q(q-1)}-h_q\}}{2(h_q-h_1)}
\longrightarrow \frac{q^2(q-2)}{2(q-1)}.
$$
At $q=23$, $e=10^{-30}$ gives 241.301227730 and the limiting ratio is 252.477272727. The limits take $e\downarrow0$ separately for each prime, which suffices to obstruct a uniform subquadratic bound on this term. These arrays need not minimize $\tau$. A proof exploiting minimality, cancellation between terms, or another endgame could escape this obstruction. 100-digit decimal checks on all five stress groups

## 3. Three cross-field tests

Write $k=d[X;X]$, $Y=X-X'$ for an independent copy, and $b(X)=\min_H d[X;U_H]$. The table gives the largest observed ratio for each test. A ratio above one falsifies that test with coefficient one. The last column includes a second, adversarial optimization over the full probability simplex.

| Group | Dyadic growth | Dyadic residual | Collision bridge | Half-spectrum rounding | Line or point |
|---|---:|---:|---:|---:|---:|
| $\mathbb F_3^2$ | 1.461 | 2.000 | 4.395 | 2.014 | **1.0473** |
| $\mathbb F_5^2$ | 2.211 | 3.854 | 3.159 | 1.751 | 0.7669 |
| $\mathbb F_7^2$ | 2.216 | 3.859 | 2.699 | 1.799 | 0.7462 |
| $\mathbb Z/11$ | 3.425 | 7.388 | 2.035 | 2.009 | 0.7214 |
| $\mathbb Z/23$ | 5.480 | 14.237 | 1.615 | 1.960 | 0.7213 |

The initial sweep included Gaussians, tilted Gaussians, subgroup mixtures, lazy and nearest-neighbor walks, random densities and, in rank two, quadratic graphs with noise. It tested 470 nondegenerate laws per plane, 457 on the 11-cycle and 458 on the 23-cycle. Raw maxima and seeds · numerical record

### Jump 1. Binary convolution depth

For $j=\lceil\log_2p\rceil$, $T=2^j$ and $S_T\sim\mu^{*T}$, the two ratios are $(H(S_T)-H(X))/(jk)$ and $b(S_T)/k$.

**Counterexample.** On $\mathbb Z/23$, $\mu_{10^{-7}}$ gives $H(S_{32})-H(X)=4.94481\times10^{-5}$ against $5k=9.02349\times10^{-6}$. Its nearest-subgroup residual is $14.237k$. As $e\downarrow0$, the ratios tend to $(T-1)/j$ and $T/2$ respectively, since the point is then the cheapest subgroup. This also defeats any fixed coefficient in these two proposed bounds as $p$ grows. The number of nonzero independent leaves, and the arbitrary holding probability of a Cayley walk, both matter. numerical record

### Jump 2. Fourier rounding and the Shannon–collision bridge

The collision ratio is $b(X)/(\log p\,[H_2(Y)-H_2(X)])$, with $H_2(X)=-\log\sum_x\mu(x)^2$. The rounding ratio is $d[X;U_K]/(k\log p)$, where $K$ annihilates the span of all characters with $|\widehat\mu|\ge1/2$.

**Collision counterexample.** On $\mathbb F_3^2$, $\mu_{10^{-7}}$ gives $b(X)=8.58459\times10^{-7}$ against a proposed budget of $1.95309\times10^{-7}$. For fixed $p,N$, the numerator has order $e\log(1/e)$ and the collision increment has order $e$. Even the best subgroup cannot rescue this bridge with a finite constant.

**Rounding counterexample.** On $\mathbb F_5^2$ the centered product Gaussian of width 0.9 has $|\widehat\mu(e_i)|=0.532172$ in both coordinate directions. Rounding selects the point at cost 1.292277 against $k\log5=0.753313$. This kills the specified cutoff and budget together. The example gives no asymptotic obstruction to a larger Shannon-based rounding constant. Numerical witnesses

**A spectral estimate that does survive.** For a candidate line $L$, define its entropy deficit $a_L(X)=\log p-H(X\mid X\bmod L)$. Give the cosets masses $w_i$ and translate their conditional laws $P_i$ to $L$. Put $s_\chi=\sum_iw_i|\widehat P_i(\chi)|^2$ for characters of $L$. Then
$$
a_L(Y)\le B_L:=\log\Big(1+\sum_{\chi\ne1}s_\chi^2\Big).
$$
Conditioning on both input cosets can only increase the deficit. In cosets $i,j$ the difference law has Fourier magnitudes $|\widehat P_i\widehat P_j|$. Shannon entropy dominates collision entropy. Parseval followed by concavity of the logarithm gives the displayed bound after averaging. This retains the Shannon deficit on the left and confines the collision estimate to a single $p$-point fiber. The largest positive numerical excess over 9,376 line checks was $2.2\times10^{-16}$. Fiberwise verification

### Jump 3. Pay for a quotient one line at a time

For $\pi:G\to G/L$, write $\bar k=d[\pi X;\pi X]$. Two identities turn line selection into a concrete induction:
$$
d[X;U_{\pi^{-1}K}]-d[\pi X;U_K]=\tfrac12 a_L(X),
\qquad k-\bar k=a_L(X)-a_L(Y).
$$
The first follows from the coset formula, the second from the chain rule. The drop is nonnegative by data processing applied to $a_L(X)=D_{\rm KL}(\mu\|\mu*U_L)$ and convolution with $-X'$.

The proposed step at coefficient $c$ permits stopping at the point when $H(X)/2\le c\log p\,k$. Otherwise it asks for one line with $a_L(X)/2\le c\log p\,(k-\bar k)$. Inductively lifting the subgroup telescopes these prices, giving $b(X)\le c\log p\,k$ in every rank if the step always succeeds. This formulation allows zero-cost lines. The final table column measures the least $c$ admitting either action.

**Counterexample at $c=1$.** On $\mathbb F_3^2$ put mass $73/100$ at zero and $27/800$ at each other point. Stopping costs 0.572354 against 0.546299 available. Every line costs 0.299058 against 0.285706 available. Symmetry exhausts the choices. The initial structured sweep missed this violation. The free optimizer found it and the rational law reproduces it. The tested laws admit $c=2$; arbitrary ranks and laws remain open. Even a proof of this line step over all prime fields would still require a prime-power or other torsion argument for general exponent $m$. Optimizer · Rational check

**Two sufficient line tests.** The spectral bound pays a step whenever $a_L(X)/2\le c\log p\,(a_L(X)-B_L)$. A second test uses the total mass $\beta_L=\sum_x\min_{t\in L}\mu(x+t)$ of the largest $L$-invariant submeasure. In the convolution kernel $-X'$, that component sends $\mu$ and $\mu*U_L$ to the same law. Joint convexity of KL and data processing on the rest give $a_L(Y)\le(1-\beta_L)a_L(X)$. Hence a positive $\beta_L$ pays the step with multiplier $1/(2\beta_L)$ on $k-\bar k$. These estimates differ in practice. For the uniform law on the nonzero residues mod 23, $\beta_L=0$, stopping costs $11.10\log(23)k$, and the spectral test pays the line at $0.160\log(23)k$. All five groups

**Where both sufficient tests lose information.** Fix an odd prime $p$, let $q=p^r$, take $Z$ uniform on $\mathbb F_q^d$, and put $X=(Z,\sum_j Z_j^2)$. Regard the graph as a subset of an elementary abelian **exponent-$p$** group. Conditional on $Z-Z'=v\ne0$, the vertical difference is uniform on $\mathbb F_q$, because the derivative of the quadratic is a surjective affine functional. Thus $k=(1-q^{-d})\log q$. Any vertical $\mathbb F_p$-line costs only $(k-\bar k)/[2(1-q^{-d})]$. The true line step works.

Yet along **every** $\mathbb F_p$-line, at most $(p-1)/q$ of graph mass sees a second graph point in its fiber. For a nonvertical direction $(v,w)$, each $t\in\mathbb F_p^\times$ imposes $2Z\cdot v+t\sum v_j^2=w$, of probability $1/q$. Vertical fibers are singletons on the support. Hence $\beta_L\le(p-1)/q$, every $s_\chi\ge1-(p-1)/q$, and $a_L(X)\ge(1-(p-1)/q)\log p$. Uniformly in $L$, $a_L(X)-B_L\le O_p(1/q)$. Taking $r,d$ large makes both sufficient line tests and the point stop arbitrarily expensive in units of the proposed budget. On $p=3,q=9,d=2$, enumeration of all 364 lines gives best actual coefficient 0.461 versus 5.829 from the fiberwise Fourier test. The whole ambient subgroup is also cheap for these graphs. Graph verification

**A repair passes the small groups and fails on large primes.** Take the collision entropy *after* averaging over pairs of cosets with the same difference. For each difference coset $u$, let $r_u=\Pr(\pi Y=u)$ and $R_u$ be its conditional law on $L$. Then $B'_L=\sum_u r_u\log(p\sum_t R_u(t)^2)$ bounds $a_L(Y)$ by Shannon versus collision entropy. This calculation retains the positions of point masses in each fiber. It is exact on vertical lines of the quadratic graph because each resulting conditional law is uniform or a point. On the five required stress groups, the largest observed coefficient for “stop or use $B'_L$” was respectively **1.2522, 0.9411, 0.9070, 0.9192, 0.9239** in the initial sweep. Coefficient two survived this sweep. Five-group stress output · Quadratic graph comparisons

A planted spike kills the repair. On a prime cycle take $e=p^{-1/4}$ and $X\sim e\delta_0+(1-e)U_{\mathbb F_p\setminus\{1\}}$. The missing residue gives $\beta_G=0$. Here $a_G(X)=\log p-H(X)=O(e\log p)=o(1)$ and $0<k\le a_G(X)$. Thus the normalized point price $H(X)/(2k\log p)$ diverges. Meanwhile each nontrivial Fourier coefficient of $X$ is $e+O(1/p)$, so $B'_G=\log(1+\sum_{\chi\ne1}|\widehat\mu(\chi)|^4)\to\log 2$. The only line has negative estimated drop $a_G(X)-B'_G$. At $p=10^9+7$ the normalized point price is 6.110904, the repaired test funds no line, and the actual Shannon line price is only 0.024215. Thus allowing an arbitrary fixed coefficient in the point-or-collision test still fails. Directly taking the whole group works on this family. The remaining open step is a **Shannon** estimate selecting a line or a cheap subgroup, uniformly in the rank. Closed-form spike verification, including the five required groups

Run `python3 verify.py` in this directory with NumPy and SciPy. The compressed array contains the finite laws used by the independent dense-shift check.
