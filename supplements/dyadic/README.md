# A fixed-field obstruction to a single-line estimate

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. An explicit scalar-invariant construction over the field of three elements refutes the proposed line bound.

**Conjecture 2 is false, even for uniform scalar-invariant sets over the fixed field $\mathbb F_3$. Conjecture 1 remains open in this investigation.** There is an explicit family whose optimal point-or-line price is asymptotic to $d/4$, whereas its optimal global price tends to $1/2$, the smallest possible positive ratio. Here $d$ is the polynomial degree in the construction. The rank grows and the exponent stays three.

| Ambient rank over $\mathbb F_3$ | Degree $d$ | Stop price at least | Every line price at least | Whole-group price at most |
|---:|---:|---:|---:|---:|
| 660 | 9 | 2.25 | 2.0262 | 0.63381 |
| 7,308 | 27 | 6.75 | 6.5090 | 0.53923 |
| 81,672 | 81 | 20.25 | 20.0030 | 0.51258 |
| 896,700 | 243 | 60.75 | 60.5010 | 0.50415 |
| 9,605,340 | 729 | 182.25 | 182.0003 | 0.50138 |

These are outward-rounded **certified bounds**, obtained with rational arithmetic. Section 1 proves them without enumerating a probability vector of length $3^n$. Section 3 proves the global inequality for nested Haar mixtures and products of uniform intervals. Section 5 identifies the obstruction to a uniform two-copy contraction. Section 6 rules out the direct common-total cyclotomic array.

Write $D(X)=\mathcal D_{\rm avg}(X)$, $\ell=\lceil\log_2p\rceil$, $b(X)=\min_H d[X;U_H]$, $k(X)=d[X;X]$. All entropies use natural logarithms. Distances use independent copies. For the line step use the underlying inequalities, so a line of zero cost and zero drop is free.

## 1. A uniform cone defeats every line
Take $p=3$, $k\ge2$, $d=3^k$, $q=3^{2k}=d^2$, and $T=3$. Let $P_d=\mathbb F_q[x,y]_{\le d}$ be the vector space of formal polynomials of total degree at most $d$. Set
$$
 m=\binom{d+2}{2},\qquad b=\binom{d+1}{2},\qquad
 G=P_d^T\cong\mathbb F_3^{2kTm}.
$$
For each $t\in\mathbb F_q$ let $l_t=y-tx-t^2$, $V_t=(l_tP_{d-1})^T$, and
$$
 S=\bigcup_t V_t,\qquad X=U_S,\qquad Y=X-X'.
$$
Multiplication by every nonzero field scalar preserves $S$. Thus every dyadic difference has law $Y$, and $D(X)=H(Y)-H(X)$. The shared factor in an input triple determines a line in the affine plane. For two distinct input lines, every component of the difference vanishes at their intersection. A prescribed shift almost always destroys that common zero. The next estimates turn this observation into a bound uniform over ambient directions.

**Geometry of a difference.** For $s\ne t$ the two affine lines meet at $P_{st}=(-(s+t),-st)$. This point determines the unordered pair, by its sum and product. Define $W_{st}$ by requiring all $T$ polynomial components to vanish at $P_{st}$. Then
$$
 V_s+V_t=W_{st},\qquad
 \dim_{\mathbb F_q} V_s=Tb,\qquad
 \dim(V_s\cap V_t)=T(b-d).
$$
Indeed, a polynomial divisible by both distinct linear factors is divisible by their product. This gives the intersection dimension from $P_{d-2}$. The sum is contained in the evaluation kernel, and both dimensions are $T(m-1)$. At two distinct points the evaluations on $P_d$ are independent because a constant and an affine linear polynomial separate their values. Consequently a uniform vector in $W_{st}$ has independent uniform component values at any other hidden point. The support of $Y$ is the union of the $W_{st}$ over distinct pairs. Equal-label differences lie in $V_t$, already contained in that union.

**Incidence bound for every direction.** Fix any nonzero vector $v\in G$, and take a nonzero component polynomial $f$ of $v$. The substitution $g(s,t)=f(-(s+t),-st)$ gives a nonzero formal polynomial of total degree at most $2d$. For example, in lexicographic order the leading monomials of $(s+t)^i(st)^j$ are $s^{i+j}t^j$, all distinct. A nonzero bivariate polynomial of degree $D_0$ has at most $D_0q$ zeros on $\mathbb F_q^2$. To count them, write $h$ for its degree in the second variable. At most $D_0-h$ first coordinates kill its leading coefficient, and elsewhere there are at most $h$ roots. For independent uniform $s,t$, the unconditional probability of $s\ne t$ and $v\in W_{st}$ is therefore at most $2d/q$.

**Transferring to the uniform set.** Let $\mu=q^{-1}\sum_t U_{V_t}$ and
$$
 C=\big(1-(q-1)q^{-Td}/2\big)^{-1}.
$$
The two-term inclusion-exclusion bound gives $|S|\ge q|V_0|/C$. Each point of $S$ has $\mu$-mass at least $1/(q|V_0|)$. Hence $U_S\le C\mu$ pointwise, and the probability of any event of two independent inputs is at most $C^2$ times its value under the mixture.

Fix the **prime-field** line $L=\mathbb F_3v$. Call an output bad if its $L$-coset contains a second point of $S-S$. Under the mixture, equal labels cost at most $1/q$. Given distinct labels, the output is uniform on $W_{st}$. A second point in the same $W_{st}$ requires $v\in W_{st}$. For any other hidden point $P_{ab}$ and any fixed $u\in\mathbb F_3^\times$, the chance that $Y+uv\in W_{ab}$ is $q^{-T}$, by independent evaluations. Union-bounding and transferring gives, uniformly over **all** $L$,
$$
 \Pr(\mathrm{bad})\le
 \varepsilon=C^2\left(\frac{1+2d}{q}
             +\frac{(p-1)\binom q2}{q^T}\right).
$$
A singleton coset has zero conditional entropy and every other coset contributes at most $\log p$. Thus $a_L(Y)\ge(1-\varepsilon)\log p\ge(1-\varepsilon)a_L(X)$. Also $a_L(X)\ge a_L(Y)>0$ by convolution data processing. The quotient identity now gives a price at least $1/(2\varepsilon)$ on every line, including infinite price when the drop vanishes. This proves simultaneously the pointwise inequalities that the proposed line-averaging proof sought to contradict.

The obstruction also covers every quotient of bounded positive dimension. For a kernel $K$ of dimension $h$, a non-singleton output fiber produces a collision on one of the $(p^h-1)/(p-1)$ lines of $K$. Hence $H(Y\mid Y\bmod K)\le h\log p\,\varepsilon(p^h-1)/(p-1)$. The same cost and drop identities, with $h\log p$ replacing $\log p$, show that every fixed $h$ also has divergent price. This explains why allowing a fixed number of lines in a single step still misses the cheap global subgroup.

**Point and global prices.** We have $H(X)\ge Tb\log q$ and $D(X)\le T(m-b)\log q=T(d+1)\log q$. The point price is at least $d/4$. To bound it from above and evaluate the global price, give every point of $S$ a deterministic label $J$ of a component containing it, breaking ties arbitrarily. Then $\max_t\Pr(J=t)\le C/q$. For independent $X,X'$,
$$
 H(X,X'\mid J,J')\ge(2Tb-2)\log q.
$$
Within any fixed pair of labels and for a prescribed difference, the pair lies in a fiber of cardinality at most $|V_J\cap V_{J'}|$. The conditional entropy of this fiber is bounded by its log cardinality. Averaging gives
$$
 H(Y)\ge [Tb+Td(1-C/q)-2]\log q,\qquad
 D(X)\ge [Td(1-C/q)-3]\log q,
$$
using $H(X)\le(Tb+1)\log q$. In particular
$$
 \frac{d[X;U_G]}{D(X)}
 \le\frac{T(d+1)}{2[Td(1-C/q)-3]},\qquad
 \frac{H(X)}{2D(X)}
 \le\frac{Tb+1}{2[Td(1-C/q)-3]}.
$$
Since $\varepsilon=2/d+O(d^{-2})$, squeezing the point-or-line minimum gives $(1+o(1))d/4$. For every subgroup, the triangle inequality through $U_H$ gives $d[X;2^jX]\le 2d[X;U_H]$. Thus $1/2\le b(X)/D(X)\le1/2+o(1)$. This also explains how the same family separates the two conjectures.

The finite-field checks include exact evaluation ranks, exhaustive direction checks in small instances, an exhaustive check of the entropy and collision inequalities on all 364 lines of a six-dimensional instance, and a degree-nine polynomial over $\mathbb F_{81}$ hitting 684 of 3,240 hidden points, exactly the predicted count for a product of nine chosen line equations. [Certificate code](certificate.py) · Certificate output


## 2. Audit of the dyadic bridge
The summand $j=0$ is $k(X)$. The displayed triangle estimate in the question only applies for $j\ge1$. The claimed numerical upper bound still holds, by the stronger elementary inequality $d[X;2X]\le3k(X)$.

Indeed let $X,Y,Z$ be independent copies and put $A=X-Y-Z,\ B=Z-Y$. Their sum is $X-2Y$. Given $X,Y$, the pair has entropy $H(Z)$, so
$$
 H(X-2Y)+H(Z)\le H(A,B)\le H(A)+H(B).
$$
Diminishing returns for independent summands gives $H(X-Y-Z)\le2H(X-Y)-H(X)$ because the gain from adding $-Z$ is $I(Z;X-Y-Z)\le I(Z;X-Z)$. This proves the bound. The dyadic triangle chain and the actual $j=0$ term give
$$
 D(X)\le\left(\ell^{-1}+\tfrac32(\ell-1)\right)k(X)
 \le\tfrac92(\ell-1)k(X)\qquad(\ell\ge2).
$$

For a group quotient $\pi$ by $L$, $d[X;U_H]=H(X\bmod H)+(\log|H|-H(X))/2$, by uniformity on cosets after Haar smoothing. Applying this twice gives the lift identity in the question. Subtracting the two entropy differences for each $j$ gives $D(X)-D(\pi X)=a_L(X)-\mathbb E_j a_L(X-2^j X')$. Nonnegativity follows by applying convolution data processing to $a_L(X)=D_{\rm KL}(\mu\Vert\mu*U_L)$. On the counterexample these identities give a line cost much larger than the drop.

If the global conjecture holds, $b(X)\ll\log p\, k(X)$ follows. For the two-law version, choose a subgroup for $X$, use $k(X)\le2d[X;Y]$ and $d[Y;U_H]\le d[X;Y]+d[X;U_H]$. The fixed-characteristic counterexample to the line step leaves this implication intact.


## 3. Two positive global results
### Nested subspace mixtures have a dimension-free line step

Every mixture $X\sim\sum_{r=0}^k w_rU_{H_r}$ along a flag starting at $H_0=0$ satisfies Conjectures 1 and 2 with constant 16, independently of the number of scales and their dimensions.

Discard zero weights and combine repeated subspaces. If $X$ is a point the inequalities hold trivially. Write $\theta=1-w_0$ and choose a line in the smallest positive-dimensional component. A mass $\theta$ of the convolution kernel is invariant under this line. Since $a_L$ is relative entropy to line smoothing, joint convexity and convolution data processing give $a_L(Y)\le(1-\theta)a_L(X)$ because the invariant component gives identical smoothed and unsmoothed outputs, and the other component contributes at most $a_L(X)$. Thus $\theta\ge1/32$ pays a line at price at most 16. This argument also gives price at most 1 on a mixture of two nonzero complementary subspaces, by taking a line in the heavier one. After quotienting by that line, the two images still meet only at zero. Continuing until one component becomes zero reduces to the flag case, so the global bound 16 also holds for these two-subspace mixtures.

For $\theta<1/32$, let $u=\Pr(X\ne0)\le\theta$, let $B$ be the conditional nonzero law, and let $v=\Pr(Y\ne0)$. Exactly one nonzero input occurs with probability $2u(1-u)$, whence $2u(1-u)\le v\le2u$. Its output has entropy at least $H(B)$ by concavity. Separating zero from nonzero gives
$$
 H(Y)\ge h(v)+2u(1-u)H(B),\qquad H(X)=h(u)+uH(B),
$$
where $h$ is binary entropy. For $0<u\le1/32$,
$$
 \frac{h(v)}{h(u)}\ge
 \frac{(31/16)(\log(1/u)-\log2)}{\log(1/u)+1}>1.2.
$$
This uses $h(v)\ge v\log(1/v)$, $h(u)\le u(\log(1/u)+1)$, and the right side is smallest at $u=1/32$. Consequently $D(X)\ge H(X)/5$, paying the point. Projecting a flag mixture gives another flag mixture, so the lift identity and induction also prove $b(X)\le16D(X)$. As an exact check on arbitrary ranks, convolution replaces the component index $R$ by $\max(R,R')$, which squares the cumulative weights.

### Uniform intervals and independent products

If $X$ is uniform on any arithmetic progression in $\mathbb F_p$, then $b(X)\le75D(X)$. The same bound holds for independent products of such laws and their injective affine images.

By affine invariance take $A=[0,M-1]$ and assume $1<M<p$, since the two endpoints have zero cost. Put $P=\log p,\ h=\log M,\ u=\min(h,P-h)$, so $b(X)=u/2$. For $c=2^j<p$, the number of representations $i-cj'\equiv z\bmod p$ with $i,j'\in A$ is at most $(1+2cM/p)(1+M/c)$. Indeed the possible integer lifts occupy an interval of length at most $2cM$, and each lift restricts $j'$ to an interval of length at most $M/c$. Bounding Shannon entropy by min-entropy gives
$$
 H(X-cX')-h\ge \min(\log c,P-\log c,u)-\log6.
$$
For example, this follows by bounding the product by $6\max(1,cM/p)\max(1,M/c)$. The function $\min(x,P-x,u)$ is 1-Lipschitz and has mean $u-u^2/P\ge u/2$ on $[0,P]$. Coupling $x=tP$ to $j=\lfloor t\ell\rfloor$ for uniform $0\le t<1$ moves $x$ by at most $\log2$. Hence $D(X)\ge u/2-\log12$. If $u\ge4\log12$, this suffices.

For smaller $u$ and $M\le2p/3$, let $r(s)$ count representations of the difference. For $0\le t<M$, $r(\pm t)=M-\min(t,p-M)$. Independent uniform indices $I,J$ have $\mathbb E|I-J|=(M^2-1)/(3M)\ge M/4$. Since $p-M\ge M/2$, $\mathbb E r(I-J)\le7M/8$. The collision probability of $X-X'$ equals $\mathbb E r(I-J)/M^2$, so $k(X)\ge\log(8/7)$. The triangle inequality through $cX$ gives $k(X)\le2d[X;cX]$. Thus $b/D\le4\log12/\log(8/7)<75$.

Finally let $\alpha=M/p>2/3$. Every nontrivial Fourier coefficient of the probability law, using unnormalized characters, has modulus at most $s=(1-\alpha)/\alpha$, by summing over the complement. Parseval gives $\sum_{\xi\ne0}|\widehat X(\xi)|^2=s$. Thus the chi-squared divergence from uniform of every dyadic output is at most $s^3$. Its entropy deficit is at most $\log(1+s^3)\le s^3\le(3/8)\log(1/\alpha)$, using $s\le1/2$ and $s\le(3/2)\log(1/\alpha)$. This gives $D(X)\ge(5/8)\log(1/\alpha)$.

For independent factors, $D$ adds and one can take the product of the chosen subgroups. In fact **the global minimum adds exactly**. For two factors and any subgroup $H$, project it to $H_1$ in the first factor and intersect it with the second to get $H_2$. The entropy of the joint coset is at least $H(X_1\bmod H_1)+H(X_2\bmod H_2)$. This follows by retaining $X_1\bmod H_1$ and conditioning on the entire $X_1$ in the residual term. Independence makes that conditional coset a translate of $X_2\bmod H_2$. Now use $|H|=|H_1||H_2|$ and the coset cost formula. The opposite inequality follows from product subgroups. Translation and injective linear images preserve the asserted upper bound.


## 4. Graphs, spheres, sparse cones and high-entropy products
**Quadratic graph.** Put $Q(z)=\sum z_i^2$, $Z=U_{\mathbb F_p^r}$, and $X=(Z,Q(Z))$. There is an exact formula for every dilation. Conditional on the horizontal difference $u=Z-cZ'$, the vertical difference is $Q(u)+2c\,u\cdot Z'+c(c-1)Q(Z')$. For $c=1$ it is uniform when $u\ne0$ and constant otherwise. For $c\ne1$, completing the square shows its entropy is $H(Q(Z))$. The respective gains are therefore $(1-p^{-r})\log p$ and $H(Q(Z))$. On the vertical line the price is exactly $\log p/(2D)$.

Every Fourier coefficient with nonzero vertical frequency has modulus $p^{-r/2}$, by completing squares in the normalized Gauss sums. The squared modulus of a one-variable quadratic sum equals $p$ before normalization, as one sees by differencing the summation indices and using additive-character orthogonality. All remaining nontrivial coefficients vanish. Thus every output has chi-squared divergence at most $(p-1)p^{-r}$, by Parseval. Its entropy deficit is bounded by the same number since $D_{\rm KL}\le\log(1+\chi^2)$ by Jensen. For fixed $p$, $D=\log p+O_p(p^{-r})$. Stopping costs $r/2+O_p(rp^{-r})$ and the optimal line price is $1/2+O_p(p^{-r})$, using the universal lower bound $1/2$ for positive-cost lines. A free line would give translation invariance, and invariance of the graph would require a constant directional derivative for every base point, forcing zero horizontal and vertical displacement.

**Sphere.** For $A=\{x:\sum_{i=1}^n x_i^2=1\}$, additive-character expansion of the indicator gives $\big||A|-p^{n-1}\big|\le(p-1)p^{n/2-1}$. The same expansion with a nontrivial linear character inserted kills the zero-frequency term of the defining equation and bounds the unnormalized sum by $(p-1)p^{n/2-1}$. Thus, for fixed $p$, $\max_{\xi\ne0}|\widehat{U_A}(\xi)|=O_p(p^{-n/2})$. Parseval gives $\sum_{\xi\ne0}|\widehat{U_A}(\xi)|^2=p^n/|A|-1=O_p(1)$, so each output has entropy deficit $O_p(p^{-n})$. The line deficit of an output is bounded by its total deficit, by the chain rule. On a coordinate line each occupied input fiber has at most two points, giving $a_L(X)\ge\log(p/2)>0$. Hence the coordinate line costs $1/2+O_p(p^{-n})$, while the point costs $(n-1)/2+O_p(np^{-n/2})$. A free line would imply invariance along a nonzero vector. Invariance along a vector $v$ would give $2x\cdot v+Q(v)=0$ at every sphere point, in particular at each pair $\pm e_i$, forcing $v=0$. This proves the same asymptotic for the optimal line. In rank nine over $\mathbb F_3$, the indicated graph and sphere lines cost 0.500073 and 0.500055.

**A spanning union of independent lines.** For $A=\bigcup_{i=1}^M\mathbb F_p e_i$, $|A|=1+M(p-1)$. With probability $\rho=M(M-1)(p-1)^2/|A|^2$ the two inputs occupy distinct, nonzero axes. Conditional on this event, their difference is uniform on $\binom M2(p-1)^2$ points of weight two. Hence for fixed $p$, $H(Y)=2\log M+O_p(1)$ by concavity and $H(Y)\le2H(X)$. The point price tends to $1/2$. Scalar invariance alone permits both these cheap examples and the counterexample of Section 1.

**Products and absence of affine lines.** For $X=U_A^{\otimes n}$ on copies of a fixed prime cycle, $H/(2D)$ is exactly the one-coordinate point price and every coordinate line has exactly the one-coordinate full-group price. If $A$ is proper, the product contains no affine line. For nontrivial $A$, a positive lower bound and the coordinate upper bound give constant scaling in $n$. For a high-entropy choice $A=\mathbb F_p\setminus\{0\}$, each coordinate output has mass $1/(p-1)$ at zero and $(p-2)/(p-1)^2$ elsewhere. These expressions give the prices at any prime.

For $p=3$ the point-or-line minimum on this product is **exactly** $\log(3/2)/\log2=0.5849625007\ldots$ for every $n$. To check all oblique lines, write $x=(0,1/2,1/2)$ and $y=(1/2,1/4,1/4)$. For either noise law $z$, put $I_j(z)=H(3^{-1}\sum_t(z+t)^{\otimes j})-jH(z)$, where $z+t$ is its translate. This is the information about a uniform shift in $j$ independent noisy observations, so it is increasing in $j$. For a line with $j$ nonzero coordinates the two deficits are $I_j(x),I_j(y)$, since scalar signs preserve both laws and the other coordinates cancel. Write $r=I_1(y)/I_1(x)$. Finite sums give $I_2(y)>rI_2(x)$ and $I_3(y)>r\log3$. Monotonicity then handles every $j\ge3$ since $I_j(x)\le\log3$. The checking script certifies these strict comparisons with rational upper and lower bounds for logarithms. Thus the cheapest line has support one. The point price is 1 since $D(x)=\log2/2$. Proof checks and values · [Code](checks.py)


## 5. What two-copy fibring gives a minimizer
There is an exact four-input identity. Fix a nonzero $c$, let $S=X_1+cX_2$, and let $P_s$ denote the law of $X_1\mid S=s$. Make a second independent pair with sum $S'$. For $\lambda=2^j$, put $V=X_1-\lambda X'_1$, $T_\lambda=S-\lambda S'$. The invertible coordinate change $(x_1,x_2)\mapsto(x_1,x_1+cx_2)$ and the entropy chain rule give
$$
 2D(X)=D(S)+
 \mathbb E_{\lambda,s,t}d[P_s;\lambda P_t]
 +\mathbb E_\lambda I(V;S,S'\mid T_\lambda).
$$
Indeed the output in the original coordinates is a pair of independent differences, while in the new coordinates it is $(V,T_\lambda)$. Condition on $S,S'$ in the residual entropy of $V$ and use $2H(X)=H(S)+\mathbb E_sH(P_s)$ on the input. The cross term uses two independently sampled fiber labels. Substituting $\mathbb E_s D(P_s)$ for it would require an additional estimate. The same identity holds with any probability weights on the nonzero dilations. Independent joint-law verification

**A uniform fractional contraction fails even if the sum and the conditional law are both available.** Work at the fixed prime 5. In one coordinate let $A\sim(1-e)\delta_0+eU$. In another independent coordinate take $B$ with masses $p^{-1}(1+t f(x))$ where $f=(1,-1,0,0,0)$. Use $X=(A,B)$ and $t=\sqrt{pD(A)}$. As $e\downarrow0$, for every nonzero $c$, simultaneously,
$$
 \frac{D(S)}{D(X)}\to1,\qquad
 \frac{\mathbb E_sD(P_s)}{D(X)}\to1,\qquad
 \frac{\mathbb E_{\lambda,s,t'}d[P_s;\lambda P_{t'}]}{D(X)}\to1.
$$

Here are the expansions. In the first coordinate $D(A)=(1-1/p)e\log(1/e)+O_p(e)$, from the exact rare-jump convolution law in Section 6. The sum has rare parameter $2e-e^2$, hence its budget is asymptotic to $2D(A)$. For the fiber at sum zero the off-zero mass is $O_p(e^2)$, giving entropy and budget $O_p(e^2\log(1/e))$. The other sums have total probability $O_p(e)$ and bounded conditional budget. The independent-label cross term is also $O_p(e)$, by distinguishing whether either label is nonzero.

In the second coordinate, expansion of $(1+z)\log(1+z)$ gives entropy deficit $t^2\mathbb E_U f^2/2+O_p(t^3)=t^2/p+O_p(t^3)$. The convolution of two such perturbed uniforms has density $1+O_p(t^2)$ relative to uniform, so its budget is $O_p(t^4)$, and $D(B)\sim t^2/p$. Given a sum $s$, the first-order perturbation is $f(x)+f((s-x)/c)$. Averaging its squared norm over uniform $s$ gives $2\mathbb E_U f^2$, since the cross term vanishes. Actual label weights differ from uniform by $O_p(t^2)$. Both the diagonal and independent-label conditional budgets are thus asymptotic to $2D(B)$ because the output of convolving two such fibers has deficit $O_p(t^4)$. The coordinates of the conditioned product stay independent. Adding the two expansions proves the limits. They hold term by term in $\lambda$, so reweighting the dyadic terms, or adding a fixed nonnegative multiple of the ordinary self-distance on this diagonal pair, yields the same obstruction to a uniform fractional gain.

At $e=10^{-30}$, $c=1,2,4$, the three respective normalized budgets were 0.990140252, 1.006573166 and 1.009859748 to the shown precision. In particular the average conditional self-budget can increase. These results concern contraction uniform over inputs. They allow a strictly positive gain depending on the law, improvements specific to minimizers, other competitors, or reference-distance gains. Decimal calculations

**Precisely where minimality could help.** For reference $\nu$, the best subgroup value of $\tau=D+\eta d[\nu;\cdot]$ is $\eta b(\nu)$. By the triangle inequality $d[\nu;X]\ge b(\nu)-b(X)$. Thus a global bound $b\le C_0D$ forces every minimizer to have $D=0$ for $\eta<1/C_0$. A zero-budget law is uniform on a coset because $k=0$ makes the translates of the law by each point in its support identical in the mixture defining the difference, so the law is invariant under the subgroup of support differences and supported on one of its cosets. Conversely, if a subgroup minimizes for every reference at some fixed $\eta>0$, take $\nu=X$ and compare with $X$ itself to get $b(X)\le D(X)/\eta+k(X)\le(\eta^{-1}+2)D(X)$. This gives a precise minimizer criterion for Conjecture 1. A finite free-logit search with Gaussian and random references in $\mathbb F_3^2,\mathbb F_{31}$ at $\eta=1/4,1,2$ found no competitor below the best subgroup in those trials. That search supplies no certificate for all laws or even for those individual minima. The four-input identity and the alternative pairwise functional have not established the criterion.


## 6. Cyclotomic arrays
The study 1 memo specifies the size and a root of unity but supplies no cell weights, common conditioning statistic, or decrement inequality. Two explicit implementations can be tested. The ordinary GGMT row/column/diagonal partitions and Shmalo's row/two-diagonal partitions in odd size use a shared total. The latter use an additive identity in the **characteristic** of the value group. [GGMT, §5](https://arxiv.org/abs/2404.02244) · Shmalo, supplied manuscript, §4.1 · study 1 memo

**Common-total obstruction.** Suppose $q\mid p-1,\ q>1$. In the standard three partitions, any cellwise identity of the form
$$
 f(i)+g(j)+h(i-j)=0 \quad\text{in }\mathbb F_p
$$
has only constant solutions. Sum over $j$ to see $qf(i)$ is constant, and $q$ is invertible. Average over the other classes to finish. The same argument works for any three pairwise orthogonal partitions into $q$ classes of size $q$ (including the two-diagonal version for odd $q$). It works for vector-valued coefficients too. Thus any such zero-sum triple of weighted row statistics consists only of multiples of the total.

This also rules out reweighting individual cells while retaining one nondegenerate **linear total** recoverable linearly from each family of disjoint scalar row sums. Indeed if the total coefficient at a cell is $w_{ij}\ne0$, recoverability says it equals the class multiplier times that partition's cell coefficient. Divide every cell coefficient by $w_{ij}$. The normalized coefficients are then constant on each class, reducing to the previous identity. For even $q$ the usual two-diagonal partitions already lack orthogonality. Rows, columns and one diagonal still give three orthogonal partitions.

**An actual root twist.** Take row and column sums of unchanged cells, and take diagonal sums $D_h=\sum_{i-j=h}\zeta^j X_{ij}$. Cellwise,
$$
 \zeta^i-\zeta^j-\zeta^j(\zeta^{i-j}-1)=0.
$$
This gives the desired formal cancellation. But $A=\sum_{ij}\zeta^i X_{ij}$ is recoverable both from rows and from $D_h$, as $\sum_h\zeta^hD_h$. With independent Haar cells on $\mathbb F_p$, $A$ and the ordinary total $S$ are independent uniforms because their coefficient vectors are linearly independent. Therefore $I(\mathrm{rows};(D_h)_h\mid S)\ge H(A\mid S)=\log p$, although the input multidistance is **zero**. The usual small-information estimate conditioned on that total is false for this explicit twist. The common-total obstruction explains why simply adjusting weights to restore it would forfeit the nonconstant zero-sum linear forms.

**Rare jumps give a separate quadratic loss.** Let $\mu_e=(1-e)\delta_0+eU_{\mathbb F_p}$, and $h_t=H((1-e)^t\delta_0+[1-(1-e)^t]U)$. A linear combination of $t$ independent cells with nonzero coefficients has entropy $h_t$, since every nonzero coefficient preserves this law. For fixed $p,t$, $h_t=(1-1/p)t e\log(1/e)+O_{p,t}(e)$, by separating the zero atom. A row has entropy $h_q$ and the all-nonzero root-weighted form $A$ has entropy $h_{q^2}$. For point reference, the corresponding unrestricted reference cost divided by the input multidistance satisfies
$$
 \frac{q(h_{q^2}-h_q)}{2(h_q-h_1)}\longrightarrow q^2/2 .
$$
At $(p,q)=(127,7),(257,16),(8191,13)$ and $e=10^{-54}$ the values were 24.1273, 125.2259 and 82.8527, versus limits 24.5, 128 and 84.5. These are lower bounds on the size of a proof term and are compatible with quadratic or cubic upper bounds. The failed centering and information identities are what prevent a direct application of the published endgame.

**Cyclotomic Bohr test.** For an order-$q$ root take uniform sets cut out by $\max_{0\le i<q}|\zeta^i x|_p\le R$, where $|\cdot|_p$ is the absolute centered representative. Root-weighted independent summands from these sets have precisely the same laws as unweighted ones. Across eight $(p,q)$ pairs, including a root outside the entire subgroup generated by 2 at $p=73$, the largest observed $b/D$ was 0.8450 and the largest observed $(H(X^{*q})-H(X))/k(X)$ was 2.5438. Here $X^{*q}$ denotes the sum of $q$ independent copies. These sets give no asymptotic counterexample to a polylogarithmic PFR bound. Changing the conditioning statistics or introducing different forms would require a new proof. The specified mechanism yields neither an $O(q^2)$ nor an $O(q^3)$ theorem from the identities checked here. [Array and Bohr tests](mechanisms.py) · Output for all eight pairs

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 certificate.py
```
