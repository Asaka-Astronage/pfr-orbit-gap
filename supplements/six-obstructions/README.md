# Six tests for linear orbit-averaged entropy bounds

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement.

**All six proposed inequalities fail for every absolute constant.** Each required ratio diverges on an explicit family. The sampled-difference flag fails even on the study 8 harmonic product at large $Q$. Its expected best subgroup costs $\Omega(Q\log m)$ on a product with $2m$ scales, although a coordinate subgroup costs $O(Q)$. The linear PFR inequality remains open in this hunt.

## 1. Poisson entropy production and a subgroup at time one
Use the centered jump law $K_S=\mathcal L(c(Y'-Y''))$, with independent uniform $c\in S$. Centering makes the flow translation-equivariant and keeps every affine Haar input fixed. Let $Y_t$ have law $Y*\exp_*(t(K_S-\delta_0))$. Define
$$
 A=H(Y_1)-H(Y),\qquad R=\min_V[H(\pi_VY)+H(Y_1+U_V)-H(Y_1)] .
$$
**Claim tested.** $\max(A,R)\le C Q$. For positive times the entropy derivative is the mean relative entropy of a jump translate against the current law. Integrating gives $A$, with the initial endpoint understood by continuity. For a minimizer $V$ of $R$,
$$
 A+R-2d(Y,U_V)=H(\pi_VY_1)-H(\pi_VY)\ge0 .
$$
Thus the one-unit entropy budget and the residual subgroup certificate would suffice.

**Kill.** Take $Y=U_{\{0,1\}}$. For full scalars a jump vanishes with probability $1/2$ and otherwise is uniform off zero. Every nontrivial eigenvalue of $K_S$ is $1-p/[2(p-1)]$. Hence $Y_1=(1-w)Y+wU_G$, $w=1-\exp[-p/(2(p-1))]$, and $A\ge w(\log p-\log2)$. Of the four input pairs, two give the same difference only at the slopes $\pm1$, yielding $Q=(p-2)\log2/(p-1)$. The ratio also diverges for dyadic scalars. Conditional on exactly one jump and a nonzero difference, the jump has entropy at least $\log|S|$. This event has probability $1/(2\mathrm e)$ and $|\langle2\rangle|\ge\log_2(p+1)$. The failure concerns entropy production with the scalar hidden inside the kernel.


## 2. A two-sided Rényi subgroup cost
Write $Z=\pi_VY$, $P=\mathcal L(Y)$ and $P_V=\mathcal L(Y+U_V)$. Define
$$
 K=\tfrac12\min_V[H_{1/2}(Z)+D_2(P\Vert P_V)],\quad
 H_{1/2}(Z)=2\log\sum_z\sqrt{P_Z(z)},\quad
 D_2(P\Vert P_V)=\log\left(|V|\sum_{x:P(x)>0}\frac{P(x)^2}{P_Z(\pi_Vx)}\right).
$$
**Claim tested.** $K\le C Q$. Ordinary relative entropy against $P_V$ equals the conditional Haar deficit. Monotonicity in the Rényi orders gives $K\ge b$. This asks for a single optimization of a quotient entropy and a conditional collision norm over subgroups.

**Kill.** Write $\mu_e=(1-e)\delta_0+eU_{\mathbb F_p}$, $f_p(e)=H(\mu_e)$. Here $Q=f_p(2e-e^2)-f_p(e)$. The two available subgroup costs are $\log\sum_x\sqrt{\mu_e(x)}$ and $\tfrac12\log(p\sum_x\mu_e(x)^2)$. The first is asymptotic to $(p-1)\sqrt{e/p}$, the second tends to $L/2$, and $Q\sim(1-1/p)e\log(1/e)$. This kills the bound at fixed $p=3$. Exact additivity on products, proved below, permits arbitrarily large $Q$ at the same ratio.


## 3. Independence of three polynomial evaluations
For iid $X_0,X_1,X_2\sim Y$, evaluate $P(t)=X_0+tX_1+t^2X_2$ at $0,1,-1$. The three locations are distinct for every odd prime. Use total correlation, the relative entropy of the joint output against the product of its marginals. Invertibility of the Vandermonde matrix gives
$$
 T=\sum_{t\in\{0,1,-1\}}H(P(t))-3H(Y).
$$
**Claim tested.** $b\le CT$, a stability inequality for independence after this fixed change of variables. Affine Haar inputs give $T=0$. For full scalars, the Ruzsa triangle inequality through $cY$, averaged over $c$, gives $d(Y,Y),d(Y,-Y)\le2Q$. Adding an independent summand decreases the gain from the next summand by data processing. Thus $T\le3d(Y,-Y)+d(Y,Y)\le8Q$. For dyadic scalars the sum-difference bound $d(Y,-Y)\le3d(Y,Y)$ gives $T\le20Q$. The proposed inverse implication uses three inputs and unconditional output laws. [Sum and difference entropy inequalities](https://arxiv.org/html/2512.11217v2#A1)

**Kill.** For $a=\lfloor\sqrt p\rfloor+1$, take $Y=U_{\{0,\ldots,a-1\}}$. Both $P(1)$ and $P(-1)$ have support of size at most $3a-2$, so $T\le2\log3$. Meanwhile $b=\tfrac12\min(\log a,\log(p/a))\sim(\log p)/4$. For the numerical witness the exact triple counts are the coefficients of $(1+z+\cdots+z^{a-1})^3$, with no wrap. Reflecting one interval changes only the translate of the triple-sum law. The same support argument applies to fixed-size invertible evaluation matrices with uniformly bounded sums of absolute integer coefficients in each row. Scalar-random evaluation points growing with $p$ fall outside this obstruction.


## 4. A modular upper bound on the subspace lattice
Choose a dual basis $\ell_1,\ldots,\ell_n$ and put $h_i=H(\ell_iY)$. On its Boolean lattice of coordinate quotients, majorize quotient entropy by the modular function $J\mapsto\sum_{i\in J}h_i$. Optimizing over the kept coordinates $J$ and over all dual bases gives
$$
 M=\min_{\text{dual bases}}\sum_i\min(h_i,L/2)-H(Y)/2 .
$$
**Claim tested.** $M\le C Q$. For $V=\bigcap_{i\in J}\ker\ell_i$, subadditivity gives $H(\pi_VY)\le\sum_{i\in J}h_i$, hence $b\le M$. This is a minimum-weight basis problem for a vector matroid with weights $\min(H(\ell Y),L/2)$. It asks if a separable upper certificate retains enough of the exact submodular objective after optimizing the coordinate system.

**Kill.** Let $Y=(t,t^2,\ldots,t^n)$ for uniform $t\in\mathbb F_p$, $n=\lfloor\sqrt p\rfloor$. A nonzero linear functional gives a nonconstant polynomial of degree at most $n<p$, so each output atom has mass at most $n/p$. Every $h_i\ge\log(p/n)\ge L/2$, while $H(Y)=L$. Exactly $M=(n-1)L/2$, and $Q\le L$ for either scalar group. This majorant also overcharges the ordinary $d(Y,Y)\log p$ budget since $d(Y,Y)\le L$.

For $n\ge3$ the full-scalar budget is exactly
$$
 Q=L-\frac{L/p+(1-1/p)\log2}{p-1}.
$$
The first three difference coordinates together with degree zero are the moments of $\delta_t-c\delta_u$. Off the diagonal the $2\times2$ moment determinant is $-c(t-u)^2$. The quadratic recurrence recovers the unordered roots. Their weights distinguish the order except at $c=-1$, which loses $(1-1/p)\log2$ of entropy. On the diagonal there is a loss $L/p$ only at $c=1$. Direct counting at $p=5,7,17$ checked the formula. Count checks


## 5. Global optimization over exact mixtures of affine Haar laws
Allow arbitrary weights and translations in an exact representation $Y\mid J=j\sim U_{a_j+W_j}$. Define
$$
 \Gamma=\inf_{J,V}\left[\tfrac12 I(Y;J)+\mathbb E d(U_{W_J},U_V)\right].
$$
**Claim tested.** $\Gamma\le C Q$. The label price counts only information actually learned about the mixture component. Expanding entropies in $d(Y,U_V)$ and using $I(Y+U_V;J)\le I(Y;J)$ gives $b\le\Gamma$. The dimension formula for the sum of two subspaces gives exactly
$$
 \Gamma=\tfrac12 H(Y)+\min_{J,V}\left[\tfrac12\dim V-\mathbb E\dim(V\cap W_J)\right]L .
$$

**Kill.** On a prime line the largest possible full-line mixture weight is $p\min_xP_Y(x)$. Allocate that mass to Haar and use singleton labels for the remainder to attain it. For $Y=(1-\beta)U+\beta\delta_0$ and $0<\beta<1/2$ this yields
$$
 \Gamma=\beta L-\tfrac12(L-H(Y)),\qquad
 Q=H((1-\beta^2)U+\beta^2\delta_0)-H(Y)=\tfrac{p-1}{2}\beta^2+O_p(\beta^3).
$$
Thus $\Gamma/Q\sim2L/[(p-1)\beta]$ at fixed prime, with full support. For the boundary witness $U_{\mathbb F_p\setminus\{0\}}$ only singleton components are possible. Here $\Gamma=\log(p-1)/2$ and $Q\le\log(p/(p-1))$. Both obstructions allow optimization over every translation and label.


## 6. A sampled-difference flag with oracle choice of time
For iid differences $D_i=Y_i-Y'_i$ put $W_0=0$ and $W_j=\operatorname{span}(D_1,\ldots,D_j)$. The flag eventually reaches the span of all support differences almost surely. Define
$$
 B=\mathbb E\min_{j\ge0}d(Y,U_{W_j}).
$$
**Claim tested.** $B\le C Q$. The oracle sees the entire sample path and the true law. Its output is admissible, hence $b\le B$. This is a sampling assertion for one law. Multiplying sampled differences by nonzero scalars preserves every span.

**Kill at fixed prime.** Take $Y=U_H\otimes\mu_e$, $H=\mathbb F_p^m$, $e=1/m$, identifying $H$ with the zero-last-coordinate subspace. Write $h=f_p(e)$ and $s=(1-1/p)(2e-e^2)$. With probability $1-(1-s)^m$ a transverse difference appears by draw $m$. Before that draw, the flag has rank at most $m-1$ inside $H$ and its cost is at least $(L+h)/2$. Thereafter projection to the last coordinate is surjective. Entropic distance decreases under projection, so the cost is at least $(L-h)/2$. Consequently
$$
 \frac BQ\ge [1-(1-s)^m]\frac{L-h}{2[f_p(2e-e^2)-f_p(e)]}.
$$
The prefactor tends to $1-\exp[-2(1-1/p)]$, the denominator tends to zero, and choosing $H$ directly costs $h/2$. On prime lines every nonconstant input instead has a flag containing both subspaces and exactly $B=b$.

### A second obstruction on the study 8 product at large $Q$

Set $\rho_x=\exp(-x)\delta_0+(1-\exp(-x))U_{\mathbb F_5}$, $g(x)=H(\rho_x)$. Use $k$ independent copies of the product with one coordinate of each type $x=2^i$, $-m\le i<m$. Here $k$ is a multiplicity. Exactly $Q=k[g(2^m)-g(2^{-m})]\asymp k$ by telescoping. A coordinate subgroup costs $O(k)$ since $\sum_{i<0}g(2^i)$ and $\sum_{i\ge0}[L-g(2^i)]$ converge. This is the earlier $Q\log N$ entropy-growth family. [study 8 construction, §§3.2–3.3](../logarithmic-factor/README.md)

Take a snapshot after $j=\lfloor km/4\rfloor$ raw draws. Project onto the $r=k\ell$ coordinates of types $2^{-1},\ldots,2^{-\ell}$. A sampled difference has independent radial coordinates of parameters $2x$. For each nonzero linear functional on this projection, character orthogonality bounds its probability of vanishing by $u=(1+4\exp(-2^{1-\ell}))/5$. Taking a union bound over annihilators gives failure probability at most $\delta=(5^r-1)u^j$ for full projected rank by the snapshot.

* Up to the snapshot, rank is at most $j$, so $2d\ge H(Y)-jL\ge kmg(1)-jL$.
* After a successful snapshot the projection remains surjective. Its distance to projected Haar gives $2d\ge rL-k\sum_{i=1}^{\ell}g(2^{-i})$.

Take $\ell=\lfloor(\log_2m)/2\rfloor$. Then $\log\delta\le O(k\log m)-\Omega(k\sqrt m)$, and the entropy sum in the second bound is $O(k)$. It follows that $B/Q=\Omega(\log m)$ uniformly in positive integer $k$ as $m$ grows. In particular $k$ may tend to infinity. The finite lower bounds below optimize integer $\ell$ in this same inequality.

| $m$ | $k$ | $\ell$ | Upper bound on failure | Lower bound on $B/Q$ |
|---:|---:|---:|---:|---:|
| 128 | 8 | 3 | $1.33\times10^{-5}$ | 0.81238 |
| 4096 | 8 | 7 | $5.50\times10^{-6}$ | 2.64424 |
| 65536 | 32 | 10 | $9.25\times10^{-133}$ | 4.12974 |
| 1048576 | 128 | 14 | $2.99\times10^{-171}$ | 6.12730 |


## Do the failures persist when $Q$ itself is large?
Yes for all six, already with full scalars. For the Poisson example take $t=\lfloor\sqrt{\log p}\rfloor$ independent fair-pair coordinates. Then $Q_t=tQ_1$. The vector heat increment is independent of the input and has the original heat increment as its first marginal. Conditional on the first output, the remaining inputs are still independent of the entire increment, so the remaining conditional output entropy is at least their input entropy. Hence $A_t\ge A_1\gg\log p$, giving $A_t/Q_t\to\infty$. For the Rényi and exact-mixture costs the product identities below preserve the divergent ratios under any number of repetitions, so one may choose enough copies to send $Q$ to infinity.

For the interval of length $a$ the full-scalar mean collision probability of the difference is $a^{-2}+(1-1/a)^2/(p-1)$. This counts equal pairs by checking first whether each of the two coordinate differences is zero. Shannon entropy dominates collision entropy, and Jensen gives $Q\ge-\log[a^{-2}+(1-1/a)^2/(p-1)]-\log a\sim(\log p)/2$ in the sense that the lower bound has that asymptotic. The moment curve already has $Q\sim\log p$. Its modular obstruction even withstands offering the point and whole-space costs as independent fallback choices. Adjoin an independent $n$-dimensional Haar factor. Every nonzero functional still has entropy at least $L/2$, so $M=(n-1)L/2$ in the enlarged space. The point costs $(n+1)L/2$, the whole space costs $(n-1)L/2$, and $Q$ is unchanged. Finally §6 allows $k\to\infty$ directly on the harmonic product.


## Cross-tests and numerical scope
Each column uses the ratio defined in the kill table. Column 3 divides by total correlation. Brackets denote lower and upper estimates from analytic inequalities evaluated in floating point. We evaluated all six candidates on each listed law. The first harmonic row enumerates all 1120 subspaces of $\mathbb F_5^4$ and transition probabilities along all complete flags. The two larger rows use product formulas.

| Law | $Q$ | Poisson | Rényi | Evaluation | Modular | Mixture | Flag |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ternary spike, $e=10^{-6}$ | 0.00000968521 | 1.96398 | 119.11993 | 0.13944 | 0.54771 | 0.54771 | 0.54771 |
| Ternary $f_3(q)=L/2$, $q=0.239192257262$ | 0.239006 | 1.33429 | 1.60879 | 0.37128 | 1.14915 | 1.14915 | 1.14915 |
| Ranks 0, 1, 2 mixed in $\mathbb F_3^2$ | 0.375829 | 1.06100 | 1.12853 | 0.27226 | 0.69877 | 2.22439 | 0.69877 |
| study 8 stationary $F=J=\mu_s$, $\eta=.02$, $p=5$ | 0.358274 | 1.28320 | 1.56471 | 0.35069 | 1.06779 | 1.17831 | 1.06779 |
| study 8 harmonic $m=2,k=1$ | 0.896710 | 1.16252 | 1.40835 | 0.29895 | 0.84217 | 1.75252 | 0.91710 |
| study 8 harmonic $m=128,k=8$ | 12.87550 | [1.24370, 1.34506] | 1.88218 | 0.24986 | 0.79204 | 1.31749 | [0.81238, 63.20438] |
| study 8 padded $m=192,k=8$ | 527.89577 | [0.64709, 0.64958] | 1.03106 | 0.24999 | 0.50717 | 78.83752 | [0.50717, 2.80992] |
| 8191 sparse signed digits, $S=\langle2\rangle$ | 1.997080 | 1.32274 | 1.59614 | 0.31408 | 1.00144 | 1.00144 | 1.00144 |
| Inclusive square-root interval, $p=257$, $S=\langle2\rangle$ | 1.534307 | 1.27087 | 0.88505 | 0.94655 | 0.88505 | 0.92329 | 0.88505 |
| Box with side lengths 2 and 9, $p=17$, full scalars | 1.259365 | 1.51894 | 0.52770 | 0.28908 | 0.52770 | 1.14755 | 0.83183 |

The mixed-rank weights are .23 on the origin, .29 on diagonal Haar, .31 on one coordinate-line Haar and .17 on plane Haar. For stationarity the input was the common law of the actual stationary pair for the study 8 reference $\mu_{.6}$. We solved its radial first-variation equation at $\eta=.1,.02,.001$, giving $s=.257750265054,.280887274786,.286386809984$, and checked derivatives varying one member. The 8191 law uses all 13 signed digits with probabilities $1/26,24/26,1/26$. We recovered $b/Q=1.001439110735$. The sweep includes 127 and 257 signed digits, both scalar groups when distinct for the tested intervals, three unequal-side boxes and five ternary spikes down to $10^{-10}$. [35 structured rows](structured.csv) · Stationarity and arithmetic checks

For the padded product use $\eta=.1,\ \beta=.01$ and 2,600,819 near-Haar coordinates as in study 8 §3.3. Its block-information condition follows from the weight-at-least-two Fourier calculation there. The joint deficit is at most $124\beta^4<(\eta/2)[g(-2\log\beta)-g(-\log\beta)]$ per padding coordinate. The choice $m=192$ covers the study 8 horizon at this $Q$. At $N=2^{32}$ the unpadded $m=128$ law gains $32.0000Q$ and the padded law gains $1.75620Q$. No global-minimizer assumption enters these tests. [Compressed products](products.csv)

### How the high-rank costs were checked

* For independent one-dimensional inputs with entropies $h_i$, choose a coordinate set $I$ onto which $V$ projects isomorphically. The complementary coordinate vectors are independent modulo $V$. Conditioning on $Y_I$ gives $H(\pi_VY)\ge\sum_{i\notin I}h_i$. Coordinate subspaces attain the resulting minimum, proving additivity of $b$. For $K$, convolution with the independent shift from $Y_I$ increases the order-$1/2$ entropy of the complementary quotient law, weakly. The $I$-projection of $Y+U_V$ is Haar, so data processing gives $D_2(Y\Vert P_V)\ge\sum_{i\in I}D_2(Y_i\Vert U)$. This proves exact additivity of $K$.
* Total correlation of the three evaluations adds by independence. For $M$, each form has entropy at least that of any coordinate with nonzero coefficient in it. The nonzero determinant gives a permutation matching the forms to distinct such coordinates. Thus the coordinate basis is optimal and $M=b$ on these products.
* For $\Gamma$, product mixtures give the upper bound by the sum of factor costs. For an arbitrary mixture on two independent blocks, project each component to block one and condition on the first-block value to obtain its affine fibre in block two. The rewards satisfy $\dim(V\cap W)\le\dim(\pi V\cap\pi W)+\dim(V_0\cap W_0)$, where the subscript zero denotes the part in the projection kernel. Every conditional mixture represents the same second input law by independence. Also $\dim V=\dim\pi V+\dim V_0$. Substitution in §5 gives the reverse bound, hence equality.
* The Poisson clock is **shared**. Given the jump count $N\sim\mathrm{Pois}(1)$, coordinate type $x$ has entropy $g((1+2N)x)$ and coordinates are independent. Hence $A$ is between the conditional entropy gain and that gain plus $H(N)$. For $R$, a coordinate subgroup gives an upper bound $\sum_i\min(g(x_i),L-\mathbb E g((1+2N)x_i))$ by further conditioning fibre entropies on the clock. The calculation uses counts 0 through 21, with omitted expected entropy bounded by $nL/22!$. For the flag, $b$ and the snapshot inequality give lower bounds. The two endpoint subspaces give an upper bound. This accounts for the broad intervals in the table.
* On planes, all quotient directions are enumerated. For a line target in the mixture problem its maximum overlap reward is the sum of the maximal uniform masses on its parallel lines. For a whole-plane target, an LP over all affine lines and the plane maximizes component rank subject to the pointwise mass constraints. Remaining mass goes on singleton labels. For the random flag the first nonzero difference selects its line in proportion to the difference mass on that punctured line. In rank four the probability of moving to a given one-rank extension $W'$ is $[P(D\in W')-P(D\in W)]/[1-P(D\in W)]$. Every outgoing probability sum was checked against one.

### Adversarial simplex search

Each candidate had its own maximization on each requested group, with full and dyadic scalars at 7. Three Dirichlet starts used concentrations .16, 1 and 8. Each underwent 75 proposed moves, including pairwise mass transfers reaching boundary faces and moves toward uniform. There were 8,100 proposals. The search excluded scores with $Q\le10^{-7}$ for numerical stability. The analytic tests handle much smaller budgets. These are the best scores found per objective, generally at different inputs. [36 winning probability vectors and budgets](search.csv)

| Group and scalars | Poisson | Rényi | Evaluation | Modular | Mixture | Flag |
|---|---:|---:|---:|---:|---:|---:|
| $\mathbb F_3^2$, full | 1.500 | 1.588 | .357 | 1.034 | 59.252 | .965 |
| $\mathbb F_5$, full | 2.157 | 1.626 | .386 | .983 | 120.396 | 1.043 |
| $\mathbb F_5^2$, full | 1.147 | 1.258 | .332 | 1.003 | 105.732 | .763 |
| $\mathbb F_7$, dyadic | 2.129 | 1.536 | .431 | 1.091 | 71.357 | 1.061 |
| $\mathbb F_7$, full | 2.295 | 1.557 | .440 | .925 | 124.828 | 1.031 |
| $\mathbb F_{11}$, full | 1.967 | 1.488 | .383 | .858 | 151.520 | .999 |

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
```
