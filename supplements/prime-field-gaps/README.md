# Prime-field gap scans and orbit applications

The scan below is reproducible. The extensions to prime-power ideals and transitive actions are completed paper drafts awaiting separate mathematical review. The orbit-gap Lean project formalizes the base theorem under its two stated inputs. It does not certify these additional extensions. No A/B/C grade or separate ChatGPT referee report is recorded for this release. [Base paper](../../PAPER.md) · [Lean verification](../../lean/README.md)


## Findings

The most substantial strengthening is a **linear** estimate. On $\mathbb Z/p^r\mathbb Z$ with the full unit group, every law admits an ideal $I$ with $d[Y;U_I]\asymp Q$ when $I$ minimizes the distance. Both constants are absolute. The same conclusion holds for any action transitive on nonzero vectors, including the full Singer cycle and $\mathrm{SL}_d(\mathbb F_p)$, $d\ge2$. In the transitive case it is equivalent to $\min(H(Y),\log|G|-H(Y))\asymp Q$. These strengthen the published upper bound by removing its logarithm. Sections 4–5 give independent proofs using collision counts and two propositions of Green–Manners–Tao (GMT).

For arbitrary cyclic modulus the published theorem already gives a factorization-independent quasilinear bound under full units or its specified CRT multiplier. For dyadic-invariant unions of cosets in a prime field, it gives growth in terms of the smaller of set size and reciprocal density, even if the dyadic subgroup is small compared with the set. For a multiplicative subgroup itself there is no new sumset exponent. The fixed-order gap is an extremal coset problem already studied in number theory. Sections 2 and 7 identify the relevant theorems and the limits of the priority check.

## 1. Inputs, normalization and conversion

We use natural logarithms and independent copies in $d[X;Z]=H(X'-Z')-(H(X)+H(Z))/2$. Write $U_A$ for the uniform law of a nonempty set, $k=d[Y;Y]$, $Q=|S|^{-1}\sum_{c\in S}d[Y;cY]$, and $b_S=\min_{cV=V\ (\forall c\in S)}d[Y;U_V]$ over additive subgroups. The published theorem, for nontrivial finite abelian $G$ and any subgroup $S\le\mathrm{Aut}(G)$, is
$$
 b(Y)\le b_S(Y)\le C Q\log(2+Q/\eta),\qquad
 \eta=\min(1,\Delta),\quad
 \Delta=\min_{\chi(z)\ne1}\max_{c\in S}|1-\chi(cz)|.
 \tag{1}
$$
Here $C$ is absolute and unspecified. For $G=0$ all distances vanish. In particular the dyadic lower bound $\sqrt3$ concerns $\Delta$. The following deductions take (1) as input. The paper already contains the integer multiplier, CRT, full-unit, cone, Frobenius and transitive matrix gap calculations. The local prior-work audit gives the identity-action reduction to Raghavan and GMT. [Published statement and proof](../../PAPER.md) · [TeX statement](../../paper.tex) · [Prior-work audit, §§2,5](../../PRIOR_WORK.md) · Wave 8, §§2–3

For every $g\in S$, the triangle inequality through $cY$, averaged in $c$, gives $d[Y;gY]\le2Q$, since the relative coefficient is uniform. In particular $k\le2Q$ and $\max(k,Q)\in[Q,2Q]$. Conversely, the triangle through $U_V$ gives $Q\le2b_S$. This supplies the matching lower bound wherever the upper bound is linear. An invariant law gives $Q=k$. A uniform coset of an invariant subgroup has zero distance from its subgroup, irrespective of its center.

If $Z=Y\bmod V$, adding or subtracting independent $U_V$ makes the law uniform on each coset with the original quotient weights. The chain rule therefore gives
$$
 2d[Y;U_V]=2H(Z)+\log|V|-H(Y)
 = H(Z)+\{\log|V|-H(Y\mid Z)\}. \tag{2}
$$
Both summands on the right are nonnegative. Thus $d\le F$ controls quotient entropy and mean conditional entropy deficit, each by $2F$, and $|\log |V|-H(Y)|\le2F$. This specifies precisely the sense of approximation. At the endpoints $V=0,G$ the distances are $H(Y)/2,(\log |G|-H(Y))/2$.

Write $n=|A|,\ K=|A+A|/n,\ K_-=|A-A|/n,\ y=\log K$. Always $k(U_A)\le\log K_-\le2y$. For the second inequality, for each difference $a-b$ fix one representation and map $(a-b,u)$ to $(a+u,b+u)$ injectively from $(A-A)\times A$ into $(A+A)^2$. If $-A=A$, $k\le y$. The factor-one argument in the question fails even for invariant sets. In $\mathbb F_{31}$, $A=\langle5\rangle=\{1,5,25\}$ has six sums, six distinct nonzero ordered differences and three zero differences. Hence $k=(2/3)\log3>\log2=y$. The cone in the published proof is symmetric.

For uniform $A$, (2) implies a coset slice $E=A\cap(x+V)$ of size at least $ne^{-2F}$, because the largest quotient mass is at least $e^{-H(Z)}$. Also $|V|\le ne^{2F}$. One representative from each occupied coset gives disjoint translates of $E$ inside $A+A$, so the number of occupied cosets is at most $Kn/|E|$. Using translates of $-E$ gives $K_-n/|E|$. These covering arguments will also be used with slices obtained directly by collisions.

## 2. Exact prime-field gap

For $t\mid p-1$ write $H_t$ for the unique order-$t$ subgroup and $|x|_p=\min(x\bmod p,(-x)\bmod p)$. Define the integer
$$
 R(p,t)=\min_{a\ne0}\max_{h\in H_t}|ah|_p.
$$
Every nontrivial pairing is $e(az/p)$ with nonzero product, where $e(u)=\exp(2\pi i u)$. Since the chord is increasing on centered angles in $[0,1/2]$,
$$
 \Delta=2\sin(\pi R/p),\qquad \eta=1\ \Longleftrightarrow\ 6R\ge p. \tag{3}
$$
It is a *multiplicative translate* that may fit in a centered interval. Dilation back to $H_t$ changes the interval to an arithmetic progression. No choice of generator changes $R$.

**Elementary bounds.** The maximum norm on a coset is unchanged on adjoining its negative. Thus $R(p,t)=R(p,2t)$ for odd $t$ and odd $p$. Also $R(p,t)\le R(p,u)$ if $t\mid u$, by inclusion on every coset. At most $2R$ distinct nonzero residues fit at radius $R$, and for odd $t$, odd $p$, the signed orbit has $2t$ elements. Thus $R\ge t/2$ for even $t$, $R\ge t$ for odd $t$, with $R(2,1)=1$ separately. For $t=1,2$ (when available), $R=1$; for $t=p-1$, $R=\lfloor p/2\rfloor$. At fixed $p$, orders $1,2$ exhaust raw minima whenever both exist, since width one admits only $\pm1$. All orders tie for the capped minimum at $p=2,3,5$.

**Small rational multipliers.** Suppose $u/v\bmod p\in H_t$, with $p\nmid uv$ and $|u|\ne |v|$. Then $R/p\ge1/(|u|+|v|)$. In fact, take the centered representatives $x_j$ on the cycle of $u/v$ starting at any nonzero element of a minimizing coset. If $(|u|+|v|)R<p$, every congruence $vx_{j+1}\equiv ux_j$ is an integer equality. Iteration around the cycle contradicts $|u|\ne|v|$. One can minimize the height over signed representations and reciprocals. A signed integer of magnitude $a\ge2$ gives $\Delta\ge2\sin(\pi/(a+1))$; this uniform integer bound is attained at modulus $a+1$ in the published example. A ratio of height at most six forces $\eta=1$. Merely adjoining $-1$ makes no improvement. Small height with $|u|=|v|$ supplies no such argument.

**Fixed order, sharp exponent.** Set $r=\varphi(t)$, including $r=1$ at $t=1$. Let $L_t$ be the maximum coefficient $\ell^1$-norm of $X^j\bmod\Phi_t(X)$, $0\le j<t$, in the power basis of degree $<r$. With $B=\lfloor(p-1)^{1/r}\rfloor$,
$$
 \max_{1\le s\le r} s^{-1/2}p^{-1/s}
 \ \le\ R(p,t)/p\ \le\ L_t/B . \tag{4}
$$
In particular $\eta(\mathbb F_p,H_t)\asymp_t p^{-1/\varphi(t)}$ as $p\to\infty$, $p\equiv1\bmod t$. The constants here depend on $t$.

1. Take a generator $g$, fix $a\ne0$, put $x_j\equiv ag^j\bmod p$ centered, and $f(X)=\sum_{j=0}^{t-1}x_jX^j$. Modulo $p$, $f(g^{-1})=at\ne0$. If $f$ vanished at any primitive complex $t$-th root, the monic integer polynomial $\Phi_t$ would divide $f$, contradicting that evaluation. The circulant matrix $(x_{i-j\bmod t})$ has the $f(\zeta)$ as eigenvalues by the Fourier basis, hence rank at least $r$ over $\mathbb Q$.
2. For each $s\le r$ take a nonsingular $s$-minor. Modulo $p$ the whole matrix has rank one, with entries $ag^i g^{-j}$. Subtract integer multiples of its first column from the other $s-1$ to make them zero modulo $p$ in the minor. The nonzero determinant is divisible by $p^{s-1}$. Hadamard bounds its absolute value by $(\sqrt{s}\max_j|x_j|)^s$. Minimize over $a$.
3. Place the $p$ points $(\{ag^i/p\})_{0\le i<r}$, $0\le a<p$, in $B^r<p$ equal boxes of the unit cube. Subtract two in one box. The resulting nonzero $a\bmod p$ has $\|ag^i/p\|\le1/B$ for $i<r$. Reduce $X^j$ modulo $\Phi_t$, evaluate at $g\bmod p$, and use the circle triangle inequality to get the bound $L_t/B$ for every $j$. Finally $4u\le2\sin(\pi u)\le2\pi u$ for $0\le u\le1/2$. Dirichlet's theorem on primes in progressions supplies arbitrarily large admissible primes for each fixed order.

The integer $R(p,t)$ is exactly the classical quantity $M_1(t,p)$ of Robinson (1993) and Powell (1997). Powell's publisher abstract credits Robinson's upper bounds and states matching lower bounds and refinements of the upper constants. Thus the identification includes the extremal problem itself. Powell's Theorem 3 gives the simultaneous upper estimate, quoted explicitly by Cipra–Cochrane–Pinner in their §5 proof of the Waring-number lower bound. In their equation (19) the explicit Powell upper bound is $R/p\le c_t p^{-1/r}$, with $c_t=\prod_{\ell\mid t,\ \ell\ {\rm odd\ prime}}\ell^{1/(2\ell-2)}\ll\sqrt{\log(2t)}$. This can be much stronger than the elementary upper constant in (4). Their Theorem 1 also gives the matching lower bound, since every residue is a sum of $O_t(p^{1/r})$ elements of $H_t\cup\{0\}$. Multiply such a representation by a minimizing $a$, targeting a centered residue of norm $\lfloor p/2\rfloor$, and sum centered norms. This gives $R\gg_t p^{1-1/r}$. Thus even the **two-sided** scale follows from prior work. Formula (4) gives self-contained constants. The bibliographic identification was checked against Powell's publisher-supplied abstract. The displayed upper constant was checked via Cipra–Cochrane–Pinner's explicit quotation of Theorem 3. [Robinson (1993)](https://doi.org/10.2307/2152964) · [Powell publisher metadata](https://api.crossref.org/works/10.1090/s0025-5718-97-00797-7) · [Powell (1997)](https://doi.org/10.1090/S0025-5718-97-00797-7) · [Cipra–Cochrane–Pinner, Theorem 1 and proof of Theorem 3](https://www.math.ksu.edu/~pinner/RevisedHeilbronn3.pdf) · [Banks–Shparlinski, §2, related least-residue second moments](https://arxiv.org/pdf/1310.5669)

**Exact small orders.** For $t=4$, write $p=a^2+b^2$, $a>b>0$; then $R=a$. For $t=3,6$, write $p=a^2+ab+b^2$, $a>b>0$; then $R=a+b$. Existence and uniqueness of the displayed pairs are the classical two-square and Eisenstein-prime representations (also used in the cited Waring paper, Theorem 2). In the first case $b/a$ squares to $-1\bmod p$, so $\{\pm a,\pm b\}$ realizes the upper bound. Any narrower coset gives $0<x^2+y^2<2p$ divisible by $p$, since $y/x$ has order four. Uniqueness up to signs and exchange contradicts the smaller width. In the second case $b/a$ is a nontrivial cube root, so $\{a,b,-a-b\}$ realizes the upper bound. Write $s=a+b$. A narrower triple has representatives $x,y,z$ bounded by $s-1$ with sum divisible by $p$. Since $p\ge3s^2/4>3(s-1)$ for $s\ge3$, their sum is zero as integers. Up to simultaneous sign, its two same-sign entries $u,v>0$ have $u+v\le s-1$; their ratio has order three. Hence $p\mid u^2+uv+v^2\le(s-1)^2<2p$. The representation of $p$ forces $u+v=s$. Adjoining negatives deals with order six. [Cipra–Cochrane–Pinner](https://www.math.ksu.edu/~pinner/RevisedHeilbronn3.pdf)

**Large orders.** Let $B_H=\max_{a\ne0}|t^{-1}\sum_h e(ah/p)|$. The mean square chord on any coset is $2-2\Re(t^{-1}\sum_he(ah/p))$, so $\Delta\ge\sqrt{2(1-B_H)}$. Parseval gives $\sum_{a\ne0}|\sum_he(ah/p)|^2=t(p-t)$. Each maximum repeats on $t$ scalars, so $B_H\le\sqrt{p-t}/t$. In particular $t^2\ge4(p-t)$ is an explicit sufficient condition for $\eta=1$. Counting alone also suffices when the signed orbit size is at least $p/3$.

For each fixed $\delta>0$, BGK gives $B_H\ll_\delta p^{-\epsilon(\delta)}$ for $t\ge p^\delta$. Thus $\eta=1$ for sufficiently large $p$ depending on $\delta$; including the finitely many exceptions gives a positive lower bound depending on $\delta$. In fact $\Delta\to2$ uniformly in this range. For any interval $J$, Fourier inversion gives the coset proportion in $J$ as $|J|/p+O(B_H\log(2p))$: the normalized interval transform at $a\ne0$ has modulus at most $1/(2|a|_p)$ by the geometric sum and the sine bound. An interval around $p/2$ of any fixed positive relative length therefore meets every coset eventually. Bourgain's smaller threshold $t>p^{C/\log\log p}$ also gives $B_H=o(1)$ and hence eventual cap one. These are sufficient conditions. Fixed $t\ge3$ never gives a uniform positive gap; generator size and order convey different information. For example $t=\operatorname{ord}_p(2)\ge\log_2(p+1)$ since $p\mid2^t-1$, but the dyadic proof does not use cancellation. [BGK (2006)](https://doi.org/10.1112/S0024610706022721) · [Bourgain–Glibichuk, Theorem 1 quoting Bourgain's smaller threshold](https://www.math.ias.edu/files/avi/Bourgain_Glibichuk.pdf) · [Bourgain–Konyagin–Shparlinski, elements of small height in individual cosets](https://arxiv.org/abs/1103.0567)

## 3. What (1) gives on fields and irreducible modules

Let $D_N(h)=\min(h,\log N-h)$. For *any* irreducible action on an elementary abelian group of size $N$, every additive subgroup is an $\mathbb F_p$-subspace and the only invariant ones are $0,G$. Equation (2) gives the **identity** $2b_S=D_N(H(Y))$. In particular on $\mathbb F_p$ this holds for every $H_t$, even the identity. Thus
$$
 D_p(H(Y))\le2C Q_H\log(2+Q_H/\eta),\qquad
 Q_H\gg \frac{D_p(H(Y))}{\log(2+D_p(H(Y))/\eta)}. \tag{5}
$$
For the inversion, if $Q_H\ge D_p$ the inequality follows after adjusting an absolute constant. Otherwise replace $Q_H$ inside the increasing logarithm by $D_p$.

For $HA=A$, let $D=\log\min(n,p/n)$. Apply (5) with $Q_H=k\le2\log K$ to get
$$
 \log K\gg D/\log(2+D/\eta),\qquad
 |A+A|\ge n\exp\{cD/\log(2+D/\eta)\}. \tag{6}
$$
The same inverse lower bound applies directly to $d[U_A;U_A]$. Equivalently $D\ll y\log(2+y/\eta)$. At absolute gap the denominator in (6) is $\log(2+D)$, which can be substantially smaller than $\log(2+\log p)$. These forms also cover $K=1$ and $n=p$. Replacing this denominator indiscriminately by an unshifted iterated logarithm can give the wrong sign for small sets. No optimality in $D$ is known here for all absolute-gap actions. A union of many $H$-cosets can have large product set; the estimate does not require control of that product set.

**Obstruction even with exact nontrivial symmetry.** Fix $t$ and let $p\equiv1\bmod t$ tend to infinity. Put $L=\lfloor p^{1/(2t)}/4\rfloor$ and
$$
 A=\left\{\sum_{h\in H_t}j_hh: |j_h|\le L\right\}.
$$
Multiplication by $H_t$ permutes the coordinates. For sufficiently large $p$, $2L+1\le n\le(2L+1)^t\le\sqrt p$, using the single coordinate $1$ for the lower bound. Each coordinate interval $[-2L,2L]$ is covered by two translates of $[-L,L]$. Taking images gives $|A+A|\le2^t n$ even with collisions. Thus $D\gg_t\log p$ at bounded $Q=k$. In fact $k$ stays bounded below by a positive absolute constant for sufficiently large $p$ at fixed $t$: otherwise GMT Proposition 1.3 would put $Y$ within $12k$ of an endpoint, contradicting (2). By (4), $\log(1/\eta)\asymp_t\log p$. This witnesses the order of the gap loss at fixed order, even for unions with exact $H_t$-symmetry. The test set is generally much larger than $H_t$.

**Scalar action in higher dimensions.** On $\mathbb F_p^d$, $H_t\le\mathbb F_p^\times$ preserves *every* subspace. The gap is exactly (3), since $\ell(hz)=h\ell(z)$ and every nonzero pairing occurs. Equation (2) gives approximation to a subspace. For $d>1$, a law uniform on a proper nonzero subspace has $Q=0$ at intermediate entropy, so an endpoint dichotomy is impossible.

More generally let $H\le\mathbb F_q^\times$ act on $\mathbb F_q^d$, and let $E=\mathbb F_p[H]$, a finite subring of a field and hence a field. An invariant additive subgroup is closed under sums and compositions of scalar operators, so precisely the $E$-linear subspaces are witnesses. In dimension one over $\mathbb F_q$, the action is irreducible exactly when $E=\mathbb F_q$. The gap has the dimension-independent **trace formula**
$$
 \Delta=\min_{\lambda\in E^*,\ \lambda(1)\ne0}
       \max_{h\in H}|1-e(\lambda(h)/p)|,\qquad E^*=\mathrm{Hom}_{\mathbb F_p}(E,\mathbb F_p).
 \tag{7}
$$
Indeed a nonzero pairing restricts the additive functional on $Ez$ to $u\mapsto\ell(uz)$; conversely extend any such functional from one $E$-line. Equivalently $\lambda(u)=\mathrm{Tr}_{E/\mathbb F_p}(bu)$ by nondegeneracy of trace. Formula (7) reduces to (3) only in the prime-scalar case. The integer ratio bound applies when that ratio is present as a prime-field scalar. Full field scalars give $\eta=1$: in odd characteristic they contain $2$, and in characteristic two every nontrivial phase is $-1$. Extension-field exponential sum estimates require their own subfield hypotheses. For example, the trace pairing can kill an entire proper subfield, so cancellation for all nonzero ambient characters cannot be assumed. [Bourgain–Glibichuk, extension-field hypotheses](https://www.math.ias.edu/files/avi/Bourgain_Glibichuk.pdf)

**Linear groups.** If $S$ is transitive on nonzero vectors, any nonzero linear functional on the orbit attains all nonzero residues. Hence $\Delta=2\sin(\pi\lfloor p/2\rfloor/p)$, $\eta=1$, independently of dimension. $\mathrm{SL}_d$ is transitive for $d\ge2$: complete a vector to a basis and adjust another column to prescribe the determinant. A Singer cycle is multiplication by $\mathbb F_{p^d}^\times$ on the additive field; adjoining Frobenius preserves transitivity. Frobenius *alone* fixes the prime field, is reducible in extension degree $>1$, and has exact raw gap $2\sin(\pi/p)$ by evaluating at $1$ with $\ell(1)=1$. For $\mathrm{SL}_1$ the action is trivial. Transitive-invariant nonempty sets are $\{0\},G\setminus\{0\},G$; invariant laws have an arbitrary atom at zero and constant mass per nonzero vector. For $N>2$ the sum of the nonzero set with itself is $G$, since for each target one can avoid two forbidden summands. At $N=2$ this sum is $\{0\}$.

Irreducibility alone implies no absolute gap, even for nonabelian groups in dimension two. Over odd $\mathbb F_p$ take signed coordinate permutations. Sign-flipping a nonzero coordinate and subtracting isolates that coordinate in any invariant subspace, and permutations then generate the whole space. The orbit of $e_1$ has first coordinate $0,\pm1$; the universal minimum nonzero chord matches this upper bound. Symmetric boxes of side comparable to $\sqrt p$ are invariant under this group, with bounded doubling in fixed dimension and endpoint distance growing with $\log p$.

## 4. Removing the logarithm for transitive actions and additive bases of slopes

**Transitive action, arbitrary law.** If $S$ acts transitively on $G\setminus\{0\}$, then $b_S(Y)\asymp Q$ with absolute constants. In fact a nontrivial finite abelian group with this transitivity has prime exponent (all nonzero elements have the same order), hence is elementary abelian. The collision calculation below also works directly without this observation.

1. Start with $X=U_A$, $|G|=N$, $|A|=n$, and two independent differences $D,D'$ of iid copies. Each vanishes with probability $1/n$. Conditional on a nonzero $D'$, the vector $cD'$ for uniform $c\in S$ is uniform on the nonzero orbit. Thus the mean collision probability of $X_1-cX_2$, with $c$ held fixed within each collision experiment, is exactly
$$
 P=n^{-2}+(1-1/n)^2/(N-1).
$$
By Shannon entropy dominating collision entropy and Jensen for $-\log$,
$$
 Q_S(U_A)\ge\log n-\log(1+(n-1)^2/(N-1))\ge D_N(\log n)-\log2. \tag{8}
$$
For the last step, $(n-1)^2/(N-1)\le n^2/N$ and $1+n^2/N\le2\max(1,n^2/N)$. The upper bound $Q_S(U_A)\le D_N(\log n)$ follows from the joint input entropy and the ambient entropy. The rational lower bound before taking logarithms, $x/[1+(x-1)^2/(N-1)]$ at $x=n$, is unchanged by $x\mapsto N/x$ by expansion. At $u=\min(n,N/n)\le\sqrt N$ its denominator is at most $1+(u-1)/(u+1)$ (the endpoint $u=1$ is immediate). Thus $Q_S(U_A)\ge\log((1+u)/2)\ge\frac12\log u$ by AM–GM, including near saturation. Equation (8) also verifies the leading coefficient for sets to within an additive $\log2$.
2. For arbitrary $Y$, GMT Proposition 1.2(i) supplies a set $A$ with $e=d[Y;U_A]\le6k+\log2$ and $\log K_-(A)\le12k+2\log2$. The entropy triangle gives $|H(Y)-\log n|\le2e$; $D_N$ is 1-Lipschitz. Two more triangles give $q=Q_S(U_A)\le Q+2e$. Consequently
$$
 D_N(H(Y))\le Q+4e+\log2\le49Q+5\log2 .
$$
3. To remove the additive constant use $q_0=\min(\epsilon_0/2,\log(2)/100)>0$ from the orbit paper, where $\epsilon_0$ is the absolute GMT small-distance threshold. If $Q\le q_0$, GMT gives $V$ within $12k\le24Q$. Each $cV$ has the same size and distance at most $50Q<\log2$ from $U_V$ (triangle through $Y,cY$). That distance is $\log[V:V\cap cV]$, forcing invariance. Thus $D_N\le48Q$. For $Q>q_0$ absorb the additive constant in step 2. Conversely $Q\le2b_S=D_N$ by §1. This proves the result, including $Q=0$. [GMT, Propositions 1.2–1.3](https://arxiv.org/pdf/2306.13403) · [Murphy–Petridis, related projection second moments](https://arxiv.org/abs/1601.03981)

In particular (8) is valid for *all* sets, including intervals and translated sets, and the linear theorem holds for all laws under the full one-dimensional field-scalar action. Full prime-field scalars on $\mathbb F_p^d$ for $d>1$ have many orbits. The general linear orbit-gap question from the published paper remains open in that case by these arguments.

**Prime-field additive basis variant.** If every nonzero scalar is a sum of at most $s$ elements of $H$, then $D_p(H(Y))\ll s Q_H(Y)$ for every law, with an absolute implied constant. Here and below this notation means $D_p$ applied to the Shannon entropy, not the subgroup. In particular $t\ge p^\delta$ gives a bound linear in $Q_H$ with constant depending on $\delta$.

To prove it write $g(u)=H(X-uY)-H(Y)$, with $X,Y,B$ iid, and $g(0)=0$. For possibly dependent $U,V$ and independent noise $T$,
$$
 H(U+V)\le H(U-T)+H(T+V)-H(T).
$$
Indeed the pair determines its sum and has joint conditional entropy $H(T)$ given $U,V$; conditioning just on the sum can only increase this. Put $U=X-uY,V=-vY,T=uB$ for $u\ne0$. The entropy gain on adding $-uB$ to $X-uY$ is at most its gain on adding to $-uY$, by data processing under the independent noise $X$. This latter gain is $d[Y;-Y]\le3k$. For $v\ne0$ the other output $uB-vY$ has entropy at most $H(Y)+g(u)+g(v)$ by the distance triangle through $Y$; for $v=0$ its entropy is exactly $H(Y)$. Hence
$$
 g(u+v)\le 2g(u)+g(v)+3k .
$$
Add one $u\in H$ at a time, allowing zero partial sums. Since $g(u),k\le2Q_H$, all slopes have $g\le10sQ_H$. Apply the transitive theorem with the full scalar group.

For $t\ge p^\delta$ and sufficiently large $p$, BGK gives $B_H\le p^{-\epsilon}$ after reducing the exponent. The $s$-fold sum of iid uniform elements of $H$ assigns each residue probability $p^{-1}(1+E)$ with $|E|\le(p-1)B_H^s<1$ for $s>1/\epsilon$, by Fourier inversion. For the finitely many smaller $p$, $1\in H$ supplies a bounded length depending on $\delta$. Thus the additive-basis hypothesis holds. This sharpening can be very expensive as $\delta\downarrow0$. The corresponding set consequence has an elementary prior route: by (8) some slope has $|A-cA|\ge \min(n^2,p)/2$, while $HA=A$ places $A-cA$ in $A-jA$ for $j\le s$. Plünnecke–Ruzsa bounds this by $K^{1+s}n$. Thus a polynomial gain for unions at fixed $\delta$ was already available. [BGK](https://doi.org/10.1112/S0024610706022721) · [Glibichuk–Konyagin, additive bases](https://arxiv.org/pdf/math/0702729) · [Petridis, Plünnecke's inequality](https://arxiv.org/abs/1101.2532)


## 5. Ideals in cyclic rings

Every additive subgroup of $R_m=\mathbb Z/m\mathbb Z$ is $dR_m$ for a unique divisor $d\mid m$; lift it to a subgroup of $\mathbb Z$ containing $m\mathbb Z$. Every ideal in this list is fixed by every unit. Thus $b_S=b$ even for a non-invariant law. With $Z_d=Y\bmod d$, (1)–(2) give the exact optimization problem and its bound
$$
 \min_{d\mid m}\{2H(Z_d)+\log(m/d)-H(Y)\}
 \ \le\ 2C Q_S\log(2+Q_S/\eta_m). \tag{9}
$$
At a minimizing divisor the quotient entropy and within-coset deficit are both controlled. For a prime power $d=p^j,\ 0\le j\le r$. Taking $Y$ uniform on *any translate* of an ideal gives $Q=0$; arbitrary-law conclusions asserting support near the origin would already fail in this case.

**Exact gap including imprimitive characters.** Write $S_e$ for the image in $(\mathbb Z/e)^\times$. Then
$$
 \Delta_m=2\sin\!\left(\pi\min_{1<e\mid m}\
       \min_{u\in(\mathbb Z/e)^\times}\max_{c\in S_e}|uc|_e/e\right). \tag{10}
$$
Every nonzero phase $az/m\bmod1$ reduces to a primitive numerator at some denominator $e\mid m$, and conversely one can take $z=1$ and $a=(m/e)u$. This proves both directions. For an odd prime $p$, even a subgroup of size $p$ modulo $p^2$ can have gap $2\sin(\pi/p)$: take $S=1+p\mathbb Z\bmod p^2$. At denominator $p$ its action is trivial, whereas at denominator $p^2$ a primitive orbit consists of a complete residue class modulo $p$, with points spaced by $p$. For odd $p$ at least one has centered norm at least $(p^2-p)/2\ge p$; at $p=2$ the corresponding raw gap is instead $\sqrt2$. This is why a large cardinality upstairs alone is insufficient.

For full units, reduction to units at every divisor is onto (lift prime power by prime power, then use CRT). For odd $e$ choose $(e-1)/2$; for $4\mid e$ choose $e/2-1$; for $e=2\bmod4,\ e\ge6$ choose $e/2-2$; at 2 choose 1. All are units of norm at least $e/6$. Thus $\eta_m=1$, and $m=6$ attains raw gap 1. For an integer unit $a\ge2$ use §2's no-wrap proof at each phase denominator, with the congruence now modulo $e$; this gives $\Delta_m\ge2\sin(\pi/(a+1))$. On odd $m$, $2\cdot A=A$ or $2Y\stackrel d=Y$ therefore gives the uniform budget $F=O(k\log(2+k))$, with $k\le2\log K$ for sets. For even $m=2^u m_o$, exact doubling invariance forces the support into $2^u R_m$ by iteration. Work in this odd-order ideal; its subgroups are ideals of $R_m$ and all relevant distances agree. An arbitrary non-invariant law at even $m$ cannot use doubling as an automorphism.

For arbitrary $m$ the published cyclic CRT choice $g\equiv2\bmod m_o,\ g\equiv3\bmod 2^u$ has $\Delta_m\ge2\sin(\pi/12)$. To see this, write the phases $w_j=u_j+v_j$ with $u_{j+1}=2u_j,\ v_{j+1}=3v_j$ on the circle. Then $u_j=3w_j-w_{j+1}$, $v_j=w_{j+1}-2w_j$. At least one component is nonzero initially and attains norm at least $1/3$ or $1/4$ respectively, by integer escape. If all $\|w_j\|<1/12$, both alternatives are impossible. Take any group containing this multiplier. Formula (9) gives the absolute budget $F=C'Q\log(2+Q)$, uniformly over factorizations. For invariant $A$ the same ideal has $ne^{-2F}\le |I|\le ne^{2F}$, a slice of at least $ne^{-2F}$, and at most $Ke^{2F}$ occupied cosets by §1. An exactly invariant set does not generally occupy one coset at small positive cost.

For *full-unit-invariant sets* at arbitrary $m$ one can also center the rich slice. Let $s\le Ke^{2F}$ be the number of occupied cosets of $I$, and let $l$ be the additive order of $x+I$ in $R_m/I$. All $\varphi(l)$ primitive multiples of this element are occupied, since units modulo $m$ map onto units modulo $l$. Thus $\varphi(l)\le s$. The elementary inequality $l\le2\varphi(l)^2$ follows on multiplying $\varphi(q^a)^2/q^a=q^{a-2}(q-1)^2$ over prime powers: every factor is at least one except for $q^a=2$, where it is $1/2$. The ideal $I'=I+\langle x\rangle$ contains $E$, has $|I'|=l|I|\le2s^2ne^{2F}$, and $|A\cap I'|\ge ne^{-2F}$. The use of all units in this centering step is essential to the stated orbit count.

For arbitrary $S$, the identity action also gives $O(k\log(2+mk))$ and either bound can be used. The identity price at bounded $k$ is necessary already on the prime cyclic interval of length $\lfloor\sqrt p\rfloor$: $k\le\log2$, while its endpoint distance is asymptotic to $\frac14\log p$. The original audit traces the identity bound independently to Raghavan and GMT. [Published Corollaries 1–2 and §4](../../PAPER.md) · [Prior audit, §2](../../PRIOR_WORK.md)

### A linear bound on prime powers from the unit orbits

For $G=R_{p^r}$, full units $S$, and **every** probability law,
$$
 \tfrac12 Q\le \min_{0\le j\le r} d[Y;U_{p^jR_{p^r}}]\le C_1Q. \tag{11}
$$
The constants are absolute in both $p$ and $r$. The proof uses the nested ideals and averaging over all units. A quantitative variant for other cyclic rings and restricted units follows below.

1. Let $X=U_A,\ n=|A|,\ q=Q_S(X)$, and write $w(x)=\Pr(X_1-X_2=x)$. Then $w(x)\le1/n$. For each $S$-orbit $O$ put $\beta_O=\sum_{x\in O}w(x)$. A uniform unit sends a fixed element uniformly over its orbit, so the mean collision probability of $X_1-cX_2$ is
$$
 P=\sum_O\beta_O^2/|O|,\qquad P\ge e^{-q}/n . \tag{12}
$$
The inequality follows from $q+\log n\ge-\log P$, with the direction as displayed. This is an average of *conditional* collision probabilities. Averaging the output laws before taking entropy would change the parameter.
2. Elements of additive order $d=p^i>1$ form one orbit of size $\varphi(d)\ge d/2$. Indeed they are the primitive elements of the unique subgroup of size $d$, and every unit mod $d$ lifts. Include $d=1$ for zero. Let $I$ be the subgroup of the largest order $p^i\le4ne^q$ available. Every outside orbit then has size $>2ne^q$. Its contribution to (12), summed outside, is at most $e^{-q}/(2n)$, since $\sum\beta_O^2\le1$. Inside, $\beta_O/|O|\le1/n$. Therefore $w(I)\ge e^{-q}/2$.
3. The probability $w(I)$ is the sum of squares of the coset masses of $A$; a largest mass is at least that sum. Thus a coset slice $E$ has $|E|\ge ne^{-q}/2$, $|I|\le4ne^q$, and at most $2K_-(A)e^q$ cosets meet $A$ by the disjoint translates of $-E$. Formula (2) gives
$$
 d[X;U_I]\le\log K_-(A)+\tfrac32 q+\log4 .
$$
The support-doubling term here is needed in this proof to control the quotient tail.
4. Use the GMT approximating $A$ in §4, for which $e\le6k+\log2,\ \log K_-(A)\le12k+2\log2,\ q\le Q+2e$. One final triangle gives $b(Y)\le\tfrac32Q+36k+8\log2\le 73.5Q+8\log2$. Below $q_0$, the small-distance argument from §4 gives $b(Y)\le24Q$; above $q_0$ absorb the constant. The reverse inequality follows from $Q\le2b$. This proves (11). The real-number constants in intermediate bounds do not specify a numerical value for $C_1$.

For an exactly full-unit-invariant *set* there is a simpler centered statement on $p^r$. Take its largest occupied additive order $d$. The entire set is inside the ideal of size $d$ and contains its whole primitive orbit, of size $\varphi(d)\ge d/2$ (with the singleton case immediate). This gives density at least $1/2$ without any doubling input. The arbitrary-law estimate (11), including laws without symmetry, is the stronger application.

**How much of the proof works on general moduli.** Let $J=[R_m^\times:S]$, $\rho=m/\varphi(m)$, and $W$ the maximum size of a family of pairwise incomparable divisors of $m$ under divisibility. In addition to (9), one has
$$
 b(Y)\ll Q+\log(2J\rho)+\log W. \tag{13}
$$
For a uniform $A$, every orbit on elements of order $d$ has size at least $\varphi(d)/J\ge d/(J\rho)$ by reduction and the prime-factor product for $\varphi$. In (12) discard orders $d>2J\rho n e^q$ at cost $\le e^{-q}/(2n)$. As above at least $e^{-q}/2$ of $w$ lies in the union of the surviving ideals. Their maximal members are at most $W$ in number, so one such $I$ has $w(I)\ge e^{-q}/(2W)$, $|I|\le2J\rho ne^q$. Consequently the coset count is at most $2WK_-e^q$ and (2) bounds the distance by $\log(2WK_-)+\frac32q+\frac12\log(2J\rho)$. Apply GMT as before. This derivation explains exactly where a cost for the divisor lattice enters. For full units on a prime power $W=1,\rho\le2$; for a subgroup of bounded index the proof yields linearity with a constant depending only on that index, using the same small-$Q$ estimate. Equation (13) can be combined with (9) by taking the better bound. A uniform linear estimate on *all* moduli is not established here.

**Tripling on cyclic 2-groups.** For $r\ge3$, the order of $3\bmod 2^r$ is $2^{r-2}$, so its cyclic group has index two in the units. Indeed $v_2(3^2-1)=3$, and each subsequent squaring adds one to this valuation because $3^{2^j}+1\equiv2\bmod8$ for $j\ge1$. The order is a power of two and this computation identifies the first power reaching $1\bmod 2^r$. At $r=1,2$ the index is one. Thus (13) and the small-$Q$ argument give $b(Y)\asymp Q_{\langle3\rangle}(Y)$ with an absolute constant. In particular $b(Y)\asymp k$ for tripling-invariant laws on **cyclic** 2-groups, sharpening the quasilinear corollary there.

**A matrix extension of (11).** More generally suppose $0=V_0<\cdots<V_l=G$ is an $S$-invariant chain and every orbit in $V_i\setminus V_{i-1}$ has size $\ge |V_i|/B$ for $i\ge1$, $B\ge1$. Use the largest $V_i$ of size $\le2Bne^q$ in step 2 (the zero subgroup has size one). The identical tail bound, slice estimate and cover proof give $b_S(Y)\ll Q+\log(2B)$, hence $b_S(Y)\asymp_B Q$ by the small-distance invariance proof. In particular on $G=(\mathbb Z/p^r)^d$ with $S=\mathrm{GL}_d(\mathbb Z/p^r)$ the constant is absolute. The chain is $p^rG,\ldots,pG,G$. At each level $p^jG$ the shell consists of $p^j$ times vectors with a unit coordinate; permuting, scaling and subtracting multiples of coordinates sends any primitive vector to $e_1$ by invertible operations. The shell is one orbit of relative size $1-p^{-d}\ge1/2$. These are also the only invariant subgroups: a subgroup meeting its outermost occupied shell contains the entire shell, including the multiples $p^je_i$ that generate that level. Thus the comparison controls distance to one of the specified $p^jG$, uniformly in all three parameters. This argument applies to full unit or matrix averages; it supplies no comparable orbit-size assumption for an arbitrary irreducible group.

## 6. Small product set without an action

Let $A\subseteq\mathbb F_p^\times$, $M=|AA|/n$. The average $Q_A=n^{-1}\sum_{a\in A}d[U_A;aU_A]$ exists, but (1) needs the uniform measure of an automorphism **group**. Even $M=1$ does not imply $Q_A=O(1)$. Take growing odd $t$, primes $p\equiv1\bmod t$ with $p>3^t$, and $A=H_t$. The maximal-doubling theorem of Cochrane–Cochrane–Spencer gives $t(t+1)/2$ distinct unordered sums. Hence nonzero ordered differences have unique representations (equality of two such differences gives equality of unordered sums), and $Q_A=k=(1-1/t)\log t$. The group average includes the full *additive* self-distance even when multiplicative doubling is exactly one. [Cochrane–Cochrane–Spencer, Theorem 2(ii)](https://www.math.ksu.edu/~cvs/cochrane_cochrane_spencer-doubling.pdf)

For an example with trivial exact stabilizer, choose $p>2^{3n}$ prime, $A=\{2^i:0\le i<n\}$, $n\ge2$. Then $|AA|=2n-1$. The order of 2 exceeds $3n$; the exponent interval has a unique start preceded by a missing exponent, so its stabilizer in $\langle2\rangle$ is trivial. Any stabilizer of $A$ belongs to $A$ since $1\in A$. For $c=2^j\in A$, the differences $2^i-2^{j+l}$ do not wrap into collisions mod $p$. A nonzero signed difference uniquely determines both exponents from its sign, 2-adic valuation and odd part. Only the zero bin has multiplicity $z=n-j$. Thus $g(c)=\log n-(z/n^2)\log z\ge(1-1/n)\log n$, simultaneously for every $c\in A$. High multiplicative energy alone likewise cannot bound $Q_A$, since Cauchy–Schwarz gives $E^\times(A)\ge n^3/M$.

There is a legitimate partial bridge. For $r\in A/A$, $B_r=A\cap rA$ nonempty, support Ruzsa triangle through $-B_r$ gives
$$
 |A-rA|\le |A+B_r||rA+B_r|/|B_r|\le K^2n^2/|B_r|.
$$
It follows by the same representation injection as in §1, with the two outer sets different. Hence $g(r)\le2\log K+\log(n/|B_r|)$. The multiplicative triangle gives $|A/A|\le M^2n$. Since $\sum_r|B_r|=n^2$, ratios with $|B_r|<n/(2M^2)$ account for at most half the ordered pairs. If one *independently knows* that every element of an actual subgroup $H$ has overlap at least $\tau n$, one gets $Q_H\le2\log K+\log(1/\tau)$ and can apply (5). The pair-weighted statement alone enforces neither closure nor a uniform gap. Plünnecke controls bounded products, and BSG can extract a subset with small product doubling from high energy, but neither operation makes an entire nontrivial stabilizer compulsory, as the progression shows.

One can also bound $Q_A$ **using classical sum–product as input**. Every $g(a)\le D=\log\min(n,p/n)$ since output entropy is at most both $2\log n$ and $\log p$. If $n<p^{5/8}$, Roche-Newton–Rudnev–Shkredov give $\max(K,M)\gg n^{1/5}$. If $p^{5/8}\le n\le p^{2/3}$, Garaev gives $\max(K,M)\gg n/\sqrt p\ge n^{1/5}$; if $n\ge p^{2/3}$ he gives $\max(K,M)\gg\sqrt{p/n}$. Thus at *all sizes* $Q_A\le D\ll\log(2KM)$. In fact this bounds the **maximum over all scalars**. Reversing this deduction to claim a new proof of sum–product would use the desired conclusion as input. In particular (6) has no unconditional substitute $Q_H\leftarrow\log M$. [Roche-Newton–Rudnev–Shkredov](https://arxiv.org/abs/1408.0542) · [Garaev](https://arxiv.org/abs/0706.0702)


## 7. Prior-art comparison and publication assessment

The comparison depends on which of $A,H,Y$ appear in the input. A theorem about $H+H$ addresses a single orbit. A theorem about $\max(|A+A|,|AA|)$ allows the product set to account for all the growth. A bound on $Q_H(Y)$ concerns the mean **conditional** Shannon entropy $H(Y_1-hY_2\mid h)-H(Y)$, with $h$ independent and uniform on $H$.

| Prior work | Verified comparison |
|---|---|
| Bourgain–Katz–Tao; Bourgain–Konyagin; Bourgain–Glibichuk–Konyagin | BKT gives a fixed-power gain for the maximum of sumset and product set in the window $p^\delta<n<p^{1-\delta}$. Bourgain–Konyagin treat small sets in the 2003 announcement; BGK is the 2006 three-author work. Subgroup exponential-sum cancellation gives §2 and the additive basis in §4. These comparisons award no new cancellation estimate to (1). [BKT](https://arxiv.org/abs/math/0301343) · [BK (2003)](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/S1631-073X%2803%2900281-4/) · [BGK (2006)](https://doi.org/10.1112/S0024610706022721) |
| Heath-Brown–Konyagin | Their Stepanov argument for $t\le p^{2/3}$ gives additive energy $E^+(H)\ll t^{5/2}$. Since the difference collision probability is $E^+(H)/t^4$, already $k(U_H)\ge\frac12\log t-O(1)$. Cauchy–Schwarz gives $\vert H+H\vert \gg t^{3/2}$ because sum and difference representation counts have equal second moments. Both beat the rate inferred from (6) at unbounded $t$ in this range. Their Heilbronn sum uses modulus $p^2$ and a particular phase, a different statistic from the minimum over all characters in (10). [HBK, Lemma 3, §§3–4](https://doi.org/10.1093/qjmath/51.2.221) |
| Schoen–Shkredov; Shkredov–Vyugin; Shkredov | For $p^\epsilon\le t\le p^{2/3-\epsilon}$, Schoen–Shkredov give $\vert H\pm H\vert \ge t^{3/2+\delta(\epsilon)}$ for sufficiently large $p$. Shkredov–Vyugin give $\gg t^{5/3}/\sqrt{\log t}$ for $2\le t\ll\sqrt p$. In particular this still beats (6) for a subgroup of growing logarithmic size. Shkredov's asymmetric sum–product work also treats invariant unions, with explicit size/energy hypotheses; it is unsafe to label all union-of-cosets expansion new. [Schoen–Shkredov](https://academic.oup.com/qjmath/article-abstract/63/3/713/1570963) · [Shkredov–Vyugin](https://arxiv.org/pdf/1102.1172) · [Shkredov, Theorems 12, 18 and Corollary 20](https://arxiv.org/pdf/1705.09703) |
| Cochrane–Cochrane–Spencer | Their Theorem 2(ii) gives *maximal* doubling for $3^t<p$. In this range $\vert H+H\vert =t(t+1)/2$ for odd $t$ and $t^2/2+1$ for even $t$. Theorem 2(i) gives $H+H\supseteq\mathbb F_p^\times$ when $t>p^{3/4}$. Neither small subgroups nor near-saturation furnish a new record from (6). [Original paper, Theorem 2](https://www.math.ksu.edu/~cvs/cochrane_cochrane_spencer-doubling.pdf) |
| Rudnev; Roche-Newton–Rudnev–Shkredov; Stevens–de Zeeuw; subsequent bounds | Rudnev's point–plane incidence theorem has characteristic/collinearity restrictions. RRS obtain a $6/5$ sum–product exponent at $n<p^{5/8}$. Stevens–de Zeeuw give point–line bounds, used with higher energies by Shakan–Shkredov in breaking $6/5$. Mohammadi–Stevens obtain $5/4$, up to log factors, for $n\ll\sqrt p$. These are polynomial benchmarks, including small sets. For a union of $l$ nonzero cosets, $AA$ has at most $l^2$ cosets and $M\le l$. Thus sufficiently *few* cosets also inherit polynomial additive growth (e.g. $l=o(n^{1/5})$ in the RRS window). With many cosets the maximum can be attained by $AA$. [Rudnev](https://arxiv.org/abs/1407.0426) · [RRS](https://arxiv.org/abs/1408.0542) · [Stevens–de Zeeuw](https://arxiv.org/abs/1609.06284) · [Shakan–Shkredov](https://arxiv.org/abs/1806.07091) · [Mohammadi–Stevens](https://arxiv.org/abs/2103.08252) |
| Petridis; Murphy–Petridis | Plünnecke controls iterated additive sums under additive small doubling. Projection second moments count coincidences averaged over slopes. These are precisely the elementary overlaps with §§4–6. The all-law transfer uses GMT in addition. [Petridis](https://arxiv.org/abs/1101.2532) · [Murphy–Petridis](https://arxiv.org/abs/1601.03981) |
| Green–Ruzsa; Sanders; Raghavan; Gowers–Green–Manners–Tao | Green–Ruzsa give a containing coset progression; Sanders' Bogolyubov–Ruzsa lemma gives progression structure in an iterated difference set and a bounded-exponent subgroup form. Raghavan v2 gives the sharper convex-progression cover. GGMT gives $b(Y)\ll m^3 k$ at exponent $m$. The local prior-work audit explains why Raghavan's intermediate bounds plus GMT already yield $O(k\log(2+mk))$. These supply structural comparisons and GMT supplies actual ingredients of (11). The exponent-dependent estimates alone do not give its absolute linear constant. [Green–Ruzsa](https://arxiv.org/abs/math/0505198) · [Sanders 2012](https://arxiv.org/abs/1011.0107) · [Raghavan v2](https://arxiv.org/html/2512.11217v2) · [GGMT](https://arxiv.org/abs/2404.02244) · [Prior audit](../../PRIOR_WORK.md) |
| Tao on rings; Bourgain on general moduli; $p$-adic work | Tao's structure alternatives start with simultaneous additive/multiplicative structure and address zero divisors and finite subrings or dilates. Bourgain's general-modulus Theorem 1 gives polynomial growth under nonconcentration of reductions at large divisors and an upper size bound. Salehi Golsefidy uses digit-scale Shannon entropy in $p$-adic sum–product; Shen's projection results include a discretized growth theorem for nonconcentrated unit sets. These address different hypotheses and outputs from (9) and (11), which allow full concentration on an ideal coset. [Tao (2009)](https://arxiv.org/pdf/0806.2497) · [Bourgain (2007)](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf) · [Salehi Golsefidy](https://mathweb.ucsd.edu/~asalehig/SG_SumProductPAdic.pdf) · [Shen](https://arxiv.org/abs/2607.12251) |
| Bourgain–Gamburd | Uniform spectral expansion for Cayley graphs of $\mathrm{SL}_2(\mathbb F_p)$ from specified generators concerns a random walk on the matrix group. Here a uniform group element acts on an additive vector space, and the output is an entropy dichotomy. The transitive proof needs only the orbit counts. [Bourgain–Gamburd (2008)](https://annals.math.princeton.edu/wp-content/uploads/annals-v167-n2-p07.pdf) |
| Entropic sum–product and dynamics | Gavalakis–Goh–Kontoyiannis study $H(X+X')$ and $H(XX')$, with min-entropy and positive-characteristic restrictions in their field bounds. Li's Shannon-entropic result treats real variables. Guruswami–Velingker study entropy increase over a fixed prime alphabet in polarization, and Lindenstrauss–Meiri–Peres study dynamical entropy of convolutions of invariant measures on the circle. Finite periodic orbit measures have zero dynamical entropy; the finite Shannon entropy in (5) can be large. A blanket claim that entropic sum–product or entropy under doubling symmetry is new would be incorrect. [Gavalakis–Goh–Kontoyiannis](https://arxiv.org/abs/2604.20233) · [Li](https://arxiv.org/html/2607.29042v1) · [Guruswami–Velingker](https://arxiv.org/abs/1411.6993) · [Lindenstrauss–Meiri–Peres](https://annals.math.princeton.edu/articles/12470) |

**Small dyadic symmetry, many cosets.** Equation (6) is informative precisely when the available description is $2\cdot A=A$, the dyadic subgroup need not have power size, and no useful product-doubling bound on $A$ is available. There is also a classical obstruction from rectification when $0\in A$: a Freiman 2-isomorphism $f$ into $\mathbb Z$ would give $f(2x)-f(0)=2(f(x)-f(0))$ from $x+x=2x+0$. Iteration around a nonzero cycle contradicts injectivity. Green–Ruzsa therefore preclude such sets in their sufficiently sparse rectifiable regime. Their sufficient density cutoff has logarithmic cost $O(K^2\log(2K))$. Equation (6) instead bounds the smaller of the two endpoint distances at cost $O(\log K\log(2+\log K))$. The small-size alternative matters when comparing these statements. The dyadic quasilinear budget is already a corollary of the local paper. [Green–Ruzsa, rectification](https://arxiv.org/abs/math/0403338) · [Published orbit Corollary 1](../../PAPER.md)

**Priority judgment.** The prime-field gap scale has direct classical antecedents. The subgroup sumset estimates, the endpoint specialization of (1), and the full-unit quasilinear cyclic corollary do not justify a new general sum–product theorem. The strongest candidate for a short follow-up is the all-law linear theorem for a chain of ideals in §5, with the transitive case and the additive-basis variant as comparisons. These are strict improvements of the *available upper formulas* and elementary consequences of existing tools once the orbit collision identity is used. I did not find the same linear ideal-distance statement in the checked original papers or targeted searches on random dilations, finite valuation rings, $p$-adic projection and entropy polarization. This establishes a mathematical strengthening of the local paper. First-publication priority remains unconfirmed. The proof of (11) requires no new incidence theorem.

## 8. Exhaustive prime-field computation

The enumeration uses the specified Python interpreter and the standard library. Each order is verified both by powers of a generator and by the roots of $X^t=1$. For every coset its maximum centered residue is computed in integers, and the minimum is checked independently by testing every scalar at the optimal radius and at radius one less. Ties are decided by integer/rational comparison; decimal chords are display values only.

| Order $t$ | Eligible primes $\le500$ | Minimum $R/p$ | Raw $\Delta$, rounded | Number with $\eta<1$ |
|---:|---:|---:|---:|---:|
| 1 | 95 | 1/499 | 0.012591 | 92 |
| 2 | 94 | 1/499 | 0.012591 | 92 |
| 3 | 45 | 23/487 | 0.295654 | 40 |
| 4 | 44 | 15/421 | 0.223399 | 40 |
| 5 | 22 | 59/311 | 1.122662 | 0 |
| 6 | 45 | 23/487 | 0.295654 | 40 |
| 7 | 15 | 105/449 | 1.340686 | 0 |
| 8 | 20 | 62/401 | 0.933713 | 4 |
| 9 | 14 | 128/487 | 1.470067 | 0 |
| 10 | 22 | 59/311 | 1.122662 | 0 |
| 11 | 9 | 129/397 | 1.705074 | 0 |
| 12 | 21 | 79/457 | 1.033544 | 0 |
| 16 | 11 | 126/433 | 1.584127 | 0 |
| 20 | 9 | 141/401 | 1.786614 | 0 |
| 24 | 9 | 64/193 | 1.726599 | 0 |
| 30 | 9 | 100/271 | 1.833014 | 0 |

The denominator identifies the unique raw minimizing prime in each row (a nonzero reduced fraction with prime denominator cannot recur at another prime). If that minimum exceeds $1/6$, *every* eligible prime ties for the capped minimum. Across 95 primes, 894 pairs and 218 orders, 586 pairs cap at one. The largest order below the cap in this scan is 8; no threshold of 9 follows for larger primes. A separate exact search finds the first below-cap primes for orders 5, 7 and 9 at 661, 4733 and 7741, with radii 104, 771 and 1228 respectively. For example at $p=421$, order four has generator $29$ and the minimizing coset is represented by $14$: $14\cdot29\equiv-15\bmod421$. At $p=487$ the order-three minimum has two different minimizing cosets, represented by 2 and 23. At $p=401$, order eight has a minimizing coset represented by 17.

- [All 894 pairs, exact radii, generators and all tied coset representatives](eta_all.csv). A listed representative denotes its entire coset of scalars. Capped minimizers include all cosets when $6R\ge p$.
- [All 218 orders, exact extrema and tied primes](eta_by_order.csv). [Minimizing subgroup orders at each prime](eta_by_prime.csv) also reports the versions restricted to $t\ge2$ and $t\ge3$ when nonempty.
- [Verifier](verify_sumprod.py) and successful run. To reproduce from this directory, run the command below. It overwrites the three generated CSV tables and the log.

~~~sh
python3 -u verify_sumprod.py > verification.log
~~~

Beyond the prime sweep, the checks cover every unit subgroup at moduli 2 through 60, exact rational collision identities and coset-cover inequalities for 3,580 uniform sets over prime powers, 330 further tests with restricted units and composite cutoffs, and 2,462 nonuniform and uniform integer-weight laws on prime fields of size at most seven. The 2,021 tests of invariant unions through prime 19 also check overlap, difference and product inequalities. The quadratic trace formula, small matrix orbits, signed and nonsymmetric cases, and the trivial-stabilizer example have separate checks. Integer inequalities include the rational and cyclotomic bounds, monotonicity, small-order formulas, and the $3^t<p$ sumset counts. Entropies use floating-point logarithms with absolute tolerance $10^{-11}$. Numerical checks stress the explicit inequalities; uniform asymptotics, existence, priority and constants hidden in cited theorems depend on the proofs and literature, not on finite enumeration.
