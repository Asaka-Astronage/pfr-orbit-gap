# Scalar invariance, trimming and a pivot estimate

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. The linear-regime use of the pivot requires the field-size term to be dominated. In the complementary regime the displayed bound retains that term.

The separate Claude proof review checked the main argument with the following qualifications. Proposition 1.3 of Gowers–Green–Manners–Tao states the constant 12. The constant 6 used in the argument comes from its section 5 proof. The small-doubling threshold is unspecified, so the implied constants here are ineffective. The comparison for the sumset estimate depends on the benchmark (including the remark after the HKL theorem).

## 1. A large subset with scalar symmetry and small cardinality doubling

Even a uniform cone can violate the proposed $|2A|/|A|\le e^{2k}$. Take a plane and one independent line over a large field. Their union has size $p^2+p-1$, its sumset is the whole rank-three space, and $k=O((\log p)/p)$. The output lies in the plane except with probability at most $2/p$, so its quotient entropy is $O((\log p)/p)$ and its conditional entropy is at most $2P$.

**Trimming lemma.** There is a cone $A=-A\ni0$ with $\Pr(X\in A)>.99$ and
$$
 |\log|A|-h|=O(1+k),\qquad \log(|2A|/|A|)=O(1+k). \tag{2}
$$
Write $\mu,\nu$ for the laws of $X,S=X-X'$. Put $U=-\log\mu(X)$, $U'=-\log\mu(X')$, $V=-\log\nu(S)$. Both $V-U'$ and $V-U$ are information densities with mean $k$, using $S$ conditional on either input. For an information density $J=\log(dQ/dR)$ sampled under $Q$, $\mathbb E J_-\le1/e$ by $-x\log x\le1/e$ on $[0,1]$. Hence $\mathbb E|V-U'|,\mathbb E|V-U|\le k+2/e$. By independence and Jensen,
$$
 \mathbb E|U-h|\le \mathbb E|U-U'|\le2k+4/e,\qquad
 \mathbb E|V-h|\le3k+6/e .
$$
Take $T=10^5(1+k)$. Let $E$ be the atoms of $\mu$ with surprisal within $T$ of $h$, and $D$ the output atoms with surprisal at most $h+T$. Both are invariant. Markov's inequality gives failure probability below $10^{-4}$ for each. In $E$ retain the points $a$ satisfying $\Pr(a-X'\in D)\ge7/8$, obtaining an invariant set $A_0$ of mass $>.99$ by Markov again. For $a,b\in A_0$, the common witnesses $x\in E$ with $a-x,b-x\in D$ have mass greater than $1/2$. Each has mass at most $e^{-h+T}$. Thus every $a-b$ has at least $e^{h-T}/2$ distinct representations as a difference of elements of $D$. Since $|D|\le e^{h+T}$,
$$
 |A_0-A_0|\le2e^{h+3T},\qquad .99e^{h-T}\le |A_0|\le e^{h+T}.
$$
Adjoin zero, contributing at most $|A_0|+1$ new sums. This proves (2). The surprisal bounds preceding the set construction also hold for arbitrary laws.

**Recovering the tail.** Suppose $Z=\pi X$ lands in a set of $R\ge1$ cosets with probability $1-u\ge .99$. Then
$$
 H(Z)\ll d[Z;Z]+\log R+1. \tag{3}
$$
For $u>0$, denote the outside conditional entropy by $h_o$. Conditioning on the two membership indicators gives $H(Z-Z')\ge2u(1-u)h_o$, since the entropy of an independent sum is at least that of either summand. Also $H(Z)\le\log2+\log R+u h_o$. Subtract to bound $u(1-2u)h_o$ and substitute. At $u=0$ the result is immediate. Thus a subgroup with $A$ covered by $R$ cosets and $\log |H|\le h+O(1+k)$ costs $O(1+k+\log R)$.

**A global pivot.** For any cone $A\ni0$ of doubling $K$,
$$
 p>K^4\quad\Longrightarrow\quad 2A=\operatorname{span}A. \tag{4}
$$
If $v\in3A\setminus2A$, the $p$ translates $A+tv$ are disjoint. An overlap gives a nonzero multiple of $v$ in $A-A=2A$, a cone. Their union lies in $4A$ since $3A$ is a cone. This contradicts $|4A|\le K^4|A|$. Thus $2A+A=2A$, giving (4).

For (2), when $P>4\log K$ take $H=2A$ in (3). Its size is $K|A|$, giving $b\ll1+k$. For $k\le\epsilon_0$ use small-distance stability. For $k>\epsilon_0$, $1+k\le(1+1/\epsilon_0)k$, so $k\le cP$ with a sufficiently small absolute $c$ guarantees the strict hypothesis. This proves the linear regime of (1).

## 2. Where the field size cancels in Bogolyubov–Ruzsa

**Spectral cost.** For a nonzero linear functional $\xi$ and invariant $Z$, let $q=\Pr(\xi Z=0)$. With the Fourier transform of a probability measure normalized to one at zero,
$$
 \widehat\mu(\xi)=(pq-1)/(p-1),\qquad
 P-H(\xi Z)=D_{\rm KL}(\mathrm{Bern}(q)\Vert\mathrm{Bern}(1/p)). \tag{5}
$$
The nonzero output is uniform. For $d$ independent functionals the joint entropy is at least $H(Z)-(n-d)P$ and at most the sum of their entropies. Thus the sum of their one-dimensional deficits is at most $nP-H(Z)$. At any fixed threshold $0<\delta<1$ this gives
$$
  \dim\langle\mathrm{Spec}_\delta(Z)\rangle\,P
       \ll_\delta nP-H(Z). \tag{6}
$$
Indeed negative coefficients have modulus at most $1/(p-1)$. For sufficiently large $p$, modulus at least $\delta$ forces $q\ge\delta$, and the deficit is at least $qP-\log2\ge\delta P/2$. For the finitely many smaller primes Pinsker gives a deficit at least $2\delta^2(1-1/p)^2$. Select a basis from the spectrum. For a uniform cone of density $\alpha$, the right side is $\log(1/\alpha)$. This adapts the entropy proof of Chang's inequality using the scalar orbits in (5). [Impagliazzo–Moore–Russell](https://arxiv.org/abs/1205.0263)

A bound $dP\ll k$ for the raw ambient spectrum is false. A proper subspace has $k=0$ and its annihilator has coefficient one. Even for full span, the plane-plus-line example in §1 has a coefficient tending to one on the normal to the plane.

Every positive-radius Bohr set on $d$ characters contains their joint kernel, of index $p^r$ for linear rank $r\le d$. Scalar closure of an ambient sumset leaves this index unchanged. Saturating a Bohr set can enlarge it without filling its span. The centered box $[-1,1]^2$ over $p\ge7$ meets just four nonzero directions. Conversely, partition each of $d$ normalized phase coordinates into $m$ equal bins. If $p>m^d$, two of the $p$ multiples of any vector fall in the same box, so a nonzero multiple has every centered phase smaller than $1/m$. Neither observation yields a linear cost from an arbitrary Bohr witness.

**Cone Bogolyubov–Ruzsa bound.** For a cone $A\ni0$ of doubling $K$, $4A$ contains a subspace $H$ with
$$
 |H|\ge |A|\exp[-O(\log^4(2K))]. \tag{7}
$$

1. **Dense linear model.** Take $r$ minimal nonnegative with $p^r>(|12A|-1)/(p-1)$. A random linear map to $\mathbb F_p^r$ kills each projective direction in $12A$ with probability $p^{-r}$. The union bound gives a map $L$ with $\ker L\cap12A=\{0\}$. Its image $G'$ has size at most $2|12A|\le2K^{12}|A|$ by minimality, also when $r=0$. The map $L$ is injective on $A$. Thus $B=L(A)$ is a cone of density $\alpha\ge(2K^{12})^{-1}$ in $G'$. Counting directions saves the rounding factor $p$ from a union bound over individual points.
2. **An invariant set of almost-periods.** Write $f(x)=\mathbb E_{b\in B}1_{2B}(x+b)$, so $f=1$ on $B$. Norms use ambient Haar probability. Take $t=\lceil\log_2(16/\alpha)\rceil$, $q=\max(2,\log(1/\alpha))$. For $m=\lceil Cqt^2\rceil$ independent samples from $B$, the empirical average $f_{\bf b}$ has $\mathbb E\|f_{\bf b}-f\|_q^q\le(C_1\sqrt{q/m})^q$. This follows pointwise by integrating the sample tail $2e^{-2mu^2}$ and then averaging over $x$. For large $C$, at least half the tuples have norm error at most $1/(100t)$. Some coset of the diagonal in $(G')^m$ contains at least $|G'|\alpha^m/2$ good tuples, by averaging over its $|G'|^{m-1}$ cosets. Their shifts from one fixed good tuple lie in $T=\{s:\|f(\cdot+s)-f\|_q\le1/(50t)\}$ by translation of the empirical averages. This **full** set is invariant since $f$ is invariant. Its density is at least $\alpha^m/2$. Any sum of $t$ such shifts changes $f$ by at most $1/50$ in this norm. Averaging over $B$ costs at most $\alpha^{-1/q}\le e$ by Hölder. Thus for independent uniform $b,b'\in B$ and $z_i\in T$, $\Pr(b+b'+\sum z_i\in2B)\ge1-e/50$.
3. **Fourier cutoff and lift.** Let $W=\mathrm{Spec}_{1/2}(U_T)^\perp$. Adding $U_W$ to this random sum changes the probability by at most $2^{-t}/\alpha\le1/16$. In Fourier inversion every removed term has $|\widehat{U_T}|^t\le2^{-t}$, the Haar-normalized indicator coefficients of $2B$ have modulus at most one, and $\sum|\widehat{U_B}|^2=1/\alpha$. The resulting probability exceeds $1/2$, so a translate of $2B$ occupies more than half of $W$. Its differences cover $W$, giving $W\subseteq4B$. By (6), $\log(|G'|/|W|)\ll\log(2/\alpha^m)\ll\log^4(2/\alpha)$. Every $w\in W$ has a unique preimage $s(w)\in4A$ since $8A\subseteq12A$. Also $s(w)+s(v)-s(w+v)\in\ker L\cap12A$, so $s$ is linear. Its image proves (7).

For the set (2), $A+H\subseteq5A$. It meets at most $K^5|A|/|H|$ cosets, and $\log|H|\le\log|4A|\le h+O(1+k)$. Equations (2), (3), (7) give $b\ll(1+k)^4$. Small-distance stability gives (1). The surviving losses are $t\asymp\log(2/\alpha)$ to suppress the Fourier tail, $m\asymp qt^2$ to control $t$ translations, and $m\log(1/\alpha)$ for the sampling density. The factor $\log p$ cancels for the spectrum of the **invariant almost-period set**.

**Literature check.** Sanders' general Theorem 1.1 gives a proper symmetric coset progression in $2A-2A$, of rank $O(\log^6(2K))$ and log-size loss $O(\log^6(2K)\log(2\log(2K)))$ relative to $|2A|$. Extracting its subgroup can cost up to its rank times $P$. The dense argument above adapts Croot–Sisask sampling and Lovett §§4–5. Lovett states his exposition over the binary field. Schoen–Sisask Theorem 1.7 gives an affine subspace in $3A$ over the fixed field of five elements. Fei's cubic bound for $2A-2A$ and Polcyn–Reiher–Schoen's quadratic bound for $6A-6A$ have binary main statements. The latter discusses bounded torsion in §5.1. The general quadratic logarithmic rank claim in Kościuszko–Schoen 2311.04125 was withdrawn for an error in Lemma 5.1. None of these statements supplies the linear entropy bound here. [Sanders, Theorem 1.1](https://arxiv.org/pdf/1011.0107) · [Croot–Sisask](https://arxiv.org/pdf/1003.2978) · [Lovett](https://www.theoryofcomputing.org/articles/gs006/gs006.pdf) · [Schoen–Sisask](https://arxiv.org/pdf/1408.2568) · [Fei](https://arxiv.org/abs/2611.38354) · [Polcyn–Reiher–Schoen](https://arxiv.org/html/2612.02101v1) · [Withdrawal notice](https://arxiv.org/abs/2311.04125v2)

## 3. Mixtures of subspace Haar measures

**Arbitrary arrangements, a metric calculation.** Let $V,W$ be iid from the mixing distribution, with repeated labels combined, $X|V\sim U_V$, and $J=H(V)$. Write
$$
 \rho(V,W)=\dim V+\dim W-2\dim(V\cap W),\quad
 g=\tfrac12 P\,\mathbb E\rho(V,W),\quad
 m=\tfrac12P\min_H\mathbb E\rho(V,H).
$$
Then
$$
 g-J\le k\le g+2J,\qquad m-J/2\le b\le m+J,\qquad b\le k+J/2. \tag{8}
$$
Indeed $h=P\,\mathbb E\dim V+i$, where $i=I(V;X)\le J$. Conditional on $V,W$, the independent difference $S$ is Haar on $V+W$. Its label information is between zero and $2J$. This gives the first pair of bounds. In the subgroup formula the extra information of $\pi_H X$ about $V$ is between zero and $J$, giving the second pair. For the last inequality average the cost of the competitor $W$: its first term in the distance is $H(S|W)$, and its two input entropies average to $h$ and $h-i$. Hence
$$
 \mathbb E_W d[X;U_W]=k+i/2-I(W;S).
$$
The triangle inequality for $\rho$ follows from codimension subadditivity of intersections, or the Ruzsa triangle applied to Haar laws. Thus $g/2\le m\le g$. If $J=o(g)$, the ratio is $m/g+o(1)$, between $1/2-o(1)$ and $1+o(1)$. This covers arbitrary incidences, weights and dimension scales subject to that entropy condition. A spread exhausting the directions can have large label information and a nearly uniform mixture, so discarding label information in general would be invalid.

**Transversal planes.** For $M\ge2$ equally weighted $r$-planes with pairwise zero intersections, $g=(1-1/M)rP$, $m=rP/2$. In fact for each $H$, the dimensions of its intersections with any two distinct planes sum to at most $\dim H$. Average over the pairs and take $H=0$ for equality in the minimum. Hence if $\log M=o(rP)$ the ratio equals $M/(2(M-1))+o(1)$, with no independence hypothesis on three or more planes. A sunflower with a common kernel and pairwise disjoint quotient petals reduces exactly to its quotient: in a fixed splitting the common Haar factor is independent and adds zero to $b$ and $k$. Product additivity of $b$ follows from the projection argument in the preceding §2. An arbitrary partial spread with many labels is a much larger question: already $r=1$ admits any choice of projective directions.

**All weighted families with pairwise spanning sums.** Suppose every two distinct mixing subspaces sum to a common ambient space $G$ (after restriction to their span). Then $b\le100k$, independent of the number of components, their dimensions, and their weights. This includes arbitrary weighted partial spreads of $r$-planes in dimension $2r$ and arbitrary mixtures of distinct hyperplanes. In general $\mathbb E a_V\le k$ by conditioning on the second label, and $a_{V+W}\le a_V+a_W$ by independent Haar smoothing. If the maximum weight is at most $.99$, distinct labels have probability $1-\sum w_i^2\ge .01$, so $a_G\le200k$ and $d[X;U_G]=a_G/2$. If one label has weight $>.99$, choose its subspace $H$. Then $a_H\le k/.99$, and the quotient has nonzero mass less than $.01$, giving $H(\pi_H X)\le5k$ by the rare-atom lemma of the preceding §1. One component alone gives $k=b=0$. For equal weights there is a sharper exact identity: the output law is $M^{-1}\mathcal L(X)+(1-M^{-1})U_G$. Entropy concavity gives $b/k\le M/[2(M-1)]$ at every $p$ when $k>0$. More generally if $m$ independent mixing subspaces span $G$ with probability at least $\theta$, the same smoothing argument gives $b\le mk/(2\theta)$. This supplies a test for noncoordinate configurations even when the label entropy in (8) is large. [Rare-atom lemma](../fixed-rank/README.md)

**Coordinate theorem.** In any common linear basis let $T$ be an arbitrary random subset of the coordinates and $X|T$ Haar on their coordinate span. There is an absolute $C$ such that $b(X)\le Ck$ for all $n,p,T$. One can take $3$ for $P\ge16$. No independence, symmetry, or regularity of the masks is required.

Put $q_i=\Pr(i\in T)$, $D=\{i:q_i\ge1/2\}$, $F=D^c$, $H=\operatorname{span}\{e_i:i\in D\}$. Write $a_J$ for coordinate smoothing on a set $J$. Conditioning on the second mask gives $k\ge\mathbb E a_T$. The function $a_J$ is increasing, vanishes at the empty set, and has diminishing increments by independent smoothing. In a fixed ordering of $D$, let $\Delta_i$ be its chain increments along all of $D$. For every $T$, adding only $T\cap D$ gives $a_T\ge\sum_{i\in T\cap D}\Delta_i$. Thus $a_H\le2k$.

For the quotient write $Z=X_F$ and $S=Z+Z'$. Then $d[Z;Z]=H(Z)-H(Z|S)$ by independence and symmetry. Also $H(Z|S)\le\sum_{i\in F}H(Z_i|S_i)$. Reveal the indicator that both latent masks are active at $i$, of probability $q_i^2$. On this event at most $P$ further nats are needed. On its complement $Z_i$ is either $0$ or $S_i$, and the choice matters only for $S_i\ne0$, of probability at most $2q_i$. Hence
$$
 H(Z_i|S_i)\le q_i^2P+h_2(q_i^2)+2q_i\log2\le q_i^2P+4q_i.
$$
The last bound uses $h_2(x)\le x(1+\log(1/x))$. Since $H(Z)\ge H(Z|T)=P\sum_{F}q_i$ and $q_i<1/2$, at $P\ge16$ this gives $H(Z|S)\le3H(Z)/4$. Thus $H(Z)\le4k$. The subgroup formula gives $b\le3k$. For $p<e^{16}$ use the bounded-torsion entropy theorem with its $O(p^3)$ bound. The maximum over this fixed finite range is an absolute constant. [GGMT, Theorem 1.3](https://arxiv.org/html/2404.02244v1)

Consequences include all weighted Johnson-graph or expander-selected coordinate families, Hamming spheres of masks, flags with arbitrary dimension jumps, and coordinate trees and posets. A flag admits an adapted basis. A tree built by direct sums of independent edge spaces also admits one. A tree with only a root and incomparable leaves already permits an arbitrary antichain of subspaces, so the tree description alone supplies no common basis. Equation (8) still applies there. For all $r$-subsets uniformly, $J\le n\log2$ and $g=r(1-r/n)P$. The signed-permutation symmetry gives $b=\min(h,nP-h)/2$ by the invariant minimizer argument of the preceding §2. For $r/n\to\alpha\in(0,1)$ and $p,n\to\infty$ this gives $b/k\to 1/(2\max(\alpha,1-\alpha))$.

**Supremum.** Its value over all subspace mixtures is undetermined. It exceeds $1.17$ if prime two is included, and exceeds $1.14$ already at prime three. For $X=(1-q)\delta_0+qU_{\mathbb F_p}$ put $s=q(1-1/p)$ and $h(q)=h_2(s)+s\log(p-1)$. Its difference has parameter $2q-q^2$. At the unique $q$ with $h(q)=P/2$ the ratio is $(P/4)/(h(2q-q^2)-P/2)$, giving $1.17075878$ and $1.14914752$ respectively. The inequalities also follow by substitution with $q=.2201$ and $.2392$ respectively. Allowing a common Haar factor makes both component subspaces positive-dimensional. Along growing primes, $q=1/2$ gives a ratio tending to one. Independent products preserve the ratio and are themselves mixtures of subspaces, allowing growing rank as well. The examples with unequal weights concern the weighted supremum.

## 4. Scaled boxes, Gaussian products and sparse sets

Let $Y$ be arbitrary, $X=CY$ with a shared independent uniform $C\ne0$, $Q=\log(p-1)$, and $D_*(Y)=\mathbb E_{c\ne0}d[Y;cY]$. Conditioning on the scalar, or on both scalars in the independent difference, gives
$$
 b(Y)-Q/2\le b(X)\le b(Y)+Q,\qquad
 D_*(Y)-Q\le k(X)\le D_*(Y)+2Q. \tag{9}
$$
For the first comparison every linear quotient has identical projected component entropies. For the second, the relative scalar is uniform. Each label contributes at most its own entropy.

**Uniform coordinate sets, any sizes or shapes.** Let $Y$ be uniform on $\prod_j A_j$, $L_j=|A_j|$, $u_j=\min(L_j,p/L_j)$, $M=\sum_j\log u_j$. Then $b(Y)=M/2$ by product additivity, and
$$
 M-E\le D_*(Y)\le M,\qquad E=\sum_j\log\big(1+(u_j-1)^2/(p-1)\big). \tag{10}
$$
For one coordinate and two independent draws $I,J$ the average collision probability of $I-cJ$ is $L^{-2}+(1-L^{-1})^2/(p-1)$. Two input pairs with both differences nonzero collide for exactly one scalar. Shannon entropy dominates collision entropy and $-\log$ is convex. For $L\le\sqrt p$ subtract $\log L$ from the resulting lower bound; for $L\ge\sqrt p$ use $p$ times the collision probability, which equals $1+(p/L-1)^2/(p-1)$. The upper bound uses both the ambient size and the pair entropy. Conditional on $c$ the coordinate entropies add. This proves (10). In particular $E\le2M/P$: $(u-1)^2/\log u$ increases on $[1,\sqrt p]$ by differentiation, and $\log(1+x)\le x$.

If $p\to\infty$ and $M/P\to\infty$, equations (9)–(10) and $k/2\le b$ give **$b/k\to1/2$**. At $L_j\simeq p^{\alpha_j}$ the leading scale is $\sum_j\min(\alpha_j,1-\alpha_j)P$ when rounding errors are negligible. A single common input label costs at most $P$, while a typical relative dilation supplies entropy coordinate by coordinate. For unequal sides, large coordinates can already belong to the optimizing subgroup. There is no need for the entire output to approach ambient Haar. For $M/P$ bounded the asymptotic squeeze may be inconclusive, but the linear theorem below still applies.

**One-dimensional all-dilates inequality.** For an arbitrary law $Y$ on the prime line, $b(Y)\ll D_*(Y)$ with an absolute constant. This assertion needs its own proof: the tensorization equivalence of the preceding increases rank. Write $d_*=D_*(Y)$, $h=H(Y)$, $k_0=d[Y;Y]\le2d_*$ by the triangle inequality through $cY$. By §1 the event $E$ of input surprisal within $T=10^5(1+k_0)$ of $h$ has mass $v>.99$. Its conditional law $B$ has largest atom at most $e^{-h+T}/v$ and entropy at most $h+T$. Its collision probability $s$ is at most its largest atom. The average output collision probability for $B-cB'$ is exactly $s^2+(1-s)^2/(p-1)$ by the same pair count. Jensen therefore gives
$$
 \mathbb E_c H(B-cB')\ge\min(2h,P)-O(T).
$$
Condition the two inputs of $Y-cY'$ on their separate membership bits. In each cell the independent output entropy is at least the average of the two input entropies. In the double-good cell it exceeds this baseline by $H(B-cB')-H(B)$, averaged over $c$. The unconditioned input entropy exceeds the averaged conditional input entropy by at most $\log2$. Hence
$$
 d_*\ge v^2[\min(h,P-h)-O(T)]-\log2.
$$
Thus $b(Y)=\min(h,P-h)/2\ll1+d_*$. If $d_*\le\epsilon_0/2$ use $b(Y)\le6k_0\le12d_*$ instead. This proves the assertion across the transition.

**Shared scalar times an arbitrary product.** For independent prime-line laws, $b(Y)=\sum b(Y_i)$, and $D_*(Y)=\sum D_*(Y_i)$ even though the same $c$ appears in all coordinates. The preceding result and (9) give $b(CY)\ll k(CY)+P$. When $k(CY)\ge cP$, absorb $P$. When $k(CY)<cP$, use (1). Thus $b(CY)\ll k(CY)$ without restrictions on support, widths, or concentration. This includes coordinate Bohr sets, sparse digit products, arbitrary translates of boxes, rectangular Gaussian products and their invertible linear images.

**Correlated Behrend-type and sparse families.** Let $A$ be *any subset* of $[0,L)^n\subset\mathbb F_p^n$. For all but at most $(2L-2)^2$ nonzero slopes, $(a,b)\mapsto a-cb$ is injective even on the ambient box pairs: a nontrivial collision would determine $c$ in one differing coordinate as a ratio of two nonzero integer differences of magnitude $<L$. Thus for uniform $Y$ on $A$, $D_*(Y)\ge(1-(2L-2)^2/(p-1))\log|A|$ (the exceptional slopes have nonnegative growth). If $L^2/p\to0$ and $\log|A|\gg\log p$ in the sense of a diverging ratio, (9), the point competitor and the triangle give $b(CY)/k(CY)\to1/2$. In particular choose the largest integer squared-norm layer. It has size at least $L^n/(nL^2+1)$ by pigeonhole and includes the digit-sphere construction underlying Behrend sets. Freiman cubes embedded with independent generators reduce by linear coordinates to a box. The unrestricted nonproduct sparse case remains open.

## 5. Algebraic cones and projective constructions

**A prime-field polynomial-ideal family.** In study 2 §1 replace its extension field by $\mathbb F_p$, take $P_d$ of total degree at most $d$, and let $V_t=((y-tx-t^2)P_{d-1})^T$ with $T=3$. Write $a=\binom{d+2}{2}$, $r=\binom{d+1}{2}$. Unique factorization gives dimensions $Tr$ and $T(r-d)$ for a component and for a distinct pair intersection. Thus $g=(1-1/p)TdP$ for the equal-label mixture, $J=P$, and its ambient deficit is at most $T(d+1)P$. Equations (8) and the whole-space competitor yield
$$
 \tfrac12\le b/k\le T(d+1)/[2((1-1/p)Td-1)] .
$$
Hence $b/k\to1/2$ as $p,d\to\infty$, with no local quotient argument.

The uniform law on the union has the same limit. Inclusion–exclusion gives size at least $p^{Tr+1}(1-(p-1)p^{-Td}/2)$ and at most $p^{Tr+1}$. Assign each point one of its component labels. The maximum label probability is at most $1/[p(1-(p-1)p^{-Td}/2)]$. Given two labels and a difference, the input pair has at most the corresponding intersection size possibilities. The chain rule gives $H(X-X')\ge 2h-2P-[Tr-(1-\Pr(\text{equal labels}))Td]P$. Since $h\ge TrP$, this again gives $k\ge[(1-o(1))Td-2]P$, while the whole-space deficit is at most $T(d+1)P$. [Original construction](../dyadic/README.md)

**Grassmannian in Plücker coordinates.** Take uniform nonzero simple $r$-vectors in $\bigwedge^r\mathbb F_p^s$, $s\ge2r$, $r\ge3$. For $p\to\infty$, $b/k\to1/2$ uniformly in these dimensions. Two independent underlying $r$-planes $U,V$ intersect nontrivially with probability at most $(p^r-1)^2/[(p^s-1)(p-1)]$, by counting expected common lines. On the disjoint event the difference $\omega=u-v$ determines the signed components up to interchange. Indeed the linear functionals $\lambda$ for which contraction $\iota_\lambda\omega$ is simple or zero form exactly $U^\perp\cup V^\perp$. If both contractions are nonzero their sum has minimal supporting space of dimension $2(r-1)$: contractions by $r-2$ covectors supported on one direct summand recover the entire supporting $(r-1)$-plane there, and likewise in the other summand. A simple $(r-1)$-vector has supporting dimension $r-1$. The maximal linear subspaces of the union are its two constituents (a subspace contained in a union of two subspaces lies in one). This recovers $U,V$, and projection recovers the signed terms. Therefore the conditional input-pair entropy given the difference is at most $\log2+\log2+2h\Pr(U\cap V\ne0)$, using the uniform input support. The point competitor and $k/2\le b$ prove the claim. Adding zero with its uniform-set weight gives the same limit by the same good-pair argument. The $r=2$ alternating-matrix case and the Segre and quadratic Veronese calculations are in the preceding §4. [the preceding](../fixed-rank/README.md)

**Nilpotent matrices and mixtures over flags.** Let $l\ge2$ and choose a complete flag uniformly in $\mathbb F_p^l$. Choose $X$ uniformly among endomorphisms lowering this flag by one step. Both this subspace mixture and the uniform law on the nilpotent cone have $b/k\to1/2$ when $p\to\infty$ with $l/p\to0$, including fixed $l$. Here is a Fourier check in the trace-zero ambient space of dimension $D=l^2-1$. Write $N=l(l-1)/2$ and $F_l$ for the number of flags.

The characters are trace pairings with matrices $B$ modulo scalars. The transform of the mixture is the probability that $B$ preserves a random flag, since the trace-annihilator of strictly upper triangular matrices is upper triangular. For nonscalar $B$ this probability is at most $3^l p^{-(l-1)}$. In dimension two at most two lines are invariant. In dimension $l\ge3$ the fraction of eigenlines is at most $2/p$: the distinct eigenspace dimensions sum to at most $l$, and the sum of their line counts is maximized by dimensions $l-1,1$. At most one line has scalar quotient, since it must contain the image of $B-aI$ of rank one for a unique $a$ (two different scalars would imply $l\le2$). Condition on the first line and induct. The exceptional line has probability at most $p^{-(l-1)}$, giving the stated bound.

For independent flags, the lower-by-one spaces in relative permutation position $w$ have intersection dimension $N-\ell(w)$, where $\ell(w)$ counts inversions. There are $p^{\ell(w)}$ such second flags for a fixed first flag. Indeed simultaneous flag reduction gives the permutation positions by Gaussian elimination. In each position the triangular stabilizer of the first flag acts transitively; its stabilizer of the second has all diagonal entries free and exactly $N-\ell(w)$ upper entries free, giving the orbit count. The intersection of the two strict triangular spaces has those same free upper entries. In particular $F_l=\sum_w p^{\ell(w)}=\prod_{i=1}^l(1+\cdots+p^{i-1})$, by inserting the last letter of a permutation. [Gauss–Bruhat decomposition](https://math.ug/alggeom3-ws2324/sect0004.html)

The collision probability of the flag mixture is consequently $p^{-2N}l!p^N/F_l\le l!p^{-2N}$. By Parseval and the preceding maximum, the chi-squared divergence of the difference from trace-zero Haar is at most $9^l l!p^{-(l-1)}$, which tends to zero in the stated regime. Its entropy deficit is at most this bound. In contrast both input laws have deficit at least $DP-\log(F_lp^N)\ge(l-1)P+l\log(1-1/p)$, by the support bound. For the uniform nilpotent law, every nilpotent lowers some complete flag. At least $(1-1/p)^{l-1}F_lp^N$ distinct nilpotents lower a unique flag: nonzero first superdiagonal entries give one Jordan block and its unique kernel flag. The uniform law is thus pointwise bounded by $(1-1/p)^{-(l-1)}$ times the mixture. Its difference is dominated by the square of this factor times the mixture difference. In particular its collision probability is at most the fourth power of the factor times the latter collision probability, so its entropy deficit tends to zero as well. For both laws the ambient deficit tends to infinity, $k$ is asymptotic to that deficit, and the whole-space competitor completes the proof.

**Cones over arbitrary sets of projective parameters.** For $4\le n\le p$, take the lines through $(1,t,\ldots,t^{n-1})$ for $t$ in any $M$-element subset of $\mathbb F_p$. This permits Behrend, progression or sparse parameter sets. Distinct sets of up to four directions are independent by the Vandermonde determinant. For uniform nonzero scalar and uniform parameter, on distinct input labels the difference identifies the unordered pair and the signed summands. On equal labels the ambiguity costs at most $2h$. Thus $H(X,X'|X-X')\le2\log2+2h/M$, and $M,p\to\infty$ gives ratio $1/2+o(1)$. This is a growing-degree Veronese curve construction. These examples, and the dimension-metric calculation for low-entropy families of planes on a variety, leave the unrestricted algebraic-cone question open. In fact without degree or complexity restrictions every finite union of rational lines is algebraic (take the product of their vanishing ideals).

## 6. Random scalars in the variational argument

The signed differences of three inputs always sum to zero. Small *conditional mutual information* for their three pairs is the missing premise. In the four-input GGMT proof each edge and its disjoint complement recover the same total. For a total with four nonzero coefficients, scaling columns reduces any recoverable three triangle edges to the unsigned edge rows on three inputs, up to row scalings. Their determinant is $-2$. Reversing an edge in one difference triangle loses this common complementary-edge property. Scalar invariance controls individual laws and preserves convolution, but a conditional joint law includes the coefficients of every occurrence of a shared input. At three copies the independent complementary summand used by the four-input bound is absent. the preceding §6 has the explicit fixed-total computations. No orbit conditioning is needed here. [GGMT, (3.5)–(3.8)](https://arxiv.org/pdf/2311.05762) · [the preceding §6](../fixed-rank/README.md)

**A valid field-uniform variational estimate.** Define $q(A,B)=\mathbb E_{c\ne0} d[A;cB]$, with uniform scalar. It is symmetric and obeys the triangle inequality by averaging two independent scalars through an intermediate law. For fixed references $R_1,R_2$ minimize over *all* pairs of laws
$$
 \tau(A,B)=q(A,B)+\eta(q(R_1,A)+q(R_2,B)).
$$
Compactness gives a minimizer. For invariant inputs and references this functional equals the ordinary one at that pair. Unrestricted $q$ is a distinct choice of objective; its benefit is that it admits the actual conditional competitors. Let $A_1,A_2,B_1,B_2$ be independent copies of their respective laws. For fixed $t\ne0$ form $S_A=A_1+tA_2$, $S_B=B_1+tB_2$. Let $F_a,G_b$ denote the conditional laws of $A_1,B_1$ at the respective sums. Then
$$
 2q(A,B)=q(S_A,S_B)+\mathbb E_{a,b}q(F_a,G_b)+I_t,\qquad
 I_t=\mathbb E_c I(A_1-cB_1;S_A,S_B\mid S_A-cS_B).
 \tag{11}
$$
In the original coordinates the two differences are independent. In the sum coordinates apply the chain rule to the first difference and $S_A-cS_B$, then condition further on the two independent sum labels. Their residual information gives $I_t$. The input entropy identity is $2H(A)=H(S_A)+H(A_1|S_A)$ and likewise for $B$. This proves (11) termwise before averaging over $c$.

For any reference $R$,
$$
 q(R,S_A)+\mathbb E_a q(R,F_a)-2q(R,A)
      \le H(S_A)-H(A).
$$
For the sum competitor, smoothing by an independent $R$ can only reduce the increment from adding $tA_2$ to $A_1$ (rescale $R$ for each outer scalar). Subtract half the input entropy change to get half the displayed bound. For the fibre competitor use concavity on the output and $I(A_1;S_A)=H(S_A)-H(A_2)$ for the input. This accounts for the other half. Minimality compares the sum pair and every fibre pair with $(A,B)$, so
$$
 0\le\mathbb E_t I_t\le \eta[q(A,A)+q(B,B)]\le4\eta q(A,B). \tag{12}
$$
Uniform $t$ absorbs the minus sign. Thus a random-scalar calculation genuinely gives a $p$-independent small-information estimate at a minimizer. It bounds **one** conditioned block comparison. It does not supply a signed triangle on a single fibre with all three estimates. Conditional on $t,c$ the determinant obstruction persists for complementary triangle edges. A shared scalar in $A_1+cA_2$ and $B_1+cB_2$ changes no joint law of these disjoint sums for invariant inputs, since their conditional product law is constant in $c$.

For unrestricted three-input signed differences one can already see the information scale in an invariant example. At fixed $p$, let each input be $(1-e)\delta_0+eU$. Set $j=(1-1/p)e$. Then $h=j\log(1/e)+O_p(e)$ and $k=j\log(1/e)+O_p(e)$. Each difference is nonzero with probability $2j+O(e^2)$, while the pair $(A-B,B-C)$ is nonzero with probability $3j+O(e^2)$, by separating zero, one, and multiple nonzero inputs. In a fixed finite space such an output has entropy equal to its binary nonzero entropy plus $O_p(e)$. Thus $I(A-B;B-C)/k\to1$. The signed relation alone gives no $O(\eta k)$ bound uniform over inputs. This example makes no assertion about a minimizer.

The older $m$-copy paper uses partitions of an $m$-array and an identity in the exponent to produce its triple. Its quantitative multidistance bound is $O(m^3)$ in Theorem 1.3. Neither (11) nor the determinant calculation rules out a different bounded-copy construction with different statistics. A full decrement, including one specific to minimizers, is unresolved. [GGMT §§5–6](https://arxiv.org/html/2404.02244v1)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
python3 independent_checks.py
```
