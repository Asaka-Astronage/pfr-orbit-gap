# Mixtures of subspace Haar measures

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement.

**Verdict.** I obtain a dimension-independent smoothing theorem for every arrangement, including an amortized bound for passing to its quotient. The quotient can still have arbitrarily large entropy relative to its doubling. I find neither a proof of the absolute linear bound for all mixtures nor a divergent counterexample. Two restrictions have different outcomes. Uniform mixtures of distinct subspaces of a common dimension have exactly the same optimal constant as arbitrary weighted mixtures. For one-dimensional Haar components I obtain an exact representation criterion and a quantitative transfer theorem. Unrestricted equivalence with the scalar-invariant core does not follow from completing punctured lines.

Write $G=\mathbb F_p^n$, $P=\log p$, $h=H(X)$, $S=X-X'$ with an independent copy, $k=H(S)-h$, and $b=\min_H d[X;U_H]$. All entropies are in nats. The component $V$ is a random subspace, $X\mid V\sim U_V$, and independent copies have independent labels. Such $X$ is invariant under every nonzero scalar, so sums and differences have the same law. In particular every term of the dyadic average in Conjecture 1 equals $k$ for odd $p$. A divergent mixture would refute both conjectures. The all-nonzero-dilates average for an arbitrary law is a different functional. [the preceding, §§1–2](../fixed-rank/README.md) · Dyadic conjecture

## 1. A lattice theorem that pays for the quotient step
For any law $Y$, set $a_W(Y)=H(Y+U_W)-H(Y)$. Smoothing is independent and the result is Haar inside each occupied coset. Hence
$$
a_W(Y)=\dim W\,P+H(\pi_WY)-H(Y),\qquad
d[Y;U_W]=\tfrac12\big(H(\pi_WY)+a_W(Y)\big).
$$
The pair $(\pi_A Y,\pi_B Y)$ determines and is determined by $\pi_{A\cap B}Y$. Its two entries have the common function $T=\pi_{A+B}Y$. Thus the submodularity gap of $W\mapsto H(\pi_W Y)$ is exactly $I(\pi_A Y;\pi_B Y\mid T)\ge0$. Adding a modular function leaves this gap unchanged. This proves the same submodularity, with the same gap, for $a_W(Y)$ and $d[Y;U_W]$. Also $a_0=0$, and $a_W$ is increasing, since adding independent noise increases entropy. Global distance minimizers are closed under both meet and join. The projection-entropy submodularity already appears in the preceding. [the preceding, §2](../fixed-rank/README.md)

For $0<\alpha\le1$ maximize
$$
\Phi_\alpha(H)=\mathbb E\dim(V\cap H)-\alpha\dim H.
$$
At $\alpha=1/2$ this is exactly a subspace median for dimension distance. The intersection term is supermodular since $(V\cap A)+(V\cap B)\subseteq V\cap(A+B)$ and the dimensions obey the modular identity. Maximizers form a nonempty sublattice and have a unique largest member. For **any** maximizer $H$,
$$
\begin{aligned}
\mathbb E[\dim(V\cap H)-\dim(V\cap U)]&\ge\alpha\dim(H/U) &&(U\le H),\\
\mathbb E\dim(\bar V\cap D)&\le\alpha\dim D &&(D\le G/H),\qquad \bar V=\pi_H V.
\end{aligned} \tag{1}
$$
Compare $H$ with $U$ and with the preimage of $D$. In the second comparison $(V+H)\cap W=(V\cap W)+H$ for $W\ge H$. For the largest maximizer the second inequality is strict for $D\ne0$. The first line controls ranks in **quotients of $H$**. It does not say $\mathbb E\dim(V\cap U)\ge\alpha\dim U$ for every $U\le H$.

**Fractional covering lemma for the subspace lattice.** Let $f$ be increasing and submodular on $[0,H]$, $f(0)=0$. If a random $B\le H$ satisfies $\mathbb E[\dim B-\dim(B\cap U)]\ge\alpha\dim(H/U)$ for all $U\le H$, then
$$
                         \mathbb E f(B)\ge\alpha f(H).                 \tag{2}
$$
For $H=0$ this is immediate. Starting at $U_0=0$, choose $U_i>U_{i-1}$ minimizing the slope
$$
s_i=\frac{f(U_i)-f(U_{i-1})}{\dim U_i-\dim U_{i-1}}
$$
over all extensions in $H$. Stop upon reaching $H=U_t$. The nonnegative slopes are nondecreasing. An extension from $U_i$ of smaller slope would give an extension from $U_{i-1}$ of slope less than $s_i$ by taking a weighted average. Put $b_i=\dim(B\cap U_i)$. Applying submodularity to $U_{i-1}$ and $B\cap U_i$ and then using the minimizing slope gives
$$
 f(B\cap U_i)-f(B\cap U_{i-1})
 \ge f(U_{i-1}+(B\cap U_i))-f(U_{i-1})\ge s_i(b_i-b_{i-1}).
$$
This includes zero jumps. The identity $\sum_i s_i(b_i-b_{i-1})=\sum_i(s_i-s_{i-1})(b_t-b_{i-1})$, with $s_0=0$, now allows (1) to be applied to each **suffix**. The corresponding weighted sum for $\dim U_i$ telescopes to $f(H)$. This proves (2). No hypothesis on the probability of an individual flag jump is needed.

For a complete flag, the jump-by-jump submodular inequality in the question is valid. The proposed lower bound on every jump probability fails for every flag in the following example. In a plane, mix all lines uniformly with total weight $1-\delta$ and give the whole plane weight $\delta$, where $0<\delta<(p-1)/(2p)$. Every first line has jump probability $\delta+(1-\delta)/(p+1)<1/2$. Yet $\Phi_{1/2}(G)=\delta>0$, all lines have negative score, and $G$ is the unique median. Grouping consecutive dimensions in (2) matters.

**Amortized smoothing theorem.** Set $Z=\pi_H X$ and $k_Z=H(Z-Z')-H(Z)$. For every $H$,
$$
 k-k_Z=a_H(X)-a_H(S)\ \ge\ \mathbb E a_{H\cap V}(X).                \tag{3}
$$
Indeed $a_H(Y)=D(\mathcal L(Y)\Vert\mathcal L(Y+U_H))$, directly by coset uniformity. Condition the second input to $S$ on its label. Joint convexity of relative entropy bounds $a_H(S)$ by $\mathbb E a_H(X+U_V)=\mathbb E[a_{H+V}(X)-a_V(X)]$. Submodularity bounds this by $a_H(X)-\mathbb E a_{H\cap V}(X)$. Subtracting the two coset formulas gives the equality in (3). Separately, entropy concavity gives $\mathbb E a_V(X)\le k$.

Apply (2) to $f=a(X)$ and $B=V\cap H$ using (1). For any maximizer,
$$
 \boxed{\alpha a_H(X)\le k-k_Z.}\qquad
 b(X)\le\tfrac12 a_H(X)+b(Z)\le\frac{k-k_Z}{2\alpha}+b(Z).          \tag{4}
$$
The lift inequality follows by evaluating the preimage of an optimal quotient subgroup in the distance formula. In particular $a_H\le2k$ at the median. The factor two is sharp as $p\to\infty$: give the point and a line weights $1/2$ each, take the line as median, and obtain $a_H=P/2+O(1)$ and $k=P/4+O(1)$ by conditioning on the two labels. At $\alpha=1/2$, a constant $C\ge1$ for the residual law gives the **same** $C$ upstairs. Thus it suffices to treat arrangements with strict sub-half-density on every nonzero subspace, including the whole ambient space. This reduction alone gives no estimate on their entropy.

A consequence independent of the median terminology is $b\le k/(2\alpha)$ whenever $\mathbb E\dim(\pi_U V)\ge\alpha\dim(G/U)$ for every $U$. The full space is then a maximizer. In particular, if a linear group preserving the label law acts irreducibly and $\mathbb E\dim V\ge\alpha n$, this bound holds. The largest maximizer is invariant and is either zero or $G$, and $\Phi_\alpha(G)\ge\Phi_\alpha(0)$. The argument also applies to the join of $s$ iid components with $\mathbb E a_{V_1+\cdots+V_s}(X)\le sk$ by subadditivity, giving $b\le sk/(2\alpha)$ under the corresponding projected-rank condition. This can apply when $s$ samples never span $G$.


## 2. What prevents the quotient entropy bound
Uniformly mix every line of $\mathbb F_p^n$. For $\dim W=j$ the incidence expectation is $(p^j-1)/(p^n-1)$. At $n=2$ both endpoints maximize $\Phi_{1/2}$. At **every $n\ge3$ the unique maximizer is zero**, since the incidence is less than $j/2$ for all $j>0$. The law has mass $1/p$ at zero and is uniform elsewhere. With $N=p^n$, write it as $\theta\delta_0+(1-\theta)U_G$ for $\theta=(1/p-1/N)/(1-1/N)$. The output has parameter $\theta^2$. In particular
$$
 h=h_2(1/p)+(1-1/p)\log(N-1),\qquad
 0<k\le\log N-h\le (\log N)/p+O(1/N).
$$
Already for $n=3$ and $p\to\infty$, $h/k\to\infty$. This disproves the quotient claim under **strict** sub-half-density, even after taking the largest median. The entropy optimum is $G$ for large $p$. By submodularity and irreducibility the largest distance minimizer is an endpoint, and $G$ is the cheaper endpoint. In this example using the equivalent radial latent representation changes the incidence test.

If $H_e$ minimizes the **entropy distance**, $Z=\pi_{H_e}X$ has zero as a distance minimizer by the exact lift formula. Equivalently,
$$
         H(Z\mid\pi_D Z)\le \tfrac12\dim D\,P\qquad(D\le G/H_e).       \tag{5}
$$
In particular $b(Z)=H(Z)/2$. For its latent component $B$, $a_B(Z)\ge\tfrac12\dim B\,P$ pointwise, so $L=P\mathbb E\dim B\le2k_Z$. Let $T=Z+Z'$, and let $B'$ be the second label. The exact identity
$$
 k_Z=\mathbb E a_{B'}(Z)+I(B';T),\qquad H(Z\mid T)=H(Z)-k_Z          \tag{6}
$$
follows by conditioning and independence. The first term in (6) lies between $L/2$ and $L$. For a sequence with $H(Z)>0$ satisfying (5), $H(Z\mid T)/H(Z)\to1$ **if and only if** $L=o(H(Z))$ and $I(B';T)=o(H(Z))$. Then $I(B;Z)=H(Z)-L$ carries nearly all input entropy. A linear inequality in this endpoint case requires quantitative recovery of information about the component from the sum when the conditional Haar entropy is small. For example $I(B;Z)\le A L$ already gives $H(Z)\le2(1+A)k_Z$. For an entropy minimizer different from zero one must also bound its smoothing cost. Equations (3)–(4) control that cost for a dimension median.

**Low-information classes.** Write $i=I(V;X)$, $J=H(V)$, $g=P\mathbb E[\dim V-\dim(V\cap V')]$, and $m=(P/2)\min_H\mathbb E[\dim V+\dim H-2\dim(V\cap H)]$. Conditioning gives
$$
 k=g-i+I(V+V';S),\qquad
 d[X;U_H]=\tfrac P2\mathbb E\rho(V,H)+I(V;\pi_H X)-i/2 .
$$
Since the projected information lies in $[0,i]$, one gets $|b-m|\le i/2\le J/2$. This sharpens the printed upper side $m+J$ of study 4 (8) and verifies the upper side asked about here. Conditioning on the second label also gives $\mathbb E_V d[X;U_V]=k+i/2-I(V';S)$. Hence $b\le k+i/2$. For $i\le\eta g$, $\eta<1$, this gives $b\le[1+\eta/(2(1-\eta))]k$. For a median quotient with information $i_Z$, (4) improves the analogous estimate to $b(X)\le k+i_Z/2$. These criteria use the entropy carried by the sample or quotient and tolerate arbitrarily many redundant labels. The common-basis theorem ($b\le3k$ for $P\ge16$), the pairwise-spanning theorem ($b\le100k$), and the field-uniform general scalar estimate $b\ll k(1+k)$ apply as previously proved. study 4, §3 · earlier, §§1–2

**A constant-weight subfamily suffices.** Suppose the mixing law has a subfamily of total weight $\gamma>0$ whose normalized mixture $A$ obeys $b(A)\le C_0 k(A)$. The remaining components and their weights are arbitrary. Then $b(X)\ll_{\gamma,C_0}k(X)$. To prove it, let $B$ denote the bit marking the subfamily in the second independent input, and let $X_b$ be its conditional law. Direct conditioning gives
$$
 \mathbb E_b d[X;X_b]=k+\tfrac12 I(B;X')-I(B;S)\le k+\tfrac12 h_2(\gamma).
$$
All these distances are nonnegative. Thus $\gamma d[X;A]\le k+h_2(\gamma)/2$. The Ruzsa triangle gives $k(A)\le2d[X;A]$ and $b(X)\le d[X;A]+b(A)$. Use small-distance stability for $X$ to absorb the additive constant. This includes a heavy component of *any* fixed positive weight. It also covers an arbitrary positive-weight structured spread mixed with unrestricted higher-dimensional components whenever the spread itself has a linear theorem.

For pairwise-spanning arrangements with largest weight at most $1/2$, in fact $b\le k$. Partition a unit circle into consecutive intervals of the label weights. Sample the labels at a uniform point and its half-turn. Both marginals have the prescribed law, and the labels are distinct almost surely. Their subspaces span, giving $a_G\le a_V+a_W$ in this coupling. Average and use $\mathbb E a_V\le k$. This sharpens the general pairwise-spanning estimate in this weight range.


## 3. Lines, scalar invariance, and the exact cost of the zero atom
**Representation.** Let $u=\Pr(X=0)$ and $s_L=\Pr(X\in L\setminus0)$ for a scalar-invariant law. Its unique orbit decomposition is $u\delta_0+\sum_L s_L U_{L\setminus0}$. A mixture of genuine one-dimensional Haars has exactly $u=1/p$, and conversely every invariant law with that zero mass has this representation. If the zero-dimensional component is also allowed, the exact criterion is $u\ge1/p$. In fact the line weights must be $p s_L/(p-1)$, with the remaining weight $(pu-1)/(p-1)$ at the zero subspace. Higher-dimensional Haar components can have zero mass below $1/p$. Even a mixture over arbitrary dimensions must have a positive atom at the origin. Thus scalar invariance by itself gives an exact equivalence with **punctured** orbits and a zero label.

Here is what a theorem for genuine lines would imply, including for laws of arbitrarily high entropy. Write $e=1/p$, $t=1-e$, and let $X_e$ be $X$ with independent erasure to zero of probability $e$. It is a point-and-line Haar mixture. Its total variation distance from $X$ is $e(1-u)$. For $H\le G$ define
$$
 B_t(X)=\min_H\big[t\,d[X;U_H]+\tfrac e2\dim H\,P\big].
$$
The mixture entropy inequalities give, with $h_2$ binary entropy,
$$
\begin{aligned}
 B_t(X)-\tfrac12 h_2(e)&\le b(X_e)\le B_t(X)+h_2(e),\\
 t^2 k+teh-h_2(e)&\le k(X_e)\le t^2 k+teh+2h_2(e).                 \tag{7}
\end{aligned}
$$
For the first line, the projected and input entropies are their conditional means given the erasure bit plus quantities in $[0,h_2(e)]$. For the second, the entropies conditional on the two bits are $0,h,h+k$ for zero, one, two surviving inputs. The input conditional mean is $th$. In particular the extra term $teh$ occurs in the **growth rate itself**.

**Tensor transfer with no additive error.** If $b\le Ck$ holds for all mixtures of genuine lines, without a zero-dimensional component, then every scalar-invariant $X$ satisfies
$$
 B_t(X)\le C(t^2 k+teh),\qquad b(X)\le C(tk+h/p).                   \tag{8}
$$
For independent blocks $A,B$, every subgroup $D$ projects to $D_1$ in the first block and intersects the second in $D_2$, with $\dim D=\dim D_1+\dim D_2$. The joint coset determines $A\bmod D_1$. Given $A$, its remaining entropy is $H(B\bmod D_2)$. This bounds the quotient entropy below by the sum of marginal quotient entropies, and product subgroups give equality for the minimum. Hence both $b$ and $B_t$ add on independent blocks, as does $k$. Apply (7) to $m$ independent copies with **one common erasure**. To enforce genuinely one-dimensional labels, sample the line through $(X^{\otimes m},1)$ and take its Haar point $(c X^{\otimes m},c)$, $c$ uniform on the whole field. Its first marginal is the required erased vector by scalar invariance. Setting the last coordinate to zero changes the entropy of any linear projection by at most $P$, by coupling and the entropy chain rule. This changes $b$ by at most $3P/2$ and $k$ by at most $2P$ (also couple the two differences using their last coordinate). Divide by $m$ and take $m\to\infty$ at fixed $p$. The second inequality follows from $B_t\ge t b$.

Conversely, a universal (8), **in its stronger $B_t$ form**, implies an absolute linear bound for the point-and-line class. Any member $Y$ is $X_e$ with $X$ of law $(\mathcal L(Y)-e\delta_0)/t$. Equation (7) gives $b(Y)\le C k(Y)+(C+1)h_2(e)$. For $k(Y)$ below the absolute small-distance threshold use $b(Y)\le6 k(Y)$, and above it absorb the additive constant. This is a logical equivalence for existence of an absolute constant with a precisely specified, erasure-adjusted scalar inequality. [Green–Manners–Tao, Proposition 1.3](https://arxiv.org/abs/2306.13403)

Three consequences delimit the proposed equivalence.

- Under the line hypothesis the unadjusted scalar conclusion follows when $h/p=O(k)$. It also follows for all laws with $b=h/2$: for $p>4C$ absorb $C h/p$ in (8), and for the finitely many smaller primes use the bounded-torsion entropy theorem. In particular this would settle **the entropy-minimizing quotient** in §2, even when its geometric median gives no guidance. Any scalar counterexample sequence with $p\to\infty$ and $h/p=o(b)$ transfers to genuine lines by the construction proving (8), since $B_t/(t^2k+teh)\to\infty$. [GGMT, Theorem 1.3](https://arxiv.org/abs/2404.02244)
- The error can dominate both original costs. Take $X$ uniform on $G\setminus0$. Then $h=\log(N-1)$ and $k\le\log(N/(N-1))$, also $b\le\tfrac12\log(N/(N-1))$. The completion is the radial law in §2. At fixed $p$ and $n\to\infty$, (7) gives $k(X_e)=te\log N+O(1)$. The same contrast holds for $p\to\infty$, for example $n=p^2$. The original punctured set has no nonzero translation period. Tensoring with a shared erasure retains the $teh$ term after division by the tensor length.
- A stronger conditional transfer covers **all** scalar inputs with $k=O(p)$, regardless of rank or $h$. Here are the details using the subset theorem in earlier. For a uniform cone $A\ni0$ of doubling $K$, take $D\subseteq8A$ a subspace with $\log(|A|/|D|)\ll\log^2(2K)$. Then $a_D(U_A)\le\log(|9A|/|A|)\le9\log K$, and $Z=\pi_D U_A$ has entropy at most $\log(|9A|/|D|)\ll\log^2(2K)$. Also $k_Z\le\log K$. Lifting (8) gives $b(U_A)\ll_C\log(2K)+\log^2(2K)/p$. For a general scalar input, earlier trimming supplies such a cone of mass $>.99$ with $\log K=O(1+k)$ and $\log|A|=h+O(1+k)$. If $k=O(p)$, the witness for $U_A$ costs $O_C(1+k)$. Its subgroup has log size at most $\log|A|+O_C(1+k)$, and its richest coset contains a fraction $\exp[-O_C(1+k)]$ of $A$ by the projected entropy bound. Translates of that slice by one representative per occupied coset are disjoint in $2A$. Thus $A$ occupies at most $\exp[O_C(1+k)]$ cosets. study 4's tail bound for a quotient with $.99$ mass on these cosets gives $b(X)\ll_C1+k$. Small-distance stability absorbs the additive term. The constants here may depend on the fixed constant in $k=O(p)$. earlier, §§1–3 · study 4, (3)

I do not obtain the reverse implication from the line theorem to the unadjusted scalar core in unrestricted rank and entropy. The example disproves a rank-uniform relative entropy-error argument for completing lines. It does not disprove logical equivalence by a different reduction. The forward implication from the scalar core to all subspace mixtures is exact with the same constant.

**Transfer from bounded component rank.** The corresponding result for genuine subspace mixtures is stronger. If all mixtures of components of rank at most $r\ge1$ satisfy $b\le Ck$, then for any scalar-invariant $Y$,
$$
             b(Y)\le O((C+1)r)k(Y)+C p^{-r}H(Y).                         \tag{8a}
$$
Take the span of $r$ independent samples of $Y$ and a Haar point on that span. Equivalently use $r$ iid coefficients uniform in the entire field, allowing rank deficiency in the map from the coefficient space. Given the number $j$ of nonzero coefficients the point has law $Y_j$, a sum of $j$ iid inputs. Put $u=1-p^{-r}$. For $j\ge1$, $H(Y)\le H(Y_j)\le H(Y)+(j-1)k(Y)$, since further independent smoothing decreases each entropy increment and $Y$ is symmetric. Projected entropies of $Y_j$ are at least those of $Y$. Consequently the candidate distance of the span mixture $M$ to **each** subgroup is at least $u[b(Y)-(r-1)k(Y)/2]-\log(r+1)/2$ by conditioning on $j$. For $M-M'$ the conditional laws use up to $2r$ nonzero coefficients and the probability of a nonempty sum is $1-p^{-2r}$. Its entropy is at most $(1-p^{-2r})H(Y)+(2r-1)k(Y)+\log(2r+1)$, whereas $H(M)\ge u H(Y)$. Apply these inequalities with $Y^{\otimes m}$ in place of $Y$, divide by $mu$, and take $m\to\infty$ with $r$ fixed. This proves (8a).

Applying (8a) to the cheap $8A$ quotient in the preceding proof gives $b(U_A)\ll (C+1)r L+C p^{-r}L^2$ with $L=\log(2K)$. The same trimming and richest-coset argument gives a linear scalar bound throughout $k=O(p^r)$ for **fixed** $r$. If the all-mixture constant is absolute and all $r$ are available, take $r=\max(1,\lceil\log_p(1+L)\rceil)$. This yields the conditional scalar estimate $b(X)\ll_C k[1+\log_p(2+k)]$ at every scale. Thus a scalar counterexample with $k$ bounded by a fixed power of $p$ would already refute the arbitrary-mixture theorem. This argument leaves a logarithmic factor for superpolynomial $k$.


## 4. Uniform weights, fixed component dimension, and label entropy
**Exact equivalence of weighted mixtures and uniform distinct planes of common dimension.** Their best constants, including the possibility of infinity, coincide. Fix a weighted arrangement with finitely many distinct labels. For each tensor length $m$ round the counts $mw_i$ to nonnegative integers $c_i$ summing to $m$ with $|c_i-mw_i|\le1$. Take a uniform permutation of that multiset of labels. Conditional on the word $(i_1,\ldots,i_m)$, use the Haar law on $V_{i_1}\oplus\cdots\oplus V_{i_m}$ in separate blocks. All such spaces are distinct by projection to the blocks. Every component has dimension $\sum_i c_i\dim V_i$, and all have equal weight.

Couple an iid word of labels to this fixed-count word. Change a uniformly chosen set of excess occurrences to a uniformly permuted list of deficient labels. The result is exchangeable and has the specified counts, hence is uniform on that type. The expected number $D_m$ of changed positions is at most $\tfrac12\sum_i(\sqrt{m w_i(1-w_i)}+1)=O(\sqrt m)$ at the fixed original arrangement. Couple Haar draws identically at unchanged positions. In either direction, knowing the changed-position mask and the new entries reconstructs the other vector. Each conditional entropy is at most $m h_2(D_m/m)+D_m nP=o(m)$ by subadditivity and concavity. Thus input entropies and **all** projected entropies differ by $o(m)$ uniformly in the projection. For differences use two independent coupled copies and debit both masks and both lists of changed entries. Therefore the normalized $b,k$ of the uniform fixed-rank mixture converge to those of the starting law by product additivity. This proves the assertion, including arbitrary real weights. For a single zero-dimensional component the conclusion is immediate.

A restriction $\dim V_i\ge r$ and $J=o(rP)$ alone has the same problem as unrestricted mixtures. One can append a common independent Haar space of arbitrarily large dimension to every component. It changes neither $k$ nor $b$, by additivity, and leaves the label entropy unchanged. This also preserves equality of component dimensions. A small ratio $J/g$, or better $i/g$ bounded strictly below one, is a genuine restriction by §2. The common dimension offset cancels from $g$.


## 5. Structured high-entropy arrangements
### Incidence constraints from flags and isotropic spaces

An entire Schubert family admits a linear result. Fix any flag $0=F_0<\cdots<F_s=G$. **Every law invariant under its full flag stabilizer satisfies $b\ll k$, uniformly in the number of steps.** This includes uniformly chosen subspaces subject to any conditions on their dimensions of intersection with the flag, and arbitrary mixtures of such orbits. It allows dependence between all those incidence conditions.

The stabilizer acts transitively on each shell $F_j\setminus F_{j-1}$ by extension of an adapted basis. Given its shell, the output is therefore uniform there. Include the zero shell and let $D$ denote the dimension of the corresponding $F_j$, with zero assigned dimension zero. Each shell has relative density at least $1-1/p$ in its supporting space. Its relative entropy to that Haar law is at most $\log 2$. For two given shells, data processing applied to independent inputs and subtraction puts their output within relative entropy $2\log2$ of Haar on the larger supporting space. Write $J_D=H(D)$, $g_D=(P/2)\mathbb E|D-D'|$, and use a median $d_*$ in the support of $D$ with supporting flag space $F_*$. Then
$$
 k\ge g_D-J_D-2\log2,\qquad
 d[X;U_{F_*}]\le (P/2)\mathbb E|D-d_*|+J_D+(\log2)/2 .
$$
Indeed $P\mathbb ED-\log2\le h\le P\mathbb ED+J_D$, the conditional sum entropy is at least $P\max(D,D')-2\log2$, and the projected entropy is at most $P\mathbb E(D-d_*)_++J_D$. Since a median minimizes the absolute deviation, $(P/2)\mathbb E|D-d_*|\le g_D$. Comparing the dimension law with the probability on integers proportional to $\exp[-P|j-d_*|/4]$ yields $J_D\le g_D/2+O(1)$, with an absolute normalizing constant because $P\ge\log2$. Thus $b\le3k+O(1)$. The absolute small-distance theorem absorbs the additive constant as in §3. Individual components need not have a common coordinate basis or pairwise span.

**Isotropic examples.** In a split quadratic space of dimension $2d$ in odd characteristic, take a uniform maximal totally isotropic $d$-space, allowing both families. There is a coupling $(V,W)$ of this marginal with itself such that $V\oplus W=G$. Start with the complementary coordinate isotropic spaces of the hyperbolic form and act on both by one uniform isometry. The marginals agree because coordinate swap is an isometry. Transitivity follows by extending an isotropic basis $(e_i)$: choose dual partners for the polar pairing, then subtract half their symmetric Gram matrix along the $e_i$ to make the partners totally isotropic. This gives a hyperbolic basis. The same construction with a symplectic basis gives the uniform Lagrangian law in a symplectic space (basis extension follows by symplectic elimination). For either coupling $a_G\le a_V+a_W$, so $b\le a_G/2\le k$. This coupling need not match the independent labels used to generate the actual sum. The symplectic ensemble also has uniform nonzero output by transitivity on nonzero vectors. The quadratic ensemble is supported on the singular cone. In fact one can mix uniform orbits of totally isotropic spaces of arbitrary dimensions for the full split orthogonal group. Every nonzero output is then uniform on the singular vectors: writing the form as $x\cdot y$, swap the two coordinates of the hyperbolic splitting if needed, send $x\ne0$ to $e_1$ by a basis change with inverse transpose on $y$, and remove $y\perp e_1$ by a skew shear $y\mapsto y+Kx$. This proves transitivity. The zero mass is $\mathbb E p^{-\dim V}\ge p^{-d}$, so the resulting law is a mixture of the already treated maximal law and $\delta_0$. One of these two good components has weight at least $1/2$, and the constant-weight result in §2 applies. The symplectic case at arbitrary ranks follows from uniformity on all nonzero vectors. A subgroup of the isometry group with more point orbits requires its own analysis.

### All random-rank square determinantal mixtures

Let $G=M_d(\mathbb F_p)$. Choose $T\in\{0,\ldots,d\}$ with **any** law, then a uniform $T$-space $A\le\mathbb F_p^d$. The component consists of all matrices whose columns lie in $A$. Its dimension is $dT$. These are Haar mixtures on determinantal varieties and their multiscale combinations, with arbitrary dimension weights. **There is an absolute $C$ such that $b\le Ck$ throughout this family.**

Left and right multiplication by invertible matrices preserve the law and act irreducibly on the matrix space as a linear representation of the product group. For $d\ge2$, from a matrix with a nonzero entry, subtract its image under the identity from its image under a row transvection to isolate a nonzero row. A column transvection and subtraction then isolate a matrix unit up to scalar. Row and column permutations give every unit. The argument works at $p=2$ as well, and $d=1$ is immediate. Thus
$$
                 2b=\min(h,d^2P-h).                                    \tag{9}
$$
If $\mathbb ET\ge d/2$, §1 gives $b\le k$ immediately. If $\Pr(T>0)\le1/32$, then $\Pr(X\ne0)\le1/32$ and the rare-atom estimate gives $h\le5k$. [the preceding, §1](../fixed-rank/README.md)

Here is a uniform estimate for the remaining parameters. Put $f(r)=2dr-r^2$, let $T'$ be independent, and put $s=\min(d,T+T')$. With absolute error constants,
$$
 h=P\mathbb E f(T)+O(1+\log(d+1)),\qquad
 H(S)=P\mathbb E f(s)+O(1+\log(d+1)).                                 \tag{10}
$$
The lower errors in both statements are $O(1)$. To verify this, the number of $a$-by-$b$ rank-$j$ matrices is
$$
 N(a,b,j)=\prod_{i=0}^{j-1}\frac{(p^a-p^i)(p^b-p^i)}{p^j-p^i}.
$$
Count factorizations through a $j$-space and divide by its changes of basis. In particular $\log N(d,d,j)=P f(j)+O(1)$ since $\prod_{i\ge1}(1-2^{-i})>0$. Conditional on output rank, the matrix is uniform on that orbit. Given input label dimension $a$, its rank has the law of a Haar $a$-by-$d$ matrix. The probability of a rank shortfall at least $j\ge1$ from $a$ is at most $C p^{-j(d-a+j)}$. Indeed a specified $j$-space lies in the left kernel with probability $p^{-dj}$, and the number of choices is at most $C p^{j(a-j)}$ by the same product formula.

For the sum, given the two column spaces, the columns are independent Haar in their join of dimension $v$. Given dimensions $a,b$ with $a+b\le d$, the probability $a+b-v\ge j$ is at most
$$
 {a\brack j}_p{b\brack j}_p/{d\brack j}_p\le C p^{-j(d-a-b+j)} .
$$
This counts $j$-spaces in the intersection in expectation, with Gaussian binomial coefficients obtained from the matrix count. When $a+b>d$, use the annihilators to get $\Pr(d-v\ge j)\le C p^{-j(a+b-d+j)}$. In both cases the shortfall $J_0=s-v$ has tail at most $Cp^{-j(d-s+j)}$. For an integer shortfall $J_0$ from $u\le d$ with this bound (with $u$ in place of $s$), the expected loss in $P f$ is
$$
 P\sum_{j\ge1}(2(d-u)+2j-1)\Pr(J_0\ge j)=O(1).
$$
For example $P(d-u+j)\exp[-Pj(d-u+j)/2]$ is bounded absolutely and the remaining exponential is summable in $j$ uniformly for $P\ge\log2$. Apply this first to the join dimension and then to the rank of its Haar matrix. The input needs only the latter estimate. Including the rank entropy, between zero and $\log(d+1)$, proves (10).

Set $F=\mathbb Ef(T)/d^2$. From $(1-s/d)\le(1-T/d)(1-T'/d)$ one gets
$$
        k\ge d^2P F(1-F)-\log(d+1)-O(1).                              \tag{11}
$$
When $\mathbb ET<d/2$, Jensen gives $1-F=\mathbb E(1-T/d)^2>1/4$. When $\Pr(T>0)>1/32$, $d^2F\ge(2d-1)/32$. Consequently for all sufficiently large $d$, uniformly in $p$ and the weights, (11) gives $k\ge d^2PF/8$ and (10) gives $h\le2d^2PF$. Use the point subgroup. The finitely many remaining **matrix sizes** have bounded ambient rank $d^2$, so the field-uniform fixed-rank bound of the preceding applies (or use bounded torsion at $p=2$). This completes the uniform theorem. [the preceding, §1](../fixed-rank/README.md)

For example at fixed rank proportion $T/d\to x\in(0,1/2)$ deterministically, as $d,p\to\infty$, (9)–(10) give
$$
 \frac bk\longrightarrow
 \frac{\min(2x-x^2,(1-x)^2)}{2x(2-3x)} .
$$
At $x=1-1/\sqrt2$ this is approximately $0.761$. Each pair of component spaces spans at most $2dT<d^2$ dimensions. The log number of labels is $T(d-T)P+O(1)$, of the same order as the conditional input entropy $dTP$. The arbitrary-weight theorem also covers a dense component with small weight combined with a large collection of low-rank components.

### Partial spreads at the two proposed scales

For a fixed arrangement of $M$ distinct $r$-planes with pairwise zero intersection and equal weights the input entropy is exactly $h_2(p^{-r})+(1-p^{-r})\log(M(p^r-1))$. The output can depend on incidences among the joins. earlier proves that a random uniform arrangement of distinct $r$-planes, $2r<n$, $\log M\asymp rP$, $rP\to\infty$, has $b/k\to1/2$ in probability when $e_0=\min(2s_0,nP)-\min(s_0,nP)\to\infty$, $s_0=\log(Mp^r)$. This sampling model need not give a partial spread for $r>1$. The estimate gives $k=e_0+O_{\mathbb P}(1)$ and no relative conclusion at bounded $e_0$. In particular $M=p^r$ gives $s_0=2rP$ and $M\asymp p^{n/2-r}$ gives $s_0=nP/2+O(1)$ when the stated entropy-scale hypotheses hold. For a conic family in ambient rank $3r$ earlier finds limit $1/2$, and for its correlated two-colour extension the limit is $2/3$. The uniform-subset experiment below samples actual partial spreads of lines and includes the two requested scales up to integer rounding. earlier, §4

There is also a deterministic test for partial spreads at high label entropy. Put $q=p^r$ and let $L$ be the largest number of unordered pairs of distinct petals giving a particular sum of two **nonzero** vectors, one from each petal. For each pair the decomposition is unique once the petals are assigned, by disjointness. With $M\ge2$, the event of nonzero coefficients and distinct labels has probability $v=(1-1/M)(1-1/q)^2$. Conditional on that event the unordered, petal-indexed input is uniform on $\binom{M}{2}(q-1)^2$ possibilities. Its output loses at most $\log L$ nats. Thus
$$
 H(S)\ge v\log\big(\tbinom M2(q-1)^2/L\big).
$$
If $q,M\to\infty$ and $L\le(Mq)^\eta$ for a fixed $\eta<1$, this gives $k\ge(1-\eta-o(1))h$, hence a linear bound, without randomness or a joint basis. For $\log L=o(\log(Mq))$, the point upper bound and $k/2\le b$ squeeze $b/k\to1/2$. This test allows large label entropy, but it requires control of how many secants pass through an output.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 identities.py
```
