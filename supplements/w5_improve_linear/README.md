# Sampling, small doubling and a quadratic entropy bound

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. The entropy transfer uses the conditional weighted cost. The sumset logarithmic saving depends on the comparison benchmark, and the main orbit theorem supersedes this bound.

The separate Claude proof review checked the main argument with the following qualifications. Proposition 1.3 of Gowers–Green–Manners–Tao states the constant 12. The constant 6 used in the argument comes from its section 5 proof. The small-doubling threshold is unspecified, so the implied constants here are ineffective. The comparison for the sumset estimate depends on the benchmark (including the remark after the HKL theorem).

## 1. Two sampling estimates and a subspace

Work first in a finite vector space \(G\) of size \(N\), with a cone \(B\) of density \(\alpha>0\). Write \(\mu=U_B\) as a probability measure, \(T_\mu g(x)=\mathbb E_b g(x+b)\), and \(\tau_v g(x)=g(x+v)\). Products of measures in this section mean convolution or, when acting on a function, composition of these commuting operators. Norms and function inner products use uniform probability on \(G\). Fourier coefficients of measures use character expectations.

**Turning a shift-equivariant estimate into a subspace.** Use \(j=1\) or \(3\), put \(D=(j+1)B\), \(g=1_D\), \(h=\mu^j g\), \(L=\log(2/\alpha)\), and \(\lambda=8L\). Define the density
\[
              \pi=e^{\lambda h}/Z,\qquad Z=\mathbb E_G e^{\lambda h}.
\]
Here \(h=1\) on \(B\), so \(\log Z\ge\lambda-\log(1/\alpha)\). Positivity of relative entropy gives \(\lambda\langle\pi,h\rangle\ge\log Z\). Consequently, if \(Q\) is the law of a point of density \(\pi\) plus \(j\) independent samples of \(\mu\), then \(Q(D)\ge7/8\). This fixed test suffices for containment.

Suppose a tuple \(\mathbf a\) of \(s\) independent uniform samples of \(B\) gives an estimate \(h_{\mathbf a}\), defined on tuples from all of \(G^s\), with
\[
 \mathbb E_{\mathbf a} h_{\mathbf a}(x)=h(x),\qquad
 h_{\mathbf a+v}(x)=h_{\mathbf a}(x+v),\qquad
 \mathbb E_{\mathbf a} e^{\lambda(h_{\mathbf a}(x)-h(x))}\le 1+\eta^2          \tag{2}
\]
at every \(x\), where \(\eta=1/100\) and the tuple shift is diagonal. Put \(f=\sqrt\pi\) and \(f_{\mathbf a}=e^{\lambda h_{\mathbf a}/2}/\sqrt Z\). For the centered error \(U=\lambda(h_{\mathbf a}-h)\), Jensen gives \(\mathbb E(e^{U/2}-1)^2\le\mathbb E e^U-1\). Hence \(\mathbb E\|f_{\mathbf a}-f\|_2^2\le\eta^2\). At least half the tuples have error at most \(2\eta\). There are \(N^{s-1}\) diagonal orbits, so one contains at least \(N\alpha^s/2\) good tuples. Differences from one such tuple give elements of
\[
                 T=\{v:\|\tau_v f-f\|_2\le4\eta\}.
\]
Thus \(|T|/N\ge\alpha^s/2\). Both \(h\) and \(f\) are invariant. Taking this **whole** set makes \(T\) invariant even when the chosen orbit is asymmetric.

Let \(W\) annihilate \(\{\xi:|\widehat{U_T}(\xi)|\ge1/2\}\). Parseval, applied to the average over \(t\in T\) of \(\|\tau_t f-f\|_2^2\), bounds the squared Fourier mass off this spectrum by \(16\eta^2\), because the multiplier there is \(2(1-\Re\widehat{U_T})\ge1\). For each \(w\in W\), \(\|\tau_w f-f\|_2\le8\eta\) and Cauchy–Schwarz gives \(\|\tau_w\pi-\pi\|_1\le16\eta\). Convolution contracts this distance. Both \(D\) and \(D+w\) therefore have \(Q\)-mass greater than \(1/2\). They intersect, so \(W\subset D-D=2(j+1)B\).

For completeness, a nonzero functional \(\xi\) on a uniform point \(Z_T\) of \(T\) takes value zero with probability \(u=\Pr(\xi Z_T=0)\) and has equal probabilities elsewhere. Thus its character expectation is \((pu-1)/(p-1)\). On the half-spectrum its entropy deficit from \(P\) is at least \(cP\). For \(p\ge16\) use \(u\ge1/2\) and \(P-H(\xi Z_T)\ge uP-\log2\). For smaller primes apply Pinsker to the binary events, using \(|u-1/p|\ge(1-1/p)/2\). The sum of the deficits along independent functionals is at most \(\log(N/|T|)\), by subadditivity of the projected entropies and the size of the joint kernel. Choosing a basis from the spectrum proves
\[
                       \log [G:W]\ll 1+s\log(1/\alpha).                  \tag{3}
\]

**Cubic bound in \(4B\).** With \(j=1\) take \(h_{\mathbf a}(x)=s^{-1}\sum_i g(x+a_i)\). Its centered exponential moment is at most \(\exp(\lambda^2/(8s))\). Indeed for a variable in \([0,1]\) the second derivative of its log moment generating function is a tilted variance at most \(1/4\). Integrate twice and use independence. Taking \(s=\lceil C\lambda^2\rceil\) for a sufficiently large absolute \(C\) proves (2) and gives \(O(L^3)\) in (3). Fei's reversible martingale gives another way to save one logarithm. Here the single bounded test and exponential tilt suffice. [Fei, Lemma 2.10](https://arxiv.org/html/2611.38354v1) · [HKL, Theorem 2](https://arxiv.org/html/2612.03344v1)

**Quadratic bound in \(8B\).** Take \(j=3\). Draw three independent batches of \(M\) samples each, with empirical measures \(\nu_i\). For \(a\in\mathbb F_p\) define
\[
 K_{i,a}=\begin{cases}a_*\nu_i & a\ne0,\\ \mu & a=0,\end{cases}
 \qquad E_{i,a}=K_{i,a}-\mu .
\]
The subscript \(*\) denotes pushforward by scalar multiplication. Each \(K_{i,a}\) has mean \(\mu\). Translating all original samples by \(v\) translates \(K_{i,a}\) by \(av\), including at \(a=0\). Use the estimator
\[
 h_{\mathbf a}=
 \sum_{1\le i<j\le3}\mathbb E_u K_{i,u}K_{j,1-u}\mu g
       -2\mathbb E_{u,v}K_{1,u}K_{2,v}K_{3,1-u-v}g,                    \tag{4}
\]
where index averages are uniform over the entire field, and \(u,v\) are independent in the double average. These averages introduce no extra sampled coordinates. Every term shifts by the original tuple shift since its scalar coefficients sum to one. Within a term the batches are independent, so its expectation before the signed combination is \(\mu^3g\). For each batch \(i\), the expansion \(K=\mu+E\) gives exactly \(2\mathbb E_u E_{i,u}\mu^2g\) from the pair terms and its negative from the triple term. **The first-order error cancels identically**, even though the dilates of each one batch are highly dependent.

Here are the moment details. For independent empirical measures \(\nu,\nu'\) from \(\mu\), fixed \(0\le\psi\le1\), and a fixed point \(x\), put \(V=(\nu-\mu)(\nu'-\mu)\psi(x)\). Then
\[
               \mathbb E e^{zV}\le \exp(3z^2/M^2),\qquad |z|\le M/2.     \tag{5}
\]
Condition on the first batch and write \(\Delta=(\nu-\mu)\psi\). The second batch averages centered values of \(\Delta(x+b)\). They have modulus at most two. Using \(e^y\le1+y+y^2\) on \([-1,1]\) and independence gives the bound \(\exp((z^2/M)\mathbb E_b\Delta(x+b)^2)\). Move the expectation outside the exponential by Jensen. At every fixed \(y\), the preceding bounded-variable estimate yields \(\Pr(|\Delta(y)|>t)\le2e^{-2Mt^2}\) by exponential Markov. Integrating gives \(\mathbb E e^{M\Delta(y)^2}\le3\). Concavity of the power \(z^2/M^2\le1\) now gives (5). The same proof holds conditional on an independent random \(\psi\).

After cancellation, the three pair terms in (4) contribute two-error terms with total absolute weight three. The triple term contributes three two-error terms of total weight six and one three-error term of weight two. Write its third error as \(K_{3,a}-\mu\). Every resulting term has two independent errors applied to a test in \([0,1]\), possibly depending on the third independent batch. The total absolute weight, including the index averages, is at most \(3+6+4=13\). At fixed nonzero scalar indices the scaled samples are iid from \(\mu\) by cone symmetry. Any term with a zero-index error vanishes. Applying convexity of the exponential to the signed weighted sum (pad by a zero term to weight 13) and then (5) gives
\[
       \mathbb E e^{\lambda(h_{\mathbf a}(x)-h(x))}
             \le \exp(3\cdot13^2\lambda^2/M^2),\qquad 13\lambda\le M/2 .
\]
Thus (2) holds with \(M=\lceil C\lambda\rceil\) for a sufficiently large absolute \(C\). Equation (3) uses \(s=3M\), independently of \(p\), and gives \(\log[G:W]\ll L^2\). In the construction in HKL's footnote each scalar index had its own samples. The cone assumption permits the reuse in (4). [HKL, Lemmas 9–11 and footnote after (8)](https://arxiv.org/html/2612.03344v1#S4)

## 2. Small doubling, lifting, and entropy

For either \((r,\beta)=(4,3),(8,2)\) choose \(m\) minimal nonnegative with \(p^m>(|3rA|-1)/(p-1)\), where \(3rA\) denotes the \((3r)\)-fold sum. A random linear map into \(\mathbb F_p^m\) kills any specified line with probability \(p^{-m}\). Counting the nonzero directions of the cone \(3rA\) gives a map whose kernel meets it only at zero. Its image \(G'\) has size at most \(2|3rA|\), by minimality, also when \(m=0\). The map is injective on \(A\). Plünnecke's inequality gives \(|3rA|\le K^{3r}|A|\), so the image \(B\) of \(A\) has density at least \((2K^{3r})^{-1}\) in \(G'\). The preceding result gives \(W\subseteq rB\) of log-index \(O(\log^\beta(2K))\). Every \(w\in W\) has a unique representative \(s(w)\in rA\), since differences lie in \(2rA\). The defect \(s(w)+s(v)-s(w+v)\) belongs to the kernel in \(3rA\), hence vanishes. This linear section gives (1) since \(|G'|\ge|A|\). The quadratic result uses \(24A\) for the model. [Plünnecke–Petridis](https://arxiv.org/abs/1101.2532)

Here are the details transferring (1) to general invariant laws. Put \(h_X=H(X)\). For \(S=X-X'\), write \(U,U',V\) for the surprisals of the two inputs and the output. Each of \(V-U,V-U'\) is an information density under its joint law, has mean \(k\), and has expected negative part at most \(1/e\) by \(-x\log x\le1/e\). Consequently \(\mathbb E|U-h_X|\le\mathbb E|U-U'|\le2k+4/e\), and \(\mathbb E|V-h_X|\le3k+6/e\). Use \(T_0=10^5(1+k)\), input set \(E=\{|U-h_X|\le T_0\}\), and output set \(D_0=\{V\le h_X+T_0\}\), understood as sets of atoms. Both failures have probability below \(10^{-4}\). Keep \(a\in E\) with \(\Pr(a-X'\in D_0)\ge7/8\), obtaining by Markov an invariant \(A_0\) of mass \(>.99\). For each \(a,b\in A_0\), common witnesses \(x\in E\) with \(a-x,b-x\in D_0\) have mass \(>1/2\). Each atom there has mass at most \(e^{-h_X+T_0}\). Counting representations in \(D_0-D_0\), with \(|D_0|\le e^{h_X+T_0}\), gives \(|A_0-A_0|\le2e^{h_X+3T_0}\). The individual upper and lower atom bounds give \(.99e^{h_X-T_0}\le|A_0|\le e^{h_X+T_0}\). Adjoining zero to \(A_0=-A_0\) produces \(A\) with
\[
   \Pr(X\in A)>.99,\quad \log|A|=h_X+O(1+k),\quad \log K=O(1+k).
\]

For the quadratic witness \(H\subseteq8A\), we have \(\log|H|\le h_X+O(1+k)\) and \(A\) occupies \(R\le |9A|/|H|\) cosets, with \(\log R\ll(1+k)^2\). Let \(Z=X\bmod H\), with mass \(u\le.01\) outside those cosets and outside conditional entropy \(h_o\) if \(u>0\). The two membership indicators of independent inputs show \(H(Z-Z')\ge2u(1-u)h_o\). Also \(H(Z)\le\log2+\log R+u h_o\). Since \(d[Z;Z]\le k\) by data processing of \(I(X';X-X')\), these inequalities give \(H(Z)\ll1+\log R+k\), including \(u=0\). Uniformity in each coset gives the exact formula
\[
           d[X;U_H]=H(Z)+(\log|H|-h_X)/2.                               \tag{6}
\]
Thus \(b\ll(1+k)^2\). For \(k\le\epsilon_0\) the absolute small-distance theorem gives \(b\le6k\). For \(k>\epsilon_0\) absorb the constant into \(k(1+k)\). This proves the stated entropy bound. The earlier \(b\ll k\) for \(k\le cP\) also follows from this trimming: if \(p>K^4\), a point \(v\in3A\) outside \(2A\) would give \(p\) disjoint translates \(A+tv\subseteq4A\), impossible. Then \(2A=\operatorname{span}A\) and (6) costs \(O(1+k)\). For \(k>\epsilon_0\), a sufficiently small absolute \(c\) ensures the strict pivot hypothesis. [GMT, small-distance Proposition 1.3](https://arxiv.org/pdf/2306.13403) · [study 4, trimming and pivot](../w4_scalar_core/README.md)

## 3. What the linear step would require

**Covering criterion.** Up to absolute constants, the linear entropy core is equivalent to the following single-coset assertion for all cones \(A\ni0\) of doubling \(K\):
\[
  |H|\le(2K)^C|A|,\qquad \max_x|A\cap(x+H)|\ge (2K)^{-C}|A|.             \tag{7}
\]
Indeed, put \(B_0=A\cap(x+H)\) for a maximizing coset. Choose one representative in \(A\) per occupied \(H\)-coset. Their translates of \(B_0\) are disjoint in \(2A\), so \(R\le K|A|/|B_0|\). The preceding trimming, tail estimate and small-distance result imply \(b\ll k\) from (7). Conversely apply the linear core to \(U_A\), whose entropy gain is at most \(\log K\). If its distance to \(U_H\) is \(d\), (6) is also \(2d=H(\pi_H U_A)+H(U_A+U_H)-H(U_A)\), where \(\pi_H\) is the quotient. Both terms are nonnegative. Thus \(\log|H|\le\log|A|+2d\), and the most likely coset has probability at least \(e^{-2d}\). This proves (7). In particular a density increment that finds one rich coset **in the original space** would suffice. In a dense linear model the whole image space already satisfies (7). Lifting it requires controlling the inverse map.

**Iterating a large character.** In a dense cone, if a nonzero functional has kernel mass \(u\ge\delta\), restriction to that kernel multiplies the density by \(pu\) and retains fraction \(u\) of the set. With fixed \(\delta>0,\ p\ge\delta^{-2}\), each such cut pays its codimension \(P\) with at least \(P/2\) of log-density gain. Consequently an entire sequence costs at most \(2\log(1/\alpha)\) in log-index. The difficulty is the terminal set. The elementary Parseval bound on chi-square divergence from Haar after \(s\) convolutions is \(\delta^{2s-2}/\alpha\) if every nontrivial coefficient has modulus below \(\delta\). This estimate has no constant-density consequence at arbitrarily small \(\alpha\) and fixed \(s\).

There is a sharper obstruction to stopping at an empty nontrivial half-spectrum in the original space. For large primes put \(d=\lfloor p/4\rfloor\), \(Z=C(1,t,\ldots,t^{d-1})\) with uniform independent \(C\ne0,t\in\mathbb F_p\), and \(X=(U_{\mathbb F_p^d},Z)\) independently. Every nontrivial character either has zero Fourier expectation on the first factor or tests a nonzero polynomial with at most \(d-1\) roots. The scalar formula in §1 gives modulus \(<1/2\) in the latter case. Yet \(H(Z)=\log(p(p-1))\), and \(k(X)=k(Z)\sim 2P\). On distinct labels the difference determines the two signed summands up to order by independence of any four distinct Vandermonde columns. Revealing the equal-label bit costs at most \(\log2\), and the equal-label event contributes at most \(2H(Z)/p\) to the conditional input entropy. By (6), the first factor as subgroup costs \(H(Z)/2\). The point and the whole space both cost order \(dP\). The spectrum stopping rule misses the inexpensive intermediate subgroup. This example allows an exact Haar factor, which a general procedure may detect by other means.

**Fibring and the scalar label.** For complementary edge pairs at a fixed linear total with all coefficients nonzero, rescale the input columns so that all total coefficients equal one. Any edge determining the total with its disjoint complement must be proportional to the restriction of that row to the edge. On three vertices the three rows are then proportional, after common column scaling, to \((1,1,0),(0,1,1),(1,0,1)\), with determinant of magnitude two. In odd characteristic there is no signed triangle relation among these three rows. Multiplying each edge by a nonzero scalar preserves the rank. Choosing different totals separately for different edges brings a different conditioning variable into each information bound. Indeed two nonproportional totals on four independent Haar vectors in \(\mathbb F_p^d\) are independent Haar vectors by surjectivity. Even given the first total, the orbit of the second has entropy at least \(dP-\log(p-1)\). An independent Haar factor of arbitrary dimension can be appended without changing either \(b\) or \(k\) (use product additivity below). Thus co-revealing different totals can cost far more than a single scalar label, also at large \(k\). This limits that attempted repair of the four-copy argument. [the preceding, §§2, 6](../fixed-rank/README.md) · [study 4, equations (11)–(12)](../w4_scalar_core/README.md)

**A one-step estimate with invariant minimizers.** This quantifies how much of the fibring argument actually survives orbit conditioning. Set \(q(F,G)=\mathbb E_c d[F;cG]\), \(Q_p=\log(p-1)\). For invariant references \(R_1,R_2\), minimize
\[
 \tau(A,B)=q(A,B)+\eta(q(R_1,A)+q(R_2,B))
\]
over *invariant* pairs; a minimizer exists by compactness. For independent scalarizations \(\bar F,\bar G\), conditioning on both scalars gives \(q(\bar F,\bar G)\le q(F,G)+2Q_p\), since the mean component output entropy is the one in \(q(F,G)\), and input entropies only increase. For an invariant reference, conditioning just on the new scalar gives \(q(R,\bar F)\le q(R,F)+Q_p\). Thus every unrestricted fibre pair is an admissible comparison with penalty at most \((2+2\eta)Q_p\) after scalarization.

Take independent copies \(A_1,A_2,B_1,B_2\), nonzero \(t\), \(S_A=A_1+tA_2,\ S_B=B_1+tB_2\), and \(F_a=(A_1\mid S_A=a),\ G_b=(B_1\mid S_B=b)\). With \(a,b\) independently distributed as the sums, the chain rule gives
\[
 2q(A,B)=q(S_A,S_B)+\mathbb E_{a,b}q(F_a,G_b)+I_t,\quad
 I_t=\mathbb E_c I(A_1-cB_1;S_A,S_B\mid S_A-cS_B).
\]
Indeed the two independent differences can be written invertibly as the first difference and their weighted sum. Conditioning the residual entropy of the first difference further on the two sums gives the displayed information term. For any reference \(R\),
\[
 q(R,S_A)+\mathbb E_a q(R,F_a)-2q(R,A)\le H(S_A)-H(A).
\]
For the sum term, adding independent \(R\) reduces the entropy increment from the second summand by data processing. For the fibre term, output entropy is concave under averaging, while \(H(A)-H(A_1\mid S_A)=H(S_A)-H(A)\). Each term therefore costs at most half the right side above its own baseline. Compare the invariant sum pair at no penalty and the scalarized fibre pairs with the penalty just proved. Averaging over \(t\) gives
\[
 0\le\mathbb E_t I_t\le\eta[q(A,A)+q(B,B)]+(2+2\eta)Q_p
                    \le4\eta q(A,B)+(2+2\eta)Q_p .                      \tag{7a}
\]
The last inequality is the Ruzsa triangle through the opposite invariant law. This proves a small relative information bound on **one block comparison** when \(q(A,B)\gg P/\eta\). It supplies neither two more compatible edges on the same fibre nor a lower bound on the size of a minimizing distance in terms of the reference distance. It would be incorrect to infer a decrement of the original \(k\) from (7a). [study 4, unrestricted minimization](../w4_scalar_core/README.md)

A genuinely **global** additive leak would be harmless. If \(b(X)\le Ck(X)+F(p)\) uniformly in rank for invariant \(X\), apply it to \(X^{\otimes m}\), which is invariant, has \(k\) multiplied by \(m\), and has additive \(b\). To see the last claim for independent blocks, project a subgroup onto the first block and intersect it with the second. The joint coset determines the first quotient, and conditional on the entire first input its remaining entropy is exactly that of the second quotient. The chain rule and the product of the two subgroup sizes give the lower bound in (6), and a product subgroup attains it. Divide by \(m\) and let \(m\to\infty\). In particular it suffices to prove a uniform slope only for \(k\ge T(p)\), for any finite field-dependent threshold: tensor until that threshold is crossed. A divergent-ratio sequence can likewise be chosen with \(k/P\to\infty\), and a one-off \(O(P)\) cost can be made smaller than any fixed \(\eta k\). A loss per unresolved fibre or dimension has no such guarantee. The quadratic estimate leaves a factor of \(m\) after division. the preceding's shared-scalar tensor argument gives equivalence with \(b(Y)\le C D_*(Y)\) for unrestricted laws, with \(D_*=\mathbb E_{c\ne0}d[Y;cY]\) and identical \(C\). The integer-dilate inequality gives \(D_*(Y)\ll P\,d[Y;Y]\). Thus linearity would imply Goal 7(B). [the preceding, §2](../fixed-rank/README.md) · [GGMT, sums of dilates](https://afst.centre-mersenne.org/item/10.5802/afst.1839.pdf)

**Binary lower bounds and scope of the sources.** GGMT gives polynomial coset covering in characteristic two. A subspace of size at least \(|A|(2K)^{-O(1)}\) *inside* a fixed higher sumset would give the polynomial Bogolyubov conjecture (in the dense formulation, codimension \(O(\log(2/\alpha))\)). The recent papers explicitly treat it as open. There is no established quadratic lower bound for that higher-sumset conclusion in these sources. HKL Theorem 4 gives a superlinear lower bound for the stronger requirement of total-variation smoothing after a fixed number of convolutions. Its distinguishing test need not detect a missing point in the sumset. For \(2A\) alone a different obstruction really exists. In the binary cube take the Hamming ball of radius \(\lfloor n/2-\sqrt n\rfloor\), of density bounded below by the binomial central limit theorem. Its double sum has weights at most \(n-2\sqrt n\). A codimension-\(d\) subspace has a vector of weight at least \(n-d\) by setting all its information coordinates to one. This forces \(d\ge2\sqrt n\), with bounded doubling. Here \(4A\) is the whole cube for large \(n\), by partitioning the support of any vector into four sets of size at most the ball radius. [GGMT](https://arxiv.org/abs/2311.05762) · [HKL, Conjecture 1 and Theorem 4](https://arxiv.org/html/2612.03344v1)

In the precise *relative-to-\(|A|\)* formulation, a linear log-size loss really can be necessary. In \(\mathbb F_2^m\) take \(A=\{0,e_1,\dots,e_m\}\), with \(K=(1+m+\binom m2)/(m+1)\). Every element of \(rA\) has weight at most \(r\), whereas every dimension-\(d\) subspace contains a vector of weight at least \(d\) by its information coordinates. Thus \(\log(|A|/|H|)\ge\log(m+1)-r\log2=\log K-O_r(1)\) for all \(H\subseteq rA\). The dense example of an actual subspace has \(K=1\) and witnesses only the ambient codimension lower bound.

Sanders' general progression theorem and Schoen–Sisask's Theorem 1.7 on affine subspaces of \(3A\) over \(\mathbb F_5\) do not state (1) with the field-uniform log-size loss. Polcyn–Reiher–Schoen give the binary quadratic bound inside \(12A\). In their bounded-torsion extension the diagonal shift of the sum of \(\ell+1\) variables must equal the shift of one variable. Their proof of Proposition 4.1 uses \((\ell+1)u=u\) exactly when identifying the two auxiliary functions. Scalar invariance of a marginal does not imply this pointwise identity. Their Theorem 5.1 uses \(2\ell+2\) positive and as many negative summands. Formula (4) avoids this torsion step. Its cost is \(O(L)\) samples at \(O(L)\) log-density per sample. Neither this calculation nor the total-variation barrier proves a lower bound of order \(L^2\) for containment or covering. [Sanders](https://arxiv.org/abs/1011.0107) · [Schoen–Sisask](https://arxiv.org/abs/1408.2568) · [Polcyn–Reiher–Schoen, §§4–5](https://arxiv.org/html/2612.02101v1)

## 4. Large-label mixtures of non-coordinate planes

All entropies below are for a fixed arrangement of planes. The randomness of an arrangement is external to the entropy calculation. Write \(N=p^n\); the Ruzsa triangle gives \(k/2\le b\), while the point and ambient competitors give \(2b\le\min(H(X),\log N-H(X))\).

**Random \(r\)-planes, across the saturation threshold.** Select \(M\) independent uniform \(r\)-planes, with equal mixing weights, and let \(X\) be Haar on the selected component. The result also holds for a uniformly selected family of \(M\) distinct planes whenever such a family exists. Suppose \(2r<n,\ rP\to\infty,\ \log M\asymp rP\). Put
\[
               s=\log(Mp^r),\qquad a=\min(s,\log N),\qquad
               e=\min(2s,\log N)-a.
\]
Then, in probability over the arrangement, with tight additive errors,
\[
            H(X)=a+O_{\mathbb P}(1),\qquad
            k=e+O_{\mathbb P}(1),\qquad b=e/2+O_{\mathbb P}(1).         \tag{8}
\]
In particular \(b/k\to1/2\) in probability whenever \(e\to\infty\). For \(M=p^r,\ n=3r\), one gets \(k=rP+O_{\mathbb P}(1)\), exactly in the large-label range \(J=rP\). For \(n\ge4r\) with the same \(M\), the growth is \(2rP+O_{\mathbb P}(1)\). Equation (8) makes no relative-error claim when \(e\) is bounded.

*Proof.* Give each block an independent uniform injection \(L_i:\mathbb F_p^r\to\mathbb F_p^n\), and map a block vector \(z\) to \(L(z)=\sum_i L_i z_i\). For two distinct block words, conditioning on all but one differing block shows that their images collide with probability at most \(1/(N-1)\). Indeed the image of a specified nonzero block difference is uniform on nonzero ambient vectors. For a uniform source on \(t\) words the expected output collision probability is at most \(1/t+1/(N-1)\). Shannon entropy dominates negative log collision probability, hence Jensen gives an expected deficit from \(\min(\log t,\log N)\) of at most \(\log3\). The deficit is nonnegative and therefore \(O_{\mathbb P}(1)\) by Markov. For sampling distinct planes the comparisons below use at most four blocks. Their marginal frame law is that of independent frames conditioned on these plane images being distinct. For \(G_r\) possible planes this costs a factor at most \((1-6/G_r)^{-1}=1+o(1)\) in the off-diagonal collision probability, since \(G_r\ge (p^n-1)/(p^r-1)\to\infty\). Thus the same entropy estimate applies.

The input block word has one uniform label and one Haar coefficient. Except on the zero event of probability \(p^{-r}\), it is uniform on \(M(p^r-1)\) words. For the difference, except on an event of probability at most \(2p^{-r}+1/M\), there are two nonzero blocks at distinct labels, uniform on \(\binom M2(p^r-1)^2\) words. Order and signs preserve that uniformity. The two good-source log sizes are \(s+O(1)\) and \(2s+O(1)\). Conditioning on the good-event indicator gives each full output entropy at least its good entropy times the good probability. The losses are bounded by \(2s(2p^{-r}+1/M)=o(1)\). The upper bounds \(\min(s,\log N)\) and \(\min(2s,\log N)\) follow from the latent input entropies and ambient size. Subtract for \(k\). For \(b\), squeeze using the endpoint costs and \(\min(a,\log N-a)=e\). This proves (8).

**A structured arrangement in dimension \(3r\).** Let \(q=p^r\) and view \(\mathbb F_q^3\) over \(\mathbb F_p\). Take the \(q+1\) field lines through \((1,t,t^2)\) and \((0,0,1)\), with uniform component and Haar coefficient. They are \(r\)-planes; each pair spans only \(2r\) dimensions. Distinct nonzero supports are disjoint, so the exact zero mass is \(1/q\) and
\[
 H(X)=h_2(1/q)+(1-1/q)\log(q^2-1)
      =2\log q+O((\log q)/q).
\]
Every additive character is a trace character with coefficients in \(\mathbb F_q^3\), by nondegeneracy of the finite-field trace pairing. On this mixture its Fourier coefficient is the fraction of the projective conic annihilated by its coefficient vector: a nonzero coefficient vector gives at most two roots of a nonzero homogeneous binary quadratic, counting the point at infinity. Parseval gives output chi-square at most \((q^3-1)(2/(q+1))^4\). Relative entropy from Haar is at most \(\log(1+\chi^2)\) by Jensen. Thus \(k=\log q+O((\log q)/q)\), and \(k/2\le b\le(3\log q-H(X))/2\) pins down \(b=k/2+O(1/q)\). No basis makes these planes coordinate when \(q+1>3\): disjoint coordinate supports of size \(r\) in \(3r\) positions number at most three. Here \(J=\log(q+1)\) and the mean dimension-distance cost of study 4 is \(g=(1-1/(q+1))\log q\), so its estimate \(k\ge g-J\) gives no positive lower bound. One may also make all pair intersections positive-dimensional by adjoining a common independent Haar factor, with both costs unchanged. Choosing its dimension below \(r\) keeps twice the new component dimension below the new ambient dimension.

**A correlated family with positive-dimensional intersections and no common kernel.** For any two blocks \(A,B\), let \(I=I(A;B)\) and \(k_A=d[A;A]\), and similarly for \(B\). The following useful estimates tolerate dependence:
\[
 |b(A,B)-b(A)-b(B)|\le I/2,\qquad |k(A,B)-k_A-k_B|\le I.               \tag{8b}
\]
For a subgroup of the product, let \(H_1\) be its first projection and \(H_2\) its intersection with the second block. The joint coset determines \(A\bmod H_1\), and conditional on \(A\) has entropy \(H(B\bmod H_2\mid A)\ge H(B\bmod H_2)-I\). In (6) the two log sizes add, and subtracting half the joint input entropy restores \(I/2\). This gives the lower bound. A product of marginal minimizers and subadditivity of quotient entropy give the upper bound. For the growth estimate put \(S_A=A-A'\), \(S_B=B-B'\) with an independent copy of the pair. The difference from \(k_A+k_B\) is \(I-I(S_A;S_B)\), and the latter mutual information is at most \(2I\) by data processing. This also proves the same growth estimate for \(D_*\) by using the scaled differences at each \(c\).

In particular, iterating (8b) over prime-line coordinates and summing \(I(Y_i;Y_{<i})\) gives an all-dilates bound for arbitrary correlated laws:
\[
 b(Y)\ll D_*(Y)+\mathcal I,\qquad \mathcal I=\sum_i H(Y_i)-H(Y).
\]
Indeed the sum of marginal \(D_*\) is at most \(D_*(Y)+\mathcal I\), and the prime-line inequality of study 4 bounds every marginal \(b\) by its \(D_*\) up to an absolute factor. This gives a linear result whenever total correlation is \(O(D_*(Y))\) in some basis. [study 4, §4](../w4_scalar_core/README.md)

For odd \(q=p^t\), split the \(q+1\) projective conic labels into two equal classes with colors \(i=0,1\). Let \(L_0,L_1\) be the two coordinate field lines in \(\mathbb F_q^2\); denote the conic line of label \(a\) by \(V_a\). Mix uniformly the spaces \(L_{i(a)}\oplus V_a\). The component rank is \(2t\) in ambient rank \(5t\), and \(J=\log(q+1)\). Two different labels of the same color have intersection of dimension \(t\), while different colors give zero intersection. Asymptotically half the pairs have positive intersection. No common basis makes all components coordinate for \(q+1>3\): the two monochromatic intersections would be coordinate, and quotienting out their sum would give \(q+1\) disjoint coordinate \(t\)-planes in dimension \(3t\). The pair of blocks has mutual information at most \(\log2\), by conditional independence given the color. The dependence is actual, since both nonzero blocks reveal the same color.

The first marginal \(F\) has entropy \(\log q+O(1)\) by conditioning on the color. Its difference is half the law of \(F\) and half ambient Haar, giving \(k_F=\tfrac12\log q+O(1)\) by the entropy bounds for mixtures. For any \(\mathbb F_p\)-subspace \(H\), the sum of the dimensions of \(L_0\cap H,L_1\cap H\) is at most \(\dim H\). Consequently the mean of the two projected Haar entropies is at least \((t-\dim H/2)P\). Concavity and (6) give \(b(F)\ge\tfrac12\log q-O(1)\); the point gives the reverse bound. The second marginal is the uniform conic mixture above. Equation (8b) now gives
\[
     k=\tfrac32\log q+O(1),\qquad b=\log q+O(1),\qquad b/k\longrightarrow 2/3.
\]
This overlapping family is quantitatively different from a typical random arrangement, while still satisfying a linear bound.

**All planes in the Grassmannian.** Uniformly mixing *all* \(r\)-planes gives a radial law with zero mass \(v=p^{-r}\) and uniform nonzero output, by transitivity. Equivalently its law is \(\theta\delta_0+(1-\theta)U_G\) for \(\theta=(v-N^{-1})/(1-N^{-1})\). The difference has the same form with parameter \(\theta^2\). Write \(D(v)=v\log(Nv)+(1-v)\log((1-v)/(1-N^{-1}))\) and \(v'=N^{-1}+(1-N^{-1})\theta^2\). Exactly \(k=D(v)-D(v')\). For \(2r<n,\ rP\to\infty\), \(D(v)=v(n-r)P+O(v)\) and \(D(v')=o(D(v))\): indeed \(v'=O(v^2+N^{-1})\) and \(D(v')\le v'\log N\). Thus \(k\sim p^{-r}(n-r)P,\ b\sim k/2\). Even the dense case can have \(k\gtrsim P\) when the ambient rank is sufficiently large. This Grassmannian has much greater label entropy than the conic example.

## 5. Dependent Bohr constraints and their scalar cones

**A bound for correlated subsets of a Cartesian set.** Let \(Y=U_B\) for any \(B\subseteq E=\prod_i A_i\) of relative density \(e^{-\sigma}\) in \(E\). Put \(l_i=|A_i|,\ u_i=\min(l_i,p/l_i)\),
\[
       M_0=\sum_i\log u_i,\qquad
       E_0=\sum_i\log(1+(u_i-1)^2/(p-1)).
\]
Then
\[
 M_0-E_0-3\sigma\ \le D_*(Y)\ \le 2b(Y)\ \le M_0+\sigma.              \tag{9}
\]
The last bound uses as subgroup the span of coordinates with \(l_i>\sqrt p\). The quotient entropy is at most the sum of the remaining \(\log l_i\), and \(H(Y)=\sum_i\log l_i-\sigma\); insert these in (6). For any \(c\ne0\), the triangle through this or any other linear subgroup bounds \(d[Y;cY]\le2b(Y)\) when the minimizer is used.

For the lower bound fix \(c\). The difference-output probability under \(U_B\) is at most \(e^{2\sigma}\) times its value under \(U_E\) at every point. Its collision probability is therefore at most \(e^{4\sigma}\) times that for \(U_E\), which is a product of one-coordinate collision probabilities \(s_i(c)\). Take negative logs first, then average over the **one shared scalar**. Jensen bounds \(-\mathbb E\log s_i(c)\ge-\log\mathbb E s_i(c)\). Counting two input pairs gives \(\mathbb E s_i(c)=l_i^{-2}+(1-l_i^{-1})^2/(p-1)\): when both coordinate differences are nonzero exactly one scalar makes them match. Subtract \(\log l_i\); the result is \(\log u_i-\log(1+(u_i-1)^2/(p-1))\), on either side of \(\sqrt p\). Subtracting the actual joint \(H(Y)\) restores \(\sigma\), giving (9).

For \(X=CY\) with one independent uniform nonzero scalar, let \(Q_0\) be the log number of distinct component laws among \(cY\). Conditioning on scalar labels gives
\[
 b(Y)-Q_0/2\le b(X)\le b(Y)+Q_0,\qquad
 D_*(Y)-Q_0\le k(X)\le D_*(Y)+2Q_0.                                   \tag{10}
\]
For the first inequality use (6) and equality of projected entropies of all dilates; mixing changes each entropy by between zero and \(Q_0\). For the second condition on both labels in the difference and on one in the input. The average component output entropy minus \(H(Y)\) equals \(D_*(Y)\) by the uniform relative scalar. Thus if \(E_0+\sigma+Q_0=o(M_0)\), then \(k(X)\sim D_*(Y)\sim M_0\) and \(b(X)\sim b(Y)\sim M_0/2\). In particular (9) allows substantial dependence between coordinates.

There is also a quantitative unrestricted consequence of the quadratic theorem. For any \(Y\), let \(D=D_*(Y)\). Then \(b(Y)\ll D(1+P+D)\). Indeed scalarize \(Y^{\otimes m}\) with one shared scalar and apply (10) with \(Q_0\le P\). Product additivity and §2 give
\[
 m b(Y)\ll (mD+2P)(1+mD+2P)+P .
\]
If \(D>0\), take \(m=\max(1,\lceil P/D\rceil)\); then \(P\le mD\le P+D\) whenever \(D\le P\), and \(m=1\) when \(D>P\). If \(D=0\), let \(m\to\infty\). The factor depending on \(P+D\) is precisely why this use of tensor powers falls short of the linear all-dilates conjecture.

**An increasing-rank Bohr set closed under an increasing group of dilations.** Let \(D_m\le\mathbb F_p^\times\) have order \(m\), let \(\|z\|_p\) denote centered absolute residue, and define
\[
 S_R=\{z:\|az\|_p\le R\text{ for all }a\in D_m\},\qquad
 B=\{x:\ x_i,\ x_i+x_{i+1}\in S_R\text{ for every }i\bmod n\},\quad n\ge3 .
\]
The frequency set consists of all \(ae_i,a(e_i+e_{i+1})\), \(a\in D_m\), with common normalized width \(R/p\). Its linear rank is \(n\) and it contains dependent directions in every cycle. All coordinate projections equal \(S_R\) by testing one-coordinate vectors. Whenever \(1<|S_R|<p\), there are \(a,b\in S_R\) with \(a+b\notin S_R\), so \(B\) is a proper subset of the product of its projections. Both \(B\) and \(Y=U_B\) are exactly invariant under \(D_m\).

Choose \(R=\lfloor p^{1-1/(4m)}\rfloor\), with \(m^2=o(P)\), and \(n/m\to\infty\). Fixed \(m\) is allowed; for \(m\to\infty\) one can choose primes \(p\equiv1\bmod m\) sufficiently large for each \(m\). The following bounds justify every scale used here.

- Partition centered residues on each of the \(m\) frequencies into intervals of diameter at most \(R\), using at most \(2p/R\) intervals for large \(p\). The largest cell of the map \(z\mapsto(az)_{a\in D_m}\) has at least \(p(R/(2p))^m\) points; differences from one fixed point lie in \(S_R\). Thus \(\log|S_R|\ge3P/4-O(m)\), while \(|S_R|\le2R+1\) from the identity frequency.
- On \([-R,R]\) use at most six intervals of diameter \(\lfloor R/2\rfloor\). The same difference argument gives \(|S_{\lfloor R/2\rfloor}|\ge6^{-m}|S_R|\). Since \(S_{\lfloor R/2\rfloor}^n\subseteq B\subseteq S_R^n\), the log relative-density loss \(\sigma\) is at most \(mn\log6\). Partitioning \([-2R,2R]\) into at most six intervals of diameter \(R\) also gives \(|S_{2R}|\le6^m|S_R|\). The assumed scale ensures \(2R<p/2\) eventually.
- Here \(M_0=n\log(p/|S_R|)\ge n(P/(4m)-O(1))\) and \(E_0\le n\log2\). Also \(Q_0\le\log((p-1)/m)\). Thus \(E_0+\sigma+Q_0=o(M_0)\), and \(M_0/P\to\infty\).

In contrast to the typical dilate, for every \(c\in D_m\) the entropy gain equals \(d[Y;Y]\le\log(|B-B|/|B|)\le nm\log6+\sigma=O(nm)\), since \(B-B\subseteq S_{2R}^n\). This is \(o(M_0)\). In fact (9) and the pointwise upper bound \(d[Y;cY]\le M_0+\sigma\) show \(d[Y;cY]/M_0\to1\) in probability over a uniform \(c\), by Markov on the nonnegative deficit from that upper bound. Hence this non-product family has diverging \(b(Y)/d[Y;Y]\), but \(b(Y)/D_*(Y)\to1/2\), \(b(CY)/k(CY)\to1/2\), and \(k(CY)\gg P\) with a diverging ratio. Neither a growing exact stabilizer nor the dependent frequencies defeat the all-dilates bound in this family. The estimates do not classify Bohr sets with arbitrary constraints and relative-density losses.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
python3 independent_checks.py
```
