# Entropy estimates in fixed rank and structured cones

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement.

**Core verdict: OPEN in this investigation.** An unconditional bound for scalar-invariant laws is
\[
 b(X)\le (128n/3+5/2)\,d[X;X].
\]
Together with bounded-torsion PFR this excludes a divergent ratio at fixed rank or fixed characteristic. The symmetrized box at side length comparable to \(\sqrt p\) has ratio tending to \(1/2\), uniformly in rank. A dyadically symmetrized interval at the same scale on Mersenne primes has ratio tending to **1**. The scalar-invariant problem is equivalent, with the *same* optimal constant, to an all-dilates inequality for arbitrary laws. Below are the proofs and the obstruction to the proposed four-copy argument. The general dyadic Conjecture 1 also remains unresolved. Prior-art check · Finite computations

Write \(b(X)=\min_{V\le G}d[X;U_V]\), where \(U_V\) is uniform on the subspace \(V\). All entropies are in nats. Variables in a Ruzsa distance are sampled independently. Write \(k=H(X-X')-H(X)\), \(P=\log p\), and \(\pi_V:G\to G/V\). Convolution powers below always use independent summands. Full scalar symmetry makes sums and differences equidistributed. It gives identical laws for different coefficient choices **on a fixed support** of independent copies. Changing the number of nonzero coefficients can change the law.

## 1. A field-uniform theorem in fixed rank
Put \(a_V=H(X+U_V)-H(X)=\log|V|-H(X\mid\pi_V X)\). Directly from uniformity within cosets,
\[
 d[X;U_V]=\tfrac12(a_V+H(\pi_V X))
          =H(\pi_V X)+\tfrac12(\log|V|-H(X)).
\]
In particular, the point and the whole group have costs \(H(X)/2\) and \((nP-H(X))/2\). The Ruzsa triangle inequality gives \(b\ge k/2\).

For each line \(L\) put \(w_L=\Pr(X\in L\setminus\{0\})\), and write \(N_L\) for uniform noise on its nonzero points. The scalar-invariant law decomposes exactly into these laws and the zero atom. If independent noise \(Z\) is added, the entropy increment is \(I(Z;X+Z)\). Smoothing the original input by further independent noise decreases this increment by data processing. Thus two independent copies of \(N_L\) give an increment at most twice the one-copy increment. The sum of the two noises has law \(\gamma U_L+(1-\gamma)\delta_0\), where \(\gamma=1-(p-1)^{-2}\ge3/4\), by counting nonzero pairs. Concavity of entropy now gives
\[
 k\ge \sum_L w_L[H(X+N_L)-H(X)]\ge\tfrac38\sum_L w_L a_L.\tag{1}
\]
Take the span \(V\) of positive-weight lines with \(a_L\le (256/3)k\). At most \(1/32\) of the mass lies outside it by (1), including the case \(k=0\) directly. Choose a basis of at most \(n\) of these lines. Successive independent line smoothings produce \(U_V\) noise. Diminishing increments give \(a_V\le (256/3)n k\).

For completeness, if a law \(Z\) has nonzero mass \(u\le1/32\), then \(H(Z)\le5d[Z;Z]\). For \(u>0\), write \(B=(Z\mid Z\ne0)\), and \(v=\Pr(Z-Z'\ne0)\in[2u(1-u),2u]\). Conditioning on exactly one nonzero input and using entropy concavity on the nonzero output gives
\[
 H(Z-Z')\ge h_2(v)+2u(1-u)H(B).
\]
Here \(h_2\) is binary entropy. Since \(h_2(u)\le u(\log(1/u)+1)\) and \(h_2(v)\ge v\log(1/v)\), their ratio is at least \((31/16)(\log(1/u)-\log2)/(\log(1/u)+1)>6/5\). Also \(2(1-u)>6/5\). Subtract \(H(Z)=h_2(u)+uH(B)\). The zero law follows directly. This is the rare-atom estimate in study 2 §3. Apply it to \(Z=\pi_V X\). Data processing for the entropy increment gives \(d[Z;Z]\le k\) (or use homomorphism fibring). Substitution in the coset formula proves the stated theorem. The loss in this proof is the sum over a basis of the cheap lines. Neither (1) nor the small quotient mass bounds that sum by an absolute multiple of \(k\).

Even in rank one an absolute constant must be at least 1. For a law with zero mass \(1/2\) and the rest uniform on nonzero points, its entropy is \(P/2+O(1)\). The difference has nonzero mass \(3/4-O(1/p)\) and entropy \(3P/4+O(1)\). Hence \(b/k\to1\).


## 2. Tensor powers and arbitrary laws
For any law \(Y\) define \(D_*(Y)=\mathbb E_{c\in\mathbb F_p^\times}d[Y;cY]\) with uniform \(c\). The core with constant \(C\) is equivalent to \(b(Y)\le C D_*(Y)\) for unrestricted \(Y\). One direction is immediate. For the other, put \(B=Y^{\otimes N}\) (a vector of independent copies) and \(X=\lambda B\) with **one shared**, independent uniform scalar. Entropies of mixtures lie between the mean component entropy and that mean plus the label entropy. For every subgroup \(H\), all scaled components have the same projected entropy since \(H\) is linear. Thus
\[
 b(B)-\tfrac12\log(p-1)\le b(X)\le b(B)+\log(p-1),\qquad
 k(X)=N D_*(Y)+O(\log(p-1)).
\]
The latter follows by conditioning a difference on its two scalars and the input on one. These error bounds are uniform in \(N\).

For independent blocks \(A,B'\), \(b(A,B')=b(A)+b(B')\), including oblique subgroup competitors. For a subgroup \(H\) of the product let \(H_1\) be its first projection and \(H_2\) its intersection with the second summand. The joint coset determines \(A\bmod H_1\). Given the entire \(A\), its remaining entropy is \(H(B'\bmod H_2)\). The chain rule and conditioning therefore bound its entropy below by the sum of the two projected entropies. Also \(|H|=|H_1||H_2|\). The coset formula gives the lower bound and a product of minimizers attains it. Divide the preceding inequalities by \(N\) and send \(N\to\infty\) at fixed \(p\). This proves equivalence. In particular a proof may allow arbitrary competitors if it controls **all** relative scalar dilates on average. Simply replacing a conditional law by its scalar mixture changes the objective.

**Exact subgroup optimization by symmetry.** The function \(H\mapsto H(\pi_H X)+\tfrac12\log|H|\) is submodular on the subspace lattice. The pair of projections for \(H,J\) determines the projection for \(H\cap J\), and the projection for \(H+J\) is a common function of both. Entropy submodularity and the dimension formula give the claim. Minimizers are consequently closed under sums. Their sum is a minimizer fixed by every linear symmetry of the law. If the symmetry action is irreducible, then
\[
 b(X)=\tfrac12\min\{H(X),nP-H(X)\}.\tag{2}
\]
This makes the minima below genuine optima. In particular a signed-permutation invariant law has (2) for odd \(p\), since a sign flip isolates an individual coordinate and permutations move it to every coordinate.


## 3. Boxes, projective intervals, and repeated scalarization
Let \(A=[-M,M]\) have odd size \(L=2M+1\asymp\sqrt p\), let \(Y\) be uniform on \(A^n\), and set \(X=\lambda Y\). The distribution weights a projective direction by the number of box points on it. Giving all represented directions equal weight is a different experiment. Both have the symmetries for (2).

For independent \(I,J\sim U_A\), let \(h_c=H(I-cJ)\). Averaged over a nonzero scalar \(c\), the collision probability of \(I-cJ\) is exactly
\[
 L^{-2}+(1-L^{-1})^2/(p-1).
\]
Indeed two identical pairs collide for all scalars. When both coordinate differences are nonzero there is precisely one scalar giving a collision. Shannon entropy dominates collision entropy, and Jensen gives \(\mathbb E h_c\ge P-O(1)\). Conditional on both scalars the difference coordinates are independent, so
\[
 H(X-X')\ge n(P-O(1)),\qquad n\log L\le H(X)\le n\log L+\log(p-1).
\]
For \(n\ge3\) the input deficit \(F=nP-H(X)\) is at least \((n/2-1)P-O(n)\). The output deficit is \(O(n)\). Hence \(F-O(n)\le k\le F\), and \(k/2\le b\le F/2\) proves **\(b/k=1/2+O(1/\log p)\) uniformly for \(n\ge3\)**. For growing \(n,p\) this is growth of order \(n\log p\) in the difference entropy.

Here is also the borderline \(n=2\) calculation. For an additive character of nonzero frequency \(\xi\), scalar averaging gives \(\widehat\mu(\xi)=(p\Pr(\xi\cdot Y=0)-1)/(p-1)=O(1/L)\), since a line has at most \(L\) box points. The origin has mass \(L^{-2}\) and every other atom has mass at most \(1/[L(p-1)]\). Parseval gives \(\sum|\widehat\mu|^2=p^2\sum\mu^2=O(\sqrt p)\), where the origin contributes \(O(1)\). Consequently the output deficit is at most its chi-squared divergence \(\sum_{\xi\ne0}|\widehat\mu(\xi)|^4=O(1/\sqrt p)\). The input deficit is at least the binary relative entropy of the event \(X_1=0\) against Haar. Its probabilities are \(1/L,1/p\), giving \(\gg (\log p)/\sqrt p\). The same squeeze gives ratio \(1/2+O(1/\log p)\). For \(n=1\), the input has mass \(1/L\) at zero and is uniform elsewhere. The same binary lower bound applies and the output has chi-squared divergence \((p-1)((p/L-1)/(p-1))^4=O(1/p)\). This covers all ranks.

**Uniform measure on the union of the box lines.** This weighting also gives \(b/k\to1/2\) uniformly for \(n\ge2\) wherever \(k>0\). Write \(S=\mathbb F_p^\times A^n\), including zero. It has at least \(c(p-1)L^n\) elements for \(n\ge2\), with \(c>0\) depending only on the comparison constants in \(L\asymp\sqrt p\). Indeed, take the first two coordinates to be a positive coprime pair at most \(t=\lfloor\min(M,\sqrt p/3)\rfloor\). At least \((1-\sum_{d\ge2}d^{-2})t^2\gg L^2\) pairs qualify, by a union bound. Two such pairs with the same slope modulo \(p\) have integer determinant zero because its absolute value is less than \(p\). Primitivity then forces the same pair and the scalar 1. Taking arbitrary remaining coordinates gives distinct directions, each contributing \(p-1\) points.

The law \(U_S\) is pointwise at most \(c^{-1}\) times the scalarized box law because each represented point has at least one representation. Its difference law is therefore at most \(c^{-2}\) times the preceding difference law. If \(\nu\le K\mu\), relative to Haar \(u\) one has
\[
 D(\nu\Vert u)\le\log K+K(D(\mu\Vert u)+1/e).
\]
Indeed bound the positive part of \(\log(\mu/u)\) in the expectation under \(\nu\), and use \(-x\log x\le1/e\) to bound the discarded negative part under \(\mu\). Hence the union's output deficit is \(O(n)\). Its support has size at most \((p-1)L^n\), so the same deficit squeeze applies for \(n\ge3\). In rank two the union has density \(\rho\gg1\). Every nonzero Fourier coefficient is \(O(1/p)\) by scalar invariance and the bound \(p/|S|\) on the mass of a line. Therefore the output deficit is at most \(O(p^{-2})(\rho^{-1}-1)=O(p^{-2})\log(1/\rho)\) by Parseval. The input deficit is exactly \(\log(1/\rho)\), giving the limit also when the input is very close to Haar. If \(S=G\) both costs vanish; this always happens in rank one.

**Several independent scaled boxes.** Conditional on the \(t\) scalars, the \(t\)-fold sum is a product. Write \(g_t=\mathbb E H(\sum_{i\le t}\lambda_i I_i\mid\lambda_1,\dots,\lambda_t)\), meaning the mean of the component entropies. Its vector entropy lies in \([ng_t,ng_t+t\log(p-1)]\). By (2), for fixed \(p,t\), the exact high-rank limit of the ratio is
\[
 \frac{\min(g_t,P-g_t)}{2(g_{2t}-g_t)}
\]
when the denominator is positive. For \(t=2\) this tends to \(1/2\) as \(p\to\infty\). In detail, \(P-g_2=O(1)\) by the collision computation and is \(\gg P/p\) from the event \(\lambda_1=\lambda_2\), when the scalar sum has support size at most \(2L\). For four independent scalars the averaged chi-squared divergence of the conditional coordinate is \((p-1)((p/L-1)/(p-1))^4=O(1/p)\). This follows by Parseval and independence of the four Fourier factors at any fixed nonzero frequency. Thus \(P-g_4=o(P-g_2)\). This multiple-sum conclusion uses the stated order of limits. Finite tests of both choices of cone weights and the two-sum law appear in the log.

**A cone over a projective progression.** Take \(X=\lambda(1,T)\) with \(T\) uniform on \(L\) distinct slopes, for instance an interval. Its entropy is \(\log((p-1)L)\). With probability \(1-1/L\) two slopes are distinct, and conditional on these slopes their difference has entropy \(2\log(p-1)\) by invertibility of the two-column matrix. For \(L\asymp\sqrt p\) the output deficit is \(O(P/L+1/p)\) while the input deficit is asymptotic to \(P/2\). Again \(b/k\to1/2\). Exact enumeration at \(p=101,L=10\) gives 0.50581613.


## 4. Determinantal, tensor, and energy-rich subspace cones
**Square matrices.** Let \(X\) be uniform on rank \(\le r\) in \(m\times m\) matrices with \(0<r<m\). For fixed \(m,r\) and \(p\to\infty\), write \(f_j=j(2m-j)\), \(s=\min(2r,m)\). Then
\[
 \lim b/k=\frac{\min(f_r,m^2-f_r)}{2(f_s-f_r)}.\tag{3}
\]
The same expression with \(f_r/m^2\to 2\alpha-\alpha^2\) holds as \(m\to\infty\) with \(r/m\to\alpha\in(0,1)\), even at a fixed odd prime. It also holds for simultaneous growth of \(p,m\). The limiting ratio is \(1/2\) for \(\alpha\ge1/2\), and its maximum over \(\alpha\) is \(1/(8\sqrt2-10)=0.7612\ldots\), at \(\alpha=1-1/\sqrt2\). Thus making the difference live on a proper determinantal variety does change the ratio, but gives a bounded change.

For the proof, the rank-\(j\) stratum has size
\[
 N_j=\frac{\prod_{i=0}^{j-1}(p^m-p^i)^2}{\prod_{i=0}^{j-1}(p^j-p^i)}
       \asymp p^{f_j}.
\]
Count full-rank factorizations modulo changes of basis in their inner dimension. The comparison constants are absolute since \(\prod_{i\ge1}(1-3^{-i})>0\). The top stratum dominates the ball in both limits above, because the gap \(f_r-f_{r-1}=2(m-r)+1\). Both the input and output laws are uniform conditional on rank, by independent invertible row and column transformations. These transformations act irreducibly (row and column sign changes isolate a matrix unit, and permutations give every unit), so (2) applies.

Conditional on rank \(r\), sample a matrix as \(AB^t\) with independent uniform full-column-rank frames. For the difference of two such matrices concatenate the frames into two \(m\times2r\) matrices, negating the second block on one side. The result is their product with the second transposed. Before imposing the four full-frame conditions the two concatenated matrices have independent uniform entries. A random \(a\times b\) matrix misses maximal rank by at least \(h\) with probability \(O(p^{-h(|a-b|+h)})\), by the same counting formula with unequal outer dimensions and summing its tail. Conditional on first rank \(j\), the product rank is that of a uniform \(j\times m\) matrix. The four frame conditions together have probability bounded below absolutely. Thus the product rank is \(s\) with probability \(1-O_m(1/p)\) at fixed size, and is \(s-O_{\mathbb P}(1)\) at growing size. Conditioning the original ball inputs on their top strata costs a vanishing probability in the indicated regimes. Since output entropy is rank entropy plus \(\mathbb E\log N_{\rm rank}\), division by \(P\) at fixed size or \(m^2P\) at growing size proves (3). Substitution and differentiation on the two branches give the stated maximum.

**Symmetric and alternating matrices.** For fixed size the same limit (3) holds with ambient dimension \(D=m(m+1)/2\), \(f_j=j(2m-j+1)/2\) for symmetric matrices. For alternating matrices use \(D=m(m-1)/2\), \(f_j=j(2m-j-1)/2\), even ranks, and \(s=\min(2r,2\lfloor m/2\rfloor)\). Take a nonzero proper rank bound. These cases include rank-one symmetric forms, the scalar cone over the quadratic Veronese image.

Here are details of the dimension and entropy argument. For a rank-\(j\) matrix first choose its column space, in \(\asymp_m p^{j(m-j)}\) ways by counting frames, then a nondegenerate form on \(j\) coordinates in a fixed frame. Under congruence symmetric forms diagonalize in odd characteristic by choosing a vector of nonzero norm and taking its orthogonal complement. Every invertible diagonal symmetric form has a congruence orbit of size \(\gg_m p^{j(j+1)/2}\): among invertible lower triangular changes of basis the stabilizer consists only of diagonal signs, as seen by successive elimination of the first column in \(L D L^t=D\). This also bounds each orbit above by the size of the whole space of forms. Alternating forms reduce by successive choices of a pair of pairing 1 to standard symplectic blocks. Their single nondegenerate orbit has size \(\asymp_m p^{j(j-1)/2}\), since the nonzero determinant polynomial vanishes on at most \(O_m(p^{j(j-1)/2-1})\) choices of upper entries. The elementary polynomial bound used here follows by induction in the number of variables and the univariate root bound. These counts give orbit sizes \(\asymp_m p^{f_j}\) and a bounded number of orbits per rank.

Sample the rank-\(r\) input by a uniform full frame \(B\) and independent uniform nondegenerate form \(D_r\) of the appropriate type, outputting \(BD_r B^t\). Every target has the same number of representations, one per basis of its image. A maximal \(s\)-minor of the difference of two such parametrizations is a nonzero polynomial for a suitable choice of minor. For a witness put diagonal units, or consecutive symplectic pairs, on two coordinate supports whose union has the desired size, with opposite signs for the two inputs so their difference adds on overlaps. Odd characteristic preserves the overlapping blocks. The polynomial root bound gives probability \(O_m(1/p)\) of failing to reach rank \(s\), conditioning on full frames and nondegenerate forms at bounded cost. The lower ranks of the input ball have vanishing mass. Each output is uniform on its congruence orbit. Finally the action by congruence is irreducible. Averaging diagonal sign changes against a pair of coordinate signs extracts any nonzero off-diagonal entry and its transpose. Permutations give all such pairs. In the symmetric case a shear of an off-diagonal pair produces a diagonal unit by subtraction, with coefficient 2. A shear of a nonzero diagonal matrix produces an off-diagonal component. Alternating pairs already span the alternating space. This proves (2) applies and finishes the limit.

**Three-factor Segre cone.** In fixed format \(a\times b\times c\), all dimensions at least 2, sample uniform nonzero decomposable tensors (adding the origin with the uniform-set weight changes the following limits by \(o(1)\) on the scale \(P\)). Their count is \((p^a-1)(p^b-1)(p^c-1)/(p-1)^2\). With probability \(1-O(1/p)\), two inputs have independent factor pairs in every mode. The difference on this event determines the two signed summands up to interchange. Indeed the image of flattening along the third mode is a plane spanned by two simple matrices. In bases adapted to their independent row and column pairs a combination has a diagonal two-by-two block, so its only nonzero rank-one directions are the two coordinate directions. Projecting the tensor onto these two components recovers the actual summands. Conditional input entropy on this event is twice the input entropy plus \(o(P)\) by uniformity, and the output loses at most \(\log2\) there. Concavity gives \(H(X-X')=2H(X)+o(P)\). The point upper bound and triangle lower bound yield \(b/k\to1/2\).

**Unions with a sparse sumset.** A concrete tuning is the union of all coordinate \(r\)-planes in \(\mathbb F_p^n\), uniform on the union. It spans the entire space and its difference has weight at most \(2r\). If \(r/n\to\alpha\in(0,1)\), and \(n,p\to\infty\), its exact asymptotic ratio is
\[
 \frac1{2\max(\alpha,1-\alpha)}.
\]
At \(\alpha<1/2\) the support of the difference occupies a vanishing fraction of the ambient space. At \(\alpha=1/2\) the ratio reaches 1. To prove the result, compare adjacent shell sizes \(\binom nj(p-1)^j\): the ratio of shell \(j-1\) to shell \(j\) is at most \(r/((n-r+1)(p-1))=o(1)\) for \(j\le r\). Thus the mean input weight divided by \(n\) tends to \(\alpha\). For any signed-permutation invariant law of weight \(W\), its entropy is \(H(W)+\mathbb E\log\binom nW+\mathbb E W\log(p-1)\). The first two terms are \(O(n)\). If the input coordinate has nonzero probability \(z=\mathbb EW/n\), the output coordinate is nonzero with probability \(2z-pz^2/(p-1)\) by counting cancellations. Hence the leading entropies in units \(nP\) are \(\alpha\) and \(2\alpha-\alpha^2\). Apply (2).

For an arbitrary **labelled subspace mixture**, possibly with different component dimensions, there is also a criterion that does not require the differences to fill the span. Write \(X\mid J\sim U_{V_J}\), \(a=I(X;J)\), and \(\delta=\mathbb E d[U_{V_J};U_{V_{J'}}]\) for independent labels. Then
\[
 k\ge\delta-a,\qquad b\le\delta+a/2.
\]
For the first, condition the difference on both labels and use Haar uniformity on their sum. For the second, compare to a fixed component and then average its label. Mixing the first input raises output entropy by \(I(J;X+U_V)\le a\) and raises input entropy by \(a\). Thus \(\delta\ge2a>0\) implies \(b/k\le5/2\), even in arbitrarily large rank. This addresses tunings with large pairwise dimension growth relative to the information carried by the component label. Uniform measure on a union weights intersections differently from this generative model. study 2 §1 accounts for that difference for its specific polynomial-ideal cone and obtains \(b/k\to1/2\). The criterion here has no force when the label information dominates the pairwise growth, which can happen for mixtures on many lines. [study 2 proof](../dyadic/README.md)


## 5. Small order of two on Mersenne primes
Let \(p=2^k-1\) be prime and \(0<\alpha<1\) fixed. Take a centered interval of odd length \(L\asymp p^\alpha\) (a rank-one Bohr set), \(I\) uniform there, and \(X=2^J I\) with uniform independent \(0\le J<k\). The order is exactly \(k\), since smaller positive powers of two lie strictly between 1 and \(p\) for exponents below \(k\). Thus \(D_{\rm avg}=d[X;X]\). For any sequence of such primes with unbounded \(k\),
\[
 \frac{H(X)}P\longrightarrow\alpha,\quad
 \frac{d[X;X]}P\longrightarrow\alpha(1-\alpha),\quad
 \boxed{\displaystyle\frac{b(X)}{d[X;X]}\longrightarrow
        \frac1{2\max(\alpha,1-\alpha)}} .
\]
The statement is conditional only on taking an unbounded sequence of Mersenne primes. The finite bounds below apply at each individual prime. It concerns these specified invariant laws. Other invariant laws can have different ratios.

To prove it put \(c=2^j\), \(h=\log L\), \(q_j=\min(\log c,P-\log c,h,P-h)\). The single relative dilation satisfies
\[
 h+q_j-\log6\le H(I-cI')\le h+q_j+\log3.
\]
For the lower bound, each residue has at most \((1+2cL/p)(1+L/c)\) representations, by counting integer lifts and the possible second entries for one lift. Divide by \(L^2\) and take min-entropy. For example the product is at most \(6\max(1,cL/p)\max(1,L/c)\), which gives exactly the displayed minimum. This lower bound also appears in study 2 §3. For the upper bound use support size at most \(p,L^2,(1+c)L\), and \((1+2^{k-j})L\) after multiplying the difference by the inverse dilation and exchanging the summands. Here \(2^{k-j}=(p+1)/c\).

Mixing the labels gives \(h\le H(X)\le h+\log k\). The difference entropy lies between the mean of the relative-dilation entropies and that mean plus \(2\log k\). The uniform grid \(j\log2/P\) gives
\[
 \frac1{kP}\sum_j q_j\to\int_0^1\min(x,1-x,\alpha,1-\alpha)\,dx=\alpha(1-\alpha).
\]
Finally only the point and whole field are subgroup candidates. The same limits hold for the centered discrete Gaussian of width \(\sigma\asymp p^\alpha\), with mass proportional to \(e^{-|x|_p^2/(2\sigma^2)}\). For details, truncate at \(\sigma\sqrt{10k}\). Summing the decreasing Gaussian tail by an integral and lower-bounding its normalizer by the contribution from \(|x|\le\sigma\) gives tail probability \(O(e^{-4k})\). Conditioning both inputs on truncation changes their output entropy by at most \(h_2(O(e^{-4k}))+O(Pe^{-4k})\), by the mixture bounds. The truncated law has maximum atom \(O(1/\sigma)\) and support in an interval of length \(L'=O(\sigma\sqrt k)\). The same representation count with \(L'\) bounds the largest output atom by the count times \(O(\sigma^{-2})\). The upper bound uses the same four support estimates with \(L'\). Both differ from the interval estimates with \(h=\log\sigma\) by \(O(\log k)\) uniformly in \(j\), and input entropy is \(\log\sigma+O(\log k)\). This error vanishes after division by \(P\).

For \(L=2^{\lfloor k/2\rfloor}+1\), writing \(Q=k^{-1}\sum_j q_j\), the proof gives the computable bracket
\[
 \frac{\min(h,P-h-\log k)}{2(Q+\log3+2\log k)}
 \le b/k_X \le \frac{P}{4(Q-\log6-\log k)},\qquad k_X=d[X;X],
\]
when the upper denominator is positive. The rounded-out intervals for \(k=521,2203,4423\) are respectively \([0.840,1.098]\), \([0.949,1.026]\), \([0.972,1.014]\). The script also checks the Lucas–Lehmer residues for these exponents. No enumeration of the large prime cycle is needed. At smaller primes the log contains direct FFT entropies for both the Bohr and Gaussian laws.


## 6. What fails in the four-copy argument
**The signed relation and the information estimates concern different triples.** With independent copies \(A,B,C,D\), set \(S=A+B+C+D\), \(U=A+B\), \(V=A+C\), \(T=B+C\), \(W=B-C\). The proposed signed identity reads \(U-V-W=0\). With the plus sign in the question its left side is \(2(B-C)\). Replacing \(W\) by its negative corrects this. All four of \(U,V,T,W\) have the same marginal law under full scalar symmetry. The published fibring estimates (3.5)–(3.7), assuming its minimization/decrement hypotheses, concern pairs from **\((U,V,T)\)** conditional on \(S\). Each edge sum has its complementary edge sum recoverable on the same fibre. The coefficient matrix of the first three edges on \((A,B,C)\) has determinant \(-2\). Since \(S\) alone has a nonzero fourth coefficient, these three edges have no linear relation even modulo \(S\) in odd characteristic. For Haar inputs on the whole group this matrix calculation makes them jointly independent uniforms on every \(S\)-fibre. In characteristic two their triangle sums to zero. With the alternative three edges incident to one vertex, their sum equals the common total in characteristic two, which is likewise constant on its fibre.

For \(W=B-C\), its complementary two-input statistic cannot recover \(S\) together with \(W\), since the coefficients of \(B,C\) in \(S\) are equal. More generally, for a total with nonzero coefficients \(t_i\), recoverability from each edge and its disjoint complement forces that edge's coefficients to be proportional to the corresponding \((t_i,t_j)\). This follows by comparing the one-dimensional linear information on its two inputs. Rescaling columns by \(t_i^{-1}\) and rescaling each edge reduces the triangle back to the determinant \(-2\). Changing a sign of an individual input preserves its law but changes the other edges containing that input or changes the common total. Thus the symmetry does not transfer the three conditional mutual-information bounds to the signed triangle. The identity alone supplies none of the missing small-information estimates. [GGMT §§3, 7](https://arxiv.org/pdf/2311.05762)

**Conditioning and the restricted minimizer.** The restriction of a continuous \(\tau\) to invariant laws on a finite group admits a minimum by compactness. A comparison at that minimum is valid only for competitors in the restricted class. For invariant independent summands, \(\mathcal L(U\mid S=cs)=c\mathcal L(U\mid S=s)\); this is covariance across labels. For example on \(\mathbb F_5\) take \(\Pr(A=0)=1/2\) and each other mass \(1/8\). The pair sum has mass \(5/16\) at zero and \(11/64\) elsewhere. The conditional law at \(S=1\) follows by normalizing \(\Pr(U=u)\Pr(U=1-u)\). In residue order it is
\[
 (20,20,11,11,11)/73.
\]
It is not scalar-invariant. Even its translates cannot make it invariant on the prime line since it has two heavy atoms. Direct enumeration on all 625 quadruples gives
\[
 I(U;V\mid S)=I(U;T\mid S)=0.04124739,\qquad I(U;W\mid S)=0.06716755.
\]
This distinguishes the estimates, without claiming that the example is a \(\tau\)-minimizer. A three-copy approach gets the signed identity for free; dropping the fourth variable also drops the independent complementary summand used in the two-pair fibring argument. The available identities do not bound the three required new mutual informations by \(O(\eta k)\) at such a minimizer.

There is a quantitative three-copy test as well. Set \(S_3=A+B+C\). Then \((U,S_3)\) determines \((U,C)\), \((V,S_3)\) determines \((V,B)\), and \((U,V,S_3)\) determines all three inputs. The entropy chain rule gives exactly
\[
 I(U;V\mid S_3)=2k-[H(S_3)-H(X)].
\]
This can asymptotically equal the entire budget even for invariant laws. At fixed \(p\) take \(X\sim(1-e)U_G+e\delta_0\) on the prime line. Convolution powers replace \(e\) by \(e^j\), since Haar absorbs convolution. The input entropy deficit is \((p-1)e^2/2+O_p(e^3)\) by expanding \((1+t)\log(1+t)\), so both \(k\) and \(H(S_3)-H(X)\) are asymptotic to that deficit. Thus \(I(U;V\mid S_3)/k\to1\). Direct enumeration checks this identity and limit in the log. An \(O(\eta k)\) three-copy estimate would require additional hypotheses or a separate minimizer argument.

**Projective conditioning restores the marginal symmetry at a measurable cost.** Let \([S]\) denote its nonzero scalar orbit, with zero its own orbit. The distribution of \(U\) at a fixed orbit is the scalar average of one fibre. In the preceding example the nonzero-orbit law is \((80,53,53,53,53)/292\). In general the entropy gained by coarsening is exactly \(I(U;S\mid[S])\). The independent labels in the fibring inequality also carry actual scalar values. Projectivization is not an additive homomorphism; in particular it does not preserve the identity used to decompose the Ruzsa distance.

There is a sharp zero-budget test for the proposed substitution. Take independent Haar inputs on \(\mathbb F_p\). Let \(R=(U,S-U)\), \(C'=(V,S-V)\) be the complementary row and column sums. Both determine \(S\), so the chain rule gives
\[
 I(R;C'\mid[S])=H(S\mid[S])+I(R;C'\mid S)
 =(1-1/p)\log(p-1).
\]
Indeed \(U,V,S\) are independent by linear rank, hence the fine-fibre term is zero. Here \(k=0\). At \(p=5\) the new information is 1.10903549 nats. The individual Haar edges still have zero pairwise information after coarsening. What fails is the row/column information estimate that the proof would use to bound them. Joint random scaling preserves the signed relation but retains shared orientation. Independently scaling the edges preserves their invariant marginals but generally destroys the relation. The orientation cost alone can be subextensive on tensor powers, as §2 illustrates. The coefficient-rank obstruction remains for every tensor power. These facts rule out the direct substitution and leave open a different decrement or a new bound for the signed edges.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
```
