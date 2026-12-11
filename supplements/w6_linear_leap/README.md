# Obstruction to a scalar-weighted nine-cell array

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. The coefficient obstruction is for the specified array construction.

## 1. The coefficient equation, including the choice of diagonal

Use independent cells \(X_{ij}\) with \(i,j\in\mathbb Z/3\). Let \(Y_{ij}=w_{ij}X_{ij}\) with **any** \(w_{ij}\ne0\). Write \(P_i,Q_j,R_r\) for the sums of \(Y\) on row \(i\), column \(j\), and the class \(r=-i-j\bmod3\). Each family sums to the same \(T=\sum Y_{ij}\). With representatives \(0,1,2\), GGMT forms \(Z_1=\sum iP_i,\ Z_2=\sum jQ_j,\ Z_3=\sum rR_r\). These are three different readings of the same array. A scalar multiplying a cell occurs in all three readings. [GGMT (5.12)–(5.15)](https://arxiv.org/html/2404.02244v2#S5.SS2)

For the proposed \(w\), the integer row sums, column sums and sums on \(i-j=\mathrm{const}\bmod3\) all vanish. The sums on GGMT's three classes \(r=0,1,2\) are \(3,-6,3\). Reversing the column order exchanges the two diagonal directions, so this orientation issue alone is repairable. Requiring both diagonal directions in addition to rows and columns is impossible for nonzero weights at \(p>3\). Sum the four line sums through a given cell of the order-three index plane. This counts every other cell once and the chosen cell four times. Zero row sums give zero total, leaving \(3w_{ij}=0\). A cube root of unity in the field does not affect this count.

The required identity on the input space is
\[
 Z_1+Z_2+Z_3=\sum_{ij}w_{ij}\big(i+j+[-i-j]_3\big)X_{ij}=0.             \tag{1}
\]
Here brackets select the representative in \(\{0,1,2\}\). The factors in parentheses are \(0,3,6\) as integers. For instance, putting \(X_{01}=v\ne0\) and every other cell zero gives \(3v\) with the proposed weights. Testing a single cell is legitimate even for invariant laws, since independent full-support invariant inputs give this configuration positive probability. A numerical line sum instead tests an assignment where several inputs are tied.

There is an exact minimizer witness. Take all cells independent Haar on \(G\) and use Haar references. Both the ordinary and the averaged nonnegative objectives below attain zero. At \(p>3\) the coefficient vector of the defect in (1) and that of \(T\) are independent, since their ratios at \((0,0),(0,1)\) are \(0,3\). Thus the defect is uniform **on every total fibre**, with entropy \(n\log p\) and probability \(p^{-n}\) of zero. The three scalar pairwise conditional mutual informations are zero here, by surjectivity of the two nonconstant block forms and the total onto \(G^3\). At \(p=3\) the defect vanishes identically and \(w_{ij}=1\) throughout.

### Arbitrary labels and arbitrary nonzero weights

A form recovered linearly from the rows has coefficients \(w_{ij}f(i)\) for some \(f\), and likewise for columns and diagonals. Allowing the sum of the three forms to be a function of \(T\) permits a constant \(\lambda\) on the right of the coefficient equation. Indeed a linear form determined by \(T\) annihilates its kernel. After cancelling \(w_{ij}\) the complete scalar system is
\[
 f(i)+g(j)+h(-i-j)=\lambda\quad\text{for every }i,j\in\mathbb Z/3.      \tag{2}
\]
Comparing \((i+1,j-1)\) with \((i,j)\) shows that every cyclic increment of \(f\) and \(g\) is the same \(a\). Equation (2) gives that increment for \(h\) as well. Hence \(3a=0\). At \(p>3\) all three functions are constant, so their forms are determined by \(T\); at \(p=3\) there is one additional slope. In particular the list \((1,1,-2)\) cannot serve as a nonconstant cyclic labelling. Allowing the labels to depend on the revealed weight or permutation leaves (2) on every realization. An almost-sure zero identity for a mixture must hold for almost every component.

There is no extra flexibility from assigning each reading its own within-block weights **while keeping the common total recoverable from that reading**. If a scalar total of coefficients \(t_e\ne0\) is a function of the disjoint block sums, its restriction to a block annihilates the kernel of that block sum. The two coefficient rows on the block are proportional. Absorb the proportionality into its label and normalize all cell coefficients by \(t_e\). This gives precisely the form of (2), also if the scalar total was initially specified only up to a nonzero multiple.

Even nonlinear postprocessing of the three block vectors separately, conditional on \(T\), cannot restore an identity on full-support inputs at \(p>3\). The nine block-sum rows have rank seven: their only relations are the two equalities between family totals, by (2) at \(\lambda=0\). Their image is therefore the whole space of triples of block vectors with equal totals, first in one coordinate, then in \(n\) coordinates. On \(T=t\) the possible three block vectors fill a Cartesian product. If three functions of these separate arguments sum to zero everywhere on that product, varying one argument forces its function to be constant. In particular defining \(Z_3=-Z_1-Z_2\) forfeits its recoverability from the diagonal blocks. This is a support statement and does not assume statistical independence for non-Haar laws.

### How many cells would a full grid need?

Let \(E\) be a finite set of \(N\) independent input positions. Suppose a fully supported scalar total and three scalar linear forms are used. Write \(A(e),B(e),C(e)\) for the coefficients of the three forms at \(e\), divided by the total coefficient there. For each pair of forms suppose the two are read from the two respective block families of a full rectangular grid with the common total, possibly using a different arrangement for each pair. A uniform random cell has independent row and column indices. Thus the two normalized coefficient labels in that pair are independent. The same argument applies to any balanced block designs with **pairwise independent labels on the uniform cell**, including equal cell multiplicities in each intersection.

If \(A+B+C=\lambda\) identically and \(A\) takes two distinct values, the conditional law of \(C\) given \(A=a\) is the law of \(\lambda-a-B\), by independence of \(A,B\). Independence of \(A,C\) implies the distribution of \(B\) is translation-invariant under the difference of those two values. A nonzero difference generates \(\mathbb F_p\), so \(B\) is uniform. Interchanging \(A,B\) now makes \(A\) uniform, using independence of \(B,C\). Thus every pair of values of \((A,B)\) occurs exactly \(N/p^2\) times. If any label is nonconstant we may start with that label. This proves the divisibility claim. The \(p\times p\) grid with labels \(i,j,-i-j\) attains the lower bound. In particular changing the aspect ratio to \(2\times3\) cannot work. An arbitrary matrix of forms having a linear dependence is easy to write down; this theorem concerns the extra hypothesis that supplies all three informations by the grid argument. Systems with different conditional-information proofs, incomplete grids, or additional vector-valued conditioning require separate analysis. [Earlier cyclic-array obstruction, study 2 §6](../dyadic/README.md)

## 2. Audit of the entropy argument

The April and May arXiv versions both place the chain rule in §4 and the endgame in §5.2, followed by Appendix A. Neither has a numbered §6. Below, \(D(X_1,X_2,X_3)=H(\sum X_i)-\frac13\sum H(X_i)\) with independent summands. For a fixed nonzero vector \(u\), \(D_u(X)=D((u_iX_i)_i)\). [GGMT v1](https://arxiv.org/html/2404.02244v1) · [GGMT v2](https://arxiv.org/html/2404.02244v2)

| Source step | What happens with three weighted inputs |
|---|---|
| §3, Lemma 3.1(i)–(iii), Theorem 1.3 reduction, small-distance endpoint | The pair bounds use independent-sum entropy monotonicity and the Ruzsa triangle. Apply them to the actual dilated laws. The repeated-law bound in (iii) applies if the dilated laws coincide. Haar on a subspace stays Haar on that same subspace under every nonzero dilation. A zero distance to a dilated law therefore causes no new subgroup obstruction. The reduction still needs a decrement. |
| §4, (4.1)–(4.6) | Conditional \(D\) averages over separately sampled fibre labels. A common linear projection commutes with scalar multiplication. The chain rule holds for \(D_u\) with the **same** \(u\) in the image, fibre and information terms. No invariance of an individual fibre is used. |
| (4.7)–(4.9), Corollary 4.4 | Telescoping along the successive suffix-sum projections of the scaled cells is valid. One obtains the same conditional-information term of row and column vectors given their total. Dropping later nonnegative informations gives the corollary. There is no torsion calculation here. |
| §5, (5.1)–(5.4) | GGMT assume no decrement against **all** admissible tuples. Applying that assumption at each fibre and averaging gives (5.3), and permuting competitors gives (5.4). A minimizer restricted to invariant laws need not satisfy this comparison. An unrestricted ordinary minimizer with invariant references need not itself have invariant components. For the entropy-only question one may take the support set \(S=G\). |
| Proposition 5.1, (5.5)–(5.11) | If the actual cell laws in each column permute the baseline tuple and the unrestricted comparison holds, the bound is \(42\eta D\) at \(m=3\). The two conditional comparisons use suffix fibres and row sums. The reference costs telescope in the row entropy, and the column permutation gives the last bound. All these steps apply verbatim to scaled invariant cell laws under those hypotheses. For arbitrary inputs, fixed unequal weights may already spoil the column permutation. Section 3 below gives a replacement with an unrestricted averaged objective. |
| (5.12)–(5.13), Proposition 5.3 | Taking block sums, regrouping the nine cells three ways, and processing each block vector by its chosen coefficients all work. In each comparison the columns are permutations of the original three types before weighting. The three mutual-information conclusions do not use (5.14). |
| **(5.14)** | **Fails for \(p>3\)** by (1). Multiplication of a group element by a residue class modulo 3 is well-defined independently of representative exactly when 3 kills that element. Choosing representatives makes the forms well-defined but leaves a carry of 3 or 6 on individual cells. |
| Lemma 5.4(i)–(iv), (5.16)–(5.18) | For the original column statistic with representatives \(0,1,2\), the entropy bounds use the common column law, addition of independent terms, and the small integer coefficient 2. The column with coefficient zero provides fresh noise in \(T\) when bounding \(I(T;Z_2)\); the column with coefficient one supplies a copy of each input. These estimates still hold under their column-law hypotheses. An arbitrary relabelling needs a new check of those hypotheses. |
| Lemma 5.5, (5.19)–(5.20) | Entropic BSG uses \(T_1+T_2=-T_3\) to condition on the sum and to identify the three pair entropies. For the proposed forms this substitution is invalid on the total fibre. Small pairwise conditional informations alone do not imply (5.20). |
| (5.21)–(5.24) and conclusion | Summing the three informations is valid under the hypotheses of Proposition 5.3. The low-doubling competitor \(U_w\) needed in (5.22) has not been produced. Multiplying the resulting inequalities and cancelling reference costs therefore gives no decrement. With an averaged objective there is also a separate repeated-law issue in (5.23), detailed below. |

Thus failure at (5.14) is unconditional, even granting all three desired information estimates. Restricting the variational class may break the proof earlier, but fixing that restriction cannot fix (1). [GGMT §§3–5](https://arxiv.org/html/2404.02244v2#S3)

## 3. What averaging or fixing the scalar weights actually obtains

Let \(q(A,B)=\mathbb E_{c\ne0}d[A;cB]\) and \(\overline D=\mathbb E_u D_u\) for independent uniform nonzero coordinates of \(u\). For independent inputs \(V_i\), a common linear projection \(\pi\), and labels \(L_i=\pi V_i\), put \(S_u=\sum u_i V_i\). The ordinary chain rule applied after the dilations gives
\[
 D_u(V)= D_u(L)+\mathbb E_\ell D_u((V_i\mid L_i=\ell_i)_i)
                   + I(S_u;L_1,L_2,L_3\mid\pi S_u).                     \tag{3}
\]
Knowing \(u_i L_i\) is equivalent to knowing \(L_i\) at fixed \(u\). Averaging (3) gives exactly \(\overline D\) in all three multidistance slots. The last term is the mean of the displayed CMI with the scalars revealed. Refreshing the weights in only one slot of a fixed-weight identity has no such justification.

For example, if \(\mu(0)=z\) and \(\mu(x)=v=(1-z)/(p-1)\) otherwise, the fibre of the first of two iid inputs at sum \(1\) has weights proportional to \(zv\) at \(0,1\) and \(v^2\) elsewhere. For \(z\ne v\) with \(0<z<1\) and \(p>3\), dilation by \(-2\) moves one exceptional atom. The inputs are invariant, while this fibre is not. Its transport law under dilation is from label \(1\) to label \(-2\). The numerical tests measure the resulting discrepancy between two fixed multidistances at the same label.

### Nine-cell information estimate at an unrestricted minimizer

Use one common reference law \(J\). Minimize
\[
       \overline D(X_1,X_2,X_3)+\eta\sum_i q(J,X_i)
\]
over all triples of laws on \(G\), and put \(\kappa=\overline D(X_1,X_2,X_3)\) at a minimizer. Compactness gives existence. Form the order-three array with independent copies of the type \(X_i\) on row \(i\). Independently give **each cell** a uniform nonzero weight \(t_e\), reused in all three reorganizations. For any pair of GGMT block families \(P,Q,R\),
\[
             I(\text{first family};\text{second family}\mid T,(t_e)_e)
                   \le 36\eta\kappa .                                    \tag{4}
\]
In particular the sum of the three CMIs, averaged over this *one* weight array, is at most \(108\eta\kappa\). One realization attains that sum bound. Any prescribed nonzero matrix may premultiply the random weights without changing their distribution. This argument does not assert a fixed prescribed weight matrix gives (4) for arbitrary minimizing laws.

**Proof.** In any of the three layouts choose the orientation in Proposition 5.3 so that each column permutes the three types. At fixed \(t\) call the scaled cells \(Y_{ij}\), in the new layout numbered \(1,2,3\). Let \(S_{ij}=\sum_{\ell\ge j}Y_{i\ell}\), \(V_i=S_{i1}\). Corollary 4.4 bounds the block CMI by the sum of the three column \(D\)'s minus the three competitor \(D\)'s. The competitors are \((V_i)_i\) and the two tuples of independent fibres \((Y_{ij}\mid S_{ij})_i\), \(j=1,2\), averaged over the suffix labels.

In this inequality integrate over \(t\). One may first multiply every row \(i\) by an extra independent uniform \(a_i\), since the resulting entire array of weights still has the iid uniform law. Conditional on the original \(t\), this converts every competitor \(D\) into \(\overline D\) on averaging the \(a_i\). For the fibres one couples the new label to \(a_i S_{ij}\), which gives exactly \(a_i\) times the old conditional law. The same reasoning, or independence within columns, gives \(\kappa\) for every mean column \(D\). This use of extra scalars is inside an expectation. It does not change the total of just one reading in a pathwise triple.

Apply minimality to each competitor, including every realization of its independent fibre labels. After summation the right side for the expected CMI is at most \(\eta\) times the expected excess of competitor reference costs over the three columns' reference costs. These original costs are indeed \(3\sum_i q(J,X_i)\), since \(q\) ignores individual dilations. The following two fixed-weight inequalities pay this excess:
\[
\begin{split}
 \mathbb E_s q(J,Y_{ij}\mid S_{ij}=s)-q(J,Y_{ij})
    &\le \tfrac12[H(S_{ij})-H(S_{i,j+1})]\quad(j=1,2),\\
 q(J,V_i)-q(J,Y_{i3})&\le \tfrac12[H(V_i)-H(Y_{i3})].
\end{split}                                                               \tag{5}
\]
In the first line the notation means \(q\) to the indicated conditional law. Output entropy decreases on conditioning, and the input penalty changes by half \(I(Y_{ij};S_{ij})\). In the second line, smoothing the starting summand by an independent reference decreases the entropy increment from adding the other two independent cells, by data processing. Subtract the half input-entropy increment and average the reference dilation. Telescoping gives the bound \(\eta\mathbb E_t\sum_i[H(V_i)-H(Y_{i3})]\).

For a row with type indices \(v_1,v_2,v_3\), diminishing independent increments bounds its expected growth by
\[
 \sum_{j=1,2}\big[q(X_{v_3},X_{v_j})+
                          (H(X_{v_j})-H(X_{v_3}))/2\big].
\]
Here the ratio of the two cell weights is uniform even for equal types. On summing over rows the entropy corrections vanish by the column permutations. Lemma 3.1(i) averaged over the weights gives \(\sum_{l\ne s}q(X_l,X_s)\le6\kappa\). Also \(\sum_l q(X_l,X_l)\le6\kappa\), by the triangle inequality for \(q\): \(q(X_l,X_l)\le2q(X_l,X_s)\), summed over the other two indices. The triangle follows by averaging the ordinary triangle with independent relative scalars. Each of the six terms is therefore at most \(6\kappa\). This proves (4).

For fixed nonrandom weights \(D_u\) is the ordinary multidistance of a rescaled tuple. It is permutation symmetric when weights and inputs are permuted together. Fixing unequal coordinate weights and permuting only arbitrary laws changes the objective in general. Averaging removes this defect and admits the actual fibres, as (3)–(5) show. Neither choice changes the coefficient equation (2).

For the specific fixed weight vector \((1,1,-2)\), the repeated-law step does admit an absolute bound even for a noninvariant \(U\). Diminishing increments bound \(D_{1,1,-2}(U,U,U)\) by the sum of \(H(U_1+U_2)-H(U_1)\) and \(H(U_1-2U_3)-H(U_1)\) for iid copies. GGMT Lemma A.3(i) bounds their sum by \(12d[U;U]\), using the fixed integers \(-1,2\). The decisive failure for this choice already occurred at (1).

There is a second distinction in the BSG endgame. Lemma 5.5 supplies small **ordinary** \(d[U;U]\). A putative averaged analogue of (5.23) bounding \(\overline D(U,U,U)\) by an absolute multiple of that quantity is false. Take \(U\) uniform on an interval of length \(l=\lfloor\sqrt p\rfloor\) in \(\mathbb F_p\). Then \(d[U;U]\le\log2\). For two iid interval inputs, the mean over \(c\ne0\) of the collision probability of \(U-cU'\) is \(l^{-2}+(1-l^{-1})^2/(p-1)\). Count two input pairs: equal pairs collide for every scalar, and pairs differing in both coordinates collide for exactly one scalar. Shannon entropy dominates negative log collision probability, so Jensen gives \(q(U,U)\ge\log l-O(1)\). Dropping the independent third summand gives \(\overline D(U,U,U)\ge q(U,U)\). Any endgame for this objective must also address the dilates of its new competitor. [GGMT Lemma 5.5](https://arxiv.org/html/2404.02244v2#S5.SS2) · [the preceding §3](../fixed-rank/README.md)

## 4. Dense-model covering and affine extension

Let \(A\ni0\) be a cone of doubling \(K\). Use the linear model \(L:G\to G'\) with \(\ker L\cap12A=\{0\}\), \(B=L(A)\), and \(N=|G'|\le2K^{12}|A|\). Its inverse \(s:B\to A\) is homogeneous on each line. The desired covering certificate needs a coset retaining at least \((2K)^{-O(1)}|B|\) points. A large direction alone gives no such lower bound for the particular slice on which one proves agreement. [study 4 §2](../w4_scalar_core/README.md) · [earlier §3](../w5_improve_linear/README.md)

**An exact test on any slice.** Let \(E=B\cap(x+W)\). There exists an affine extension of \(s|_E\) to \(x+W\) if and only if every relation
\[
 \sum_{b\in E}\lambda_b(b,1)=0
 \quad\text{satisfies}\quad
 \sum_{b\in E}\lambda_b s(b)=0.                                         \tag{6}
\]
Indeed the proposed linear map on the augmented columns \((b,1)\) descends to their span exactly under this condition. Extend it by a basis to the augmented affine space. One can make it a section of \(L\), by choosing lifts for the missing basis directions. On the known span it already projects to the given affine argument. All relations of support at most 12 pass the test: homogeneity puts each \(\lambda_b s(b)\) in \(A\), and the sum lies in \(\ker L\cap12A\). Thus generation of the slice's relation space by relations of support at most 12 is sufficient. Dependences of larger support are genuine extra information.

**Partial agreement is precisely the existing covering problem.** A single affine section on a subset \(E_0\subset x+W\) of size at least \((2K)^{-C}|B|\) suffices. Its image lies in a coset of a subspace \(H\) of size \(|W|\le N\le 2K^{12}|A|\). This gives earlier's single-coset criterion (7), hence a polynomial cover. To see the covering directly, choose one point of \(A\) in each occupied \(H\)-coset. Adding the rich subset to these representatives gives disjoint subsets of \(2A\).

Conversely, suppose \(A_0=A\cap(y+H)\) has size \(M\ge(2K)^{-C}|A|\) and \(|H|\le(2K)^C|A|\). Put \(V=H\cap\ker L\) and \(W=L(H)\). Injectivity on \(A_0\) gives \(|W|\ge M\), hence \(|V|=|H|/|W|\le(2K)^{2C}\) and \([G':W]\le N/M\). Choose a complement of \(V\) in \(H\). One of its \(|V|\) cosets in \(y+H\) contains at least \(M/|V|\) points of \(A_0\); \(L\) on this coset is an affine bijection to \(L(y)+W\). This proves the converse with polynomial losses. The affine agreement can occupy a subset of the model slice. Extending over **every** point of \(B\) in that slice also requires (6) for the other points.

One sufficient way to upgrade partial to full agreement is that the agreeing points \(E_0\) occupy more than half of \(x+W\). Then \(E_0-E_0=W\), and every \(b\in B\cap(x+W)\) is \(a_1-a_2+a_3\) with \(a_i\in E_0\), by fixing any \(a_3\in E_0\). The four-term relation forces the extension to agree at \(b\). Polynomial relative mass in \(B\) need not supply this density threshold.

**An example with a long relation and a rich local section.** For \(p\ge13\) take \(A\) to be the union of 13 coordinate axes in \(\mathbb F_p^{13}\). Send the first 12 standard basis vectors to the basis of \(G'=\mathbb F_p^{12}\) and the last to \(\mathbf1=(1,\ldots,1)\). Every nonzero kernel vector has support 13, so its kernel meets \(12A\) only at zero. With \(u=p-1\) one has \(|A|=1+13u,\ |2A|=1+13u+78u^2\), and \(K\ge p\). In particular \(N\le2K^{12}|A|\). A global affine extension would fix the zero lift and lift \(\mathbf1\) both to the sum of the first 12 basis vectors and to the 13th. It cannot exist.

Take \(W=\{z_{12}=0\}\) in \(G'\). Its index is \(p\le K\), and \(B\cap W\) consists of 11 whole axes, of size \(1+11u\). Its inverse extends linearly by lifting these coordinates. For \(w\in W\) with 12 distinct coordinates including the last zero, subtracting any multiple of \(\mathbf1\) leaves at least 11 nonzero coordinates. Thus even after using the diagonal generator, eight axis or diagonal summands cannot represent \(w\). This verifies \(W\not\subset8B\) in a case where the inverse has a genuine global obstruction. It also shows why injectivity on \(12A\) and the density bound, applied just to the entire model, do not prove global extension.

### A quadratic lower bound for the earlier certificate

Here is a limitation with quantified hypotheses. earlier §1 uses three independent batches of \(M\) samples, an exponential-moment parameter \(\lambda=8\log(2/\alpha)\) for density \(\alpha\), and the orbit-counting lower bound \(\alpha^{3M}/2\) for the density of certified shifts. For its estimator (4) the required \(M\) is in fact \(\Omega(\log(2K))\) on a family of dense models, even for one test point. Therefore the log-loss certified by **this moment requirement followed by this counting bound** is at least of quadratic order there.

Work over \(\mathbb F_5\), put \(C=\bigcup_{i=1}^5\mathbb F_5 e_i\), and take \(A=B=C^d\) with \(L\) the identity. Then \(|C|=21,\ |2C|=181,\ \alpha=(21/3125)^d,\ K=(181/21)^d\), satisfying the model size bound. Take \(x\) with first factor of Hamming weight two and all other factors zero. The population test \(h(x)=\Pr(x+b_1+b_2+b_3\in4B)\) for iid \(b_i\sim U_B\) equals \(1-\gamma\), where \(\gamma=6\cdot4^3/21^3>0\). The only way to miss \(4C\) in the first factor is to hit the three remaining axes once each, with nonzero coordinates. The other factors are always in \(3C\subset4C\).

With probability \(21^{-3M}\) every sample in every batch has first factor zero. Recall the estimator uses three pair terms with scalar indices \((u,1-u)\) and one population sample, minus twice a triple term with indices \((u,v,1-u-v)\). At index zero the kernel uses a population sample. In a pair at most one index is zero; in a triple at most two are zero. On the displayed event there are therefore at most two potentially nonzero population contributions to the first factor of \(x\) in every term. The other factors get at most three axis contributions. Every test in the estimator equals one, and the signed estimator itself equals \(3-2=1\). Consequently the required bound of earlier (2) implies
\[
  21^{-3M}\exp(\lambda\gamma)\le
       \mathbb E\exp(\lambda(h_{\boldsymbol a}(x)-h(x)))\le1+\eta_0^2,
 \qquad
  3M\log21\ge\lambda\gamma-\log(1+\eta_0^2),
\]
where \(\eta_0=1/100\) is the moment tolerance. Since both \(\lambda\) and \(\log(1/\alpha)\) grow linearly in \(d\), the negative logarithm of the certified density \(\alpha^{3M}/2\) is \(\Omega(d^2)=\Omega(\log^2(2K))\). The inverse is linear everywhere in this very example. The lower bound measures the loss in this proof. It leaves open the possibility of a sharper shift count or a different Bogolyubov–Ruzsa argument. No argument here finds the stated polynomial-index rich affine slice in every model. [earlier §1, equations (2)–(5)](../w5_improve_linear/README.md)

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
```
