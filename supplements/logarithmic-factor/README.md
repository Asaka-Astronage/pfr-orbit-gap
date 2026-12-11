# Numerical tests and obstructions to removing the logarithm

Supplementary research draft. Finite and analytic tests have the scope given below. See the main paper for the reviewed theorem and prior-work benchmark. No separate formal grade, Lean formalization or independent ChatGPT web review is recorded for this supplement. Numerical minimization does not establish a general linear theorem.

**Verdict — CLOSE this one-wave attack.** The constant-weight searches found Haar pairs on every tested instance. The proposed merger of two four-copy estimates fails even at an exact minimizer. The harmonic entropy profile is attained by finite-field laws that satisfy the the unrestricted-cover recurrence with \(D_j\) decreasing. They can also satisfy all the specified single-block information bounds. These are obstructions to inferences from the estimates. The uniform linear orbit-averaged PFR inequality remains open here.

Throughout, \(G=\mathbb F_p^n\), \(S\le\mathbb F_p^\times\) contains 2 for odd \(p\), and \(S=\{1\}\) at \(p=2\). All logarithms in entropies are natural. Differences in \(d[F;J]=H(F-J)-(H(F)+H(J))/2\) use independent draws. Set \(q(F,J)=\mathbb E_{c\in S}d[F;cJ]\), \(Q=q(Y,Y)\), \(b(Y)=\min_V d[Y;U_V]\), and \(\kappa=q(F,J)\). Each scalar used to define an entropy is revealed. Distinct draws from the same law are independent unless explicitly conditioned. the unrestricted-cover §1 · Audit §3, item 3

## 1. Numerical minimization and what it tests
We first minimized \(\tau_\eta=\kappa+\eta P_Y\), where \(P_Y=q(F,Y)+q(J,Y)\), on \(\mathbb F_5,\mathbb F_7,\mathbb F_5^2\), then completed the prime-line sweep. The weights were \(1/10,1/20,1/50\). Every odd prime from 3 through 127 was included. Each line used \(S=\langle2\rangle\) and also the full scalar group when distinct. Tests used intervals of length \(\max(2,\operatorname{round}\sqrt p)\). For the nine highlighted primes we also used \(0.65\delta_0+0.35U_S\). The three plane laws were uniform on two points of a line, uniform on the triangle \(\{(0,0),(1,0),(0,1)\}\), and an 85:15 mixture of uniform laws on the horizontal line and the parabola \(z=x^2\).

The benchmark is the exact Haar-pair minimum \(2\eta b(Y)\). Translations preserve all costs. In fact \(q=0\) precisely for translates of Haar on a common subspace. To see this, the \(c=1\) summand must vanish. Then \(H(F-J)=H(F)=H(J)\) and observing the difference gives no information about either input separately. Thus the difference law is each input law up to reflection/translation and is invariant under the support differences of each input. The generated subspace contains the translated supports, proving the assertion. In the benchmark we enumerated all subspaces, using \(d[Y;U_V]=H(Y\bmod V)+(\log|V|-H(Y))/2\).

| Group and reference, \(S=\langle2\rangle\) | Scalar group order | Best Haar direction | Searched \(\tau_{0.1}\) |
|---|---:|---|---:|
| \(p=3\), interval | 2 | whole line | 0.04054651 |
| \(p=5\), interval | 4 | point | 0.06931472 |
| \(p=7\), interval | 3 | whole line | 0.08472979 |
| \(p=11\), interval | 10 | point | 0.10986123 |
| \(p=13\), interval | 12 | whole line | 0.11786550 |
| \(p=17\), interval | 8 | point | 0.13862944 |
| \(p=31\), interval | 5 | whole line | 0.16422277 |
| \(p=61\), interval | 60 | whole line | 0.20314323 |
| \(p=127\), interval | 7 | point | 0.23978953 |
| \(\mathbb F_5^2\), two points on a line | 4 | point | 0.06931472 |
| \(\mathbb F_5^2\), triangle | 4 | point | 0.10986123 |
| \(\mathbb F_5^2\), noisy line | 4 | horizontal line | 0.05620380 |

Each search optimized two independently varying probability vectors. We used normalized squares of real amplitudes, FFT convolutions for each scalar separately, analytic derivatives and L-BFGS. The parametrization covers the two closed simplices. A zero amplitude can lock a face, so the starts included independently drawn full-support laws, perturbations of the reference and a perturbed point mass. The plane had an additional perturbed best-subspace start. The winning column is from optimization runs, with the exact Haar evaluations recorded separately. Independent direct convolutions and directional finite differences checked the objective and gradient. [Optimizer](experiment.py) · [Direct checks](checks.py)

Across the 186 main instances, 428 of 939 starts reached the best Haar value with \(|q|<10^{-8}\), and 933 reported solver convergence. Every instance had a hit. The largest absolute discrepancy in the recorded winning objective was \(1.1\times10^{-13}\) or less, and the largest winning \(|q|\) was below \(9\times10^{-14}\). A run can converge in a worse basin. Each tested \(\eta\) gave the same winning direction in the displayed interval cases. These data give feasible upper bounds on the minimum. They do not certify globality for general intervals or measure an asymptotic critical weight. [Small groups](small.csv) · [Prime sweep](sweep.csv) · Checks and counts

### 1.1 A certified global control, and a non-Haar stationary point

For 141 further weight/group instances we used \(Y=(1-a)\delta_0+aU_V\), \(a=0.6\), with \(V\) the prime line or the horizontal line in the plane. Here every global minimizer is exactly a pair of coset uniforms on \(V\), at **every** \(\eta>0\). Write \(Z=F\bmod V\). Conditioning on the mixture bit and using concavity gives
\[
 q(F,Y)-d[U_V;Y]\ \ge\ \tfrac12 H(Z)+(a-\tfrac12)(\log|V|-H(F\mid Z)).
\]
Indeed \(H(F-cY)\ge(1-a)H(F)+a[H(Z)+\log|V|]\). The two nonnegative terms vanish together only for Haar on one coset. Apply the same bound to \(J\) and use \(\kappa\ge0\). All 141 independent optimization cases reached the certified minimum. [Control data](control.csv)

A positive-cost **stationary point** can coexist with this global certificate for arbitrarily small weights. Take \(p=5,V=G\), and put \(F=J=\mu_s=(1-s)\delta_0+sU_G\). At \(s=1/2\), \(q(\mu_s,\mu_s)=\tfrac25\log2\), from \(\mu_s*\mu_s=\mu_{2s-s^2}\). At \(s=0,1\) the whole objective is at most \(\eta\log5\). For \(0<\eta\le1/10\) the restricted objective therefore has an interior maximum with positive \(q\). At that point exchange symmetry makes its two first variations equal. Multiplicative symmetry makes each gradient constant on nonzero residues. The single radial derivative thus tests the only invariant tangent direction, and its vanishing makes both full-simplex gradients constant on all residues. This is a genuine interior stationary pair. It gives no upper bound on the weight at which global Haar optimality fails.

### 1.2 The critical weight has a precise global meaning

For fixed \(G,S,Y\), Haar ceases to be optimal above
\[
 \eta_*=\inf_{\,P_Y<2b(Y)}\frac{q(F,J)}{2b(Y)-P_Y},\qquad \inf\varnothing=+\infty.
\]
This follows by comparing each affine function of \(\eta\) with \(2\eta b(Y)\). Below the threshold every minimizer has \(q=0\). A tie at the threshold is possible. An individual competitor beating the line would suffice to disprove collapse for that instance.

Uniform positivity of this threshold over the whole class is **equivalent, up to absolute constants**, to the stated linear theorem. If a Haar pair minimizes at fixed \(\eta\) for every \(Y\), compare with \((Y,Y)\) to obtain \(2\eta b(Y)\le(1+2\eta)Q\). Conversely suppose \(b(X)\le Cq(X,X)\) for every law in the class. The averaged triangle inequality follows by inserting an independently scaled middle law into the ordinary triangle inequality. Hence \(q(F,F)\le2\kappa\). Take \(U=U_V\) with \(d[F;U]=b(F)\le2C\kappa\). Then \(d[J;U]\le\kappa+d[F;U]\). Triangulating both reference terms gives
\[
 2b(Y)-P_Y\le d[F;U]+d[J;U]\le(4C+1)\kappa .
\]
Every \(\eta<1/(4C+1)\) forces all global minimizers to have \(q=0\). In particular the full-scalar prime-line inequality in study 4 already gives an absolute positive threshold on **that** class, without specifying the three numerical weights. The result for unrestricted rank and admissible \(S\) would include GGMT at \(p=2\). study 4 §4 · [GGMT](https://arxiv.org/html/2311.05762v2)


## 2. Four copies and the common conditioning variable
Use independent \(A_1,A_2\sim F\) and \(B_1,B_2\sim J\). Write \(L_t=A_1+tA_2\), \(M_t=B_1+tB_2\), \(U_c=A_1-cB_1\), \(T_{t,c}=L_t-cM_t\). Define \(I_{t,c}=I(U_c;L_t,M_t\mid T_{t,c})=I(U_c;L_t\mid T_{t,c})\).

For each fixed \(t\ne0\), chain rule on the two independent differences gives the study 4 identity
\[
 2\kappa=q(L_t,M_t)+\mathbb E_{l,m}q(A_1|L_t=l,B_1|M_t=m)+\mathbb E_c I_{t,c}.
\]
Here the two arguments of the middle \(q\) are independently drawn fibre laws. At a minimizer, comparing both competitors with the minimizing pair bounds the last term by
\[
 \eta\,[H(L_t)-H(F)+H(M_t)-H(J)].
\]
For the sum competitor this uses data processing for the entropy increment under reference smoothing. For the fibre competitor it uses concavity of the smoothed output entropy and \(I(A_1;L_t)=H(L_t)-H(F)\). Each costs at most half the corresponding increment. For \(-t\in S\), \(H(L_t)-H(F)=d[F;-tF]\le2\kappa\), by the ordinary triangle through \(cJ\) and averaging \(c\). The same holds for \(J\). Thus the \(4\eta\kappa\) bound works even for fixed signed \(t\in -S\), averaged over \(c\). If \(-1\notin S\), the original positive-sign \(t\in S\) still gives \(16\eta\kappa\) by \(d[F;-tF]\le d[F;-F]+d[F;tF]\le8\kappa\), using \(d[F;-F]\le3d[F;F]\). In particular the full-scalar calculation does not justify a pointwise \(4\eta\kappa\) bound for each prescribed \(c\). Also \(-1\) may be absent, as it is in \(\langle2\rangle\) at 7. study 4 §6 · [Sum-difference inequality](https://arxiv.org/html/2512.11217v2#A1)

### 2.1 Two different scalar choices can destroy the estimate on the joined fibre

Take \(F=J=Y=U_G\), an exact zero-objective minimizer for all \(\eta\). Choose \(t_1\ne t_2\) and \(c_1\ne c_2\), all nonzero, and write \(T_i=T_{t_i,c_i}\). Each \(I_{t_i,c_i}\) is zero: the three forms \((T_i,U_{c_i},L_{t_i})\) have rank three on four independent Haar inputs. But the crossed comparison satisfies
\[
                  I(U_{c_1};L_{t_2}\mid T_1,T_2)=\log|G|.
\]
Indeed the same mixed total has the two expressions
\[
 T_{t_2,c_1}=(1-t_2/t_1)U_{c_1}+(t_2/t_1)T_1
             =(1-c_1/c_2)L_{t_2}+(c_1/c_2)T_2 .
\]
On the joined fibre each crossed variable determines the other. The first remains uniform there: the rows of \((T_1,U_{c_1})\) span the two \(c_1\)-difference rows, and \(T_2\) is outside that span. Given either \(T_1\) or \(T_2\) alone the crossed pair is independent, by rank three in either case. The positive joint-fibre cost therefore also exhibits the failure of conditioning monotonicity for the very same pair. Choosing \((t_1,c_1)=(1,1)\), \((t_2,c_2)=(2,2)\) gave \(1.6094379124\) and \(1.9459101491\) by direct enumeration at 5 and 7. Verification

Coarsening to a shared label has a different problem. Two nonproportional normalized total rows have independent uniform outputs on these Haar inputs. Any deterministic statistic recoverable from each total separately must therefore be constant. Randomizing \(t,c\) independently of the copies and revealing the choices leaves these facts valid on each distinct-label event. A correlated label selection can arrange one common total, e.g. \(T_{t_2,c_1}\) for the crossed pair. It then supplies one block again.

### 2.2 Signed and nonlinear readings of a single common fibre

Fix a nondegenerate linear total and absorb its four nonzero coefficients into four coordinates \(x_i\), so \(T=\sum_i x_i\). For any split into two complementary pairs, linear edge readings which recover \(T\) from the two readings must be proportional on their own pair to the corresponding partial sum. This follows by matching coefficients on the disjoint supports. More generally, if each reading takes values in \(G\) and the pair of readings determines \(T\), fixing the complementary inputs shows that each reading determines its partial sum. There are \(|G|\) possible partial sums, so such a reading is a bijective recoding of that sum. The three complementary splits, modulo \(T\), are thus represented by
\[
       E_2=x_1+x_2,\quad E_3=x_1+x_3,\quad E_4=x_1+x_4.
\]
For odd \(p\), \(2x_1=E_2+E_3+E_4-T\), and then \(x_i=E_i-x_1\) for \(i>1\). The three edge values consequently range independently over \(G^3\) on every Haar total fibre. Even three arbitrary nonlinear readings \(f_i(T,E_i)\) whose sum vanishes on that fibre must each be constant there, by varying one edge at a time. This includes changes of signs and translations depending on the total and the revealed scalars. At \(p=2\) the displayed equation instead gives a relation modulo \(T\), exactly the distinction the GGMT endgame uses. This addresses nonlinear postprocessing of the complementary readings, without a cell-count or full-grid argument. [GGMT §§3, 7](https://arxiv.org/html/2311.05762v2) · Scope of the earlier obstruction

One can always set \(W=U_c-L_t\) and get a signed identity. Which estimate controls the other two CMIs? Take \(F=U_G,J=\delta_0\). Every \(I_{t,c}=0\), since \(L_t=T_{t,c}\), while \(I(U_c;W\mid T_{t,c})=\log|G|\) and \(\kappa=\tfrac12\log|G|\). This example tests the information implication alone. At a true minimizer comparison with \((F,F)\) and \((J,J)\) additionally requires \(2\kappa\le q(F,F)+q(J,J)\), which excludes this example. Further, a BSG step returning ordinary small self-distance on one fibre still needs an averaged comparison. A uniform interval of length \(L\) has \(d[X;X]\le\log 2\). At full scalars and \(L^2=o(p)\), all but \(O(L^2)\) slopes are injective on interval pairs, so \(q(X,X)\ge(1-o(1))\log L\). A bound in ordinary distance cannot simply be substituted into \(\tau_\eta\).

### 2.3 Even uniformly tiny block CMIs allow positive self-distance

Fix \(p=5\), let \(F=J=B_\beta=(1-\beta)U+\beta\delta_0\), and send \(\beta\downarrow0\). Each nontrivial Fourier coefficient equals \(\beta\). The entropy deficit from Haar is \(\Theta(\beta^2)\) by Taylor expansion around the positive uniform vector. The difference has nontrivial coefficients \(\beta^2\), so \(\kappa_\beta=\Theta(\beta^2)\).

The kernel of \((T_{t,c},U_c,L_t)\) on four inputs is one-dimensional with every entry of a generator nonzero: up to a common factor the kernel vector in \((A_1,A_2,B_1,B_2)\) is \((c,-c/t,1,-1/t)\). Consequently every nonzero linear combination of its three rows involves at least two inputs. The squared Fourier coefficients of the three-output law sum to \(O_p(\beta^4)\) away from zero. Parseval and \(D_{\rm KL}\le\log(1+\chi^2)\) bound its entropy deficit from uniform by \(O_p(\beta^4)\), uniformly over all nonzero \(t,c\). This also bounds \(I_{t,c}\), since subtracting the CMI from the joint deficit gives a sum of marginal and conditional deficits. In particular \(\max I_{t,c}/\kappa_\beta\to0\), even with identical input laws. These laws are competitors for which the one-block information conclusion holds, without any assumption of minimality. Section 3.3 combines this example with the recurrence.


## 3. The entropy sum and the scale of the Fourier argument
Write \(h_j=H(\sum_{i=1}^j a_iF_i\mid a_1,\ldots,a_j)\), so entropy is averaged over fixed coefficient lists, and \(\delta_j=h_j-h_{j-1}\). the unrestricted-cover (1) does telescope exactly:
\[
 D_N\le\kappa+\tfrac{\lambda}{2}
       [(h_N^F-H(F))+(h_N^J-H(J))].
\]
There are two uses of the growth estimate. The product controls \(D_j\), leading to the reference cost \(O(Q/\lambda)\). The collision lower bound in §1.3 also charges \(h_r^F-H(F)\) in its exponent, even if \(D_j\) is already bounded. The following laws distinguish the two uses.

### 3.1 The exact single-spike calculation

Let \(\mu_e=(1-e)\delta_0+eU_{\mathbb F_p}\), \(v=(1-1/p)e\), and \(H_2\) denote binary entropy. Put
\[
 f_p(e)=H_2(v)+v\log(p-1),\qquad e_j=1-(1-e)^j.
\]
Every scalar fixes \(\mu_e\), and the sum is uniform as soon as any independent mixture bit selects Haar. For \(F=J=Y=\mu_e\) the identities are
\[
 h_j=f_p(e_j),\quad Q=f_p(e_2)-f_p(e),\quad
 D_j=f_p(e_{2j})-f_p(e_j),\quad h_N-H(F)=f_p(e_N)-f_p(e).
\]
In particular, at fixed \(p\), \(Q=(1-1/p)e\log(1/e)+O_p(e)\). At \(j\sim1/e\), the gain tends to \(f_p(1-\exp(-1))>0\). At \(j\) of order \(\log(1/Q)\) the same formula gives growth of order \(Q\log(1/Q)\): \(e_j\sim je\) and \(\log(1/(je))\sim\log(1/e)\). The prescribed the unrestricted-cover horizon stays bounded as \(Q\to0\), so this small-\(Q\) calculation does not force its large-\(Q\) logarithm. At \(p=5,e=0.001,j=1000\), the exact formula gives \(Q=0.00649750\) and gain \(213.42\,Q\). Check

There is also a large-\(Q\) regime on a single prime line. Take \(p\to\infty\), \(e=1/\log\log p\), \(j=\lceil1/e\rceil\). The entropy formula, equivalently \(e\log p\le f_p(e)\le e\log p+H_2(e)\), gives \(Q\sim e\log p\) and gain \(\sim(1-\exp(-1))\log p\), of order \(Q\log Q\). Here \(D_2/Q\to2\). Equation (1) with \(F=J\) would require \(D_2\le(1+\lambda)Q\), since \(\delta_2=Q\). Thus this example actually fails a necessary minimizer test at every fixed \(\lambda<1\) for sufficiently large \(p\). Its nontrivial Fourier eigenvalue \(1-e\) also shows exactly why dilations need not give a uniform spectral gap.

### 3.2 A harmonic profile satisfying the recurrence even at \(\lambda=0\)

**Proposition.** On \(\mathbb F_5^n\) there are full-scalar-invariant \(F=J=Y\), with \(Q\) arbitrarily large, for which \(D_j\) is nonincreasing at every \(j\ge1\), yet \(\delta_j\asymp Q/j\) up to the entire the unrestricted-cover horizon. In particular \(h_N-H(F)\asymp Q\log N\). The constants are absolute.

**Construction.** Set \(\rho_x=\exp(-x)\delta_0+(1-\exp(-x))U_{\mathbb F_5}\) and \(g(x)=H(\rho_x)\). Convolution adds the parameters. For an integer \(m\ge2\) let \(X_m\) have independent coordinates of laws \(\rho_{2^\ell}\), \(-m\le\ell<m\). Any list of nonzero scalars gives the same product law for the sum of \(j\) copies. With \(\alpha=2^{-m}\), \(R=2^m\),
\[
 h_j=\sum_{\ell=-m}^{m-1}g(2^\ell j),\qquad
 D_j=h_{2j}-h_j=g(Rj)-g(\alpha j).
\]
The cancellation in the second identity is exact. For \(0<y<1\), \(f_5(y)\) is strictly increasing and concave (the law is affine in \(y\) and moves toward Haar). Thus \(g'(x)=\exp(-x)f_5'(1-\exp(-x))>0\) and
\[
 \frac{R g'(Rj)}{\alpha g'(\alpha j)}
 \le (R/\alpha)\exp(-(R-\alpha)j)\le1\qquad(j\ge1).
\]
The last inequality holds since \(2^m-2^{-m}\ge2m\log2\) for \(m\ge2\). This proves monotonicity. For \(1\le j\le2^m\),
\[
        c_0:=g(4)-g(1)>0,\qquad c_0\le D_j\le\log5 .
\]
In particular \(c_0\le Q=D_1\le\log5\). Concavity of \(h_j\) as a function of \(j\) follows from the displayed derivative for \(g\). Hence \(D_j=\sum_{i=j+1}^{2j}\delta_i\le j\delta_j\). In the other direction use \(t=\lfloor j/2\rfloor\) and \(\delta_j\le D_t/t\le3\log5/j\) for \(j\ge2\). These bounds prove the claimed two-sided profile on this family, with constants independent of \(m\).

Take \(k\) independent copies of the entire product. All the entropies and \(D_j\)'s multiply by \(k\), so \(c_0 k\le Q\le k\log5\). Choose \(m\) so that \(2^m\ge\lceil10^7(1+k\log5)^2\rceil^4\). This covers the stated \(N(Q)\) with room to spare. Summing the lower bound on \(\delta_j\) proves the proposition, even if the sum is taken in dyadic or variable-length steps. For example at \(p=5,m=12,k=1\), \(D_{4096}/Q=0.13396\), yet \((h_{4096}-h_1)/Q=10.2693\). Direct numerical checks

### 3.3 Simultaneous obstruction to using just the estimates from both waves

Fix any \(0<\eta\le1/10\). The product in §3.2 can also satisfy **every** \(I_{t,c}\le\eta Q\) at the same time as \(D_j\) decreases and \(h_N-H(F)\gg_\eta Q\log N\).

Start with \(k\) copies of \(X_m\) and call their distance \(Q_0\). For any fixed \(t,c\ne0\), the fixed-scalar fibring identity bounds their CMI by \(2Q_0\), since both comparison distances are nonnegative and these input laws are invariant. Adjoin \(M\) independent coordinates of the identical law \(B_\beta\) from §2.3 to each of \(F=J=Y\). Choose \(\beta=\beta(\eta)>0\) small enough that each such coordinate has \(I_{t,c}\le\eta\kappa_\beta/2\) for every \(t,c\) and \(r=-\log\beta\ge\log2\). Take \(M=\lceil4Q_0/(\eta\kappa_\beta)\rceil\). For fixed scalars the joint laws of the four-copy data factor over coordinates, so the CMIs add:
\[
 I_{t,c}^{\rm total}\le2Q_0+\tfrac\eta2 M\kappa_\beta
        \le\eta M\kappa_\beta\le\eta Q,\qquad Q=Q_0+M\kappa_\beta .
\]
Each added coordinate has \(D_j=g(2rj)-g(rj)\) decreasing for \(j\ge1\), by the same derivative ratio bounded by \(2\exp(-rj)\). It contributes nonnegative entropy growth. Now \(Q\le(1+4/\eta)k\log5+\kappa_\beta\). Choose \(m\) using this upper bound in the horizon formula, independently of the subsequent value of \(Q_0\). The original \(k\) copies still give \(\delta_j\ge c_0 k/j\gg_\eta Q/j\) up to \(N(Q)\). This proves the assertion for arbitrarily large \(Q\).

These examples meet (1), the dyadic comparison and even pointwise versions of the proposed small-information tests. They obey \(F=J\), so comparison of the two diagonal pairs also gives equality. For their chosen reference \(Y=F=J\), one can explicitly disprove minimality when \(m\) is large. Replace the fastest coordinate of both competitors by Haar, keeping all other coordinates. Costs add across the independent coordinates even with the same scalar. With \(\beta=\exp(-2^{m-1})\), the old contribution is \((1+2\eta)\kappa_\beta\) and the new one is \(\eta(\log5-H(B_\beta))\). Their ratio (new divided by old) tends to \(\eta/(1+2\eta)<1\) by §2.3. In particular the inference “the known estimates imply \(h_N-H(F)=O(Q)\)” is false. Whether a new consequence of global minimality bounds the growth remains unresolved. At fixed \(p=5\) the bounded-torsion theorem is already compatible with a linear subgroup distance for these laws. Large convolution growth and large subgroup distance are different claims.

### 3.4 The constant-weight recurrence also permits growth of \(D_j\) itself

The preceding examples isolate the collision-exponent cost. A variant isolates the product bound in §1.1 of the unrestricted-cover. For any fixed \(0<\lambda<1\), choose an integer \(B\ge2\) with \(1/B\le\lambda\), and set \(u=1+1/B\). Give coordinate \(\ell\) of \(X_m\) multiplicity \(w_\ell=A u^{-\ell}\), where \(A=[B(B+1)]^m\) clears all denominators. These are again actual scalar-invariant laws with \(F=J=Y\). Now \(h_j=\sum_\ell w_\ell g(2^\ell j)\). Shifting the index gives
\[
 D_j=(u-1)h_j+w_{m-1}g(Rj)-u w_{-m}g(\alpha j).
\]
The last two terms taken together are nonincreasing for \(j\ge1\), by the derivative comparison in §3.2 and \(w_{m-1}\le u w_{-m}\). Thus **(1) holds**: \(D_j-D_{j-1}\le(u-1)\delta_j\le\lambda\delta_j\) for \(j\ge2\).

Nevertheless \(Q=D_1\asymp_u A\). The coordinate \(\ell=0\) gives the lower bound. For the upper bound divide by \(A\) and sum \(u^{-\ell}[g(2^{\ell+1})-g(2^\ell)]\). For \(\ell\ge0\) bound the bracket by \(\log5\). For \(\ell<0\) it is \(O((1+|\ell|)2^\ell)\) by the exact spike entropy. Both series converge since \(1<u<2\). At \(j=2^m\), the single coordinate scale \(\ell=-m\) contributes \(A u^m[g(2)-g(1)]\) to \(D_j\). Thus \(D_{2^m}/D_1\to\infty\), with \(2^m\le N(Q)\) for all sufficiently large \(m\). In fact this occurs at a scale polynomial in \(Q\) with fixed positive exponent. So the recurrence at a fixed weight does not bound \(\max_{j\le N}D_j/\kappa\), even when imposed on genuine conditional-list entropies. If the one-block bounds are imposed as well, add the coordinates of §3.3 to these weighted products: they add \(O_\eta(Q)\) to \(D_1\), preserve the recurrence because their \(D_j\) decreases, and contribute nonnegatively at \(j=2^m\). At \(u=1.1,m=64\), direct evaluation gives \(D_{2^m}/D_1=44.9133\). The same fastest-coordinate replacement disproves global minimality for the chosen references at large \(m\). Numerical check

### 3.5 How far can the scale shrink?

Under the the unrestricted-cover bootstrap \(D_j\le2\kappa\), its Pinsker and Markov step only needs \(\delta_{s+1}\) below a small absolute constant. Thus \(s=\lceil C(1+Q)\rceil\) suffices. In its collision estimate take \(u=\lceil C'(1+Q)\log(2+Q)\rceil\) and \(r=su+1\); it needs \(u\log2\ge C''[1+Q\log r]\), which holds by choosing \(C'\) sufficiently large after \(C\). One may set the recurrence horizon to \(r=O((1+Q)^2\log(2+Q))\) and use the unrestricted-cover's weight with this smaller horizon. This improves the power in the intermediate scale. It still gives \(\log r\asymp\log(2+Q)\) at large \(Q\).

Conversely §3.2 gives \(\delta_{s+1}\gg Q/(s+1)\) throughout that range using only laws that obey the recurrence. Certifying small gain from those bounds can require \(s\gtrsim Q\). By the time this happens the entropy gain can already be \(\Omega(Q\log Q)\). The same assertion with constants depending on a fixed \(\eta\) survives the additional block tests by §3.3. Reordering the sum, assuming \(D_j\) stays bounded, or appealing to monotone entropy increments therefore leaves the collision-exponent charge in place. This establishes no lower bound for a proof using sharper structure of the selected minimizer.


## 4. Projection and other routes
For independent reference coordinates, projection does give an exact limited result. Write \(m_\eta(Y)=\min_{F,J}\tau_\eta(F,J)\). Then \(m_\eta(Y_1\otimes Y_2)=m_\eta(Y_1)+m_\eta(Y_2)\). In the lower bound apply the projection/fibre chain-rule inequality to each of the three distances, projecting to coordinate one. For \(F,J\) the residual compares their second-coordinate fibres at independent first-coordinate labels. In the two reference penalties the second reference fibre always has law \(Y_2\), so the residual terms together dominate \(m_\eta(Y_2)\) after averaging over those same labels. The projected terms dominate \(m_\eta(Y_1)\), and product minimizers attain the reverse inequality by additivity at each scalar. The same lower bound with a subgroup competitor gives \(b(Y_1\otimes Y_2)\ge b(Y_1)+b(Y_2)\), since a uniform subspace projects to Haar and has coset-Haar fibres. Product subspaces attain equality. The product reference therefore has threshold equal to the smaller factor threshold in §1.2.

For dependent reference coordinates a projection induction has a concrete missing term. For \(X=(x,x^2)\) with \(x\) uniform on \(\mathbb F_p,\ p\ge5\), the horizontal projection is Haar and each conditional vertical fibre is a point. Both subgroup costs vanish. Nevertheless \(b(X)=\tfrac12\log p\). The point and whole-plane competitors give that value. For a line \(V\), any nonzero quotient functional gives either a uniform linear image or a quadratic image with at most two preimages per value. Hence \(d[X;U_V]=H(X\bmod V)\ge\log(p/2)>\tfrac12\log p\). This rules out an induction that adds only projection and fibre subgroup costs. To make the induction work, the distance lost in projecting must pay for fitting the fibre translates to one affine structure. Ordinary fibring supplies a nonnegative remainder, but no uniform estimate converting that remainder to this cost was obtained. [Homomorphisms and entropy, GMT §4](https://arxiv.org/html/2306.13403v3)

GGMT and Tao's abridged characteristic-two proof have the required endgame at \(p=2\). The bounded-torsion version gives a covering exponent \(O(p^3)\). It does not resolve uniformity as \(p\) grows; using \(d[Y;Y]\le2Q\) preserves the coefficient's dependence on \(p\). Lovett's exposition of Sanders' covering method gives a quasipolynomial bound. It supplies no constant-\(\eta\) comparison for this objective. A field-uniform ordinary-doubling interpretation of the odd-characteristic stability preprint would already fail for intervals in the prime line: with \(L=\lfloor\sqrt p\rfloor\) and \(K<2\), the point subgroup needs \(L\) translates and the whole line has size \(p\gg L\). This prevents a direct use of an absolute ordinary-doubling covering exponent. The orbit-averaged input is a different hypothesis. [GGMT in characteristic two](https://arxiv.org/abs/2311.05762) · [Tao's abridged argument](https://terrytao.wordpress.com/2024/06/22/an-abridged-proof-of-martons-conjecture/) · [Bounded torsion](https://arxiv.org/abs/2404.02244) · [Lovett on Sanders' proof](https://www.theoryofcomputing.org/articles/gs006/gs006.pdf) · [Odd-characteristic stability preprint](https://arxiv.org/abs/2512.04433)

Kaimanovich–Vershik entropy monotonicity holds throughout §3. Raghavan's Theorem 1.4 gives \(O(\log(3K)\log\log(3K))\) for convex coset progressions. His §5 describes obstacles to improving that method in general groups, including Gaussian stability in the torsion-free setting. The finite-field product above gives an obstruction directly for the scalar-averaged entropy profile used here. Neither argument gives a lower bound on \(b(Y)/Q\). Inverse-theorem or covering arguments that use PFR as an input would still need the field-uniform input for this application. [Raghavan, Theorem 1.4 and §5](https://arxiv.org/html/2512.11217v2)

**Recommendation — CLOSE PFR-W8-2.** A universal positive weight remains consistent with the data. Proving it requires another use of global minimality or another way to pay for the common subspace. The crossed-fibre identity and the simultaneous product example identify exactly why the tested inferences stop. the unrestricted-cover's \(b(Y)\ll Q\log(2+Q)\) remains the uniform bound established in this lane.

## Reproduction

Run in this directory with Python 3. NumPy and SciPy are used by the numerical programs.

```sh
python3 checks.py
```
