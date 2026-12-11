# Orbit-Gap Bounds for Entropic Subgroup Approximation on Finite Abelian Groups

**Date:** December 11, 2026  
**Repository:** `Asaka-Astronage/pfr-orbit-gap`

## Abstract

Let $G$ be a nontrivial finite abelian group and let $S \le \operatorname{Aut}(G)$ be any subgroup of automorphisms, not necessarily abelian, equipped with the uniform probability measure. For a probability law $Y$ on $G$, define the orbit-averaged entropic Ruzsa distance $Q = \mathbb{E}_{c \in S} d[Y; cY]$, the $S$-invariant subgroup distance $b_S(Y) = \min_{V \le G:\, cV = V\ (\forall c \in S)} d[Y; U_V]$, and the dual orbit chord gap $\eta = \min(1, \min_{\chi(z) \ne 1} \max_{c \in S} |1 - \chi(cz)|)$. Adapting Rushil Raghavan's conditional-fibre recurrence to $S$-averaged distances and orbit-averaged Fourier second moments, we prove that
$$
b(Y) \le b_S(Y) \le C\, Q \log\!\left(2 + \frac{Q}{\eta}\right)
$$
with an absolute constant $C > 0$ independent of $G$, $S$, and $Y$.

Under uniform positive orbit gaps ($\eta = \Theta(1)$), the dependence on the ambient group order and exponent disappears completely: this yields exponent-independent quasilinear bounds $b_S(Y) \ll Q \log(2 + Q)$ for doubling on all odd-order finite abelian groups, tripling on all abelian $2$-groups, full scalar unit actions on all finite abelian groups, and linear-invariant cones over $\mathbb{F}_q^n$. Specializing to the identity action $S = \{1\}$ on an exponent-$m$ group recovers the unrestricted bound $b(Y) \ll k \log(2 + mk)$ ($k = d[Y; Y]$), which we also show can be deduced directly from Raghavan (`arXiv:2512.11217v2`, Propositions 3.1 and 4.2–4.3) and Green–Manners–Tao (`arXiv:2306.13403v3`). We establish sharpness of the $\log(1/\eta)$ and $\log m$ dependencies on intervals in $\mathbb{Z}/p\mathbb{Z}$, prove the exact order $\Theta(k \log p)$ of the full-scalar dilation average over $\mathbb{F}_p^n$, and exhibit an explicit proper-box counterexample ruling out naive line-pigeonhole extractions of the cone corollary from Raghavan's convex-progression cover.

---

## 1. Notation and Main Results

All logarithms are natural unless a base is displayed. For probability laws $X, Z$ on a finite abelian group $G$, the entropic Ruzsa distance is
$$
d[X; Z] = H(X' - Z') - \frac{1}{2}H(X) - \frac{1}{2}H(Z),
$$
where $X', Z'$ are independent copies of $X, Z$. Write $U_D$ for the uniform law on a nonempty finite set $D \subseteq G$, and
$$
b(Y) = \min_{V \le G} d[Y; U_V].
$$
For $S \le \operatorname{Aut}(G)$ with uniform probability measure and dual action $(c^* \chi)(x) = \chi(cx)$ on $\widehat{G}$, define
$$
q(F, J) = \mathbb{E}_{c \in S} d[F; cJ], \qquad Q = q(Y, Y), \qquad
b_S(Y) = \min_{\substack{V \le G \\ cV = V\ (\forall c \in S)}} d[Y; U_V].
$$
For nontrivial $G$, define the chord gap
$$
\Delta = \Delta(G, S) = \min_{\substack{\chi \in \widehat{G},\, z \in G \\ \chi(z) \ne 1}} \max_{c \in S} |1 - \chi(cz)|, \qquad
\eta = \eta(G, S) = \min(1, \Delta).
$$
Since $G$ is finite and nontrivial, $\Delta > 0$. Equivalently, for every $S$-stable frequency set $\Gamma \subseteq \widehat{G}$, its closed chord Bohr set $\{z \in G : |1 - \chi(z)| \le \rho\ \forall \chi \in \Gamma\}$ of radius $\rho < \Delta$ equals $\Gamma^\perp$.

### Theorem 1 (Orbit-gap subgroup approximation)
*There exists an absolute constant $C > 0$ such that for every nontrivial finite abelian group $G$, every subgroup $S \le \operatorname{Aut}(G)$, and every probability law $Y$ on $G$,*
$$
b(Y) \le b_S(Y) \le C\, Q \log\!\left(2 + \frac{Q}{\eta}\right). \tag{1}
$$
*No commutativity of $S$, symmetry of $Y$, or parity assumption on $|G|$ is required. For the trivial group all distances vanish, and for $Q = 0$ the witness has distance zero.*

### Corollary 1 (Exponent-independent bounds under absolute gaps)
1. **Integer multipliers:** For any integer $a \ge 2$ coprime to $|G|$ and $S = \langle a \rangle$, $\Delta(G, S) \ge D_a := 2\sin(\pi/(a+1))$ (attained at $G = \mathbb{Z}/(a+1)\mathbb{Z}$), giving $b_S(Y) \ll Q \log(2 + aQ)$.
   - On every **odd-order** finite abelian group, $S = \langle 2 \rangle$ has $D_2 = \sqrt{3}$ ($\eta = 1$). Every law satisfying $2Y \stackrel{d}{=} Y$ obeys $b(Y) \ll k \log(2 + k)$ uniformly in $G$, where $k = d[Y; Y]$.
   - On every **abelian $2$-group**, $S = \langle 3 \rangle$ has $D_3 = \sqrt{2}$ ($\eta = 1$).
2. **All finite abelian groups:** For every finite abelian group $G$ of exponent $m > 1$, the full scalar unit group $S = (\mathbb{Z}/m\mathbb{Z})^\times$ satisfies $\Delta \ge 1$ (attained at $m = 6$). Moreover, there exists a single cyclic CRT multiplier action with $\Delta \ge 2\sin(\pi/12)$.
3. **Cones over $\mathbb{F}_q^n$:** Let $A \subset \mathbb{F}_q^n$ be a cone ($0 \in A$, $\mathbb{F}_q^\times A = A$) with doubling $K = |A+A|/|A|$ and $L = \log(2K)$. There exists an $\mathbb{F}_q$-linear subspace $V \le \mathbb{F}_q^n$ with $|V| \le |A|\exp(O(L \log(2 + L)))$ and $|A \cap V| \ge |A|\exp(-O(L \log(2 + L)))$, uniformly in $q$ and $n$.

### Corollary 2 (Identity action at exponent $m$)
*For every finite abelian group $G$ of exponent $m > 1$ and every probability law $Y$ on $G$ with $k = d[Y; Y]$,*
$$
b(Y) \ll k \log(2 + mk).
$$
*Combinatorially, any nonempty $A \subset G$ with $|A+A| \le K|A|$ and $L = \log(2K)$ can be covered by $\exp(O(L \log(2 + mL)))$ cosets of a subgroup $V \le G$ with $|V| \le |A|\exp(O(L \log(2 + mL)))$ (in particular, $(2K)^{O(\log m)}$ cosets whenever $K \le \exp(m^{O(1)})$).*

**Credit and priority remark.** Corollary 2 is obtained immediately from Theorem 1 by taking $S = \{1\}$, where $Q = k$ and $\Delta = 2\sin(\pi/m)$. Neither version of Raghavan (`arXiv:2512.11217v1/v2`) explicitly states this sum-of-logs bound, and spanning the convex coset progression output of Raghavan Theorem 1.4 yields the product $O(L \log(2+L) \log m)$. However, as recorded in [PRIOR_WORK.md](PRIOR_WORK.md) §2, Corollary 2 can also be deduced directly from Raghavan v2 Propositions 3.1 and 4.2–4.3 together with Green–Manners–Tao (`arXiv:2306.13403v3`, Propositions 1.2–1.3) by inflating the penalty doubling horizon and choosing Bohr radius $1/(2m)$. The genuinely new mechanism of Theorem 1 is the $S$-averaged variational recurrence and orbit-averaged Fourier second moment, which eliminate the $\log m$ factor whenever $\eta = \Theta(1)$.

---

## 2. Proof of Theorem 1

We use standard properties of entropic Ruzsa distance on abelian groups: nonnegativity, symmetry, the triangle inequality, $|H(X) - H(J)| \le 2 d[X; J]$, and the sum-difference inequality $d[J; -J] \le 3 d[J; J]$ (see GGMT, `arXiv:2404.02244`, Proposition A.1).

Simultaneous application of any $g \in \operatorname{Aut}(G)$ preserves $d[\cdot; \cdot]$. Since inversion permutes $S$, $q(F, J) = q(J, F)$. Replacing $(F, J)$ by $(gF, hJ)$ reindexes $c \in S$ as $g^{-1} c h$, so $q$ is invariant under independent left actions on either argument (even when $S$ is nonabelian). Averaging the triangle inequality through $cY$ gives $d[F; F] \le 2 q(F, J)$ and $d[Y; gY] \le 2Q$ for every $g \in S$.

### 2.1. Conditional sums and the distance recurrence

Set
$$
T = \lceil 10^7 (1 + Q)^2 / \eta^2 \rceil, \qquad N = T^4, \qquad \lambda = \frac{1}{1000 \log(2N)}.
$$
By compactness of the probability simplex on $G$ and continuity of Shannon entropy, choose a minimizing pair $(F, J)$ for
$$
\tau(F, J) = q(F, J) + \lambda\big(q(F, Y) + q(J, Y)\big)
$$
over all pairs of laws on $G$. Write $\kappa = q(F, J)$ and $k_F = d[F; F]$. Comparing with $(Y, Y)$ yields
$$
\kappa \le (1 + 2\lambda)Q, \qquad q(F, Y) \le \frac{(1 + 2\lambda)Q}{\lambda}, \qquad k_F \le 2\kappa.
$$

For fixed lists $a = (a_1, \dots, a_j)$ and $b = (b_1, \dots, b_j)$ in $S^j$, let $P_a$ and $R_b$ denote the laws of $\sum_{i=1}^j a_i F_i$ and $\sum_{i=1}^j b_i J_i$ for independent copies $F_i \sim F$, $J_i \sim J$. In expectations, $a$ and $b$ are independent i.i.d. uniform lists in $S^j$. Define
$$
h_j^F = \mathbb{E}_a H(P_a), \quad h_0^F = 0, \quad \delta_j^F = h_j^F - h_{j-1}^F, \quad D_j = \mathbb{E}_{a, b} q(P_a, R_b),
$$
and similarly $h_j^J, \delta_j^J$. Left-multiplying $a$ by $a_1^{-1}$ sets the first coefficient to the identity while leaving $(a_1^{-1} a_2, \dots, a_1^{-1} a_j)$ i.i.d. uniform on $S^{j-1}$ and preserving both $H(P_a)$ and $q(P_a, R_b)$. With fully randomized lists, $D_j = \mathbb{E}_{a, b} d[P_a; R_b]$ by absorbing the extra left action on $b$; in particular $D_1 = \kappa$. For fixed summands, the entropy increment from adding an independent term equals its mutual information with the new total, which is nonnegative and nonincreasing upon adding further independent summands by data processing. Averaging over lists shows that $\delta_j^F$ and $\delta_j^J$ are nonnegative and nonincreasing in $j$.

Now let $j \ge 2$, normalize $a_1 = b_1 = \mathrm{id}$, and fix the remaining coefficients. Write $V = F_1 + V_0$ and $W = J_1 + W_0$, where $V_0, W_0$ are the remaining length-$(j-1)$ sums, and let $F_v, J_w$ be the conditional laws of $F_1, J_1$ given $V = v, W = w$. For each fixed $c \in S$,
$$
d[F; cJ] + d[V_0; cW_0] \ge d[V; cW] + \mathbb{E}_{v, w} d[F_v; cJ_w].
$$
Indeed, $(F_1 - cJ_1, V_0 - cW_0)$ has the same joint entropy as $(V - cW, F_1 - cJ_1)$, conditioning $F_1 - cJ_1$ further on $(V, W)$ decreases its conditional entropy (and knowing $cW$ is equivalent to knowing $W$), and the subtracted input entropies match by the chain rule since $(F_1, V_0) \leftrightarrow (V, F_1)$ is a bijection. Since the fibre laws $F_v, J_w$ do not depend on $c$, averaging over $c \in S$ gives
$$
\kappa + D_{j-1} \ge D_j + \mathbb{E}_{a, b, v, w} q(F_v, J_w).
$$
For the reference penalty, conditioning the output on $V$ lowers entropy on average for every $c \in S$, while the input entropy term contributes $\frac{1}{2} I(F_1; V) = \frac{1}{2}(H(V) - H(V_0))$. Hence
$$
\mathbb{E}_v q(F_v, Y) - q(F, Y) \le \frac{1}{2}\big(H(V) - H(V_0)\big),
$$
and similarly for $J_w$. Applying minimality of $(F, J)$ to every fibre pair $(F_v, J_w)$ and averaging over lists yields
$$
D_j \le D_{j-1} + \frac{\lambda}{2}\big(\delta_j^F + \delta_j^J\big). \tag{2}
$$

For $t \ge 1$, let $P, P'$ be independent length-$t$ randomized sums of $F$, and $R$ an independent length-$t$ randomized sum of $J$. Applying the triangle inequality through $R$ and $-R$, together with $d[R; -R] \le 3 d[R; R]$ and $d[R; R] \le 2 \mathbb{E}_P d[R; P]$, gives
$$
h_{2t}^F - h_t^F = \mathbb{E} d[P; -P'] \le 2 D_t + \mathbb{E} d[R; -R] \le 8 D_t,
$$
and likewise for $J$. Setting $t = \lfloor j/2 \rfloor \ge j/3$ for $j \ge 2$, monotonicity of $\delta_i^F$ gives $\delta_j^F, \delta_j^J \le 8 D_t / t \le 24 D_t / j$. Iterating (2) on $M_j = \max_{1 \le i \le j} D_i$ yields $M_j \le (1 + 24\lambda / j) M_{j-1}$. Since $\exp(24\lambda \sum_{j=2}^N 1/j) \le \exp(24\lambda(\log N + 1)) < 2$, we obtain for all $2 \le j \le N$:
$$
D_j \le 2\kappa, \qquad \delta_j^F \le \frac{96 Q}{j}, \qquad h_j^F - H(F) \le 96 Q \log j. \tag{3}
$$

### 2.2. The common coset and its $S$-invariance

Set $s = T$, let $\mu_a = P_a$ for a fully randomized length-$s$ list $a \in S^s$, and let $\nu_a = \mu_a * F$. Normalizing the coefficient of an additional independent copy of $F$ to the identity shows that its mean entropy gain equals $\delta_{s+1}^F$. For independent $x \sim F$, the mutual information identity and Pinsker's inequality give
$$
\mathbb{E}_{x, a} D_{\mathrm{KL}}(\tau_x \mu_a \Vert \nu_a) = \delta_{s+1}^F, \qquad
\mathbb{E}_{x, a} \|\tau_x \mu_a - \nu_a\|_1 \le \sqrt{2 \delta_{s+1}^F} \le \sqrt{\frac{192 Q}{T}} \le \frac{\eta}{80}.
$$
By Markov's inequality, there exists a set $E \subseteq G$ with $\Pr(F \in E) \ge 0.9$ such that $\mathbb{E}_a \|\tau_x \mu_a - \nu_a\|_1 \le \eta / 8$ for all $x \in E$.

Define Fourier coefficients $\widehat{F}(\chi) = \mathbb{E} \chi(F)$, and set
$$
M(\chi) = \mathbb{E}_{c \in S} |\widehat{F}(c^* \chi)|^2, \qquad
\Gamma = \{\chi \in \widehat{G} : M(\chi)^s \ge 1/2\}, \qquad
V = \Gamma^\perp.
$$
By independence of the $s$ coefficients in $a$, $\mathbb{E}_a |\widehat{\mu}_a(\chi)|^2 = M(\chi)^s$. For every $x, y \in E$ and every $\chi \in \Gamma$,
$$
|1 - \chi(x - y)|\,\mathbb{E}_a |\widehat{\mu}_a(\chi)|
\le \mathbb{E}_a \|\tau_x \mu_a - \tau_y \mu_a\|_1 \le \frac{\eta}{4}.
$$
Since $|\widehat{\mu}_a(\chi)| \le 1$, we have $\mathbb{E}_a |\widehat{\mu}_a(\chi)| \ge \mathbb{E}_a |\widehat{\mu}_a(\chi)|^2 = M(\chi)^s \ge 1/2$, whence $|1 - \chi(x - y)| \le \eta / 2 < \Delta$. Because replacing $\chi$ by $g^* \chi$ reindexes $c$ as $g c$ in $M(\chi)$ (using $(gc)^* = c^* g^*$), $\Gamma$ is stable under all dual actions $g^*$ ($g \in S$). By definition of $\Delta$, it follows that $\chi(x - y) = 1$ for all $\chi \in \Gamma$, so $E - E \subseteq V$ and $V$ is $S$-invariant. Hence at least $0.9$ of the mass of $F$ lies in a single coset of $V$.

### 2.3. Size bound, tail recovery, and small distances

Green–Manners–Tao (`arXiv:2306.13403v3`, Proposition 1.2(i) with $C = 4$) applies on any abelian group and gives a nonempty finite set $B \subseteq G$ with $e = d[F; U_B] \le 6 k_F + \log 2 \le 24 Q + \log 2$, so $|H(F) - \log|B|| \le 2e$.

Set $u = T^2$ and $r = s u + 1 \le N$, and fix the first coefficient of a length-$r$ list $a$ to the identity while leaving $a_2, \dots, a_r$ i.i.d. uniform in $S$. By data processing (adding independent summands reduces the entropy gain from adding $-U_B$),
$$
\mathbb{E}_a H(P_a - U_B) \le h_r^F - H(F) + H(F - U_B) \le \log|B| + J_0, \qquad J_0 = 96 Q \log r + 2e,
$$
using $H(F - U_B) = e + \frac{1}{2}(H(F) + \log|B|) \le \log|B| + 2e$. Equipping $\widehat{G}$ with uniform probability measure and $G$ with counting measure, Parseval's identity, $\sum_x p_x^2 \ge e^{-H(p)}$, and Jensen's inequality yield
$$
\int_{\widehat{G}} |\widehat{F}(\chi)|^2 M(\chi)^{su} |\widehat{U_B}(\chi)|^2\, d\chi
= \mathbb{E}_a \|p_{P_a - U_B}\|_{\ell^2(G)}^2
\ge |B|^{-1} e^{-J_0}.
$$
Off $\Gamma$, $M(\chi)^{su} < 2^{-u}$ and $\int |\widehat{U_B}|^2 = 1/|B|$, so the off-$\Gamma$ integral is at most $2^{-u}/|B|$. On $\Gamma$, the integrand is at most $1$, contributing at most $|\Gamma|/|G|$. Our choice $u = T^2$ satisfies $u \log 2 \ge J_0 + \log 2$ (using $T \ge 10^7$, $Q \le \sqrt{T/10^7}$, and $\log r \le 4 \log T \le 4\sqrt{T}$). Finite abelian duality therefore gives
$$
|V| = \frac{|G|}{|\langle \Gamma \rangle|} \le \frac{|G|}{|\Gamma|} \le 2|B| e^{J_0}, \qquad
\log|V| - H(F) \le \log 2 + J_0 + 2e.
$$

Now let $Z = F \bmod V$, with $v \le 0.1$ denoting the mass outside the heavy coset atom. If $v > 0$, let $h_o$ be the entropy of $Z$ conditional on missing that atom. Then $H(Z) = h_2(v) + v h_o$, while conditioning $Z - Z'$ on both membership indicators gives $H(Z - Z') \ge 2 v (1 - v) h_o$. Since $k_Z = d[Z; Z] \le k_F$ by data processing, subtracting gives $v(1 - 2v) h_o \le k_F + h_2(v)$, hence $H(Z) \le \frac{5}{4} k_F + \frac{9}{4}\log 2$ (also at $v = 0$). Uniformity within cosets gives $d[F; U_V] = H(Z) + \frac{1}{2}(\log|V| - H(F))$. Because $c U_V \stackrel{d}{=} U_V$ for all $c \in S$, averaging the triangle inequality through $c F$ yields
$$
d[Y; U_V] \le q(Y, F) + d[F; U_V] \ll 1 + Q \log(2T).
$$

Finally, for small $Q$, let $\epsilon_0 > 0$ be the absolute constant of Green–Manners–Tao Proposition 1.3 (`arXiv:2306.13403v3`), and set $q_0 = \min(\epsilon_0 / 2, (\log 2)/100)$. If $Q \le q_0$, then $d[Y; Y] \le 2Q \le \epsilon_0$, so Proposition 1.3 supplies a subgroup $H \le G$ with $d[Y; U_H] \le 24Q$. For every $g \in S$, the triangle inequality through $Y$ and $gY$ gives $d[U_H; U_{gH}] \le 24Q + 2Q + 24Q = 50Q < \log 2$. Since $|gH| = |H|$, we have $d[U_H; U_{gH}] = \log[H : H \cap gH]$, forcing $gH = H$ for all $g \in S$. Thus $b_S(Y) \le 24Q$ for $Q \le q_0$. For $Q > q_0$, the additive constant in $1 + Q \log(2T)$ is absorbed and $\log(2T) \ll \log(2 + Q/\eta)$ with an absolute implied constant. This completes the proof of Theorem 1. $\square$

---

## 3. Multipliers, Cones, and the Proper-Box Counterexample

### 3.1. Exact chord gaps for multipliers and standard actions

- **Integer multiplier $a \ge 2$ coprime to $|G|$:** For $\chi(z) = e^{2\pi i \theta} \ne 1$, let $t = \max_{j \ge 0} \|a^j \theta\|_{\mathbb{R}/\mathbb{Z}}$. If $0 < t < 1/(a+1)$, then at a maximizer $at < 1$ and $\min(at, 1 - at) > t$, contradiction. Hence $\Delta \ge D_a := 2\sin(\pi/(a+1))$, attained on $\mathbb{Z}/(a+1)\mathbb{Z}$. For $a = 2$ (odd $|G|$), $D_2 = \sqrt{3}$; for $a = 3$ ($2$-groups), $D_3 = \sqrt{2}$.
- **Full scalar units $(\mathbb{Z}/m\mathbb{Z})^\times$ ($m = \exp G$):** For any divisor $d \mid m$ ($d > 1$), reduction $(\mathbb{Z}/m\mathbb{Z})^\times \to (\mathbb{Z}/d\mathbb{Z})^\times$ is surjective. Taking the unit $(d-1)/2$ (odd $d \ge 3$), $d/2 - 1$ ($4 \mid d$), or $d/2 - 2$ ($d \equiv 2 \pmod 4$, $d \ge 6$), and $1$ at $d = 2$, yields centered norm $\ge 1/6$, hence $\Delta \ge 1$ (attained at $d = 6$).
- **Single cyclic CRT action:** Choosing $g \equiv 2 \pmod{m_{\text{odd}}}$ and $g \equiv 3 \pmod{m_2}$ gives additive circle phases $t_j = u_j + v_j$ with $u_j = 3t_j - t_{j+1}$, $v_j = t_{j+1} - 2t_j$; escape of $u_j$ to $1/3$ or $v_j$ to $1/4$ forces $\max_j \|t_j\| \ge 1/12$, so $\Delta \ge 2\sin(\pi/12)$.
- **Cones over $\mathbb{F}_q^n$:** Taking $S = \mathbb{F}_q^\times$ on $G = \mathbb{F}_q^n$, every $S$-invariant subgroup is an $\mathbb{F}_q$-linear subspace, and $\eta = 1$. For a cone $A$ with $Y = U_A$, $Q = d[U_A; U_A] \le \log K \le L$, so Theorem 1 gives a subspace $V$ with $d = d[U_A; U_V] = O(L \log(2+L))$. From $2d = 2H(U_A \bmod V) + \log(|V|/|A|)$ and $|V| \le |A|e^{2d}$, a coset $x + V$ meets $A$ in $\ge e^{-2d}|A|$ points, and maximal disjoint translates show at most $K e^{2d}$ cosets are occupied. If $x \notin V$, the $q - 1$ scalar multiples of $x + V$ are distinct occupied cosets, so $q - 1 \le K e^{2d}$; replacing $V$ by $V + \mathbb{F}_q x$ multiplies $|V|$ by $q \le 1 + K e^{2d}$, giving the centered subspace conclusion of Corollary 1(3).
- **Field and matrix actions:** For Frobenius alone on $\mathbb{F}_{p^t}^n$, $\Delta = 2\sin(\pi/p)$ (uniform in $t$ and $n$ at fixed $p$). For any matrix group transitive on $\mathbb{F}_p^n \setminus \{0\}$ (e.g. $\mathrm{SL}_n(\mathbb{F}_p)$, $n \ge 2$), $\Delta = 2\cos(\pi/(2p))$ for odd $p$ (and $2$ for $p = 2$), and the only invariant subgroups are $\{0\}$ and $\mathbb{F}_p^n$.

### 3.2. Why naive Raghavan-plus-lines extractions fail for cones at $p \le K^4$

For $p > K^4$, a 3-line global pivot already gives $2A = \operatorname{span}(A)$: if $v \in 3A \setminus 2A$, the $p$ translates $A + tv$ ($t \in \mathbb{F}_p$) are disjoint inside $4A$, contradicting $|4A| \le K^4|A|$. Thus the nontrivial regime for cones is $p \le K^4$.

Fix any integer $h \ge 4$ and let $p \to \infty$ through primes. Set $s = \lfloor \log p \rfloor$, $d = s + 1$, $W = \mathbb{F}_p^s$, and let $D_1 \subset D = \mathbb{F}_p^d$ be the union of the $d$ coordinate axes. In $W \oplus D$, define the cone and proper symmetric box progression (with $H = \{0\}$):
$$
A = W \times D_1, \qquad
I = [-\lfloor p/(4h) \rfloor, \lfloor p/(4h) \rfloor] \pmod p, \qquad
P = I^s \times \{-1, 0, 1\}^s \times \{0\}.
$$
Then $|A| = p^s(1 + d(p-1))$, $K = |2A|/|A| = 1 + \binom{d}{2}(p-1)^2 / (1 + d(p-1)) \asymp s p$ (so $p \le K^4$ and $L \asymp \log p$), $P$ has dimension $2s$, $|P| \le |A| e^{O(L)}$, and $A$ is covered by $M \le O_h(1)^s |D_1| = \exp(O_h(L))$ translates of $P$ — comfortably within the parameters of Raghavan Theorem 1.4. Yet:
1. The last coordinate axis in $A$ meets every translate of $P$ in at most $1$ point.
2. The richest intersection $|A \cap (x + P)| = |I|^s (1 + 2s)$ (attained at $x = 0$) has affine span of dimension $2s$, whose log-size excess over $|A|$ is $s \log p - \log|D_1| = \Theta((\log p)^2) \gg L \log(2 + L)$.
3. Every coordinate projection of $hP$ misses elements of $\mathbb{F}_p$, so $hP$ contains no affine line at all (in particular $2P - 2P$ contains no nonzero subspace).
4. For every fixed $j \ge 1$, $jA$ misses the span of the richest intersection for large $p$, and reapplying the box cover to $jA$ still leaves the last axis meeting each piece in at most one point.

Note that $d[U_A; U_P] = O(f)$ still holds for any Raghavan cover, so this counterexample rules out literal line-pigeonhole, richest-translate spanning, and bounded-sumset containment extractions, while leaving open whether a separate elementary deduction works in entropic distance.

---

## 4. All Nonzero Scalars vs. Self-Distance over $\mathbb{F}_p^n$

Let $G = \mathbb{F}_p^n$ (odd prime $p$), $k = d[Y; Y]$, $g(c) = d[Y; cY]$ for $c \ne 0$, and $Q_* = \mathbb{E}_{c \ne 0} g(c)$. Representing $c \in \mathbb{F}_p^\times$ by $a \in \mathbb{Z}$ with $1 \le |a| \le (p-1)/2$, we have
$$
g(c) \le (2 + 5\lfloor \log_2 |a| \rfloor) k, \qquad
k \le \max_{c \ne 0} g(c) \le 2 Q_*, \qquad
Q_* \le \max_{c \ne 0} g(c) \ll k \log p. \tag{4}
$$
*Proof.* Let $X, Y, B$ be i.i.d. copies of $Y$, $h = H(Y)$, and $F(a) = H(X - aY) - h$. For any (possibly dependent) $U, V$ and independent $B'$, the pair $(U - B', B' + V)$ determines $U + V$ and has conditional entropy at least $H(B')$ given $U + V$, so $H(U + V) \le H(U - B') + H(B' + V) - H(B')$. Also $H(X - B \pm Y) \le h + 2k$ by data processing and symmetry of $X - B$. Applying the auxiliary inequality to $U = X \mp Y$, $V = -aY$, $B' = B$ gives $F(a \pm 1) \le F(a) + 2k$ (in particular $F(2) \le 3k$). Applying it to $U = X$, $V = -2aY$, $B' = 2B$ gives $F(2a) \le F(2) + F(a) \le F(a) + 3k$ since doubling is an automorphism. Building $|a|$ in binary from $F(1) = k$ or $F(-1) \le 2k$ costs at most $5k$ per bit, giving (4) (matching the order of GGMT Lemma A.3(ii)). $\square$

**Sharpness on the interval.** Take $N = \lfloor \sqrt{p} \rfloor \ge 2$ and $Y = U_{\{0, \dots, N-1\}}$ on $\mathbb{Z}/p\mathbb{Z}$. Its unwrapped triangular difference distribution has
$$
k = \frac{2}{N} \sum_{j=1}^{N-1} \frac{j}{N} \log\frac{N}{j} \longrightarrow 2\int_0^1 t\log(1/t)\,dt = \frac{1}{2},
$$
while $b(Y) = \frac{1}{2}\min(\log N, \log(p/N)) = \frac{1}{4}\log p + o(1)$. For two i.i.d. differences $D, D'$, nonzero pairs collide for a unique $c \in \mathbb{F}_p^\times$, so the average collision probability of $X - cY$ is $N^{-2} + (1 - N^{-1})^2/(p-1)$. By Shannon $\ge$ collision entropy and Jensen,
$$
Q_* \ge \log N - \log\!\left(1 + \frac{(N-1)^2}{p-1}\right) \ge \log N - \log 2 = \frac{1}{2}\log p + O(1),
$$
and $g(N) = \log N$. Thus both $Q_*/k$ and $\max_{c \ne 0} g(c)/k$ have exact order $\Theta(\log p)$, and the $\log(1/\eta)$ and $\log m$ factors in Theorem 1 and Corollary 2 are order-optimal at bounded $k$. Since $K < 2$ for this interval, it also refutes Kazemi Moghadam (`arXiv:2512.04433v3`, Theorem 8.1) as printed.

---

## 5. Exact Non-Unit Constant Certificate & Open Problems

1. **Constant $1$ is impossible for $2$-invariant laws:** On $\mathbb{Z}/8191\mathbb{Z}$ ($m = \operatorname{ord}_{8191}(2) = 13$), let $Y = \sum_{j=0}^{12} 2^j Z_j \pmod{8191}$ with i.i.d. $Z_j$ taking values $-1, 0, 1$ with probabilities $1/26, 24/26, 1/26$. Then $2Y \stackrel{d}{=} Y$, so $Q = d[Y; Y]$. Exact integer convolution with outward-rounded 50-digit decimal logarithms (`scripts/verify_certificate.py`) certifies $b(Y)/d[Y; Y] > 1.00143$.
2. **Open problem (Linear orbit-averaged PFR):** Does $b_S(Y) \ll Q$ hold uniformly in $G$ and $S$ whenever $\eta(G, S) \ge \eta_0 > 0$? At $p = 2, S = \{1\}$, this reduces to binary PFR (GGMT 2023). By Section 4, an affirmative answer for $S = \mathbb{F}_p^\times$ would immediately yield the optimal-order $b(Y) \ll k \log p$ for all laws on $\mathbb{F}_p^n$ at every prime $p$.
