# Orbit-Gap Bounds for Entropic Subgroup Approximation on Finite Abelian Groups

[Lean 4 verification of Theorem 1 under the two GMT inputs](lean/README.md) · [Prime-field computations and draft orbit applications](supplements/prime-field-gaps/README.md)

A self-contained proof and prior-art benchmark for an automorphism-averaged, quasilinear entropic subgroup approximation theorem on arbitrary finite abelian groups.

## Main Theorem

Let $G$ be a nontrivial finite abelian group and let $S \le \operatorname{Aut}(G)$ be any subgroup of automorphisms (not necessarily abelian), equipped with the uniform probability measure. For any probability law $Y$ on $G$, define the orbit-averaged entropic Ruzsa distance and $S$-invariant subgroup distance
$$
Q = \mathbb{E}_{c \in S} d[Y; cY], \qquad
b_S(Y) = \min_{\substack{V \le G \\ cV = V\ (\forall c \in S)}} d[Y; U_V],
$$
where $d[X; Z] = H(X' - Z') - \frac{1}{2}H(X) - \frac{1}{2}H(Z)$ uses independent copies and natural logarithms. Define the dual orbit chord gap
$$
\Delta(G, S) = \min_{\substack{\chi \in \widehat{G},\, z \in G \\ \chi(z) \ne 1}} \max_{c \in S} |1 - \chi(cz)|, \qquad
\eta(G, S) = \min(1, \Delta(G, S)).
$$

> **Theorem 1 (Orbit-gap subgroup approximation).** There exists an absolute constant $C > 0$ such that for every nontrivial finite abelian group $G$, every subgroup $S \le \operatorname{Aut}(G)$, and every probability law $Y$ on $G$,
> $$
> b(Y) \le b_S(Y) \le C\, Q \log\!\left(2 + \frac{Q}{\eta(G, S)}\right).
> $$

In particular, whenever $S$ has a uniform positive orbit gap $\eta(G, S) \ge \eta_0 > 0$, the dependence on the ambient group order and exponent disappears completely.

## Key Corollaries

1. **Exponent-independent quasilinear bounds under absolute orbit gaps ($\eta = \Theta(1)$):**
   - **Doubling on odd-order groups:** On every finite abelian group $G$ of odd order, $S = \langle 2 \rangle$ has exact universal chord gap $D_2 = \sqrt{3}$ ($\eta = 1$). Every law satisfying $2Y \stackrel{d}{=} Y$ obeys $b(Y) \ll k \log(2 + k)$ uniformly in $G$, where $k = d[Y; Y]$.
   - **Tripling on abelian $2$-groups:** On every finite abelian $2$-group, $S = \langle 3 \rangle$ has exact chord gap $D_3 = \sqrt{2}$ ($\eta = 1$).
   - **Scalar units on arbitrary finite abelian groups:** On every finite abelian group $G$ of exponent $m > 1$, the full scalar unit group $S = (\mathbb{Z}/m\mathbb{Z})^\times$ has sharp universal gap $\Delta \ge 1$ (attained at $m = 6$). A single cyclic CRT action also achieves gap $\ge 2\sin(\pi/12)$ for every $G$.
   - **Linear-invariant cones over $\mathbb{F}_q^n$:** If $A \subset \mathbb{F}_q^n$ is a cone ($0 \in A$, $\mathbb{F}_q^\times A = A$) with doubling $K = |A+A|/|A|$ and $L = \log(2K)$, then there is an $\mathbb{F}_q$-linear subspace $V \le \mathbb{F}_q^n$ with $|V| \le |A| \exp(O(L \log(2+L)))$ containing at least $|A| \exp(-O(L \log(2+L)))$ points of $A$, uniformly in $q$ and $n$.
   - **General integer multipliers:** For any integer $a \ge 2$ coprime to $|G|$, $S = \langle a \rangle$ has sharp universal chord gap $D_a = 2\sin(\pi/(a+1))$, yielding $b_S(Y) \ll Q \log(2 + aQ)$.

2. **Identity action $S = \{1\}$ at bounded exponent $m$ (transparent credit to Raghavan v2 + GMT):**
   - Setting $S = \{1\}$ on any finite abelian group $G$ of exponent $m > 1$ gives $\eta = 2\sin(\pi/m)$ and $Q = k = d[Y; Y]$, recovering for **arbitrary unrestricted laws** $Y$
     $$
     b(Y) \ll k \log(2 + mk),
     $$
     and combinatorially a subgroup cover of $A$ by $\exp(O(L \log(2 + mL)))$ cosets of a subgroup $V$ of size $|V| \le |A| \exp(O(L \log(2 + mL)))$ (in particular, $(2K)^{O(\log m)}$ cosets whenever $K \le \exp(m^{O(1)})$).
   - **Priority transparency:** Neither version of Raghavan (`arXiv:2512.11217v1/v2`) states this sum-of-logs exponent-$m$ bound explicitly, and naive spanning of Raghavan's convex coset progression output yields the product $O(L \log(2+L)\log m)$. However, as verified in [PRIOR_WORK.md](PRIOR_WORK.md) §2, the unrestricted $S = \{1\}$ estimate can also be deduced directly from Raghavan v2 Propositions 3.1 & 4.2–4.3 combined with Green–Manners–Tao (`arXiv:2306.13403` v3, Propositions 1.2–1.3) by inflating the penalty doubling horizon and choosing spectral radius $1/(2m)$. The genuinely new content of this note is therefore the **orbit-gap theorem for arbitrary $(G, S, \eta)$** and the resulting elimination of $\log m$ under uniform positive orbit gaps.

3. **Sharpness of $\log(1/\eta)$ and $\log m$, and scalar-dilation cost over $\mathbb{F}_p^n$:**
   - On $\mathbb{F}_p^n$, both $\max_{c \ne 0} d[Y; cY]$ and $Q_* = \mathbb{E}_{c \ne 0} d[Y; cY]$ satisfy $Q_* \le \max_{c \ne 0} d[Y; cY] \le (2 + 5\lfloor \log_2((p-1)/2)\rfloor) k$ (using GGMT Lemma A.3; a self-contained diagonal proof is given in [PAPER.md](PAPER.md) §4).
   - For the uniform interval $I = \{0, 1, \dots, \lfloor\sqrt{p}\rfloor - 1\} \subset \mathbb{Z}/p\mathbb{Z}$, one has $k \to 1/2$, $b(U_I) = \frac{1}{4}\log p + o(1)$, and $Q_* = \frac{1}{2}\log p + O(1)$. Thus the $\log(1/\eta)$ and $\log m$ dependencies are order-optimal at bounded $k$, and this interval also refutes Kazemi Moghadam v3 Theorem 8.1 (`arXiv:2512.04433v3`) as printed.

## Prior-Art Summary

See [PRIOR_WORK.md](PRIOR_WORK.md) for full derivations and source comparisons. Here $L = \log(2K)$ and $D_\alpha = \log(2/\alpha)$ for ambient density $\alpha = |A|/|G|$.

| Reference | Setting & bound in exponent-$m$ abelian groups |
|---|---|
| **GGMT** (`2404.02244`) | Sparse: $(2K)^{O(m^3)}$ cosets, $\|H\| \le \|A\|$, $b(Y) \ll m^3 k$ (best at fixed $m$, $k \to \infty$) |
| **Raghavan v2 Thm 1.4** (`2512.11217v2`) | Convex coset progression budget $f = O(L \log(2+L))$; spanning gives $O(L\log(2+L)\log m)$ |
| **Raghavan v2 Props 3.1, 4.2–4.3 + GMT** | Direct deduction ([PRIOR_WORK.md](PRIOR_WORK.md) §2): sparse $O(L \log(2+mL))$ and $b(Y) \ll k\log(2+mk)$ |
| **Sanders 2012 / Aggarwal–Briët** | Sparse $C_m L^4$ in $2A-2A$; explicit prime-field $O((L+\log p)^4 \log p)$; dense $O(D_\alpha^4 \log m)$ |
| **Sanders–Konyagin** (`1212.0458`) | Sparse $L^{3+o(1)} \log m$ via convex span |
| **Schoen–Sisask** (`1408.2568`) | Dense $O(D_\alpha^4 \log m)$ in $2A-2A$ |
| **Fei / HKL** (`2611.38354`, `2612.03344`) | Dense $O(D_\alpha^3 \log m)$ in $2A-2A$; HKL 4-fold prime-field $O(p D_\alpha^2 \log p)$ in $4A-4A$ |
| **Polcyn–Reiher–Schoen** (`2612.02101`) | Dense $O(m D_\alpha^2 \log m)$ in $(2m+2)A-(2m+2)A$ |
| **Theorem 1 (this note)** | **Arbitrary $S \le \operatorname{Aut}(G)$:** $b_S(Y) \ll Q \log(2 + Q/\eta)$; eliminates $\log m$ at $\eta = \Theta(1)$ (no matching prior statement located) |

## Repository Structure

- [PAPER.md](PAPER.md) — Complete, self-contained proof manuscript (Markdown).
- [paper.tex](paper.tex) — Standalone LaTeX source of the manuscript.
- [PRIOR_WORK.md](PRIOR_WORK.md) — Detailed prior-art comparison, parameter tracking, and the direct deduction of the $S = \{1\}$ bound from Raghavan v2 + GMT.
- [VERIFICATION.md](VERIFICATION.md) — Audit log (cross-family verification of all proofs and primary citations) and limitations.
- [scripts/verify_certificate.py](scripts/verify_certificate.py) — Deterministic Python script verifying the exact integer-arithmetic / outward-rounded certificate $b/k > 1.00143$ for a $2$-invariant sparse digit law at $p = 8191$, the interval sharpness asymptotics, multiplier chord gaps, and the cone-cover box counterexample parameters.

## Reproduction

Requires Python 3 and NumPy:

```sh
python3 -B scripts/verify_certificate.py
```

## Status & Attribution

- **Verification status:** All proofs in [PAPER.md](PAPER.md) and [paper.tex](paper.tex) passed independent line-by-line cross-family adversarial review (including primary-source verification of Green–Manners–Tao `arXiv:2306.13403v3` Propositions 1.2–1.3 and Raghavan `arXiv:2512.11217v2`). **Human expert peer review is pending.**
- **Open problem:** Removing the final logarithmic factor to obtain the linear bound $b_S(Y) \ll Q$ (which specializes at $p = 2, S = \{1\}$ to binary PFR and at $S = \mathbb{F}_p^\times$ to the optimal-order $b(Y) \ll k \log p$ over all prime fields) remains open.
- **AI workflow attribution:** Problem formulation and dyadic-average program orchestration were developed with Gemini (Neon); main proofs, generalizations, counterexamples, and prior-art benchmark calculations were produced by Codex (`gpt-6.2-astra`); independent line-by-line adversarial audits and literature checks were performed by Claude.

## Supplementary calculations for the orbit-gap theorem

The fixed-field counterexample and the tests for stronger entropy estimates appear in the [supplementary calculations](supplements/README.md).
