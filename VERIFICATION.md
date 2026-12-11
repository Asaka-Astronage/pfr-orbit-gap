# Verification & Audit Record

[Lean verification, hypotheses and reproducible axiom audit](lean/README.md)

## Mathematical Proofs

Every theorem, lemma, and counterexample in [PAPER.md](PAPER.md) / [paper.tex](paper.tex) underwent independent cross-family adversarial review:

1. **Main Orbit-Gap Theorem ($b_S(Y) \ll Q \log(2 + Q/\eta)$ for arbitrary finite abelian $G$ and $S \le \operatorname{Aut}(G)$, including nonabelian $S$):**
   - Checked line by line for left/right Haar invariance of uniform measure on nonabelian $S$, conditional-fibre decomposition, monotonicity of $\delta_j$, Pinsker/Markov constants ($T = \lceil 10^7(1+Q)^2/\eta^2 \rceil$, $\sqrt{192Q/T} \le \eta/80$), dual stability of $\Gamma$ under $g^*$, collision-entropy/Parseval bound with $u = T^2$, tail recovery for $Z = F \bmod V$, and small-$Q$ subgroup invariance ($d[U_H; U_{gH}] \le 50Q < \log 2 \implies gH = H$).
   - **Primary-source verification:** Green–Manners–Tao (`arXiv:2306.13403v3`, §1.1, Propositions 1.2 and 1.3) verified directly against the original text: both propositions hold on arbitrary abelian groups for finitely supported laws, with Proposition 1.2(i) at $C = 4$ giving $d[U_S; Y] \le 6 d[X; Y] + \log 2$ and Proposition 1.3 giving an absolute $\epsilon_0 > 0$ and finite subgroup $H$ with both distances $\le 12 d[X; Y]$.
2. **Multipliers, Absolute Gaps, and Identity Action:**
   - Verified universal chord gap $D_a = 2\sin(\pi/(a+1))$ (attained at $\mathbb{Z}/(a+1)\mathbb{Z}$), doubling $D_2 = \sqrt{3}$ on odd-order groups, tripling $D_3 = \sqrt{2}$ on abelian $2$-groups, full scalar units $\Delta \ge 1$ (attained at $d = 6$), single cyclic CRT action ($\ge 2\sin(\pi/12)$), Frobenius and $\mathrm{SL}_n(\mathbb{F}_p)$ actions, and $S = \{1\}$ at exponent $m$.
3. **Scalar-Dilation Cost over $\mathbb{F}_p^n$:**
   - Independently re-derived the auxiliary inequality $H(U + V) \le H(U - B') + H(B' + V) - H(B')$, the recursions $F(a \pm 1) \le F(a) + 2k$ and $F(2a) \le F(2) + F(a)$, the resulting $Q_* \le \max_{c \ne 0} d[Y; cY] \le (2 + 5\lfloor\log_2|a|\rfloor) k$, and the matching $\frac{1}{2}\log p + O(1)$ lower bound on the interval $I = \{0, \dots, \lfloor\sqrt{p}\rfloor - 1\} \subset \mathbb{Z}/p\mathbb{Z}$.
4. **Cone-Cover Box Counterexample:**
   - Verified the proper box progression family $A = W \times D_1$ in $W \oplus D$ showing that at $p \le K^4$ the naive Raghavan-plus-lines extractions (line pigeonhole, richest translate span, bounded sums $hP$ and $jA$) fail to recover an $|A|\exp(O(L\log(2+L)))$ subspace witness. Note that a different elementary extraction operating in entropic distance $O(f)$ remains open.
5. **Prior-Art Check (`PRIOR_WORK.md`):**
   - Explicitly checked Raghavan `arXiv:2512.11217v1/v2` and demonstrated that while neither version states $b(Y) \ll k\log(2+mk)$ explicitly, the unrestricted $S = \{1\}$ estimate can be deduced from Raghavan v2 Propositions 3.1 & 4.2–4.3 + GMT by choosing spectral radius $1/(2m)$. No prior match was located for the general $(G, S, \eta)$ orbit-gap theorem or its absolute-gap consequences.

## Numerical Verification

Run:

```sh
python3 -B scripts/verify_certificate.py
```

The script deterministically verifies:
1. **Exact outward-rounded lower bound $b(Y)/d[Y; Y] > 1.00143$** for the $2$-invariant sparse signed-digit law on $\mathbb{Z}/8191\mathbb{Z}$ ($m = \operatorname{ord}_{8191}(2) = 13$, digit weights $\{-1: 1, 0: 24, 1: 1\}$), using exact arbitrary-precision Python integers for convolution counts and 50+ digit directed-rounding `Decimal` logarithms (ruling out constant $1$ in the dyadic/orbit conjecture).
2. **Interval sharpness** on $\mathbb{Z}/p\mathbb{Z}$ for $p \in \{101, 503, 2003, 10007\}$, confirming $k \to 1/2$, $b / \log p \to 1/4$, and $Q_* / \log p \to 1/2$.
3. **Exact chord gaps** $\Delta(G, S)$ for doubling on odd orders, tripling on powers of $2$, full scalar units on all moduli $2 \le m \le 60$ (confirming minimum $1.0$ attained at $m = 6$), and the CRT cyclic generator.
4. **Cone box counterexample** doubling and intersection sizes at $p = 101, 503$.

## Limitations

- Human expert peer review has not yet been conducted.
- The absolute constant $C$ in Theorem 1 is ineffective because Green–Manners–Tao Proposition 1.3 leaves $\epsilon_0$ unspecified (though every constant outside $Q \le q_0$ is explicit).
- Removing the final $\log(2 + Q/\eta)$ factor to achieve a linear bound $b_S(Y) \ll Q$ remains open.
