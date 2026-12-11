# Verification report for the PFR orbit gap

**Theorem 1 is verified in Lean, conditional on the two diagonal GMT propositions used by the paper.** The declaration `OrbitGap.orbit_gap` proves the existence of a single positive C such that every nontrivial finite abelian G, automorphism subgroup S, and law Y satisfy b(Y) ≤ b_S(Y) ≤ C Q log(2+Q/η). The axiom audit covers this declaration, both quantitative intermediate estimates, and the corollaries. The GMT inputs are ordinary hypotheses of the theorem. [Main.lean](OrbitGap/Main.lean)

## Statement conventions

The published paper defines the raw chord gap Δ using a minimum over all pairs with χ(z) ≠ 1 and defines η = min(1, Δ). Thus Δ ≥ √3 for doubling on odd-order groups and Δ ≥ √2 for tripling on 2-groups, with η = 1 in each case. The closed Bohr set uses a radius ρ ≥ 0, including ρ = 0. A negative radius and a nonempty spectrum would exclude the group identity. [Published statement](../PAPER.md)

The ambient type has an additive commutative group structure. All gap theorems assume finiteness and nontriviality. Character separation supplies an actual admissible pair, and every minimum and maximum in the gap is attained. A probability law on a finite discrete space is a Mathlib probability measure. In the orbit group, Lean writes composition of additive automorphisms as addition and the identity as zero. The type of the acting group permits noncommuting automorphisms. Stability under every member, including the inverse, gives equality of subgroup images.

## Proof and correspondence

1. The entropy, automorphism-average and subgroup-distance definitions use the finite measures and independent copies appearing in §1. Compactness supplies a minimizing pair. The conditional Ruzsa inequality and fibre penalty yield (2) after normalizing and averaging both lists. Diminishing increments and the length-doubling inequality give (3), with the published constants. The Lean proof telescopes (2) before a simultaneous induction on both entropies and the distance.
2. The mean relative entropy of a translate against the convolution equals the entropy increment. The squared L¹ estimate uses a Hellinger proof with factor 4. The paper uses the sharper factor 2. Its original choice of T still suffices in Lean. Markov's inequality and the orbit-averaged Fourier second moment put at least nine tenths of the mass in a single coset of the invariant annihilator.
3. The size argument bounds the integrand on the spectrum by the squared Fourier transform of the uniform annihilator law, which equals one there. Parseval then gives the required reciprocal subgroup size directly. A second Parseval estimate controls the complement. Jensen and the smoothing entropy bound give the lower bound on the total integral.
4. Quotienting contracts Ruzsa distance. A heavy atom gives H(Z) ≤ 2d(Z,Z)+4 by summing the heavy row and column of the independent difference table and subtracting their overlap. This replaces the binary-conditioning calculation in the paper and suffices for the same theorem.
5. The calculation uses T = ⌈10⁷(1+Q)²/η²⌉, N = T⁴ and λ = 1/(1000 log(2N)). It proves b_S ≤ 100 + 10000 Q log(2T). At Q ≤ min(ε/2, log(2)/100) the stronger invariant bound b_S ≤ 24Q applies. Absorption gives the advertised single absolute C for all Q, including zero.
6. Corollary 2 also bounds the number of occupied quotient cosets and the subgroup size for any nonempty finite set. The scalar results include finite-field cones, the cyclic CRT action, equality at modulus 6 for full units, sharpness at a+1 for every multiplier a ≥ 2, and the exact identity gap at the group exponent. The interval result proves the logarithmic obstruction with k ≤ log 2. The exact limit k → 1/2, the full-dilation average, auxiliary Frobenius/matrix examples, the proper-box example, and the 8191-point numerical certificate are outside the present Lean development.

## External mathematics

The structure `OrbitGap.ExternalInputs` is an ordinary theorem parameter, quantified over all finite abelian groups and laws in the chosen universe. Its `uniform_set` field gives a nonempty set B with d(F,U_B) ≤ 6 d(F,F) + log 2. Its `epsilon_pos` and `small_self` fields give a single positive absolute ε and a subgroup H with d(Y,U_H) ≤ 12 d(Y,Y) whenever d(Y,Y) ≤ ε. These are the diagonal instances of Proposition 1.2(i), equation (1.5) with C=4, and Proposition 1.3. The general theorem uses both fields. The small-Q and zero-Q branches need only the second assertion. No existence assertion for this structure is postulated. [Green–Manners–Tao](https://arxiv.org/html/2306.13403v3)

The orbit-averaged recurrence is derived locally. Raghavan's recurrence for the original setting is mathematical background. No field of the input structure assumes the new recurrence, the new entropy bound, or the paper's cone result. The entropic sum–difference inequality is supplied as a checked Lean proof in the vendor library. [Raghavan](https://arxiv.org/html/2512.11217v2)

## Reproduction

Use Elan and the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). In this directory run:

```sh
lake exe cache get
lake --wfail build
lake env lean VerifyAxioms.lean > actual-axioms.txt
diff -u axioms.txt actual-axioms.txt
```

A fresh build of the public modules using cached dependencies succeeded. All 168 axiom reports matched the [expected output](axioms.txt) byte for byte. The two GMT propositions are ordinary hypotheses. The project contains no proof of those inputs. No A/B/C grade or separate ChatGPT referee report is recorded for this release.

## File-by-file paper mapping

### OrbitGap/Basic.lean

§1. Types for automorphisms and complex additive characters, attained finite extrema, the two orbit gaps, stability, the closed Bohr set, and its invariant annihilator.

Public theorems include `le_maximum`, `maximum_attained`, `minimum_le`, `minimum_attained`, `perp_invariant`, `delta_pos`, `delta_mono`, `eta_pos`, `bohr_eq_perp`, `bohr_eq_perp_of_lt_eta`.

### OrbitGap/Chord.lean

§3.1. Escape of an orbit of arguments on the circle, the cyclic multiplier bound, strict collapse, odd-order doubling, tripling on groups of order coprime to 3, the 2-group specialization, the identity lower bound, and the quadratic recurrence used for CRT.

Public theorems include `exp_phase`, `chord_eq`, `multiplier_delta`, `cyclic_multiplier_delta`, `multiplier_collapse`, `doubling_delta`, `doubling_eta`, `tripling_delta`, `tripling_eta`, `twoGroup_coprime_three`, `identity_delta`, `quadratic_multiplier_delta`.

### OrbitGap/Scalars.lean

§3.1. Scalar actions and linear subspaces, construction of a centered primitive residue, lifting units across moduli, and the full-unit and single cyclic CRT gaps.

Public theorems include `centered_unit`, `unit_delta`, `unit_eta`, `crt_unit`, `cyclic_CRT_delta`.

### OrbitGap/Sharp.lean

§3.1. Exact gap on the cyclic multiplier witness modulo a+1, exact identity gap on a cyclic group, full-unit sharpness modulo 6, the canonical module for a group killed by m, character extension, and the exact identity gap at the exponent.

Public theorems include `sharp_multiplier`, `identity_cyclic_exact`, `unit_six_exact`, `exponent_units_eta`, `extend_character`, `identity_exact`.

### OrbitGap/Entropy.lean

§1 and §2. Actual probability laws, Shannon entropy and Ruzsa distance, orbit averages, subgroup distances, invariance, the entropy difference inequality, triangle bounds, and attainment of the minimum.

Public theorems include `distance_nonneg`, `distance_symm`, `distance_triangle`, `entropy_difference`, `distance_push`, `push_zero`, `push_add`, `uniform_entropy`, `subgroup_distance`, `q_nonneg`, `q_symm`, `q_push_right`, `q_push_left`, `distance_le_q_add`, `self_le_two_q`, `orbit_distance_le`, `b_le_bS`, `bS_attained`.

### OrbitGap/Fourier.lean

§2.2. Finite product laws for independent summands, stability of the threshold spectrum, product of Fourier coefficients, the orbit-averaged second moment, and the norm bound.

Public theorems include `moment_pull`, `largeSpectrum_stable`, `fourier_sumLaw`, `fourier_second_moment`, `fourier_norm_le_one`.

### OrbitGap/Variational.lean

§2.1. Existence of minimizers by compactness, their three comparison estimates, and the conditional four-variable inequality averaged over the automorphism group.

Public theorems include `exists_minimizers`, `minimizer_estimates`, `averaged_fibre`.

### OrbitGap/Fibres.lean

§2.1. Conditional probabilities on each positive-mass atom, the averaged conditional distance, reference penalty via mutual information, and minimizer comparison in each pair of fibres.

Public theorems include `weightAt_sum`, `q_law`, `conditional_q`, `reference_penalty`, `fibre_step`.

### OrbitGap/Sums.lean

§2.1–2.2. Fourier inversion and uniqueness, convolution, addition of independent laws, normalized lists, and the fixed-list convolution recurrence.

Public theorems include `fourier_inversion`, `fourier_ext`, `fourier_conv`, `fourier_push`, `shannon_push`, `lawOf_indep_add`, `entropy_lawOf`, `sumLaw_cons`, `sumLaw_left`, `convolution_step`.

### OrbitGap/Recurrence.lean

§2.1. Independent averages over two coefficient lists, normalization of a random head coefficient, and the paper’s exact distance recurrence (2).

Public theorems include `normalize_head`, `meanEntropy_succ`, `meanDistance_succ`, `distance_recurrence`.

### OrbitGap/Spectrum.lean

§2.2–2.3. Fourier transform of a translate, comparison with the counting L¹ norm, Parseval with uniform measure on the dual, and containment of all heavy-set differences in the annihilator under the stated L¹ bound.

Public theorems include `fourier_sum`, `fourier_translate`, `fourier_l1`, `chord_mul_le_l1`, `parseval`, `largeSpectrum_mean_norm`, `heavy_differences`.

### OrbitGap/Subgroups.lean

§2.3. Distance between uniform subgroup laws, rigidity below log 2 for equal-size subgroups, the two GMT input fields, and the invariant subgroup witness for small or zero Q.

Public theorems include `push_subgroupLaw`, `subgroup_pair_distance`, `equal_size_subgroup_rigidity`, `small_Q`, `zero_Q`.

### OrbitGap/Cone.lean

§3.1. Finite-field scalar gap, equality Q=k for cone laws, upper bound by log doubling, and extraction of a centered linear subspace with explicit size and intersection bounds in terms of b_S.

Public theorems include `field_eta`, `center_cone`, `cone_Q`, `cone_Q_le_log_doubling`, `cone_subgroup_reduction`.

### OrbitGap/Interval.lean

§4. Prime-order subgroup classification for b, interval cardinality, the exact interval subgroup distance, uniformly bounded self-distance, and a quantitative lower bound for the floor-square-root interval.

Public theorems include `distance_bot`, `distance_top`, `prime_b`, `interval_card`, `interval_b`, `interval_difference_card`, `interval_self`, `sqrt_interval_lower`.

### OrbitGap/Growth.lean

§2.1. Diminishing entropy increments by Kaimanovich–Vershik, normalization at length one, independent concatenation of lists, and the eight-times-D bound on doubling the length.

Public theorems include `conv_comm`, `convolution_increment`, `entropy_conv_eq`, `entropy_conv_ge`, `meanEntropy_mono`, `meanEntropy_antitone_increments`, `sumLaw_append`, `meanEntropy_double`, `meanDistance_eq`, `doubling_entropy_growth`, `sumLaw_one`, `meanEntropy_one`, `meanDistance_one`.

### OrbitGap/Horizon.lean

§2.1. Bound each increment using the block starting at floor(n/2). Telescope (2) and induct with harmonic numbers to obtain all three bounds in (3).

Public theorems include `meanDistance_symm`, `increment_le`, `horizon_bounds`, `logarithmic_growth`.

### OrbitGap/Concentration.lean

§2.2. A finite relative-entropy estimate gives a squared L¹ bound with constant 4. Averaging the exact entropy gain, applying Markov, and collapsing the stable spectrum produces a coset of mass at least 9/10. Includes the Shannon–collision inequality used in §2.3.

Public theorems include `mass_sum`, `shannon_sum`, `collision_entropy`, `l1_sq_le_relative`, `mass_conv`, `shannon_translate`, `mean_relative_translate`, `translate_variance`, `l1_triangle`, `l1_symm`, `mean_translate_variance`, `common_coset`.

### OrbitGap/Size.lean

§2.3. Smooth the normalized sum by a uniform-set law, bound its collision probability above by a frequency split and below by Jensen, then bound the size of the annihilator.

Public theorems include `uniform_parseval`, `fourier_perp`, `smoothing_entropy`, `smoothed_collision`, `annihilator_size`.

### OrbitGap/Tail.lean

§2.3. Entropy recovery from a heavy atom. Counting the heavy row and column of the independent difference table proves H(P) ≤ 2 d(P,P) + 4.

Public theorems include `heavy_atom_entropy`.

### OrbitGap/Main.lean

Theorem 1. Transfer the quotient estimates back to Y, choose the time horizon and positive penalty, establish the additive-constant bound, and combine it with small-distance rigidity. The final constant precedes all group, action, and law quantifiers.

Public theorems include `q_invariant_target`, `subgroup_reduction`, `preliminary_bound`, `orbitConstant_pos`, `orbit_gap_bound`, `orbit_gap`.

### OrbitGap/Corollaries.lean

Corollaries 1 and 2. The entropy bounds for integer multipliers, doubling and invariant laws, 2-group tripling, full scalar units, and the identity action. The finite-field result includes zero-dimensional spaces and gives a centered subspace with both exponents bounded by (4C+4)L log(2+L). Also checks the trivial-group distance.

Public theorems include `trivial_distance`, `Q_cyclic_fixed`, `identity_Q`, `identity_bS`, `scaled_gap_bound`, `integer_multiplier_bound`, `absolute_gap_bound`, `doubling_bound`, `doubling_fixed_bound`, `tripling_bound`, `unit_bound`, `identity_bound`, `cone_bound`.


### OrbitGap/Cover.lean

Corollary 2. Ruzsa’s set triangle inequality bounds k by twice the logarithm of doubling. A large fibre of the quotient map yields both a subgroup size bound and a bound on the number of occupied cosets. At exponent m, one can take the covering exponent (8C+2)L log(2+mL).

Public theorems include `set_self_doubling`, `uniform_coset_cover`, and `exponent_coset_cover`.


## Vendored dependency and attribution

The vendored modules come from the [teorth/pfr](https://github.com/teorth/pfr/tree/e41b48166c47ec1bbd9af95cb500a8f69b7bd7a8) at revision `e41b48166c47ec1bbd9af95cb500a8f69b7bd7a8`. The sum–difference file extracts the needed part of the upstream proof. The Ruzsa distance file exposes the exact quotient identity already proved inside the projection inequality. The set-distance file exposes its definition to the module system. These modules compile as source. [Upstream PFR revision](https://github.com/teorth/pfr/tree/e41b48166c47ec1bbd9af95cb500a8f69b7bd7a8)

| Path within Vendor | Role |
|---|---|
| `PFR/Fibring.lean` | The fibring identity |
| `PFR/ForMathlib/ConditionalIndependence.lean` | Conditional independent copies with a specified common coordinate. |
| `PFR/ForMathlib/Entropy/Basic.lean` | Entropy and conditional entropy |
| `PFR/ForMathlib/Entropy/Group.lean` | Translation, negation, and entropy inequalities for group-valued variables. |
| `PFR/ForMathlib/Entropy/Kernel/Basic.lean` | Entropy of a kernel with respect to a measure |
| `PFR/ForMathlib/Entropy/Kernel/Group.lean` | Kernel entropy and mutual information in a commutative group |
| `PFR/ForMathlib/Entropy/Kernel/MutualInfo.lean` | Mutual Information of kernels |
| `PFR/ForMathlib/Entropy/Kernel/RuzsaDist.lean` | Ruzsa distance between kernels |
| `PFR/ForMathlib/Entropy/Measure.lean` | Entropy of a measure |
| `PFR/ForMathlib/Entropy/RuzsaDist.lean` | Ruzsa distance |
| `PFR/ForMathlib/Entropy/RuzsaSetDist.lean` | Ruzsa distance between uniform laws on sets |
| `PFR/ForMathlib/FiniteRange/ConditionalProbability.lean` | Conditioning identities for finite-range variables. |
| `PFR/ForMathlib/FiniteRange/Defs.lean` | Finite-range variables and closure under maps and products. |
| `PFR/ForMathlib/FiniteRange/IdentDistrib.lean` | Finite-range independent copies and equal distributions. |
| `PFR/ForMathlib/Pair.lean` | Joint variables and translations between tuple representations. |
| `PFR/ForMathlib/Uniform.lean` | Uniform random variables, supports, and entropy. |
| `PFR/Mathlib/Data/Set/Card.lean` | Cardinality of intersections with singletons. |
| `PFR/Mathlib/Data/Set/Insert.lean` | Singleton-intersection simplification lemmas. |
| `PFR/Mathlib/MeasureTheory/Constructions/Pi.lean` | Evaluation maps of finite product measures. |
| `PFR/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean` | Reduction of the nonnegative integral to a full-measure set. |
| `PFR/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean` | Nonnegative integrals as sums on discrete supports. |
| `PFR/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean` | Measurability attributes for product projections. |
| `PFR/Mathlib/MeasureTheory/Measure/Dirac/Def.lean` | Real-valued evaluation of a Dirac measure. |
| `PFR/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean` | Recognizing full measure via singleton masses. |
| `PFR/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean` | Continuity of atom evaluations and finite-law convergence. |
| `PFR/Mathlib/MeasureTheory/Measure/Prod.lean` | Product-measure atom masses and finite support. |
| `PFR/Mathlib/MeasureTheory/Measure/Real.lean` | Real masses of preimages, products, and marginals. |
| `PFR/Mathlib/Probability/ConditionalProbability.lean` | Conditional mass formulas and probability normalization. |
| `PFR/Mathlib/Probability/IdentDistrib.lean` | Equal distributions under composition, products, and conditioning. |
| `PFR/Mathlib/Probability/Independence/Basic.lean` | Independence of blocks and sums, and independence under transformations. |
| `PFR/Mathlib/Probability/Independence/Kernel/IndepFun.lean` | Kernel-valued independence of finite blocks. |
| `PFR/Mathlib/Probability/Kernel/Composition/Comp.lean` | Mapped kernels, coordinate swaps, and marginalization. |
| `PFR/Mathlib/Probability/Kernel/Disintegration.lean` | Disintegration of kernels in finite spaces |
| `PFR/Mathlib/Probability/UniformOn.lean` | Uniform probability mass on a finite set and its singleton formulas. |
| `PFR/SumDifference.lean` | Sum–difference inequalities used by the paper |
