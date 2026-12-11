module

public import OrbitGap.Entropy
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

def fourier (Y : Law G) (χ : Dual G) := ∫ x, χ x ∂Y.toMeasure

variable (S : Action G)

def moment (Y : Law G) (χ : Dual G) := 𝔼 c : S, ‖fourier Y (pull c χ)‖ ^ 2

def largeSpectrum (Y : Law G) (s : ℕ) : Set (Dual G) := {χ | 1 / 2 ≤ moment S Y χ ^ s}

omit [MeasurableSingletonClass G] in
theorem moment_pull (Y : Law G) (χ : Dual G) (g : S) : moment S Y (pull g χ) = moment S Y χ := by
  apply Fintype.expect_equiv (Equiv.addLeft g)
  exact fun _ => rfl

omit [MeasurableSingletonClass G] in
theorem largeSpectrum_stable (Y : Law G) (s : ℕ) : Stable S (largeSpectrum S Y s) := by
  intro g χ hχ
  change 1 / 2 ≤ moment S Y (pull g χ) ^ s
  rwa [moment_pull]

/-- Push forward the product law of independent copies along the sum with fixed coefficients. -/
def sumLaw (Y : Law G) {s : ℕ} (a : Fin s → S) : Law G :=
  ⟨(Measure.pi (fun _ : Fin s => Y.toMeasure)).map (fun x => ∑ i, (a i).val (x i)), inferInstance⟩

theorem fourier_sumLaw (Y : Law G) {s : ℕ} (a : Fin s → S) (χ : Dual G) :
    fourier (sumLaw S Y a) χ = ∏ i, fourier Y (pull (a i) χ) := by
  unfold fourier
  change ∫ x, χ x ∂(Measure.pi _).map _ = _
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hsum (t : Finset (Fin s)) (f : Fin s → G) : χ (∑ i ∈ t, f i) = ∏ i ∈ t, χ (f i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
  simp only [hsum]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin s => Y.toMeasure) (fun i x => χ ((a i).val x))

theorem fourier_second_moment (Y : Law G) (χ : Dual G) (s : ℕ) :
    (𝔼 a : Fin s → S, ‖fourier (sumLaw S Y a) χ‖ ^ 2) = moment S Y χ ^ s := by
  classical
  simp only [fourier_sumLaw, norm_prod, Finset.prod_pow, moment, Finset.expect_pow,
    Fintype.piFinset_univ]

omit [MeasurableSingletonClass G] in
theorem fourier_norm_le_one (Y : Law G) (χ : Dual G) : ‖fourier Y χ‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp [χ.norm_apply]

end OrbitGap
