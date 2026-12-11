module

public import OrbitGap.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

def mass (Y : Law G) (x : G) := Y.toMeasure.real {x}
def l1 (Y Z : Law G) := ∑ x, |mass Y x - mass Z x|
def translate (x : G) (Y : Law G) := Y.map (x + ·)

theorem fourier_sum (Y : Law G) (χ : Dual G) :
    fourier Y χ = ∑ x, (mass Y x : ℂ) * χ x := by
  rw [fourier, integral_fintype (.of_finite : Integrable χ Y.toMeasure)]
  rfl

theorem fourier_translate (Y : Law G) (χ : Dual G) (x : G) :
    fourier (translate x Y) χ = χ x * fourier Y χ := by
  unfold fourier translate
  rw [ProbabilityMeasure.toMeasure_map, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [AddChar.map_add_eq_mul]
  exact integral_const_mul _ _

theorem fourier_l1 (Y Z : Law G) (χ : Dual G) : ‖fourier Y χ - fourier Z χ‖ ≤ l1 Y Z := by
  rw [fourier_sum, fourier_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul, norm_mul, χ.norm_apply, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

theorem chord_mul_le_l1 (Y : Law G) (χ : Dual G) (x y : G) :
    chord χ (x-y) * ‖fourier Y χ‖ ≤ l1 (translate x Y) (translate y Y) := by
  have h := fourier_l1 (translate x Y) (translate y Y) χ
  rw [fourier_translate, fourier_translate, ← sub_mul, norm_mul] at h
  have hy := (χ.val_isUnit y).ne_zero
  rw [chord, AddChar.map_sub_eq_div, ← div_self hy, ← sub_div, norm_div, χ.norm_apply, div_one,
    norm_sub_rev]
  exact h

/-- Parseval for counting measure on G and probability measure on the dual. -/
theorem parseval (Y : Law G) : (𝔼 χ : Dual G, ‖fourier Y χ‖ ^ 2) = ∑ x, (mass Y x)^2 := by
  classical
  let f (x : G) : ℂ := mass Y x
  have he (χ : Dual G) : ((‖fourier Y χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (f x * f y) * χ (x-y) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fourier_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul, Complex.conj_ofReal, ← AddChar.inv_apply_eq_conj, AddChar.map_sub_eq_div]
    dsimp [f]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect, Complex.ofReal_sum]
  simp_rw [he, Finset.expect_sum_comm, ← Finset.mul_expect, AddChar.expect_apply_eq_ite]
  simp [f, sub_eq_zero, mul_ite, sq]

variable (S : Action G)

theorem largeSpectrum_mean_norm (Y : Law G) (s : ℕ) {χ : Dual G}
    (hχ : χ ∈ largeSpectrum S Y s) :
    1 / 2 ≤ 𝔼 a : Fin s → S, ‖fourier (sumLaw S Y a) χ‖ := by
  apply (show (1 : ℝ)/2 ≤ moment S Y χ ^ s from hχ).trans
  rw [← fourier_second_moment]
  apply Finset.expect_le_expect
  intro a _
  exact sq_le (norm_nonneg _) (fourier_norm_le_one _ _)

theorem heavy_differences [Nontrivial G] (Y : Law G) (s : ℕ) (E : Set G)
    (hE : ∀ x ∈ E, ∀ y ∈ E, (𝔼 a : Fin s → S,
      l1 (translate x (sumLaw S Y a)) (translate y (sumLaw S Y a))) ≤ eta S / 4) :
    ∀ x ∈ E, ∀ y ∈ E, x-y ∈ perp (largeSpectrum S Y s) := by
  intro x hx y hy
  have he := eta_pos S
  rw [← SetLike.mem_coe, ← bohr_eq_perp_of_lt_eta (largeSpectrum_stable S Y s)
    (show 0 ≤ eta S / 2 by positivity) (show eta S / 2 < eta S by linarith)]
  intro χ hχ
  have hl := largeSpectrum_mean_norm S Y s hχ
  have hd : chord χ (x-y) * (𝔼 a : Fin s → S, ‖fourier (sumLaw S Y a) χ‖) ≤ eta S / 4 := by
    rw [Finset.mul_expect]
    exact (Finset.expect_le_expect fun a _ => chord_mul_le_l1 (sumLaw S Y a) χ x y).trans
      (hE x hx y hy)
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ chord χ (x-y) from norm_nonneg _)]

end OrbitGap
