module

public import OrbitGap.Concentration
public import OrbitGap.Subgroups

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

private theorem translate_test (a : G) (R : Law G) (f : G → ℝ) :
    ∑ z, mass (translate a R) z * f z = ∑ y, mass R y * f (a+y) := by
  have h := integral_map (μ := R.toMeasure) (φ := (a+·)) (f := f)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [integral_fintype (.of_finite), integral_fintype (.of_finite)] at h
  exact h

private theorem cross_entropy (P R : Law G) (a : G) (ha : 0 < mass P a) :
    shannon R ≤ ∑ y, mass R y * (-log (mass (conv P R) (a+y))) := by
  let A := translate a R
  let C := conv P R
  have hs x (hx : mass A x ≠ 0) : mass C x ≠ 0 := by
    rw [show C = conv P R from rfl, mass_conv]
    exact (lt_of_lt_of_le (mul_pos ha (lt_of_le_of_ne measureReal_nonneg hx.symm))
      (Finset.single_le_sum (f := fun i => mass P i * mass (translate i R) x)
        (fun i _ => mul_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ a))).ne'
  have h := l1_sq_le_relative A C hs
  have h' : 0 ≤ relEntropy A C := by nlinarith [sq_nonneg (l1 A C)]
  rw [← translate_test a R (fun z => -log (mass C z)), ← shannon_translate a R, shannon_sum]
  unfold relEntropy at h'
  simp only [mul_sub, Finset.sum_sub_distrib] at h'
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

private theorem entropy_cost (P R : Law G) :
    ∑ x, mass P x * ∑ y, mass R y * (-log (mass (conv P R) (x+y))) = shannon (conv P R) := by
  simp_rw [← translate_test _ R (fun z => -log (mass (conv P R) z)), Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← mass_conv, mul_neg, Finset.sum_neg_distrib, shannon_sum, Finset.sum_neg_distrib]

private theorem row_column {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : ι) :
    (∑ y, f a y) + (∑ x, f x b) ≤ (∑ x, ∑ y, f x y) + f a b := by
  have h := Finset.sum_le_sum (s := Finset.univ.erase a) fun x _ =>
    Finset.single_le_sum (f := f x) (fun y _ => hf x y) (Finset.mem_univ b)
  rw [← Finset.sum_erase_add _ (fun x => f x b) (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun x => ∑ y, f x y) (Finset.mem_univ a)]
  linarith

/-- A law with a heavy atom has small entropy relative to its self-distance.
The proof counts the heavy row and column in the independent difference table. -/
theorem heavy_atom_entropy (P : Law G) (a : G) (ha : 9/10 ≤ mass P a) :
    shannon P ≤ 2 * distance P P + 4 := by
  classical
  let R := push (AddEquiv.neg G) P
  let C := conv P R
  let w := mass P a
  have hw : 9/10 ≤ w := ha
  have hw' : w ≤ 1 := measureReal_le_one
  have hwpos : 0 < w := by linarith
  have hr : mass R (-a) = w := by
    unfold mass R push
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply Measurable.of_discrete (.singleton _)]
    congr 1
    ext x
    simp
  have hc0 : w^2 ≤ mass C 0 := by
    rw [show C = conv P R from rfl, mass_conv]
    apply le_trans _ (Finset.single_le_sum (f := fun x => mass P x * mass (translate x R) 0)
      (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ a))
    have he : mass (translate a R) 0 = mass R (-a) := by
      unfold mass translate
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply Measurable.of_discrete (.singleton _)]
      congr 1
      ext x
      simp [eq_neg_iff_add_eq_zero, add_comm]
    rw [he, hr, sq]
  let cost z := -log (mass C z)
  have hcost z : 0 ≤ cost z := neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)
  have hcost0 : cost 0 ≤ 2 := by
    have hc : (1:ℝ)/4 ≤ mass C 0 := by nlinarith
    have hlog := log_le_log (by norm_num : 0 < (1:ℝ)/4) hc
    rw [log_div one_ne_zero (by norm_num), log_one, show (4:ℝ) = 2^2 by norm_num, log_pow] at hlog
    dsimp [cost]
    norm_num at hlog
    linarith [log_two_lt_d9]
  let f x y := mass P x * (mass R y * cost (x+y))
  have h := row_column f (fun x y => mul_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg (hcost _))) a (-a)
  have htotal : (∑ x, ∑ y, f x y) = shannon C := by simp_rw [f, ← Finset.mul_sum]; exact entropy_cost P R
  have hrow : w * shannon R ≤ ∑ y, f a y := by
    simp_rw [f, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cross_entropy P R a hwpos) hwpos.le
  have hcol : w * shannon P ≤ ∑ x, f x (-a) := by
    have hh := cross_entropy R P (-a) (hr ▸ hwpos)
    rw [conv_comm R P] at hh
    have h' x : f x (-a) = w * (mass P x * cost (-a+x)) := by dsimp [f]; rw [hr, add_comm x]; ring
    simp_rw [h', ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hh hwpos.le
  have hcorner : f a (-a) ≤ 2 := by
    simp only [f, hr, add_neg_cancel]
    change w * (w * cost 0) ≤ _
    exact (mul_le_of_le_one_left (mul_nonneg hwpos.le (hcost _)) hw').trans
      ((mul_le_of_le_one_left (hcost 0) hw').trans hcost0)
  have hmean : shannon C = distance P P + shannon P := by
    rw [show C = conv P R from rfl, entropy_conv_eq, show push (AddEquiv.neg G) R = P by
      dsimp [R]; rw [← push_add, show (AddEquiv.neg G : AddAut G) + AddEquiv.neg G = 0 by ext; simp, push_zero],
      shannon_push]
    ring
  rw [htotal, hmean] at h
  change w * shannon (push _ P) ≤ _ at hrow
  rw [shannon_push] at hrow
  have hH : 0 ≤ shannon P := entropy_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_right hw hH, distance_nonneg P P]

end OrbitGap
