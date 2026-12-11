module

public import OrbitGap.Horizon

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
variable {G : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem mass_sum (P : Law G) : ∑ x, mass P x = 1 := by
  unfold mass
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

omit [MeasurableSingletonClass G] in
theorem shannon_sum (P : Law G) : shannon P = ∑ x, -(mass P x * log (mass P x)) := by
  rw [shannon, entropy_def, Measure.map_id, measureEntropy_eq_sum (A := Finset.univ) (by simp)]
  simp [mass, negMulLog]

theorem collision_entropy (P : Law G) : exp (-shannon P) ≤ ∑ x, (mass P x)^2 := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := mass P) (p := fun x => log (mass P x)) (fun _ _ => measureReal_nonneg)
    (mass_sum P) (fun _ _ => Set.mem_univ _)
  rw [shannon_sum, Finset.sum_neg_distrib, neg_neg]
  simp only [smul_eq_mul] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro x _
  rcases (show 0 ≤ mass P x from measureReal_nonneg).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [exp_log hx, sq]

/-- Finite relative entropy on laws for which P has support contained in Q. -/
def relEntropy (P Q : Law G) := ∑ x, mass P x * (log (mass P x) - log (mass Q x))

private theorem sqrt_log_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p ≠ 0 → q ≠ 0) :
    (√p - √q)^2 ≤ p * (log p - log q) + q - p := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, Real.sq_sqrt hq]
  have hq' := lt_of_le_of_ne hq (hs hp.ne').symm
  let t := √q / √p
  have h := Real.log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hq') (sqrt_pos.mpr hp))
  rw [log_div (sqrt_pos.mpr hq').ne' (sqrt_pos.mpr hp).ne', log_sqrt hq, log_sqrt hp.le] at h
  have hmul := mul_le_mul_of_nonneg_left h hp.le
  have he : p * (√q / √p) = √p * √q := by
    field_simp [(sqrt_pos.mpr hp).ne']
    nlinarith [sq_sqrt hp.le, mul_assoc (√p) (√q) (√p)]
  nlinarith [sq_sqrt hp.le, sq_sqrt hq, he]

/-- A finite Pinsker-type estimate with factor 4 in the squared L¹ bound. -/
theorem l1_sq_le_relative (P Q : Law G) (hs : ∀ x, mass P x ≠ 0 → mass Q x ≠ 0) :
    l1 P Q ^ 2 ≤ 4 * relEntropy P Q := by
  let a x := √(mass P x)
  let b x := √(mass Q x)
  have ha x : (a x)^2 = mass P x := sq_sqrt measureReal_nonneg
  have hb x : (b x)^2 = mass Q x := sq_sqrt measureReal_nonneg
  have hd x : |mass P x - mass Q x| = |a x - b x| * (a x + b x) := by
    rw [← ha, ← hb, sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ a x + b x by dsimp [a,b]; positivity), mul_comm]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |a x-b x|) (fun x => a x+b x)
  simp_rw [sq_abs, ← hd] at hc
  have hplus : ∑ x, (a x + b x)^2 ≤ 4 := by
    apply (Finset.sum_le_sum (g := fun x => 2*mass P x + 2*mass Q x) (fun x _ => ?_)).trans_eq
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, mass_sum]; norm_num
    · nlinarith [ha x, hb x, sq_nonneg (a x - b x)]
  have hminus := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    sqrt_log_bound (show 0 ≤ mass P x from measureReal_nonneg) (show 0 ≤ mass Q x from measureReal_nonneg) (hs x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mass_sum, add_sub_cancel_right] at hminus
  change ∑ x, (a x-b x)^2 ≤ relEntropy P Q at hminus
  apply hc.trans
  calc _ ≤ (∑ x, (a x-b x)^2) * 4 := mul_le_mul_of_nonneg_left hplus (Finset.sum_nonneg fun _ _ => sq_nonneg _)
       _ ≤ 4 * relEntropy P Q := by linarith

variable [AddCommGroup G]

theorem mass_conv (P R : Law G) (z : G) :
    mass (conv P R) z = ∑ x, mass P x * mass (translate x R) z := by
  classical
  let f := ({z} : Set G).indicator (1 : G → ℝ)
  have h (A : Law G) : mass A z = ∫ y, f y ∂A.toMeasure :=
    (integral_indicator_one (MeasurableSet.singleton z)).symm
  simp_rw [h]
  unfold conv translate
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  change (∫ y : G × G, f (y.1+y.2) ∂P.toMeasure.prod R.toMeasure) = _
  rw [integral_prod _ (.of_finite), integral_fintype (.of_finite)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

theorem shannon_translate (x : G) (P : Law G) : shannon (translate x P) = shannon P := by
  have h := entropy_comp_of_injective P.toMeasure (X := id) measurable_id (x+·) (add_right_injective x)
  simpa only [shannon, entropy_def, Measure.map_id, Function.comp_id, translate,
    ProbabilityMeasure.toMeasure_map] using h

theorem mean_relative_translate (P R : Law G) :
    ∑ x, mass P x * relEntropy (translate x R) (conv P R) = shannon (conv P R) - shannon R := by
  let T := fun x => translate x R
  let C := conv P R
  have he (x : G) : relEntropy (T x) C = -shannon R - ∑ z, mass (T x) z * log (mass C z) := by
    rw [← shannon_translate x R, shannon_sum]
    simp [relEntropy, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib, T]
  change ∑ x, mass P x * relEntropy (T x) C = _
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum, one_mul,
    Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  dsimp [T,C] at *
  simp_rw [← Finset.sum_mul, ← mass_conv, shannon_sum (conv P R), Finset.sum_neg_distrib]
  ring

theorem translate_variance (P R : Law G) :
    ∑ x, mass P x * l1 (translate x R) (conv P R)^2 ≤ 4*(shannon (conv P R)-shannon R) := by
  rw [← mean_relative_translate, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rcases (show 0 ≤ mass P x from measureReal_nonneg).eq_or_lt with hx | hx
  · simp [← hx]
  have hs z (hz : mass (translate x R) z ≠ 0) : mass (conv P R) z ≠ 0 := by
    rw [mass_conv]
    exact (lt_of_lt_of_le (mul_pos hx (lt_of_le_of_ne measureReal_nonneg hz.symm))
      (Finset.single_le_sum (f := fun i => mass P i * mass (translate i R) z)
        (fun i _ => mul_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ x))).ne'
  linarith [mul_le_mul_of_nonneg_left (l1_sq_le_relative _ _ hs) hx.le]

private theorem expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, f i^2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))

omit [MeasurableSingletonClass G] [AddCommGroup G] in
theorem l1_triangle (P R T : Law G) : l1 P T ≤ l1 P R + l1 R T := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa only [Real.dist_eq] using dist_triangle (mass P x) (mass R x) (mass T x)

omit [MeasurableSingletonClass G] [AddCommGroup G] in
theorem l1_symm (P R : Law G) : l1 P R = l1 R P := by simp_rw [l1, abs_sub_comm (mass P _) (mass R _)]

variable (S : Action G)

theorem mean_translate_variance (F : Law G) (s : ℕ) :
    ∑ x, mass F x * (𝔼 a : Fin s → S, l1 (translate x (sumLaw S F a)) (conv F (sumLaw S F a)))^2 ≤
    4*(meanEntropy S F (s+1)-meanEntropy S F s) := by
  let L x (a : Fin s → S) := l1 (translate x (sumLaw S F a)) (conv F (sumLaw S F a))
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (expect_sq (L x)) (show 0 ≤ mass F x from measureReal_nonneg)
  apply h₁.trans
  simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
  rw [meanEntropy_succ, meanEntropy, ← Finset.expect_sub_distrib, Finset.mul_expect]
  exact Finset.expect_le_expect fun a _ => translate_variance _ _

/-- A coset of the stable spectrum annihilator contains at least nine tenths of F. -/
theorem common_coset [Nontrivial G] (F : Law G) (s : ℕ)
    (hg : 4*(meanEntropy S F (s+1)-meanEntropy S F s) ≤ (eta S / 80)^2) :
    ∃ t : G ⧸ perp (largeSpectrum S F s),
      9/10 ≤ F.toMeasure.real ((QuotientAddGroup.mk' _ : G → _) ⁻¹' {t}) := by
  classical
  let cost x := 𝔼 a : Fin s → S, l1 (translate x (sumLaw S F a)) (conv F (sumLaw S F a))
  let E := Finset.univ.filter fun x => cost x ≤ eta S/8
  let V := perp (largeSpectrum S F s)
  let r := eta S/8
  have hr : 0 < r := div_pos (eta_pos S) (by norm_num)
  have htail : (∑ x ∈ Eᶜ, mass F x) * r^2 ≤ (eta S/80)^2 := by
    rw [Finset.sum_mul]
    apply le_trans _ ((mean_translate_variance S F s).trans hg)
    apply (Finset.sum_le_sum (g := fun x => mass F x * cost x ^ 2) (fun x hx => ?_)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg measureReal_nonneg (sq_nonneg _))
    have h : r ≤ cost x := le_of_lt (by simpa [E, r] using (Finset.mem_compl.mp hx))
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (cost x-r), mul_le_mul_of_nonneg_left h hr.le]) measureReal_nonneg
  have hmass : (9:ℝ)/10 ≤ ∑ x ∈ E, mass F x := by
    have H := Finset.sum_add_sum_compl E (mass F)
    rw [mass_sum] at H
    have hh : (eta S / 80)^2 = r^2/100 := by dsimp [r]; ring
    rw [hh] at htail
    have hsmall : ∑ x ∈ Eᶜ, mass F x ≤ 1/100 :=
      (le_of_mul_le_mul_right (by linarith : (∑ x ∈ Eᶜ, mass F x)*r^2 ≤ (1/100)*r^2) (sq_pos_of_pos hr))
    linarith
  have hne : E.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨y, hy⟩ := hne
  refine ⟨QuotientAddGroup.mk' V y, hmass.trans ?_⟩
  have hd := heavy_differences S F s (E : Set G) (by
    intro x hx z hz
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hz).2
    apply (Finset.expect_le_expect (fun a _ => (l1_triangle _ (conv F (sumLaw S F a)) _))).trans
    rw [Finset.expect_add_distrib]
    simp_rw [l1_symm (conv F _) (translate z _)]
    change cost x + cost z ≤ _
    linarith)
  change ∑ x ∈ E, F.toMeasure.real {x} ≤ _
  rw [sum_measureReal_singleton]
  refine measureReal_mono ?_ (measure_ne_top F.toMeasure _)
  intro x hx
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hd x hx y hy)

end OrbitGap
