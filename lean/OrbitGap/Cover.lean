module

public import OrbitGap.Corollaries
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped Pointwise
universe u
variable {G : Type u} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem set_self_doubling (A : Set G) (hn : A.Nonempty) :
    distance (uniform A hn) (uniform A hn) ≤ 2*log (((A+A).ncard:ℝ)/A.ncard) := by
  classical
  let _ := Fintype.ofFinite G
  let B := (Set.toFinite A).toFinset
  have hB : (B : Set G) = A := Set.Finite.coe_toFinset _
  have hc := Finset.ruzsa_triangle_inequality_sub_add_add B B B
  have hcard (C : Finset G) : (C : Set G).ncard = C.card := Set.ncard_coe_finset _
  have hd := setRuzsaDist_le A A hn hn
  simp only [Nat.card_coe_set_eq] at hd
  have hineq : ((A-A).ncard:ℝ)*A.ncard ≤ (A+A).ncard*(A+A).ncard := by
    rw [← hB, ← Finset.coe_sub, ← Finset.coe_add, hcard, hcard, hcard]; exact_mod_cast hc
  have hp : 0 < (A.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  have hdif : 0 < ((A-A).ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (hn.sub hn)
  have hadd : 0 < ((A+A).ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (hn.add hn)
  have hlog := log_le_log (mul_pos hdif hp) hineq
  rw [log_mul hdif.ne' hp.ne', log_mul hadd.ne' hadd.ne'] at hlog
  rw [log_div hadd.ne' hp.ne']
  unfold distance
  rw [rdist_eq_rdistm, Measure.map_id]
  change setRuzsaDist A A ≤ _
  linarith

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem count_occupied (A : Set G) (V : AddSubgroup G) (t : G ⧸ V) :
    let p := QuotientAddGroup.mk' V
    (p '' A).ncard * (A ∩ p ⁻¹' {t}).ncard ≤ (A+A).ncard := by
  classical
  let p := QuotientAddGroup.mk' V
  let I := p '' A
  let B := A ∩ p ⁻¹' {t}
  have hex (i : I) : ∃ x, x ∈ A ∧ p x = i.val := i.property
  let rep i := (hex i).choose
  let f (v : I × B) : A+A := ⟨rep v.1 + v.2.val, Set.add_mem_add (hex _).choose_spec.1 v.2.property.1⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : rep i + x.val = rep j + y.val := congrArg Subtype.val h
    have hx : p x.val = t := x.property.2
    have hy : p y.val = t := y.property.2
    have hp := congrArg p he
    simp only [map_add, hx, hy, rep, (hex _).choose_spec.2, add_left_inj] at hp
    obtain rfl : i = j := Subtype.ext hp
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hi

/-- One element of the quotient image is one occupied coset, so its cardinality is the covering number. -/
theorem uniform_coset_cover (A : Set G) (hn : A.Nonempty) (V : AddSubgroup G) :
    let Y := uniform A hn
    let d := distance Y (subgroupLaw V)
    (Nat.card V : ℝ) ≤ A.ncard*exp (2*d) ∧
      (((QuotientAddGroup.mk' V) '' A).ncard : ℝ) ≤ ((A+A).ncard / (A.ncard : ℝ))*exp (2*d) := by
  let Y := uniform A hn
  let p := QuotientAddGroup.mk' V
  let d := distance Y (subgroupLaw V)
  have : MeasurableSingletonClass (G ⧸ V) := ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  have hu : IsUniform (V : Set G) id (subgroupLaw V).toMeasure := isUniform_uniformOn
  have hV : shannon (subgroupLaw V) = log (Nat.card V) := by
    simpa [shannon, ← Nat.card_coe_set_eq] using hu.entropy_eq' (Set.toFinite _) measurable_id
  have hA : shannon Y = log A.ncard := uniform_entropy _ _
  have h₀ : 0 < (A.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  have h := (abs_le.mp (entropy_difference Y (subgroupLaw V))).1
  rw [hA,hV] at h
  constructor
  · rw [← exp_log (by exact_mod_cast Nat.card_pos : 0 < (Nat.card V : ℝ)),
      ← exp_log h₀, ← exp_add, exp_le_exp]
    linarith
  · have he : H[p ; Y.toMeasure] ≤ 2*d := ent_of_proj_le (μ := Y.toMeasure) measurable_id
      measurable_id (Set.toFinite (V : Set G)) hu
    obtain ⟨t,ht⟩ := prob_ge_exp_neg_entropy' (μ := Y.toMeasure) p Measurable.of_discrete
    have hm := (exp_le_exp.mpr (by linarith : -(2*d) ≤ -H[p ; Y.toMeasure])).trans ht
    rw [show Y.toMeasure = uniformOn A from rfl, uniformOn_real (Set.toFinite A),
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, exp_neg] at hm
    let I := (p '' A).ncard
    have hc : (I:ℝ) * (A ∩ p ⁻¹' {t}).ncard ≤ (A+A).ncard := by exact_mod_cast count_occupied A V t
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ h₀).mp hm) (Nat.cast_nonneg I)
    change (I:ℝ) ≤ (A+A).ncard/(A.ncard:ℝ)*exp (2*d)
    rw [div_mul_eq_mul_div, le_div_iff₀ h₀]
    apply (div_le_iff₀ (exp_pos (2*d))).mp
    rw [div_eq_mul_inv]
    convert hmul.trans hc using 1; ring

/-- Corollary 2 in its combinatorial form. -/
theorem exponent_coset_cover [Nontrivial G] (E : ExternalInputs.{u}) (A : Set G) (hn : A.Nonempty)
    (m : ℕ) (hm : 1 < m) (hexp : ∀ x : G, m • x = 0) :
    let L := log (2*(((A+A).ncard : ℝ)/A.ncard))
    let t := (8*orbitConstant E+2)*L*log (2+m*L)
    ∃ V : AddSubgroup G, (Nat.card V : ℝ) ≤ A.ncard*exp t ∧
      (((QuotientAddGroup.mk' V) '' A).ncard : ℝ) ≤ exp t := by
  let Y := uniform A hn
  let k := distance Y Y
  let D := ((A+A).ncard : ℝ)/A.ncard
  let L := log (2*D)
  let M := log (2+m*L)
  have hk : 0 ≤ k := distance_nonneg _ _
  have hD : 0 < D := div_pos (by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (hn.add hn))
    (by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn)
  have hk' : k ≤ 2*log D := set_self_doubling A hn
  have hL : L = log 2+log D := log_mul (by norm_num) hD.ne'
  have hL' : 0 ≤ L := by linarith [log_two_gt_d9]
  have hkL : k ≤ 2*L := by linarith [log_two_gt_d9]
  have hM : log 2 ≤ M := log_le_log (by norm_num) (by nlinarith [mul_nonneg (Nat.cast_nonneg m) hL'])
  have h₂ : log (2+m*k) ≤ 2*M := by
    have harg : 2+m*k ≤ 2*(2+m*L) := by nlinarith [mul_le_mul_of_nonneg_left hkL (Nat.cast_nonneg m)]
    have h := log_le_log (by positivity) harg
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith
  have hd := identity_bound E Y m hm hexp
  obtain ⟨V,hV⟩ := minimum_attained (fun V : AddSubgroup G => distance Y (subgroupLaw V))
  change minimum _ ≤ _ at hd
  rw [hV] at hd
  have hd' : distance Y (subgroupLaw V) ≤ 4*orbitConstant E*L*M := by
    apply hd.trans
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hkL (orbitConstant_pos E).le) h₂
      (show 0 ≤ log (2+m*k) from log_nonneg (by nlinarith [mul_nonneg (Nat.cast_nonneg m) hk]))
      (mul_nonneg (orbitConstant_pos E).le (by positivity))
    linarith
  obtain ⟨hs,hc⟩ := uniform_coset_cover A hn V
  have hbound : log D + 2*distance Y (subgroupLaw V) ≤ (8*orbitConstant E+2)*L*M := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ M by linarith [log_two_gt_d9]) hL', log_two_gt_d9]
  refine ⟨V, hs.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)), hc.trans ?_⟩
  · change 2*distance Y (subgroupLaw V) ≤ (8*orbitConstant E+2)*L*M
    linarith
  · change D*exp (2*distance Y (subgroupLaw V)) ≤ exp _
    rw [← exp_log hD, ← exp_add]
    exact exp_le_exp.mpr hbound

end OrbitGap
