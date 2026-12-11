module

public import OrbitGap.Scalars
public import OrbitGap.Subgroups
public import PFR.ForMathlib.Entropy.RuzsaSetDist
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real

variable {K G : Type*} [Field K] [Finite K] [AddCommGroup G] [Module K G]

def Cone (K : Type*) [Field K] {G : Type*} [AddCommGroup G] [Module K G] (A : Set G) :=
  0 ∈ A ∧ ∀ (u : Kˣ) (x : G), x ∈ A → u • x ∈ A

theorem field_eta [Finite G] [Nontrivial G] : eta (scalarAction (G := G) K) = 1 := by
  let p := ringChar K
  let _ : NeZero p := ⟨CharP.ringChar_ne_zero_of_finite K⟩
  let _ := ZMod.algebra K p
  let _ := Module.compHom G (algebraMap (ZMod p) K)
  apply min_eq_left
  apply (unit_delta (G := G) p).trans
  apply delta_mono
  rintro g ⟨u, hu⟩
  exact ⟨Units.map (algebraMap (ZMod p) K).toMonoidHom u, hu⟩

private theorem enlarge (V : Submodule K G) (x : G) [Finite G] :
    Nat.card ↥(V ⊔ Submodule.span K {x}) ≤ Nat.card K * Nat.card V := by
  let W := V ⊔ Submodule.span K {x}
  let f (p : K × V) : W := ⟨p.2.val + p.1 • x, Submodule.add_mem_sup p.2.property
    (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨(a, ⟨v,hv⟩), Subtype.ext e⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective f hf

omit [Finite K] in
private theorem count_scalars (A : Set G) (hA : Cone K A) (V : Submodule K G)
    (t : G ⧸ V) (ht : t ≠ 0) [Finite G] :
    Nat.card Kˣ * (A ∩ V.mkQ ⁻¹' {t}).ncard ≤ A.ncard := by
  let B := A ∩ V.mkQ ⁻¹' {t}
  let f (p : Kˣ × B) : A := ⟨p.1 • p.2.val, hA.2 _ _ p.2.property.1⟩
  have hf : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hv : (a : K) • x.val = (b : K) • y.val := congrArg Subtype.val h
    have hx : V.mkQ x.val = t := x.property.2
    have hy : V.mkQ y.val = t := y.property.2
    have hh := congrArg V.mkQ hv
    simp only [map_smul, hx, hy] at hh
    obtain rfl : a = b := Units.ext (smul_left_injective K ht hh)
    have hxy : x = y := Subtype.ext ((unitAut (G := G) a).val.injective hv)
    exact Prod.ext rfl hxy
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hf

variable [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Center the rich coset using scalar invariance, with explicit losses.
Here d is the distance to the supplied invariant additive subgroup. -/
theorem center_cone (A : Set G) (hA : Cone K A) (V : Submodule K G) :
    let Y := uniform A ⟨0,hA.1⟩
    let d := distance Y (subgroupLaw V.toAddSubgroup)
    ∃ W : Submodule K G,
      (A ∩ (W : Set G)).ncard ≥ (A.ncard : ℝ) * exp (-2*d) ∧
      (Nat.card W : ℝ) ≤ A.ncard * exp (2*d) * (1 + exp (2*d)) := by
  let Y := uniform A ⟨0,hA.1⟩
  let d := distance Y (subgroupLaw V.toAddSubgroup)
  let P := V.mkQ
  have : Finite (G ⧸ V) := Finite.of_surjective V.mkQ V.mkQ_surjective
  let _ : MeasurableSpace (G ⧸ V) := inferInstanceAs (MeasurableSpace (G ⧸ V.toAddSubgroup))
  have : MeasurableSingletonClass (G ⧸ V) := ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  have hY : shannon Y = log A.ncard := uniform_entropy A _
  have hV : shannon (subgroupLaw V.toAddSubgroup) = log (Nat.card V) := by
    have hu : IsUniform (V : Set G) id (subgroupLaw V.toAddSubgroup).toMeasure := isUniform_uniformOn
    exact (hu.entropy_eq' (Set.toFinite _) measurable_id).trans (by rw [← Nat.card_coe_set_eq]; rfl)
  have hvpos : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have hapos : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr ⟨0,hA.1⟩
  have hh := abs_le.mp (entropy_difference Y (subgroupLaw V.toAddSubgroup))
  rw [hY,hV] at hh
  have hs : (Nat.card V : ℝ) ≤ A.ncard * exp (2*d) := by
    rw [← exp_log hvpos, ← exp_log hapos, ← exp_add, exp_le_exp]
    change _ ≤ _ + 2 * distance Y _
    linarith [hh.1]
  have he : H[P ; Y.toMeasure] ≤ 2*d := ent_of_proj_le (μ := Y.toMeasure) measurable_id
    measurable_id (Set.toFinite (V.toAddSubgroup : Set G))
    (show IsUniform (V : Set G) id (subgroupLaw V.toAddSubgroup).toMeasure from isUniform_uniformOn)
  obtain ⟨t, ht⟩ := prob_ge_exp_neg_entropy' (μ := Y.toMeasure) P Measurable.of_discrete
  let B := A ∩ P ⁻¹' {t}
  have hm : (A.ncard : ℝ) * exp (-2*d) ≤ B.ncard := by
    have h := (exp_le_exp.mpr (by linarith : -2*d ≤ -H[P ; Y.toMeasure])).trans ht
    rw [show Y.toMeasure = uniformOn A from rfl, uniformOn_real (Set.toFinite A),
      Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
    rw [mul_comm]; exact (le_div_iff₀ hapos).mp h
  have hfac : 1 ≤ 1 + exp (2*d) := by linarith [exp_pos (2*d)]
  by_cases hz : t = 0
  · refine ⟨V, ?_, ?_⟩
    · have heq : B = A ∩ (V : Set G) := by
        ext y
        change (_ ∧ V.mkQ y = t) ↔ _
        rw [hz, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      exact heq ▸ hm
    · exact hs.trans (le_mul_of_one_le_right (by positivity) hfac)
  obtain ⟨x, hx⟩ := V.mkQ_surjective t
  let W := V ⊔ Submodule.span K {x}
  have hBW : B ⊆ A ∩ (W : Set G) := by
    rintro y ⟨hy,hy'⟩
    have hyq : V.mkQ y = t := hy'
    have hdif : y - x ∈ V := by
      apply (Submodule.Quotient.mk_eq_zero V).mp
      change V.mkQ (y-x) = 0
      rw [map_sub, hyq, hx, sub_self]
    exact ⟨hy, (sub_add_cancel y x) ▸ Submodule.add_mem_sup hdif (Submodule.mem_span_singleton_self x)⟩
  refine ⟨W, hm.trans (by exact_mod_cast Set.ncard_le_ncard hBW), ?_⟩
  have hu : (Nat.card Kˣ : ℝ) * B.ncard ≤ A.ncard := by exact_mod_cast count_scalars A hA V t hz
  have hmul := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (Nat.card Kˣ))).trans hu
  have hunit : (Nat.card Kˣ : ℝ) ≤ exp (2*d) := by
    rw [show -2*d = -(2*d) by ring, exp_neg, ← div_eq_mul_inv] at hmul
    have hprod : (Nat.card Kˣ : ℝ) * A.ncard ≤ A.ncard * exp (2*d) := by
      rwa [← mul_div_assoc, div_le_iff₀ (exp_pos _)] at hmul
    exact (mul_le_mul_iff_left₀ hapos).mp (by nlinarith only [hprod])
  have hK : (Nat.card K : ℝ) ≤ 1 + exp (2*d) := by
    rw [Nat.card_eq_card_units_add_one K, Nat.cast_add, Nat.cast_one]; linarith
  calc
    (Nat.card W : ℝ) ≤ Nat.card K * (Nat.card V : ℝ) := by exact_mod_cast enlarge V x
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul hs hK (by positivity) (by positivity)

open scoped Pointwise BigOperators

omit [Finite K] in
theorem cone_Q (A : Set G) (hA : Cone K A) :
    Q (scalarAction K) (uniform A ⟨0,hA.1⟩) = distance (uniform A ⟨0,hA.1⟩) (uniform A ⟨0,hA.1⟩) := by
  let _ : Fintype (scalarAction (G := G) K) := Fintype.ofFinite _
  let Y := uniform A ⟨0,hA.1⟩
  have hfix (c : scalarAction (G := G) K) : push c.val Y = Y := by
    apply Subtype.ext
    change (uniformOn A).map c.val = uniformOn A
    rw [map_uniformOn Measurable.of_discrete c.val.injective]
    congr 1
    obtain ⟨u, hu⟩ := c.property
    exact Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; rw [hu]; exact hA.2 _ _ hx)
      (fun x hx => ⟨u⁻¹ • x,hA.2 _ _ hx, by simp [hu]⟩)
  unfold Q q
  change (𝔼 c : scalarAction (G := G) K, distance Y (push c.val Y)) = _
  simp only [hfix, Fintype.expect_const]
  rfl

omit [Finite K] in
theorem cone_Q_le_log_doubling (A : Set G) (hA : Cone K A) :
    Q (scalarAction K) (uniform A ⟨0,hA.1⟩) ≤ log (((A+A).ncard : ℝ) / A.ncard) := by
  rw [cone_Q A hA]
  have hn : A.Nonempty := ⟨0,hA.1⟩
  have hsum : (A+A).Nonempty := hn.add hn
  have hs : -A = A := by
    ext x
    change -x ∈ A ↔ x ∈ A
    constructor
    · intro h; simpa using hA.2 (-1) (-x) h
    · intro h; simpa using hA.2 (-1) x h
  have he := setRuzsaDist_le A A hn hn
  rw [show A - A = A + A by rw [sub_eq_add_neg, hs]] at he
  simp only [Nat.card_coe_set_eq] at he
  have hdist : distance (uniform A hn) (uniform A hn) = setRuzsaDist A A := by
    unfold distance
    rw [rdist_eq_rdistm, Measure.map_id]; rfl
  rw [hdist, log_div (by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr hsum).ne')
    (by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr hn).ne')]
  linarith

/-- A quantitative reduction from b_S to a centered subspace. -/
theorem cone_subgroup_reduction (A : Set G) (hA : Cone K A) :
    let d := bS (scalarAction K) (uniform A ⟨0,hA.1⟩)
    ∃ W : Submodule K G, (A ∩ (W : Set G)).ncard ≥ (A.ncard : ℝ) * exp (-2*d) ∧
      (Nat.card W : ℝ) ≤ A.ncard * exp (2*d) * (1 + exp (2*d)) := by
  obtain ⟨V, hV⟩ := bS_attained (scalarAction K) (uniform A ⟨0,hA.1⟩)
  dsimp only
  rw [hV]
  exact center_cone A hA (invariantSubspace V.val V.property)

end OrbitGap
