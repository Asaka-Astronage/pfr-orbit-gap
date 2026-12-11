module

public import OrbitGap.Scalars
public import OrbitGap.Subgroups
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section
noncomputable section
namespace OrbitGap
open Real MeasureTheory ProbabilityTheory
open scoped BigOperators

private def signs (G : Type*) [AddCommGroup G] : Action G where
  carrier := {c | ∀ x, c x = x ∨ c x = -x}
  zero_mem' := fun _ => Or.inl rfl
  add_mem' := by
    intro g h hg hh x
    change g (h x) = x ∨ g (h x) = -x
    rcases hh x with e | e <;> rcases hg x with f | f <;> simp [e, f]
  neg_mem' := by
    intro g hg x
    change g.symm x = x ∨ g.symm x = -x
    rcases hg x with h | h
    · exact Or.inl (g.symm_apply_eq.mpr h.symm)
    · exact Or.inr (g.symm_apply_eq.mpr (by simp [h]))

private theorem standard_char (m : ℕ) [NeZero m] (hm : 1 < m) :
    ∃ χ : Dual (ZMod m), χ 1 ≠ 1 ∧ chord χ 1 = 2 * sin (π / m) := by
  let χ := AddChar.circleEquivComplex (AddChar.zmod m 1)
  have hval : χ 1 = (Circle.exp (2 * π / m) : ℂ) := by
    change ((AddChar.zmod m 1 1 : Circle) : ℂ) = _
    have hv := AddChar.zmod_intCast m (1 : ℤ) (1 : ℤ)
    simpa [div_eq_mul_inv, mul_assoc] using congrArg Subtype.val hv
  have hr : IsPrimitiveRoot (χ 1) m := by
    rw [hval, Circle.coe_exp]
    push_cast
    convert Complex.isPrimitiveRoot_exp m (NeZero.ne m) using 2
    ring
  refine ⟨χ, hr.ne_one hm, ?_⟩
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have ht : π / m ≤ π := (div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos])
  rw [chord, hval, norm_sub_rev, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * π / (m : ℝ) / 2 = π / m by ring]
  exact Real.norm_of_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by positivity) ht))

private theorem chord_neg {G : Type*} [AddCommGroup G] [Finite G] (χ : Dual G) (x : G) :
    chord χ (-x) = chord χ x := by
  rw [chord, chord, AddChar.map_neg_eq_inv]
  have hn : χ x ≠ 0 := (χ.val_isUnit x).ne_zero
  rw [show 1 - (χ x)⁻¹ = (χ x - 1) / χ x by field_simp]
  rw [norm_div, χ.norm_apply, div_one, norm_sub_rev]

theorem sharp_multiplier (a : ℕ) (ha : 2 ≤ a)
    (h : (Nat.card (ZMod (a+1))).Coprime a := by simp [Nat.card_zmod, Nat.coprime_self_add_left]) :
    letI : Fact (1 < a+1) := ⟨by omega⟩
    delta (cyclicMultiplier (G := ZMod (a+1)) a h) = 2 * sin (π / (a + 1)) := by
  have : Fact (1 < a+1) := ⟨by omega⟩
  let S := cyclicMultiplier (G := ZMod (a+1)) a h
  have hS : S ≤ signs (ZMod (a+1)) := by
    apply AddSubgroup.zmultiples_le.mpr
    intro x
    right
    change a • x = -x
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (a+1))]
    simp
  obtain ⟨χ, hn, hv⟩ := standard_char (a+1) (by omega)
  apply le_antisymm _ (cyclic_multiplier_delta ha h)
  apply (minimum_le (fun p : Pair (ZMod (a+1)) => orbitMax S p.val.1 p.val.2) ⟨(χ, 1), hn⟩).trans
  obtain ⟨c, hc⟩ := maximum_attained fun c : S => chord χ (c.val 1)
  change maximum _ ≤ _
  rw [hc]
  rcases hS c.property (1 : ZMod (a+1)) with he | he
  · simpa [he, Nat.cast_add_one] using hv.le
  · rw [he, chord_neg, hv, Nat.cast_add_one]

theorem identity_cyclic_exact (m : ℕ) [NeZero m] [Nontrivial (ZMod m)] (hm : 1 < m) :
    delta (⊥ : Action (ZMod m)) = 2 * sin (π / m) := by
  obtain ⟨χ, hn, hc⟩ := standard_char m hm
  refine le_antisymm ?_ (identity_delta m hm fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod m)]; simp)
  apply (minimum_le (fun p : Pair (ZMod m) => orbitMax ⊥ p.val.1 p.val.2) ⟨(χ,1), hn⟩).trans
  obtain ⟨c, h⟩ := maximum_attained fun c : (⊥ : Action (ZMod m)) => chord χ (c.val 1)
  exact h.le.trans (by simpa [show c.val = 0 from c.property] using hc.le)

theorem unit_six_exact :
    letI : Fact (1 < 6) := ⟨by decide⟩
    delta (scalarAction (G := ZMod 6) (ZMod 6)) = 1 := by
  let : Fact (1 < 6) := ⟨by decide⟩
  obtain ⟨χ, hn, hc⟩ := standard_char 6 (by decide)
  norm_num [Real.sin_pi_div_six] at hc
  apply le_antisymm _ (unit_delta 6)
  let S := scalarAction (G := ZMod 6) (ZMod 6)
  apply (minimum_le (fun p : Pair (ZMod 6) => orbitMax S p.val.1 p.val.2) ⟨(χ,1), hn⟩).trans
  obtain ⟨c, h⟩ := maximum_attained fun c : S => chord χ (c.val 1)
  obtain ⟨u, hu⟩ := c.property
  have hs : ∀ u : (ZMod 6)ˣ, (u : ZMod 6) = 1 ∨ (u : ZMod 6) = -1 := by decide
  apply h.le.trans
  change chord χ (c.val 1) ≤ 1
  rw [hu]
  change chord χ ((u : ZMod 6) * 1) ≤ 1
  rcases hs u with e | e <;> simp [e, chord_neg, hc]

/-- The module over the exponent ring comes from the annihilation law on G. -/
theorem exponent_units_eta {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G]
    (m : ℕ) [NeZero m] (hm : ∀ x : G, m • x = 0) :
    let _ := AddCommGroup.zmodModule hm
    eta (scalarAction (G := G) (ZMod m)) = 1 := by
  let _ := AddCommGroup.zmodModule hm
  exact unit_eta m

/-- Orthogonality extends a character of a finite subgroup to the whole group. -/
theorem extend_character {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Finite A] [Finite G]
    (f : A →+ G) (hf : Function.Injective f) (ψ : Dual A) :
    ∃ χ : Dual G, χ.compAddMonoidHom f = ψ := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite G
  by_contra! hn
  have h (χ : Dual G) : ∑ x : A, χ (f x) * ψ (-x) = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (hn χ) : χ.compAddMonoidHom f - ψ ≠ 0)
  have hz : (𝔼 χ : Dual G, ∑ x : A, χ (f x) * ψ (-x)) = 0 := by simp [h]
  rw [Finset.expect_sum_comm] at hz
  simp_rw [← Finset.expect_mul, AddChar.expect_apply_eq_ite, map_eq_zero_iff f hf] at hz
  simp [ite_mul] at hz

theorem identity_exact {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] :
    delta (⊥ : Action G) = 2*sin (π / AddMonoid.exponent G) := by
  let m := AddMonoid.exponent G
  have hm : 1 < m := AddMonoid.one_lt_exponent
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨x,hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G := G) .of_finite
  let H := AddSubgroup.zmultiples x
  have hc : Nat.card H = m := (Nat.card_zmultiples x).trans hx
  let e : ZMod m ≃+ H := (ZMod.ringEquivCongr hc.symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv (AddSubgroup.isAddCyclic_zmultiples x))
  let f := H.subtype.comp e.toAddMonoidHom
  obtain ⟨ψ, hn, hv⟩ := standard_char m hm
  obtain ⟨χ,hχ⟩ := extend_character f (H.subtype_injective.comp e.injective) ψ
  have hz : χ (f 1) = ψ 1 := congrArg (fun χ : Dual (ZMod m) => χ 1) hχ
  apply le_antisymm _ (identity_delta m hm AddMonoid.exponent_nsmul_eq_zero)
  apply (minimum_le (fun p : Pair G => orbitMax ⊥ p.val.1 p.val.2) ⟨(χ,f 1), hz ▸ hn⟩).trans
  obtain ⟨c, h⟩ := maximum_attained fun c : (⊥ : Action G) => chord χ (c.val (f 1))
  apply h.le.trans
  rw [show c.val = 0 from c.property]
  change ‖1 - χ (f 1)‖ ≤ _
  rw [hz]
  exact hv.le

end OrbitGap
