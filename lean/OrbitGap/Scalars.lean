module

public import OrbitGap.Chord
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
noncomputable section
namespace OrbitGap
open Real

variable {G : Type*} [AddCommGroup G]

/-- Image of the unit scalars in the additive automorphism group (composition). -/
def scalarAction (R : Type*) [CommRing R] [Module R G] : Action G where
  carrier := {c | ∃ u : Rˣ, ∀ x, c x = u • x}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro g h ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u*v, fun x => by change g (h x) = _; rw [hu, hv, mul_smul]⟩
  neg_mem' := by
    rintro g ⟨u, hu⟩
    exact ⟨u⁻¹, fun x => by apply g.injective; change g (g.symm x) = _; simp [hu (u⁻¹ • x)]⟩

def unitAut {R : Type*} [CommRing R] [Module R G] (u : Rˣ) : scalarAction (G := G) R :=
  ⟨(LinearEquiv.smulOfUnit (M := G) u).toAddEquiv, u, fun _ => rfl⟩

def invariantSubspace {K : Type*} [Field K] [Module K G] (V : AddSubgroup G)
    (hV : Invariant (scalarAction K) V) : Submodule K G where
  __ := V
  smul_mem' := by
    intro a x hx
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact hV (unitAut (Units.mk0 a ha)) x hx

/-- A primitive residue in the closed interval [d/6,d/2]. -/
theorem centered_unit (d : ℕ) (hd : 1 < d) :
    ∃ r : ℕ, r.Coprime d ∧ d ≤ 6 * r ∧ 2 * r ≤ d := by
  by_cases ho : d % 2 = 1
  · let r := d / 2
    have he : d = 1 + 2 * r := by dsimp [r]; omega
    exact ⟨r, he ▸ (Nat.coprime_add_mul_right_right r 1 2).mpr (Nat.coprime_one_right _),
      by omega, by omega⟩
  by_cases ht : d = 2
  · subst d; exact ⟨1, by decide, by decide, by decide⟩
  by_cases h4 : d % 4 = 0
  · let r := d / 2 - 1
    have he : d = 2 + 2 * r := by dsimp [r]; omega
    have hr : Odd r := ⟨d / 4 - 1, by dsimp [r]; omega⟩
    exact ⟨r, he ▸ (Nat.coprime_add_mul_right_right r 2 2).mpr hr.coprime_two_right,
      by omega, by omega⟩
  · let r := d / 2 - 2
    have he : d = 4 + 2 * r := by dsimp [r]; omega
    have hr : Odd r := ⟨d / 4 - 1, by dsimp [r]; omega⟩
    exact ⟨r, he ▸ (Nat.coprime_add_mul_right_right r 4 2).mpr (hr.coprime_two_right.pow_right 2),
      by omega, by omega⟩

variable [Finite G] [Nontrivial G]

theorem unit_delta (m : ℕ) [NeZero m] [Module (ZMod m) G] :
    1 ≤ delta (scalarAction (G := G) (ZMod m)) := by
  let S := scalarAction (G := G) (ZMod m)
  obtain ⟨p, hp⟩ := minimum_attained fun p : Pair G => orbitMax S p.val.1 p.val.2
  change _ ≤ minimum _
  rw [hp]
  let χ := p.val.1
  let x := p.val.2
  let z := χ x
  let d := orderOf z
  have hz : z ^ m = 1 := by
    change χ x ^ m = 1
    rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod m)]
    simp
  have hdvd : d ∣ m := orderOf_dvd_of_pow_eq_one hz
  have hd₀ : d ≠ 0 := fun h => NeZero.ne m (zero_dvd_iff.mp (h ▸ hdvd))
  have hd₁ : d ≠ 1 := fun h => p.property (orderOf_eq_one_iff.mp h)
  have hd : 1 < d := by omega
  let : NeZero d := ⟨hd₀⟩
  obtain ⟨r, hr, hl, hh⟩ := centered_unit d hd
  let t : ℝ := 2 * π * (r / (d : ℝ))
  have hprim : IsPrimitiveRoot (Circle.exp t : ℂ) d := by
    rw [Circle.coe_exp]
    dsimp [t]
    push_cast
    convert Complex.isPrimitiveRoot_exp_of_coprime r d hd₀ hr using 2
    ring
  have hroot : IsPrimitiveRoot z d := .orderOf _
  obtain ⟨i, -, hi⟩ := hroot.eq_pow_of_pow_eq_one hprim.pow_eq_one
  have hcop := (hroot.pow_iff_coprime (by omega) i).mp (hi ▸ hprim)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime i hcop)
  let n := (u : ZMod m).val
  have hcast : (n : ZMod d) = (i : ZMod d) := by
    have hh' := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) hu
    change (ZMod.castHom hdvd (ZMod d)) (u : ZMod m) = _ at hh'
    rw [← ZMod.natCast_zmod_val (u : ZMod m), map_natCast, ZMod.coe_unitOfCoprime] at hh'
    exact hh'
  let c := unitAut (G := G) u
  have hc : χ (c.val x) = (Circle.exp t : ℂ) := by
    change χ ((u : ZMod m) • x) = _
    rw [← ZMod.natCast_zmod_val (u : ZMod m), Nat.cast_smul_eq_nsmul, AddChar.map_nsmul_eq_pow]
    exact (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast) hroot.pow_eq_one).trans hi
  apply le_trans _ (le_maximum (fun b : S => chord χ (b.val x)) c)
  have dpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlo : 1 / 6 ≤ (r : ℝ) / d := by
    apply (le_div_iff₀ dpos).mpr
    have : (d : ℝ) ≤ 6 * r := by exact_mod_cast hl
    linarith
  have hhi : (r : ℝ) / d ≤ 1 / 2 := by
    apply (div_le_iff₀ dpos).mpr
    have : 2 * (r : ℝ) ≤ d := by exact_mod_cast hh
    linarith
  have ht : π / 6 ≤ t / 2 := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left hlo pi_pos.le]
  have ht' : t / 2 ≤ π / 2 := by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left hhi pi_pos.le]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ π / 6) ht' ht
  rw [sin_pi_div_six] at hs
  rw [chord, hc, norm_sub_rev, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_of_nonneg (by linarith)]
  linarith

theorem unit_eta (m : ℕ) [NeZero m] [Module (ZMod m) G] :
    eta (scalarAction (G := G) (ZMod m)) = 1 := min_eq_left (unit_delta m)

/-- A unit congruent to 3 on the 2-primary part and 2 on the odd part. -/
theorem crt_unit (m : ℕ) [NeZero m] :
    ∃ u : (ZMod m)ˣ, (u : ZMod m)*(u : ZMod m) + 6 = 5*(u : ZMod m) := by
  obtain ⟨k,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  let e := ZMod.chineseRemainder (hb.coprime_two_left.pow_left k)
  have h₁ : IsUnit (3 : ZMod (2^k)) := by
    simpa using (ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right k)).isUnit
  have h₂ : IsUnit (2 : ZMod b) := by simpa using (ZMod.unitOfCoprime 2 hb.coprime_two_left).isUnit
  have h := (Prod.isUnit_iff.mpr ⟨h₁,h₂⟩ : IsUnit ((3,2) : ZMod (2^k) × ZMod b)).map e.symm
  refine ⟨h.unit, ?_⟩
  rw [h.unit_spec]
  apply e.injective
  simp only [map_add, map_mul, map_ofNat, RingEquiv.apply_symm_apply]
  ext <;> norm_num

/-- Corollary 1(2), the single cyclic CRT scalar action. -/
theorem cyclic_CRT_delta (m : ℕ) [NeZero m] [Module (ZMod m) G] :
    ∃ u : (ZMod m)ˣ, 2*sin (π/12) ≤ delta (AddSubgroup.zmultiples (unitAut (G := G) u).val) := by
  obtain ⟨u,hu⟩ := crt_unit m
  refine ⟨u, quadratic_multiplier_delta _ (fun x => ?_)⟩
  change (u : ZMod m) • ((u : ZMod m) • x) + 6 • x = 5 • ((u : ZMod m) • x)
  rw [← mul_smul, ← Nat.cast_smul_eq_nsmul (ZMod m) 6, ← Nat.cast_smul_eq_nsmul (ZMod m) 5,
    ← add_smul, ← mul_smul]
  exact congrArg (· • x) hu

end OrbitGap
