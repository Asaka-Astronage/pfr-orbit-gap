module

public import OrbitGap.Main
public import OrbitGap.Cone
public import OrbitGap.Sharp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped Pointwise BigOperators
universe u
variable {G : Type u} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Finite G] in
theorem trivial_distance [Subsingleton G] (Y Z : Law G) : distance Y Z = 0 := by
  have hid : (id : G → G) = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  have hsub : (fun x : G × G => x.1-x.2) = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  simp [distance, rdist_def, hid, hsub, entropy_const]

private def stabilizer (Y : Law G) : Action G where
  carrier := {g | push g Y = Y}
  zero_mem' := push_zero _
  add_mem' := fun {g h} hg hh => (push_add g h _).trans (by rw [show push h Y = Y from hh]; exact hg)
  neg_mem' := by
    intro g hg
    change push (-g) Y = Y
    calc _ = push (-g) (push g Y) := congrArg _ hg.symm
         _ = Y := by rw [← push_add, neg_add_cancel, push_zero]

theorem Q_cyclic_fixed (Y : Law G) (g : AddAut G) (hg : push g Y = Y) :
    Q (AddSubgroup.zmultiples g) Y = distance Y Y := by
  have hle : AddSubgroup.zmultiples g ≤ stabilizer Y := AddSubgroup.zmultiples_le.mpr hg
  have h (c : AddSubgroup.zmultiples g) : push c.val Y = Y := hle c.property
  simp only [Q, q, h, Fintype.expect_const]

omit [MeasurableSingletonClass G] in
theorem identity_Q (Y : Law G) : Q (⊥ : Action G) Y = distance Y Y := by
  have h (c : (⊥ : Action G)) : c.val = 0 := c.property
  simp only [Q,q,h,push_zero,Fintype.expect_const]

theorem identity_bS (Y : Law G) : bS (⊥ : Action G) Y = b Y := by
  obtain ⟨V,hV⟩ := minimum_attained (fun V : AddSubgroup G => distance Y (subgroupLaw V))
  apply le_antisymm _ (b_le_bS _ _)
  change _ ≤ minimum _
  rw [hV]
  exact minimum_le (fun H : InvariantSubgroup (⊥ : Action G) => distance Y (subgroupLaw H.val))
    ⟨V, fun c x hx => by rw [show c.val = 0 from c.property]; exact hx⟩

variable [Nontrivial G]
private theorem jordan_chord {m : ℝ} (hm : 2 ≤ m) : 4/m ≤ 2*sin (π/m) := by
  have hm' : 0 < m := by linarith
  have h := mul_le_sin (by positivity : 0 ≤ π/m) ((div_le_iff₀ hm').mpr (by nlinarith [mul_le_mul_of_nonneg_left hm pi_pos.le]))
  have he : 2/π*(π/m) = 2/m := by field_simp [pi_ne_zero]
  rw [he] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem scaled_gap_bound (E : ExternalInputs.{u}) (S : Action G) (Y : Law G) {a : ℝ}
    (ha : 0 < a) (hgap : 1/a ≤ eta S) :
    bS S Y ≤ orbitConstant E * Q S Y * log (2+a*Q S Y) := by
  apply (orbit_gap_bound S E Y).trans
  have hq : 0 ≤ Q S Y := q_nonneg S Y Y
  have h₁ := (div_le_iff₀ ha).mp hgap
  have h₂ : Q S Y / eta S ≤ a * Q S Y := by
    apply (div_le_iff₀ (eta_pos S)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h₁ hq]
  exact mul_le_mul_of_nonneg_left (log_le_log (by have := eta_pos S; positivity) (by linarith))
    (mul_nonneg (orbitConstant_pos E).le hq)

theorem integer_multiplier_bound (E : ExternalInputs.{u}) (Y : Law G) {a : ℕ}
    (ha : 2 ≤ a) (h : (Nat.card G).Coprime a) :
    let S := cyclicMultiplier (G := G) a h
    bS S Y ≤ orbitConstant E * Q S Y * log (2+a*Q S Y) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  apply scaled_gap_bound E _ Y (by positivity)
  refine le_min ((div_le_iff₀ (by positivity)).mpr (by linarith)) ?_
  apply le_trans _ (cyclic_multiplier_delta ha h)
  apply le_trans _ (jordan_chord (by linarith : 2 ≤ (a:ℝ)+1))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith

theorem absolute_gap_bound (E : ExternalInputs.{u}) (S : Action G) (Y : Law G) (h : eta S = 1) :
    bS S Y ≤ orbitConstant E * Q S Y * log (2+Q S Y) := by simpa [h] using orbit_gap_bound S E Y

theorem doubling_bound (E : ExternalInputs.{u}) (Y : Law G) (h : Odd (Nat.card G)) :
    let S := cyclicMultiplier (G := G) 2 h.coprime_two_right
    bS S Y ≤ orbitConstant E * Q S Y * log (2+Q S Y) :=
  absolute_gap_bound E _ Y (doubling_eta h)

theorem doubling_fixed_bound (E : ExternalInputs.{u}) (Y : Law G) (h : Odd (Nat.card G))
    (hY : push (multiplier 2 h.coprime_two_right) Y = Y) :
    b Y ≤ orbitConstant E * distance Y Y * log (2+distance Y Y) := by
  have hh := (b_le_bS _ _).trans (doubling_bound E Y h)
  simpa only [cyclicMultiplier, Q_cyclic_fixed Y _ hY] using hh

theorem tripling_bound (E : ExternalInputs.{u}) (Y : Law G) {n : ℕ} (h : Nat.card G = 2^n) :
    let S := cyclicMultiplier (G := G) 3 (twoGroup_coprime_three h)
    bS S Y ≤ orbitConstant E * Q S Y * log (2+Q S Y) :=
  absolute_gap_bound E _ Y (tripling_eta _)

theorem unit_bound (E : ExternalInputs.{u}) (Y : Law G) (m : ℕ) [NeZero m] [Module (ZMod m) G] :
    let S := scalarAction (G := G) (ZMod m)
    bS S Y ≤ orbitConstant E * Q S Y * log (2+Q S Y) :=
  absolute_gap_bound E _ Y (unit_eta m)

theorem identity_bound (E : ExternalInputs.{u}) (Y : Law G) (m : ℕ) (hm : 1 < m)
    (hexp : ∀ x : G, m • x = 0) :
    b Y ≤ orbitConstant E * distance Y Y * log (2+m*distance Y Y) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : 1/(m:ℝ) ≤ eta (⊥ : Action G) := by
    refine le_min ((div_le_iff₀ (by positivity)).mpr (by linarith)) ?_
    apply (show 1/(m:ℝ) ≤ 4/m from by gcongr; norm_num).trans
    exact (jordan_chord hm').trans (identity_delta m hm hexp)
  simpa only [identity_bS, identity_Q] using scaled_gap_bound E (⊥ : Action G) Y (by positivity) h

omit [Nontrivial G] in
/-- Corollary 1(3), with a single absolute constant in both exponents. -/
theorem cone_bound {K : Type*} [Field K] [Finite K] [Module K G] (E : ExternalInputs.{u})
    (A : Set G) (hA : Cone K A) :
    let L := log (2 * (((A+A).ncard : ℝ) / A.ncard))
    let C := 4*orbitConstant E+4
    ∃ W : Submodule K G, (A ∩ (W : Set G)).ncard ≥ (A.ncard : ℝ)*exp (-C*L*log (2+L)) ∧
      (Nat.card W : ℝ) ≤ A.ncard * exp (C*L*log (2+L)) := by
  classical
  by_cases hG : Subsingleton G
  · have hA' : A = Set.univ := Set.eq_univ_of_forall (fun x => (Subsingleton.elim (0:G) x) ▸ hA.1)
    subst A
    refine ⟨⊤, ?_, ?_⟩
    all_goals
      simp only [Set.univ_add_univ, Set.ncard_univ, Nat.card_unique, Nat.cast_one, div_one, mul_one, one_mul,
        Submodule.top_coe, Set.inter_univ]
    · apply exp_le_one_iff.mpr
      have hC := orbitConstant_pos E
      have hl := log_two_gt_d9
      have hm : 0 ≤ log (2+log 2) := log_nonneg (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hm
    · have hC := orbitConstant_pos E
      have hl := log_two_gt_d9
      have hm : 0 ≤ log (2+log 2) := log_nonneg (by linarith)
      simpa using (one_le_exp (show 0 ≤ (4*orbitConstant E+4)*log 2*log (2+log 2) by positivity))
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hG
  let S := scalarAction (G := G) K
  let Y := uniform A ⟨0,hA.1⟩
  let d := bS S Y
  let D := ((A+A).ncard : ℝ) / A.ncard
  let L := log (2*D)
  have hn : A.Nonempty := ⟨0,hA.1⟩
  have hp : 0 < D := div_pos (by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr (hn.add hn))
    (by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn)
  have hq : 0 ≤ Q S Y := q_nonneg S Y Y
  have hD : Q S Y ≤ log D := cone_Q_le_log_doubling A hA
  have hL : L = log 2 + log D := log_mul (by norm_num) hp.ne'
  have hl : log 2 ≤ L := by linarith
  have hl' : 0 ≤ L := by linarith [log_two_gt_d9]
  have h₂ : log 2 ≤ log (2+L) := log_le_log (by norm_num) (by linarith)
  have hQ : Q S Y ≤ L := by linarith [log_two_gt_d9]
  have ha := absolute_gap_bound E S Y field_eta
  have hC := orbitConstant_pos E
  have hb : d ≤ orbitConstant E*L*log (2+L) := ha.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hQ hC.le) (log_le_log (by positivity) (by linarith))
    (log_nonneg (by linarith)) (mul_nonneg hC.le hl'))
  have hbig : log 2 ≤ 4*L*log (2+L) := by nlinarith [mul_le_mul_of_nonneg_left h₂ hl', mul_le_mul_of_nonneg_right hl (show 0 ≤ log 2 by positivity), log_two_gt_d9, sq_nonneg (log 2-1/2)]
  obtain ⟨W,h₁,hs⟩ := cone_subgroup_reduction A hA
  have hd : 0 ≤ d := by obtain ⟨V,hV⟩ := bS_attained S Y; change 0 ≤ bS S Y; rw [hV]; exact distance_nonneg _ _
  refine ⟨W, ?_, ?_⟩
  · apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    change -(4*orbitConstant E+4)*L*log (2+L) ≤ -2*d
    nlinarith [log_two_gt_d9, mul_nonneg hl' (show 0 ≤ log (2+L) by linarith [log_two_gt_d9])]
  · apply hs.trans
    have hx : 1 ≤ exp (2*d) := one_le_exp (by linarith)
    calc (A.ncard:ℝ)*exp (2*d)*(1+exp (2*d)) ≤ A.ncard*exp (2*d)*(2*exp (2*d)) :=
           mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = A.ncard*exp (log 2 + 4*d) := by
           rw [exp_add, exp_log (by norm_num), show 4*d = 2*d+2*d by ring, exp_add]; ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
           change log 2 + 4*d ≤ (4*orbitConstant E+4)*L*log (2+L)
           linarith

end OrbitGap
