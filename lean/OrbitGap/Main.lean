module

public import OrbitGap.Size
public import OrbitGap.Tail

@[expose] public section
noncomputable section
namespace OrbitGap
open Real MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u
variable {G : Type u} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable (S : Action G)

theorem q_invariant_target (V : InvariantSubgroup S) (F : Law G) :
    q S F (subgroupLaw V.val) = distance F (subgroupLaw V.val) := by
  have he (g : S) : V.val.map g.val.toAddMonoidHom = V.val := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact V.property g x hx
    · intro x hx
      exact ⟨g.val.symm x, V.property (-g) x hx, g.val.apply_symm_apply _⟩
  unfold q
  simp_rw [push_subgroupLaw, he, Fintype.expect_const]

/-- Transfer the quotient entropy and subgroup size estimates back to the reference law. -/
theorem subgroup_reduction (F Y : Law G) (V : InvariantSubgroup S)
    (t : G ⧸ V.val) (ht : 9/10 ≤ F.toMeasure.real ((QuotientAddGroup.mk' V.val : G → _) ⁻¹' {t})) :
    bS S Y ≤ q S F Y + (2*distance F F + 4) +
      (log (Nat.card V.val) - shannon F)/2 := by
  classical
  let proj := QuotientAddGroup.mk' V.val
  let _ : Fintype (G ⧸ V.val) := Fintype.ofFinite _
  have : MeasurableSingletonClass (G ⧸ V.val) := ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  let Z := lawOf F.toMeasure proj
  have hatom : 9/10 ≤ mass Z t := by
    change 9/10 ≤ (F.toMeasure.map proj).real {t}
    rw [map_measureReal_apply Measurable.of_discrete (.singleton _)]
    exact ht
  have he := heavy_atom_entropy Z t hatom
  have hdist : distance Z Z ≤ distance F F := by
    have h := rdist_of_hom_le proj (μ := F.toMeasure) (μ' := F.toMeasure)
      (Z_1 := id) (Z_2 := id) measurable_id measurable_id
    rw [rdist_eq_rdist_id_map] at h
    exact h
  have htrans := distance_le_q_add S Y (subgroupLaw V.val) F
  rw [q_symm S Y F, q_symm S (subgroupLaw V.val) F, q_invariant_target S V F,
    subgroup_distance F V.val] at htrans
  apply (minimum_le (fun H : InvariantSubgroup S => distance Y (subgroupLaw H.val)) V).trans
  rw [show shannon Z = H[proj ; F.toMeasure] from entropy_lawOf _ _] at he
  linarith

variable [Nontrivial G]

def timeScale (Y : Law G) := ⌈10000000 * (1 + Q S Y)^2 / eta S ^ 2⌉₊

/-- The uniform bound before absorption of the additive constant. -/
theorem preliminary_bound (E : ExternalInputs.{u}) (Y : Law G) :
    bS S Y ≤ 100 + 10000 * Q S Y * log (2*(timeScale S Y : ℝ)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let T := timeScale S Y
  let N := T^4
  let r := T*(T^2)+1
  let qy := Q S Y
  let η := eta S
  have hq : 0 ≤ qy := q_nonneg S Y Y
  have hη : 0 < η := eta_pos S
  have hη1 : η ≤ 1 := min_le_left _ _
  have hT0 : 10000000 * (1+qy)^2 ≤ (T:ℝ)*η^2 :=
    (div_le_iff₀ (sq_pos_of_pos hη)).mp (Nat.le_ceil _)
  have hT : 10000000 * (1+qy)^2 ≤ (T:ℝ) :=
    hT0.trans (mul_le_of_le_one_right (Nat.cast_nonneg T) (pow_le_one₀ hη.le hη1))
  have hT1 : (10000000 : ℝ) ≤ T := by nlinarith [sq_nonneg qy]
  have hTq : 10000000*qy ≤ T := by nlinarith [sq_nonneg qy]
  have hTnat : 10000000 ≤ T := by exact_mod_cast hT1
  have hN : 2 ≤ N := by dsimp [N]; nlinarith [Nat.pow_le_pow_left hTnat 4]
  have hr : 2 ≤ r := by dsimp [r]; nlinarith [Nat.pow_le_pow_left hTnat 2]
  have hrN : r ≤ N := by
    dsimp [r,N]
    have h₁ : 1 ≤ T^3 := one_le_pow₀ (by omega)
    nlinarith [Nat.mul_le_mul_right (T^3) (show 2 ≤ T by omega)]
  have hsN : T+1 ≤ N := by
    apply le_trans _ hrN
    dsimp [r]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right T (by positivity)) 1
  let w := 1 / (1000 * log (2*(N:ℝ)))
  have hlogT : 0 ≤ log T := log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hlog : log (2*(T:ℝ)) = log 2 + log T := log_mul (by norm_num) (by positivity)
  have hlogN : log (2*(N:ℝ)) = log 2 + 4*log T := by
    dsimp [N]; rw [Nat.cast_pow, log_mul (by norm_num) (by positivity), log_pow]; norm_num
  have hden : 0 < 1000*log (2*(N:ℝ)) := by rw [hlogN]; linarith [log_two_gt_d9]
  have hw : 0 < w := one_div_pos.mpr hden
  have hw' : w ≤ 1/2 := by apply (div_le_iff₀ hden).mpr; rw [hlogN]; linarith [log_two_gt_d9]
  obtain ⟨F,J,hm⟩ := exists_minimizers S Y w
  obtain ⟨hκ,hFY,hk⟩ := minimizer_estimates S Y F J hw (hm Y Y)
  have hκ' : q S F J ≤ 2*qy := by nlinarith [mul_le_mul_of_nonneg_right hw' hq]
  have hFY' : q S F Y ≤ 2000*qy*log (2*(N:ℝ)) := by
    apply hFY.trans
    change (1+2*w)*qy / (1 / _) ≤ _
    rw [div_div_eq_mul_div, div_one]
    have h := mul_le_mul_of_nonneg_right (show (1+2*w)*qy ≤ 2*qy by
      nlinarith [mul_le_mul_of_nonneg_right hw' hq]) hden.le
    linarith
  have hg := (logarithmic_growth S F J Y (by omega : 2 ≤ T+1) hsN hm).2.1
  have hgain : 4*(meanEntropy S F (T+1) - meanEntropy S F T) ≤ (η/80)^2 := by
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hg
    have htpos : (0 : ℝ) < T+1 := by positivity
    have hf : 4*(96*qy/(T+1)) ≤ (η/80)^2 := by
      rw [mul_div_assoc', div_le_iff₀ htpos]
      nlinarith [sq_nonneg qy, sq_nonneg η]
    linarith
  let V : InvariantSubgroup S := ⟨_, perp_invariant (largeSpectrum_stable S F T)⟩
  obtain ⟨t, ht⟩ := common_coset S F T hgain
  have hred := subgroup_reduction S F Y V t ht
  obtain ⟨B,hB,he⟩ := E.uniform_set F
  let U := uniform B hB
  let e := distance F U
  have he' : e ≤ 24*qy + log 2 := by dsimp [e,U]; linarith
  have hB' : log B.ncard - shannon F ≤ 2*e := by
    have h := (abs_le.mp (entropy_difference F U)).1
    rw [show shannon U = _ from uniform_entropy B hB] at h
    linarith
  let J₀ := 96*qy*log r + 2*e
  have hg' := (logarithmic_growth S F J Y hr hrN hm).2.2
  have hlogr : log r ≤ 4*log T := by
    apply (log_le_log (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hrN : (r:ℝ) ≤ N)).trans_eq
    simp [N, log_pow]
  have hcut : J₀ + log 2 ≤ (T^2 : ℕ)*log 2 := by
    dsimp [J₀]
    have hL := log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < T) : 0 < (T:ℝ))
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hlogr hq
    have h2 := mul_le_mul_of_nonneg_left hL hq
    have h3 := mul_le_mul_of_nonneg_right hTq (Nat.cast_nonneg T)
    have h4 := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (sq_nonneg (T:ℝ))
    nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg T)]
  have hsize := annihilator_size S F B hB T (T^2) J₀ (by dsimp [J₀]; linarith) hcut
  change log (Nat.card V.val) ≤ _ at hsize
  change bS S Y ≤ 100 + 10000*qy*log (2*(T:ℝ))
  rw [hlogN] at hFY'
  rw [hlog]
  dsimp [J₀] at hsize
  nlinarith [mul_le_mul_of_nonneg_left hlogr hq, log_two_lt_d9,
    mul_nonneg hq hlogT, mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) hq]

def cutoff (E : ExternalInputs) := min (E.epsilon / 2) (log 2 / 100)

private theorem cutoff_pos (E : ExternalInputs) : 0 < cutoff E :=
  lt_min (div_pos E.epsilon_pos (by norm_num)) (by positivity)

/-- An explicit absolute constant depending only on the universal GMT small-distance cutoff. -/
def orbitConstant (E : ExternalInputs) :=
  48 + 200 / cutoff E + 10000 * (2 * log (2*(1+10000000*(1+1/cutoff E)^2)) + 2)

theorem orbitConstant_pos (E : ExternalInputs) : 0 < orbitConstant E := by
  have h₀ := cutoff_pos E
  have hl : 0 ≤ log (2*(1+10000000*(1+1/cutoff E)^2)) := log_nonneg (by nlinarith [sq_nonneg (1+1/cutoff E)])
  unfold orbitConstant
  positivity

theorem orbit_gap_bound (E : ExternalInputs.{u}) (Y : Law G) :
    bS S Y ≤ orbitConstant E * Q S Y * log (2 + Q S Y / eta S) := by
  let qy := Q S Y
  let η := eta S
  let q₀ := cutoff E
  let A := 1 + 1/q₀
  let K := 2*(1+10000000*A^2)
  let x := 2 + qy/η
  have hq : 0 ≤ qy := q_nonneg S Y Y
  have hη : 0 < η := eta_pos S
  have h₀ : 0 < q₀ := cutoff_pos E
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg A]
  have hx : 2 ≤ x := by dsimp [x]; linarith [div_nonneg hq hη.le]
  have hL : (1:ℝ)/2 ≤ log x := by linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hk : 0 ≤ log K := log_nonneg hK
  have hC : 48 ≤ orbitConstant E := by
    change 48 ≤ 48 + 200/q₀ + 10000*(2*log K+2)
    linarith [show 0 ≤ 200/q₀ by positivity]
  change bS S Y ≤ orbitConstant E * qy * log x
  by_cases hsmall : qy ≤ q₀
  · obtain ⟨V, hV⟩ := small_Q E S Y hsmall
    apply (minimum_le (fun H : InvariantSubgroup S => distance Y (subgroupLaw H.val)) V).trans
    apply hV.trans
    have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ 48*qy by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hq) (show 0 ≤ log x by linarith)]
  have hq₀ : q₀ ≤ qy := (lt_of_not_ge hsmall).le
  have hratio : 1 ≤ qy / q₀ := (one_le_div h₀).mpr hq₀
  have hnorm : (1+qy)/η ≤ A*x := by
    have he : 1+qy ≤ A*qy := by dsimp [A]; rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have hh := div_le_div_of_nonneg_right he hη.le
    dsimp [x]
    rw [mul_div_assoc] at hh
    linarith
  let T := timeScale S Y
  have ht : (T:ℝ) ≤ 10000000*((1+qy)/η)^2+1 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000000*(1+qy)^2/η^2)
    change (⌈10000000*(1+qy)^2/η^2⌉₊:ℝ) ≤ _
    rw [div_pow]
    convert h.le using 1; ring
  have htpos : 0 < (T:ℝ) := by
    apply lt_of_lt_of_le (by positivity : 0 < 10000000*(1+qy)^2/η^2) (Nat.le_ceil _)
  have ht' : 2*(T:ℝ) ≤ K*x^2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ (1+qy)/η by positivity) hnorm 2
    dsimp [K]
    nlinarith [sq_nonneg (x-2)]
  have hlog : log (2*(T:ℝ)) ≤ log K + 2*log x := by
    apply (log_le_log (by positivity) ht').trans_eq
    rw [log_mul (by linarith) (by positivity), log_pow]; norm_num
  have hpre := preliminary_bound S E Y
  change bS S Y ≤ 100 + 10000*qy*log (2*(T:ℝ)) at hpre
  apply hpre.trans
  have h₁ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 10000*qy by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hL (show 0 ≤ qy/q₀ by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hL (show 0 ≤ qy*log K from mul_nonneg hq hk)
  change _ ≤ (48+200/q₀+10000*(2*log K+2))*qy*log x
  simp only [div_eq_mul_inv] at hratio h₂ ⊢
  nlinarith [mul_nonneg hq (show 0 ≤ log x by linarith)]

/-- Theorem 1. The constant is chosen before the group, action and law. -/
theorem orbit_gap (E : ExternalInputs.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Type u} [AddCommGroup A] [Finite A] [Nontrivial A]
      [MeasurableSpace A] [MeasurableSingletonClass A] (S : Action A) (Y : Law A),
      b Y ≤ bS S Y ∧ bS S Y ≤ C * Q S Y * log (2 + Q S Y / eta S) :=
  ⟨orbitConstant E, orbitConstant_pos E, fun S Y => ⟨b_le_bS S Y, orbit_gap_bound S E Y⟩⟩

end OrbitGap
