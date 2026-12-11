module

public import OrbitGap.Concentration
public import OrbitGap.Subgroups

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem uniform_parseval (B : Set G) (hB : B.Nonempty) :
    (𝔼 χ : Dual G, ‖fourier (uniform B hB) χ‖^2) = (B.ncard : ℝ)⁻¹ := by
  classical
  rw [parseval]
  have h (x : G) : mass (uniform B hB) x ^ 2 = (B.ncard : ℝ)⁻¹ * mass (uniform B hB) x := by
    unfold mass
    change (uniformOn B).real {x} ^ 2 = _ * (uniformOn B).real {x}
    rw [uniformOn_real_singleton (Set.toFinite _)]; split <;> simp [sq]
  simp_rw [h, ← Finset.mul_sum, mass_sum, mul_one]

theorem fourier_perp (Γ : Set (Dual G)) {χ : Dual G} (hχ : χ ∈ Γ) :
    fourier (subgroupLaw (perp Γ)) χ = 1 := by
  classical
  rw [fourier_sum]
  have h x : (mass (subgroupLaw (perp Γ)) x : ℂ) * χ x = mass (subgroupLaw (perp Γ)) x := by
    by_cases hx : x ∈ perp Γ
    · rw [show χ x = 1 from hx χ hχ, mul_one]
    · change ((uniformOn (perp Γ : Set G)).real {x} : ℂ) * _ = _
      change ((uniformOn (perp Γ : Set G)).real {x} : ℂ) * _ = ((uniformOn (perp Γ : Set G)).real {x} : ℂ)
      rw [uniformOn_real_singleton (Set.toFinite _)]
      simp [hx]
  simp_rw [h, ← Complex.ofReal_sum, mass_sum, Complex.ofReal_one]

private theorem exp_expect {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    exp (𝔼 i, f i) ≤ 𝔼 i, exp (f i) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (p := f)
    (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ _ => by positivity)
    (by simp [hc]) (fun _ _ => Set.mem_univ _)
  simpa [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul] using h

variable (S : Action G)

/-- Entropy cost of adding a smoothing law to a sum whose first coefficient is fixed. -/
theorem smoothing_entropy (F B : Law G) (k : ℕ) :
    (𝔼 a : Fin k → S, shannon (conv (conv F (sumLaw S F a)) B)) ≤
      meanEntropy S F (k+1) + shannon (conv F B) - shannon F := by
  have h (a : Fin k → S) := convolution_increment (sumLaw S F a) F B
  simp_rw [conv_comm (sumLaw S F _) F] at h
  have h' := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin k → S))) fun a _ => h a
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← meanEntropy_succ] at h'
  linarith

/-- The frequency split in §2.3. A coefficient on the large spectrum equals one
for the uniform law on its annihilator, so Parseval bounds the on-spectrum integral directly. -/
theorem smoothed_collision (F B : Law G) (s u : ℕ) :
    (𝔼 a : Fin (s*u) → S, ∑ x, (mass (conv (conv F (sumLaw S F a)) B) x)^2) ≤
      ((Nat.card (perp (largeSpectrum S F s)) : ℝ)⁻¹) +
      (1/2 : ℝ)^u * (𝔼 χ : Dual G, ‖fourier B χ‖^2) := by
  let V := perp (largeSpectrum S F s)
  have h (χ : Dual G) : ‖fourier F χ‖^2 * moment S F χ ^ (s*u) * ‖fourier B χ‖^2 ≤
      ‖fourier (subgroupLaw V) χ‖^2 + (1/2 : ℝ)^u * ‖fourier B χ‖^2 := by
    have hM : 0 ≤ moment S F χ := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have hM' : moment S F χ ≤ 1 := Finset.expect_le Finset.univ_nonempty fun c _ => pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one _ _)
    have hF := pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one F χ) (n := 2)
    have hB := pow_le_one₀ (norm_nonneg _) (fourier_norm_le_one B χ) (n := 2)
    by_cases hχ : χ ∈ largeSpectrum S F s
    · rw [show fourier (subgroupLaw V) χ = 1 from fourier_perp _ hχ, norm_one, one_pow]
      have h₁ := (mul_le_of_le_one_left (pow_nonneg hM (s*u)) hF).trans (pow_le_one₀ hM hM')
      exact ((mul_le_of_le_one_left (sq_nonneg _) h₁).trans hB).trans (le_add_of_nonneg_right (by positivity))
    · have hm : moment S F χ^s ≤ 1/2 := le_of_lt (lt_of_not_ge hχ)
      rw [pow_mul]
      have h₁ := mul_le_of_le_one_left (pow_nonneg (pow_nonneg hM s) u) hF
      exact (mul_le_mul_of_nonneg_right (h₁.trans (pow_le_pow_left₀ (pow_nonneg hM _) hm _))
        (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
  simp_rw [← parseval, fourier_conv, norm_mul, mul_pow]
  rw [Finset.expect_comm]
  simp_rw [← Finset.expect_mul, ← Finset.mul_expect, fourier_second_moment]
  apply (Finset.expect_le_expect fun χ _ => h χ).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect]
  have hp := uniform_parseval (V : Set G) ⟨0,V.zero_mem⟩
  rw [← Nat.card_coe_set_eq] at hp
  exact congrArg (· + _) hp

/-- The size bound in logarithmic form, from a GMT uniform-set witness and an entropy gain. -/
theorem annihilator_size (F : Law G) (B : Set G) (hB : B.Nonempty) (s u : ℕ) (J : ℝ)
    (he : meanEntropy S F (s*u+1) - shannon F + 2 * distance F (uniform B hB) ≤ J)
    (hu : J + log 2 ≤ (u : ℝ)*log 2) :
    log (Nat.card (perp (largeSpectrum S F s))) ≤ log B.ncard + J + log 2 := by
  let U := uniform B hB
  let R := push (AddEquiv.neg G) U
  let V := perp (largeSpectrum S F s)
  let P := fun a : Fin (s*u) → S => conv (conv F (sumLaw S F a)) R
  have hneg : push (AddEquiv.neg G) R = U := by
    rw [show R = push (AddEquiv.neg G) U from rfl, ← push_add]
    have h : (AddEquiv.neg G : AddAut G) + AddEquiv.neg G = 0 := by ext x; simp
    rw [h, push_zero]
  have hR : shannon R = log B.ncard := (shannon_push _ _).trans (uniform_entropy _ _)
  have hU : shannon U = log B.ncard := uniform_entropy _ _
  have hs := smoothing_entropy S F R (s*u)
  rw [entropy_conv_eq, hneg, hR] at hs
  have hdist := (abs_le.mp (entropy_difference F U)).2
  rw [hU] at hdist
  have hmean : (𝔼 a, shannon (P a)) ≤ log B.ncard + J := by dsimp [P]; linarith
  have hc : exp (-(log B.ncard + J)) ≤ (𝔼 a, ∑ x, mass (P a) x ^ 2) := by
    apply (exp_le_exp.mpr (neg_le_neg hmean)).trans
    rw [← Finset.expect_neg_distrib]
    exact (exp_expect _).trans (Finset.expect_le_expect fun a _ => collision_entropy (P a))
  have hR' : (𝔼 χ : Dual G, ‖fourier R χ‖^2) = (B.ncard : ℝ)⁻¹ := by
    have hh : R = uniform (Neg.neg '' B) (hB.image Neg.neg) := by
      apply Subtype.ext
      exact map_uniformOn Measurable.of_discrete neg_injective
    rw [hh, uniform_parseval, Set.ncard_image_of_injective _ neg_injective]
  have hb : 0 < (B.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hB
  have hv : 0 < (Nat.card V : ℝ) := by exact_mod_cast Nat.card_pos
  have hoff : (1/2 : ℝ)^u ≤ exp (-J) / 2 := by
    rw [show (1/2 : ℝ)^u = exp (-((u : ℝ)*log 2)) by rw [exp_neg, exp_natCast_mul, exp_log (by norm_num)]; simp [one_div],
      ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_sub, exp_le_exp]
    rw [exp_log (by norm_num)]
    linarith
  have hcol := hc.trans (smoothed_collision S F R s u)
  rw [hR', neg_add, exp_add, exp_neg, exp_log hb] at hcol
  change _ ≤ (Nat.card V : ℝ)⁻¹ + _ at hcol
  have hlow : exp (-J) / (2 * B.ncard) ≤ (Nat.card V : ℝ)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hoff (inv_nonneg.mpr hb.le)
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] at hmul hcol ⊢
    linarith
  have hsize : (Nat.card V : ℝ) ≤ B.ncard * exp J * 2 := by
    rw [exp_neg, inv_eq_one_div, inv_eq_one_div] at hlow
    field_simp [hb.ne', hv.ne', (exp_pos J).ne'] at hlow
    linarith
  exact (log_le_log hv hsize).trans_eq (by rw [log_mul (by positivity) (by norm_num),
    log_mul hb.ne' (exp_pos J).ne', log_exp])

end OrbitGap
