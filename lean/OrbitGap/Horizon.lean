module

public import OrbitGap.Growth
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace OrbitGap
open Real MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable (S : Action G)

theorem meanDistance_symm (F J : Law G) (n : ℕ) :
    meanDistance S F J n = meanDistance S J F n := by
  unfold meanDistance
  rw [Finset.expect_comm]
  simp_rw [q_symm S (sumLaw S F _) (sumLaw S J _)]

private theorem block_gain (f : ℕ → ℝ) (h : Antitone (fun k => f (k+1) - f k))
    (t n l : ℕ) (hl : t+l ≤ n) : (l : ℝ) * (f n - f (n-1)) ≤ f (t+l) - f t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hle : t + l ≤ n-1 := by omega
    have hg := h hle
    have hn : n - 1 + 1 = n := by omega
    simp only [hn] at hg
    rw [Nat.cast_succ, Nat.add_succ]
    linarith [ih (by omega)]

theorem increment_le (F J : Law G) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (meanEntropy S F n - meanEntropy S F (n-1)) ≤ 24 * meanDistance S F J (n/2) := by
  let t := n/2
  have h := block_gain _ (meanEntropy_antitone_increments S F) t n t (by dsimp [t]; omega)
  have hd := doubling_entropy_growth S F J t
  have hg := sub_nonneg.mpr (meanEntropy_mono S F (Nat.sub_le n 1))
  have hj : (n : ℝ) ≤ 3 * t := by exact_mod_cast (by dsimp [t]; omega : n ≤ 3*t)
  nlinarith [mul_le_mul_of_nonneg_right hj hg]

private theorem telescope (F J Y : Law G) (w : ℝ) (hw : 0 ≤ w)
    (hm : ∀ A B, tau S Y w F J ≤ tau S Y w A B) {n : ℕ} (hn : 1 ≤ n) :
    meanDistance S F J n ≤ q S F J + w / 2 *
      ((meanEntropy S F n - shannon F) + (meanEntropy S J n - shannon J)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [meanEntropy_one, meanDistance_one]
  | succ k _ ih =>
    have h := distance_recurrence S F J Y w hw hm k
    linarith

/-- A simultaneous induction for the finite-horizon bounds.
Summing (2) first avoids a product of Grönwall factors. -/
theorem horizon_bounds (F J Y : Law G) {N : ℕ} (w : ℝ) (hw : 0 ≤ w)
    (horizon : w * log N ≤ 1/48) (hm : ∀ A B, tau S Y w F J ≤ tau S Y w A B)
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    meanDistance S F J n ≤ 2*q S F J ∧
    meanEntropy S F n - shannon F ≤ 48*q S F J*((harmonic n : ℝ)-1) ∧
    meanEntropy S J n - shannon J ≤ 48*q S F J*((harmonic n : ℝ)-1) := by
  have hk := q_nonneg S F J
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n = 1
    · subst n
      simp [meanEntropy_one, meanDistance_one, harmonic_succ, harmonic_zero]
      linarith
    have hn₂ : 2 ≤ n := by omega
    have hpred := ih (n-1) (by omega) (by omega) (by omega)
    have ht := (ih (n/2) (by omega) (by omega) (by omega)).1
    have hstep (P R : Law G) (hd : meanDistance S P R (n/2) ≤ 2*q S F J)
        (hh : meanEntropy S P (n-1) - shannon P ≤ 48*q S F J*((harmonic (n-1) : ℝ)-1)) :
        meanEntropy S P n - shannon P ≤ 48*q S F J*((harmonic n : ℝ)-1) := by
      have hi := increment_le S P R hn₂
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hdiv : meanEntropy S P n - meanEntropy S P (n-1) ≤ 48*q S F J / n := by
        apply (le_div_iff₀ hpos).mpr
        linarith
      have he : n-1+1 = n := by omega
      have hharm := harmonic_succ (n-1)
      rw [he] at hharm
      have hharm' := congrArg (fun x : ℚ => (x : ℝ)) hharm
      push_cast at hharm'
      rw [div_eq_mul_inv] at hdiv
      rw [hharm']
      linarith
    have hF := hstep F J ht hpred.2.1
    have hJ := hstep J F ((meanDistance_symm S J F _).le.trans ht) hpred.2.2
    refine ⟨?_, hF, hJ⟩
    have hh : (harmonic n : ℝ) - 1 ≤ log N := by
      have hlog : log n ≤ log N := log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
      linarith [harmonic_le_one_add_log n]
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 48*q S F J by positivity)
    have hsum : (meanEntropy S F n - shannon F) + (meanEntropy S J n - shannon J) ≤
        2 * (48*q S F J*log N) := by linarith
    have hh' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ w/2 by positivity)
    have hlast := mul_le_mul_of_nonneg_left horizon (show 0 ≤ 48*q S F J by positivity)
    nlinarith [telescope S F J Y w hw hm hn]

/-- All three estimates in equation (3), with the paper's choice of penalty. -/
theorem logarithmic_growth (F J Y : Law G) {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hm : ∀ A B, tau S Y (1 / (1000 * log (2*N))) F J ≤ tau S Y (1 / (1000 * log (2*N))) A B) :
    meanDistance S F J n ≤ 2*q S F J ∧
    meanEntropy S F n - meanEntropy S F (n-1) ≤ 96 * Q S Y / n ∧
    meanEntropy S F n - shannon F ≤ 96 * Q S Y * log n := by
  let w := 1 / (1000 * log (2*(N : ℝ)))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hln := log_nonneg hN
  have h₂ : log (2*(N : ℝ)) = log 2 + log N := log_mul (by norm_num) (by positivity)
  have hpos : 0 < 1000 * log (2*(N : ℝ)) := by rw [h₂]; linarith [log_two_gt_d9]
  have hw : 0 < w := one_div_pos.mpr hpos
  have hw' : w ≤ 1/2 := by
    apply (div_le_iff₀ hpos).mpr
    rw [h₂]; linarith [log_two_gt_d9]
  have hh : w * log N ≤ 1/48 := by
    change (1 / _) * _ ≤ _
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hpos).mpr
    rw [h₂]; linarith [log_two_gt_d9]
  have hfull := horizon_bounds S F J Y w hw.le hh hm (by omega : 1 ≤ n) hnN
  have hhalf := horizon_bounds S F J Y w hw.le hh hm
    (by omega : 1 ≤ n/2) (by omega : n/2 ≤ N)
  have hk := (minimizer_estimates S Y F J hw (hm Y Y)).1
  have hQ : 0 ≤ Q S Y := q_nonneg S Y Y
  have hk' : q S F J ≤ 2*Q S Y := by nlinarith [mul_le_mul_of_nonneg_right hw' hQ]
  refine ⟨hfull.1, ?_, ?_⟩
  · apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))).mpr
    linarith [increment_le S F J hn, hhalf.1]
  · have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have ha : (harmonic n : ℝ) - 1 ≤ log n := by linarith [harmonic_le_one_add_log n]
    apply hfull.2.1.trans
    exact (mul_le_mul_of_nonneg_left ha (by have := q_nonneg S F J; positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hl)

end OrbitGap
