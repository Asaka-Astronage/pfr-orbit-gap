module

public import OrbitGap.Sharp
public import PFR.ForMathlib.Entropy.RuzsaSetDist
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem distance_bot (Y : Law G) : distance Y (subgroupLaw ⊥) = shannon Y / 2 := by
  have hu : (subgroupLaw (⊥ : AddSubgroup G)).toMeasure = Measure.dirac 0 := by
    ext s hs
    change uniformOn ({0} : Set G) s = _
    classical
    rw [uniformOn_singleton, Measure.dirac_apply' _ hs]
    simp [Set.indicator_apply]
  have h := rdist_zero_eq_half_ent (X := id) (μ := Y.toMeasure) (μ' := Y.toMeasure)
  rw [rdist_eq_rdist_id_map, Measure.map_const, measure_univ, one_smul, Measure.map_id] at h
  simpa only [distance, hu, shannon] using h

theorem distance_top (Y : Law G) :
    distance Y (subgroupLaw ⊤) = (log (Nat.card G) - shannon Y) / 2 := by
  rw [subgroup_distance]
  have h : (QuotientAddGroup.mk' (⊤ : AddSubgroup G) : G → G ⧸ (⊤ : AddSubgroup G)) =
      fun _ => 0 := funext fun x => (QuotientAddGroup.eq_zero_iff x).mpr trivial
  rw [h, entropy_const, zero_add, AddSubgroup.card_top]

theorem prime_b [Fact (Nat.card G).Prime] (Y : Law G) :
    b Y = min (shannon Y / 2) ((log (Nat.card G) - shannon Y) / 2) := by
  rw [← distance_bot, ← distance_top]
  refine le_antisymm (le_min (minimum_le _ ⊥) (minimum_le _ ⊤)) ?_
  obtain ⟨V, hV⟩ := minimum_attained fun V : AddSubgroup G => distance Y (subgroupLaw V)
  rcases V.eq_bot_or_eq_top_of_prime_card with e | e
  · exact (min_le_left _ _).trans (e ▸ hV.ge)
  · exact (min_le_right _ _).trans (e ▸ hV.ge)

/-- An unwrapped initial interval, embedded from Fin N into ZMod p. -/
def interval (p N : ℕ) : Set (ZMod p) := Set.range (fun i : Fin N => (i.val : ZMod p))

theorem interval_card {p N : ℕ} (h : N ≤ p) : (interval p N).ncard = N := by
  rw [← Nat.card_coe_set_eq]
  apply (Nat.card_congr (Equiv.ofInjective (fun i : Fin N => (i.val : ZMod p)) ?_).symm).trans
    (Nat.card_fin N)
  intro i j hij
  apply Fin.ext
  simpa [ZMod.val_natCast_of_lt (i.isLt.trans_le h), ZMod.val_natCast_of_lt (j.isLt.trans_le h)]
    using congrArg ZMod.val hij

/-- Exact subgroup distance of the interval, including N = floor(sqrt(p)). -/
theorem interval_b {p N : ℕ} [Fact p.Prime] (hn : 0 < N) (hp : N ≤ p) :
    let _ : MeasurableSpace (ZMod p) := ⊤
    let _ : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
    b (uniform (interval p N) (Set.range_nonempty _)) =
      min (log N / 2) (log ((p : ℝ) / N) / 2) := by
  let _ : MeasurableSpace (ZMod p) := ⊤
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have : Fact (Nat.card (ZMod p)).Prime := ⟨by rw [Nat.card_zmod]; exact Fact.out⟩
  dsimp only
  rw [prime_b, uniform_entropy (interval p N) (Set.range_nonempty _), interval_card hp, Nat.card_zmod, log_div]
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · exact_mod_cast hn.ne'

/-- The difference set of an interval fits in a translated interval of length 2N. -/
theorem interval_difference_card {p N : ℕ} [NeZero p] :
    (interval p N - interval p N).ncard ≤ 2*N := by
  let f (k : Fin (2*N)) : ZMod p := (k.val : ZMod p) - N
  have hs : interval p N - interval p N ⊆ Set.range f := by
    rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    have he : i.val + N - j.val + j.val = i.val + N := by omega
    refine ⟨⟨i.val + N - j.val, by omega⟩, ?_⟩
    change ((i.val + N - j.val : ℕ) : ZMod p) - N = i.val - j.val
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) he
    push_cast at hc
    linear_combination hc
  apply (Set.ncard_mono hs).trans
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

/-- A uniform bound on interval self-distance, independent of the prime. -/
theorem interval_self {p N : ℕ} [Fact p.Prime] (hn : 0 < N) (hp : N ≤ p) :
    let _ : MeasurableSpace (ZMod p) := ⊤
    let _ : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
    let Y := uniform (interval p N) (Set.range_nonempty _)
    distance Y Y ≤ log 2 := by
  let _ : MeasurableSpace (ZMod p) := ⊤
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let A := interval p N
  have hA : A.Nonempty := Set.range_nonempty _
  have hd := setRuzsaDist_le A A hA hA
  simp only [Nat.card_coe_set_eq, A, interval_card hp] at hd
  have hpos : 0 < (interval p N - interval p N).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (hA.sub hA)
  have hc := Real.log_le_log (by exact_mod_cast hpos)
    (show ((interval p N - interval p N).ncard : ℝ) ≤ 2 * N by exact_mod_cast interval_difference_card)
  rw [log_mul (by norm_num) (by exact_mod_cast hn.ne')] at hc
  dsimp only
  unfold distance
  rw [rdist_eq_rdistm, Measure.map_id]
  change setRuzsaDist A A ≤ _
  linarith

/-- With N = floor(sqrt(p)), b grows at least as (log p)/4 up to an absolute constant. -/
theorem sqrt_interval_lower {p : ℕ} [Fact p.Prime] :
    let _ : MeasurableSpace (ZMod p) := ⊤
    let _ : Nonempty (Fin p.sqrt) := ⟨⟨0, Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos⟩⟩
    let Y := uniform (interval p p.sqrt) (Set.range_nonempty _)
    log p / 4 - log 2 / 2 ≤ b Y := by
  let _ : MeasurableSpace (ZMod p) := ⊤
  have hn := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  let _ : Nonempty (Fin p.sqrt) := ⟨⟨0,hn⟩⟩
  dsimp only
  rw [interval_b hn (Nat.sqrt_le_self _)]
  have hn' : (0 : ℝ) < p.sqrt := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlow : (p.sqrt : ℝ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have hhigh : (p : ℝ) ≤ (2 * p.sqrt : ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' p).le.trans (Nat.pow_le_pow_left (by omega) 2)
  have h₁ := log_le_log hp' hhigh
  have h₂ := log_le_log (sq_pos_of_pos hn') hlow
  rw [log_pow, log_mul (by norm_num) hn'.ne'] at h₁
  rw [log_pow] at h₂
  rw [log_div hp'.ne' hn'.ne']
  norm_num at h₁ h₂
  exact le_min (by linarith) (by linarith [show 0 ≤ log 2 from log_nonneg (by norm_num)])

end OrbitGap
