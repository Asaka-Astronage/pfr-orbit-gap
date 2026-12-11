module

public import OrbitGap.Fourier
public import PFR.Fibring
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable (S : Action G)

def tau (Y : Law G) (weight : ℝ) (F J : Law G) := q S F J + weight * (q S F Y + q S J Y)

omit [MeasurableSingletonClass G] in
private theorem continuous_tau [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (Y : Law G) (weight : ℝ) :
    Continuous (fun p : Law G × Law G => tau S Y weight p.1 p.2) := by
  have hbase : Continuous (fun p : Law G × Law G => distance p.1 p.2) :=
    continuous_rdist_restrict_probabilityMeasure
  have hq : Continuous (fun p : Law G × Law G => q S p.1 p.2) := by
    simp only [q, Fintype.expect_eq_sum_div_card]
    apply Continuous.div_const
    apply continuous_finsetSum
    intro c _
    have hc : Continuous (fun p : Law G × Law G => (p.1, p.2.map c.val)) :=
      continuous_fst.prodMk ((ProbabilityMeasure.continuous_map (continuous_of_discreteTopology
        (f := (c.val : G → G)))).comp continuous_snd)
    have hcomp := hbase.comp hc
    exact hcomp
  have hL : Continuous (fun p : Law G × Law G => (p.1,Y)) := continuous_fst.prodMk continuous_const
  have hR : Continuous (fun p : Law G × Law G => (p.2,Y)) := continuous_snd.prodMk continuous_const
  have h₁ := hq.comp hL
  have h₂ := hq.comp hR
  have hpen := (continuous_const (y := weight)).mul (h₁.add h₂)
  have htotal := hq.add hpen
  exact htotal

private theorem compact_pair {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : A × A → ℝ) (hf : Continuous f) (y : A) :
    ∃ F J, ∀ P R, f (F,J) ≤ f (P,R) := by
  obtain ⟨⟨F,J⟩, -, h⟩ := isCompact_univ.exists_isMinOn (f := f) ⟨(y,y), trivial⟩ hf.continuousOn
  exact ⟨F,J,fun P R => h (Set.mem_univ (P,R))⟩

theorem exists_minimizers (Y : Law G) (weight : ℝ) :
    ∃ F J : Law G, ∀ P R : Law G, tau S Y weight F J ≤ tau S Y weight P R := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : BorelSpace G := ⟨by rw [borel_eq_top_of_discrete]; exact top_unique fun _ _ => .of_discrete⟩
  exact compact_pair (fun p : Law G × Law G => tau S Y weight p.1 p.2) (continuous_tau S Y weight) Y

theorem minimizer_estimates (Y F J : Law G) {weight : ℝ} (hw : 0 < weight)
    (h : tau S Y weight F J ≤ tau S Y weight Y Y) :
    q S F J ≤ (1 + 2*weight) * Q S Y ∧ q S F Y ≤ (1 + 2*weight) * Q S Y / weight ∧
    distance F F ≤ 2*q S F J := by
  unfold tau at h
  unfold Q
  refine ⟨?_, (le_div_iff₀ hw).mpr ?_, self_le_two_q _ _ _⟩
  · nlinarith [mul_nonneg hw.le (q_nonneg S F Y), mul_nonneg hw.le (q_nonneg S J Y)]
  · nlinarith [q_nonneg S F J, mul_nonneg hw.le (q_nonneg S J Y)]

set_option maxHeartbeats 800000 in
/-- The fixed-coefficient fibre inequality of §2.1, simultaneously averaged
over the automorphism on the second column. The two input sums are independent. -/
theorem averaged_fibre {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 4 → Ω → G) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) :
    (𝔼 c : S, (d[X 0 + X 2 ; μ # c.val ∘ (X 1 + X 3) ; μ] +
      d[X 0 | X 0 + X 2 ; μ # c.val ∘ X 1 | c.val ∘ (X 1 + X 3) ; μ])) ≤
    (𝔼 c : S, (d[X 0 ; μ # c.val ∘ X 1 ; μ] + d[X 2 ; μ # c.val ∘ X 3 ; μ])) := by
  apply Finset.expect_le_expect
  intro c _
  let f : Fin 4 → G → G := ![id, c.val, Neg.neg, fun x => -(c.val x)]
  let Z := fun i => f i ∘ X i
  have hZ : iIndepFun Z μ := hi.comp f fun _ => Measurable.of_discrete
  have mZ : ∀ i, Measurable (Z i) := fun i => Measurable.of_discrete.comp (hm i)
  have h := sum_of_rdist_eq Z hZ mZ
  have hm₀ := condMutualInfo_nonneg ((mZ 0).sub (mZ 1)) ((mZ 1).sub (mZ 3))
    (Z := Z 0 - Z 1 - Z 2 + Z 3) (μ := μ)
  have hle : d[Z 0 - Z 2 ; μ # Z 1 - Z 3 ; μ] +
      d[Z 0 | Z 0 - Z 2 ; μ # Z 1 | Z 1 - Z 3 ; μ] ≤
      d[Z 0 ; μ # Z 1 ; μ] + d[Z 2 ; μ # Z 3 ; μ] := by linarith
  have h2 : d[Z 2 ; μ # Z 3 ; μ] = d[X 2 ; μ # c.val ∘ X 3 ; μ] :=
    rdist_of_inj (μ := μ) (μ' := μ) (Y := c.val ∘ X 3) (hm 2) (Measurable.of_discrete.comp (hm 3)) (-(AddMonoidHom.id G))
      neg_injective
  rw [h2] at hle
  have h02 : Z 0 - Z 2 = X 0 + X 2 := by ext ω; simp [Z, f]
  have h13 : Z 1 - Z 3 = c.val ∘ (X 1 + X 3) := by ext ω; simp [Z, f]
  rw [h02, h13] at hle
  exact hle

end OrbitGap
