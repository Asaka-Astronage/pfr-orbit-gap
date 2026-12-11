module

public import OrbitGap.Variational

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def lawOf (X : Ω → G) : Law G := ⟨μ.map X, inferInstance⟩
def weightAt (Z : Ω → G) (z : G) := μ.real (Z ⁻¹' {z})

omit [AddCommGroup G] in
theorem weightAt_sum (Z : Ω → G) (hZ : Measurable Z) : ∑ z, weightAt μ Z z = 1 := by
  unfold weightAt
  rw [sum_measureReal_preimage_singleton _ fun _ _ => hZ (.singleton _)]
  simp

/-- At zero-mass atoms the value can be chosen freely in weighted sums. -/
def fibre (X Z : Ω → G) (z : G) : Law G := by
  classical
  exact if h : weightAt μ Z z = 0 then lawOf μ X else
    let _ := cond_isProbabilityMeasure_of_real h
    ⟨(μ[|Z ← z]).map X, inferInstance⟩

private theorem rd_law {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : Ω → G) (Y : Ω' → G) (hY : Measurable Y) (c : AddAut G) :
    d[X ; μ # c ∘ Y ; ν] = distance (lawOf μ X) (push c (lawOf ν Y)) := by
  rw [rdist_eq_rdist_id_map]
  change d[id ; μ.map X # id ; ν.map (c ∘ Y)] = d[id ; μ.map X # id ; (ν.map Y).map c]
  rw [Measure.map_map Measurable.of_discrete hY]

variable (S : Action G)

theorem q_law {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : Ω → G) (Y : Ω' → G) (hY : Measurable Y) :
    (𝔼 c : S, d[X ; μ # c.val ∘ Y ; ν]) = q S (lawOf μ X) (lawOf ν Y) := by
  apply Finset.expect_congr rfl
  intro c _
  exact rd_law μ ν X Y hY c.val

/-- The fibre laws on the right do not depend on the automorphism. -/
theorem conditional_q (X Z Y W : Ω → G) (hX : Measurable X) (hZ : Measurable Z)
    (hY : Measurable Y) (hW : Measurable W) :
    (𝔼 c : S, d[X | Z ; μ # c.val ∘ Y | c.val ∘ W ; μ]) =
    ∑ z, ∑ w, (weightAt μ Z z * weightAt μ W w) * q S (fibre μ X Z z) (fibre μ Y W w) := by
  classical
  have hc (c : S) : d[X | Z ; μ # c.val ∘ Y | c.val ∘ W ; μ] =
      ∑ z, ∑ w, (weightAt μ Z z * weightAt μ W w) *
        distance (fibre μ X Z z) (push c.val (fibre μ Y W w)) := by
    rw [condRuzsaDist_eq_sum' hX hZ (Measurable.of_discrete.comp hY) (Measurable.of_discrete.comp hW)]
    apply Finset.sum_congr rfl
    intro z _
    symm
    apply Fintype.sum_equiv c.val.toEquiv
    intro w
    have hpre : (c.val ∘ W) ⁻¹' {c.val w} = W ⁻¹' {w} := by ext; simp
    change _ = μ.real (Z ⁻¹' {z}) * μ.real ((c.val ∘ W) ⁻¹' {c.val w}) * _
    change _ = μ.real (Z ⁻¹' {z}) * μ.real ((c.val ∘ W) ⁻¹' {c.val w}) *
      d[X ; (μ[|Z ← z]) # c.val ∘ Y ; (μ[|c.val ∘ W ← c.val w])]
    rw [hpre]
    change _ = weightAt μ Z z * weightAt μ W w *
      d[X ; (μ[|Z ← z]) # c.val ∘ Y ; (μ[|W ← w])]
    by_cases hz : weightAt μ Z z = 0
    · simp [hz]
    by_cases hw : weightAt μ W w = 0
    · simp [hw]
    have := cond_isProbabilityMeasure_of_real hz
    have := cond_isProbabilityMeasure_of_real hw
    rw [rd_law (μ[|Z ← z]) (μ[|W ← w]) X Y hY c.val]
    simp [fibre, hz, hw, lawOf]
  simp_rw [hc, Finset.expect_sum_comm, ← Finset.mul_expect]
  rfl

theorem reference_penalty (X Z : Ω → G) (hX : Measurable X) (hZ : Measurable Z) (Y : Law G) :
    (∑ z, weightAt μ Z z * q S (fibre μ X Z z) Y) ≤ q S (lawOf μ X) Y + I[X : Z ; μ]/2 := by
  classical
  have hc (c : S) : (∑ z, weightAt μ Z z * distance (fibre μ X Z z) (push c.val Y)) =
      d[c.val ; Y.toMeasure # X | Z ; μ] := by
    rw [condRuzsaDist'_eq_sum' hX hZ]
    apply Finset.sum_congr rfl
    intro z _
    change _ = weightAt μ Z z * _
    by_cases hz : weightAt μ Z z = 0
    · simp [hz]
    have := cond_isProbabilityMeasure_of_real hz
    rw [rdist_symm, rdist_eq_rdist_id_map]
    simp [distance, push, fibre, hz]
  unfold q
  simp_rw [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  simp_rw [hc]
  have h (c : S) := condRuzsaDist_le' Y.toMeasure μ (X := (c.val : G → G))
    Measurable.of_discrete hX hZ
  calc
    _ ≤ 𝔼 c : S, (d[c.val ; Y.toMeasure # X ; μ] + I[X : Z ; μ]/2) :=
      Finset.expect_le_expect fun c _ => h c
    _ = _ := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Finset.expect_congr rfl
      intro c _
      rw [rdist_symm, rdist_eq_rdist_id_map]; rfl


private theorem weighted_minimum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (r : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ j, 0 ≤ r j)
    (hp₁ : ∑ i, p i = 1) (hr₁ : ∑ j, r j = 1) (k w : ℝ)
    (B : ι → κ → ℝ) (L : ι → ℝ) (R : κ → ℝ)
    (h : ∀ i j, k ≤ B i j + w * (L i + R j)) :
    k ≤ (∑ i, ∑ j, p i * r j * B i j) + w * ((∑ i, p i * L i) + ∑ j, r j * R j) := by
  have h₁ i : k ≤ (∑ j, r j * B i j) + w * (L i + ∑ j, r j * R j) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (h i j) (hr j)
    simp_rw [mul_add, mul_left_comm (r _) w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hr₁, one_mul] at hh
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (hp i)
  simp_rw [mul_add, mul_left_comm (p _) w, Finset.sum_add_distrib, ← Finset.sum_mul,
    hp₁, one_mul, Finset.mul_sum, ← mul_assoc] at hh
  calc
    k ≤ _ := hh
    _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp₁, one_mul]; ring

/-- One normalized, fixed-list step of the variational recurrence (2).
X₀,X₁ have the minimizing laws. X₂,X₃ are the two independent remaining sums. -/
theorem fibre_step (X : Fin 4 → Ω → G) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (Y : Law G) (w : ℝ) (hw : 0 ≤ w)
    (hmin : ∀ F J, tau S Y w (lawOf μ (X 0)) (lawOf μ (X 1)) ≤ tau S Y w F J) :
    q S (lawOf μ (X 0 + X 2)) (lawOf μ (X 1 + X 3)) ≤
      q S (lawOf μ (X 2)) (lawOf μ (X 3)) +
        w / 2 * ((H[X 0 + X 2 ; μ] - H[X 2 ; μ]) + (H[X 1 + X 3 ; μ] - H[X 3 ; μ])) := by
  let V := X 0 + X 2
  let W := X 1 + X 3
  have mV : Measurable V := (hm 0).add (hm 2)
  have mW : Measurable W := (hm 1).add (hm 3)
  have hf := averaged_fibre S μ X hi hm
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, q_law μ S μ _ _ mW,
    q_law μ S μ _ _ (hm 1), q_law μ S μ _ _ (hm 3),
    conditional_q μ S _ V _ W (hm 0) mV (hm 1) mW] at hf
  have hm₁ := weighted_minimum (weightAt μ V) (weightAt μ W) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) (weightAt_sum μ V mV) (weightAt_sum μ W mW)
    (tau S Y w (lawOf μ (X 0)) (lawOf μ (X 1))) w
    (fun z t => q S (fibre μ (X 0) V z) (fibre μ (X 1) W t))
    (fun z => q S (fibre μ (X 0) V z) Y) (fun t => q S (fibre μ (X 1) W t) Y)
    (fun z t => hmin _ _)
  have hpen := add_le_add (reference_penalty μ S (X 0) V (hm 0) mV Y)
    (reference_penalty μ S (X 1) W (hm 1) mW Y)
  dsimp only [V,W] at hpen hm₁ hf
  rw [mutualInfo_add_right (hm 0) (hm 2) (hi.indepFun (by decide : (0 : Fin 4) ≠ 2)),
    mutualInfo_add_right (hm 1) (hm 3) (hi.indepFun (by decide : (1 : Fin 4) ≠ 3))] at hpen
  unfold tau at hm₁
  linarith only [hf, hm₁, mul_le_mul_of_nonneg_left hpen hw]

end OrbitGap
