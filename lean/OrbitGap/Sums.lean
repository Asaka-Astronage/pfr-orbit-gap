module

public import OrbitGap.Spectrum
public import OrbitGap.Fibres

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem fourier_inversion (Y : Law G) (z : G) :
    (𝔼 χ : Dual G, fourier Y χ * χ (-z)) = (mass Y z : ℂ) := by
  classical
  simp_rw [fourier_sum, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
    Finset.expect_sum_comm, ← Finset.mul_expect, AddChar.expect_apply_eq_ite]
  simp [add_neg_eq_zero, mul_ite]

theorem fourier_ext (Y Z : Law G) (h : ∀ χ, fourier Y χ = fourier Z χ) : Y = Z := by
  apply Subtype.ext
  change Y.toMeasure = Z.toMeasure
  apply Measure.ext_of_measureReal_singleton
  intro z
  apply Complex.ofReal_injective
  change (mass Y z : ℂ) = mass Z z
  rw [← fourier_inversion, ← fourier_inversion]; simp_rw [h]

def conv (F P : Law G) : Law G :=
  (F.prod P).map (fun x => x.1 + x.2)

theorem fourier_conv (F P : Law G) (χ : Dual G) :
    fourier (conv F P) χ = fourier F χ * fourier P χ := by
  unfold fourier conv
  rw [ProbabilityMeasure.toMeasure_map, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [AddChar.map_add_eq_mul]
  exact integral_prod_mul _ _

theorem fourier_push (g : AddAut G) (F : Law G) (χ : Dual G) :
    fourier (push g F) χ = fourier F (pull g χ) := by
  apply integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable

theorem shannon_push (g : AddAut G) (F : Law G) : shannon (push g F) = shannon F := by
  have h := entropy_comp_of_injective F.toMeasure (X := id) measurable_id g g.injective
  simpa only [shannon, entropy_def, Measure.map_id, Function.comp_id, push,
    ProbabilityMeasure.toMeasure_map] using h

theorem lawOf_indep_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → G) (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z μ) :
    lawOf μ (X+Z) = conv (lawOf μ X) (lawOf μ Z) := by
  apply Subtype.ext
  change μ.map (X+Z) = ((μ.map X).prod (μ.map Z)).map _
  rw [← hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
    Measure.map_map Measurable.of_discrete (hX.prodMk hZ)]
  rfl

omit [AddCommGroup G] [Fintype G] [MeasurableSingletonClass G] in
theorem entropy_lawOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → G) : shannon (lawOf μ X) = H[X ; μ] := by
  simp [shannon, lawOf, entropy_def]

variable (S : Action G)

theorem sumLaw_cons (F : Law G) {n : ℕ} (g : S) (a : Fin n → S) :
    sumLaw S F (Fin.cons g a) = conv (push g.val F) (sumLaw S F a) := by
  apply fourier_ext
  intro χ
  rw [fourier_conv, fourier_sumLaw, fourier_sumLaw, fourier_push, Fin.prod_univ_succ]
  simp

theorem sumLaw_left (F : Law G) {n : ℕ} (g : S) (a : Fin n → S) :
    sumLaw S F (fun i => g + a i) = push g.val (sumLaw S F a) := by
  apply fourier_ext
  intro χ
  rw [fourier_push, fourier_sumLaw, fourier_sumLaw]
  rfl

/-- The fixed-list recurrence after passing to independent copies. -/
theorem convolution_step (F J P R Y : Law G) (w : ℝ) (hw : 0 ≤ w)
    (hm : ∀ A B, tau S Y w F J ≤ tau S Y w A B) :
    q S (conv F P) (conv J R) ≤ q S P R +
      w / 2 * ((shannon (conv F P) - shannon P) + (shannon (conv J R) - shannon R)) := by
  let L : Fin 4 → Law G := ![F,J,P,R]
  let μ := Measure.pi (fun i => (L i).toMeasure)
  let X (i : Fin 4) (x : Fin 4 → G) := x i
  have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hX (i) : Measurable (X i) := measurable_pi_apply _
  have hl (i) : lawOf μ (X i) = L i := Subtype.ext ((measurePreserving_eval _ i).map_eq)
  have hf := fibre_step μ S X hi hX Y w hw (by simpa only [hl, L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one] using hm)
  simp_rw [← entropy_lawOf] at hf
  rw [lawOf_indep_add _ _ _ (hX 0) (hX 2) (hi.indepFun (by decide)),
    lawOf_indep_add _ _ _ (hX 1) (hX 3) (hi.indepFun (by decide))] at hf
  simp only [hl] at hf
  have h₀ : L 0 = F := rfl
  have h₁ : L 1 = J := rfl
  have h₂ : L 2 = P := rfl
  have h₃ : L 3 = R := rfl
  simpa only [h₀, h₁, h₂, h₃] using hf

end OrbitGap
