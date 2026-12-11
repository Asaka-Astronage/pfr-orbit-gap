module

public import OrbitGap.Recurrence

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem conv_comm (P R : Law G) : conv P R = conv R P := by
  apply fourier_ext
  intro χ
  simp [fourier_conv, mul_comm]

theorem convolution_increment (A B C : Law G) :
    shannon (conv (conv A B) C) - shannon (conv A B) ≤ shannon (conv B C) - shannon B := by
  let L : Fin 3 → Law G := ![A,B,C]
  let μ := Measure.pi (fun i => (L i).toMeasure)
  let X (i : Fin 3) (x : Fin 3 → G) := x i
  have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hX (i) : Measurable (X i) := measurable_pi_apply _
  have hl (i) : lawOf μ (X i) = L i := Subtype.ext ((measurePreserving_eval _ i).map_eq)
  have hv : ![X 0, X 1, X 2] = X := funext fun i => by fin_cases i <;> rfl
  have h := kaimanovich_vershik (μ := μ) (X := X 0) (Y := X 1) (Z := X 2) (hv ▸ hi)
    (hX 0) (hX 1) (hX 2)
  simp_rw [← entropy_lawOf] at h
  rw [lawOf_indep_add _ _ _ ((hX 0).add (hX 1)) (hX 2)
    (hi.indepFun_add_left hX 0 1 2 (by decide) (by decide))] at h
  simp_rw [lawOf_indep_add _ _ _ (hX 0) (hX 1) (hi.indepFun (by decide)),
    lawOf_indep_add _ _ _ (hX 1) (hX 2) (hi.indepFun (by decide)), hl] at h
  exact h

theorem entropy_conv_eq (P R : Law G) :
    shannon (conv P R) = distance P (push (AddEquiv.neg G) R) + (shannon P + shannon R)/2 := by
  let μ := P.toMeasure.prod R.toMeasure
  let X : G × G → G := Prod.fst
  let Z : G × G → G := Prod.snd
  have hX : Measurable X := measurable_fst
  have hZ : Measurable Z := measurable_snd
  have hi : IndepFun X Z μ := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hlX : lawOf μ X = P := Subtype.ext measurePreserving_fst.map_eq
  have hlZ : lawOf μ Z = R := Subtype.ext measurePreserving_snd.map_eq
  have hn : lawOf μ (-Z) = push (AddEquiv.neg G) (lawOf μ Z) :=
    Subtype.ext (Measure.map_map (Measurable.of_discrete : Measurable (Neg.neg : G → G)) hZ).symm
  have h := hi.neg_right.rdist_eq hX hZ.neg
  rw [rdist_eq_rdist_id_map] at h
  change distance (lawOf μ X) (lawOf μ (-Z)) = _ at h
  rw [sub_neg_eq_add, entropy_neg hZ] at h
  simp_rw [← entropy_lawOf] at h
  rw [lawOf_indep_add _ _ _ hX hZ hi, hn, hlX, hlZ] at h
  linarith

theorem entropy_conv_ge (P R : Law G) : shannon R ≤ shannon (conv P R) := by
  have h := (abs_le.mp (entropy_difference P (push (AddEquiv.neg G) R))).1
  rw [shannon_push] at h
  rw [entropy_conv_eq]
  linarith

variable (S : Action G)

theorem meanEntropy_mono (F : Law G) : Monotone (meanEntropy S F) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [meanEntropy_succ]
  exact Finset.expect_le_expect fun a _ => entropy_conv_ge F (sumLaw S F a)

theorem meanEntropy_antitone_increments (F : Law G) :
    Antitone (fun n => meanEntropy S F (n+1) - meanEntropy S F n) := by
  apply antitone_nat_of_succ_le
  intro n
  let gain (P : Law G) := shannon (conv P F) - shannon P
  have h (k : ℕ) : meanEntropy S F (k+1) - meanEntropy S F k =
      𝔼 a : Fin k → S, gain (sumLaw S F a) := by
    rw [meanEntropy_succ, meanEntropy, ← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun a _ => by simp [gain, conv_comm F]
  rw [h, h]
  let e := Fin.consEquiv (fun _ : Fin (n+1) => S)
  rw [Fintype.expect_equiv e.symm _ (fun p => gain (sumLaw S F (Fin.cons p.1 p.2)))
    (fun a => by simp [e]), ← Finset.univ_product_univ, Finset.expect_product]
  conv_rhs => rw [← Fintype.expect_const (ι := S) (𝔼 a : Fin n → S, gain (sumLaw S F a))]
  apply Finset.expect_le_expect
  intro g _
  apply Finset.expect_le_expect
  intro a _
  simp only [sumLaw_cons, gain]
  exact convolution_increment _ _ _

theorem sumLaw_append (F : Law G) {m n : ℕ} (a : Fin m → S) (b : Fin n → S) :
    sumLaw S F (Fin.append a b) = conv (sumLaw S F a) (sumLaw S F b) := by
  apply fourier_ext
  intro χ
  simp [fourier_conv, fourier_sumLaw, Fin.prod_univ_add]

theorem meanEntropy_double (F : Law G) (n : ℕ) :
    meanEntropy S F (n+n) = 𝔼 a : Fin n → S, 𝔼 b : Fin n → S,
      shannon (conv (sumLaw S F a) (sumLaw S F b)) := by
  unfold meanEntropy
  let e := Fin.appendEquiv (α := S) n n
  rw [Fintype.expect_equiv e.symm _ (fun p => shannon (sumLaw S F (e p))) (fun a => by simp),
    ← Finset.univ_product_univ, Finset.expect_product]
  change (𝔼 a : Fin n → S, 𝔼 b : Fin n → S, shannon (sumLaw S F (Fin.append a b))) = _
  simp_rw [sumLaw_append]

theorem meanDistance_eq (F J : Law G) (n : ℕ) :
    meanDistance S F J n = 𝔼 a : Fin n → S, 𝔼 b : Fin n → S,
      distance (sumLaw S F a) (sumLaw S J b) := by
  apply Finset.expect_congr rfl
  intro a _
  unfold q
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := S) _)
  apply Finset.expect_congr rfl
  intro g _
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun _ : Fin n => Equiv.addLeft g))
  intro b
  exact congrArg (distance _) (sumLaw_left S J g b).symm

private theorem distance_to_neg (R : Law G) :
    distance R (push (AddEquiv.neg G) R) ≤ 3 * distance R R := by
  have h := rdist_of_neg_le (μ := R.toMeasure) (μ' := R.toMeasure)
    (X := id) (Y := id) measurable_id measurable_id
  rw [rdist_eq_rdist_id_map, Measure.map_id] at h
  exact h

private theorem conv_bound (P P' R : Law G) :
    shannon (conv P P') - (shannon P + shannon P') / 2 ≤
      7 * distance P R + distance P' R := by
  rw [entropy_conv_eq]
  let g := AddEquiv.neg G
  have h₁ := distance_triangle P R (push g P')
  have h₂ := distance_triangle R (push g R) (push g P')
  rw [distance_push] at h₂
  have h₃ := distance_triangle R P R
  rw [distance_symm R P] at h₃
  rw [distance_symm R P'] at h₂
  linarith [distance_to_neg R]

/-- The entropy gained by doubling the list length is controlled by D_n. -/
theorem doubling_entropy_growth (F J : Law G) (n : ℕ) :
    meanEntropy S F (n+n) - meanEntropy S F n ≤ 8 * meanDistance S F J n := by
  let P := fun a : Fin n → S => sumLaw S F a
  let R := fun b : Fin n → S => sumLaw S J b
  have h (a a' b) := conv_bound (P a) (P a') (R b)
  have hh := Finset.expect_le_expect (s := Finset.univ) fun a _ =>
    Finset.expect_le_expect (s := Finset.univ) fun a' _ =>
      Finset.expect_le_expect (s := Finset.univ) fun b _ => h a a' b
  simp_rw [Fintype.expect_const, Finset.expect_sub_distrib, div_eq_mul_inv,
    ← Finset.expect_mul, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at hh
  rw [meanEntropy_double, meanDistance_eq]
  unfold meanEntropy
  dsimp [P,R] at hh
  linarith

theorem sumLaw_one (F : Law G) (a : Fin 1 → S) : sumLaw S F a = push (a 0).val F := by
  apply fourier_ext
  intro χ
  simp [fourier_sumLaw, fourier_push]

theorem meanEntropy_one (F : Law G) : meanEntropy S F 1 = shannon F := by
  simp [meanEntropy, sumLaw_one, shannon_push]

theorem meanDistance_one (F J : Law G) : meanDistance S F J 1 = q S F J := by
  simp [meanDistance, sumLaw_one, q_push_left, q_push_right]

end OrbitGap
