module

public import OrbitGap.Sums

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable (S : Action G)

def meanEntropy (F : Law G) (n : ℕ) := 𝔼 a : Fin n → S, shannon (sumLaw S F a)
def meanDistance (F J : Law G) (n : ℕ) :=
  𝔼 a : Fin n → S, 𝔼 b : Fin n → S, q S (sumLaw S F a) (sumLaw S J b)

theorem normalize_head (F : Law G) (n : ℕ) (f : Law G → ℝ)
    (hf : ∀ (g : S) P, f (push g.val P) = f P) :
    (𝔼 a : Fin (n+1) → S, f (sumLaw S F a)) =
      𝔼 a : Fin n → S, f (conv F (sumLaw S F a)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => S)
  rw [Fintype.expect_equiv e.symm _ (fun p => f (sumLaw S F (Fin.cons p.1 p.2)))
    (fun a => by simp [e])]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  refine Eq.trans ?_ (Fintype.expect_const (ι := S) _)
  apply Finset.expect_congr rfl
  intro g _
  symm
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun _ : Fin n => Equiv.addLeft g))
  intro a
  have he : Fin.cons g (fun i => g + a i) = fun i => g + Fin.cons (α := fun _ => S) (0 : S) a i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  change f (conv F (sumLaw S F a)) = f (sumLaw S F (Fin.cons g (fun i => g + a i)))
  rw [he, sumLaw_left, hf, sumLaw_cons, AddSubgroup.coe_zero, push_zero]

theorem meanEntropy_succ (F : Law G) (n : ℕ) :
    meanEntropy S F (n+1) = 𝔼 a : Fin n → S, shannon (conv F (sumLaw S F a)) :=
  normalize_head S F n shannon fun g P => shannon_push g.val P

theorem meanDistance_succ (F J : Law G) (n : ℕ) :
    meanDistance S F J (n+1) = 𝔼 a : Fin n → S, 𝔼 b : Fin n → S,
      q S (conv F (sumLaw S F a)) (conv J (sumLaw S J b)) := by
  unfold meanDistance
  rw [normalize_head S F n (fun P => 𝔼 b : Fin (n+1) → S, q S P (sumLaw S J b))
    (fun g P => by simp_rw [q_push_left])]
  apply Finset.expect_congr rfl
  intro a _
  exact normalize_head S J n _ fun g P => q_push_right S g _ P

/-- Equation (2), with both coefficient lists averaged independently. -/
theorem distance_recurrence (F J Y : Law G) (w : ℝ) (hw : 0 ≤ w)
    (hm : ∀ A B, tau S Y w F J ≤ tau S Y w A B) (n : ℕ) :
    meanDistance S F J (n+1) ≤ meanDistance S F J n + w / 2 *
      ((meanEntropy S F (n+1) - meanEntropy S F n) +
       (meanEntropy S J (n+1) - meanEntropy S J n)) := by
  rw [meanDistance_succ, meanEntropy_succ, meanEntropy_succ]
  unfold meanDistance meanEntropy
  apply (Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun b _ =>
    convolution_step S F J (sumLaw S F a) (sumLaw S J b) Y w hw hm))).trans_eq
  simp_rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, Fintype.expect_const]

end OrbitGap
