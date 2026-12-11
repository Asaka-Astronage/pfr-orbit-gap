module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Group.End

@[expose] public section
noncomputable section

namespace OrbitGap

/-- The maximum over a nonempty finite index type. -/
def maximum {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) : ℝ := by
  classical
  letI := Fintype.ofFinite ι
  exact Finset.univ.sup' Finset.univ_nonempty f

theorem le_maximum {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) (i : ι) :
    f i ≤ maximum f := by
  classical
  let := Fintype.ofFinite ι
  exact Finset.le_sup' f (Finset.mem_univ i)

theorem maximum_attained {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, maximum f = f i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm (Finset.sup'_le _ _ hi) (le_maximum f i)⟩

def minimum {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) := -maximum (-f)

theorem minimum_le {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) (i : ι) :
    minimum f ≤ f i := neg_le.mp (by simpa [minimum] using le_maximum (-f) i)

theorem minimum_attained {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, minimum f = f i := by
  obtain ⟨i, hi⟩ := maximum_attained (-f)
  exact ⟨i, by simp [minimum, hi]⟩

variable {G : Type*} [AddCommGroup G]
abbrev Dual (G : Type*) [AddCommGroup G] := AddChar G ℂ
abbrev Action (G : Type*) [AddCommGroup G] := AddSubgroup (AddAut G)

def pull (c : AddAut G) (χ : Dual G) := χ.compAddMonoidHom c.toAddMonoidHom

def Stable (S : Action G) (Γ : Set (Dual G)) := ∀ c : S, ∀ χ ∈ Γ, pull c χ ∈ Γ

def Invariant (S : Action G) (V : AddSubgroup G) := ∀ c : S, ∀ x ∈ V, c.val x ∈ V

def chord (χ : Dual G) (x : G) := ‖1 - χ x‖

def bohr (Γ : Set (Dual G)) (ρ : ℝ) : Set G := {x | ∀ χ ∈ Γ, chord χ x ≤ ρ}

def perp (Γ : Set (Dual G)) : AddSubgroup G where
  carrier := {x | ∀ χ ∈ Γ, χ x = 1}
  zero_mem' := by simp
  add_mem' hx hy χ hχ := by simp [AddChar.map_add_eq_mul, hx χ hχ, hy χ hχ]
  neg_mem' hx χ hχ := by simp [AddChar.map_neg_eq_inv, hx χ hχ]

theorem perp_invariant {S : Action G} {Γ : Set (Dual G)} (hΓ : Stable S Γ) :
    Invariant S (perp Γ) := fun c _ hx χ hχ => hx (pull c χ) (hΓ c χ hχ)

variable [Finite G]

instance finiteAut : Finite (AddAut G) := Finite.of_injective
  (fun c : AddAut G => (c : G → G)) DFunLike.coe_injective

instance actionFintype (S : Action G) : Fintype S := Fintype.ofFinite _

abbrev Pair (G : Type*) [AddCommGroup G] := {p : Dual G × G // p.1 p.2 ≠ 1}

instance [Nontrivial G] : Nonempty (Pair G) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : G)
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hz
  exact ⟨⟨(χ, z), hχ⟩⟩

def orbitMax (S : Action G) (χ : Dual G) (z : G) := maximum fun c : S => chord χ (c.val z)

variable [Nontrivial G]

def delta (S : Action G) := minimum fun p : Pair G => orbitMax S p.val.1 p.val.2

def eta (S : Action G) := min 1 (delta S)

theorem delta_pos (S : Action G) : 0 < delta S := by
  obtain ⟨p, hp⟩ := minimum_attained fun p : Pair G => orbitMax S p.val.1 p.val.2
  change 0 < minimum _
  rw [hp]
  apply lt_of_lt_of_le _ (le_maximum _ (0 : S))
  change 0 < ‖1 - p.val.1 p.val.2‖
  exact norm_pos_iff.mpr (sub_ne_zero.mpr p.property.symm)

theorem delta_mono {S U : Action G} (h : S ≤ U) : delta S ≤ delta U := by
  obtain ⟨p, hp⟩ := minimum_attained fun p : Pair G => orbitMax U p.val.1 p.val.2
  obtain ⟨c, hc⟩ := maximum_attained fun c : S => chord p.val.1 (c.val p.val.2)
  apply (minimum_le _ p).trans
  change orbitMax S p.val.1 p.val.2 ≤ minimum _
  rw [hp]
  exact hc.le.trans (le_maximum (fun c : U => chord p.val.1 (c.val p.val.2)) ⟨c.val, h c.property⟩)

theorem eta_pos (S : Action G) : 0 < eta S := lt_min zero_lt_one (delta_pos S)

theorem bohr_eq_perp {S : Action G} {Γ : Set (Dual G)} (hΓ : Stable S Γ)
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (hρ : ρ < delta S) : bohr Γ ρ = (perp Γ : Set G) := by
  ext x
  constructor
  · intro hx χ hχ
    by_contra h
    have hd := minimum_le (fun p : Pair G => orbitMax S p.val.1 p.val.2) ⟨(χ, x), h⟩
    obtain ⟨c, hc⟩ := maximum_attained fun c : S => chord χ (c.val x)
    exact hρ.not_ge (hd.trans <| hc.le.trans (hx (pull c χ) (hΓ c χ hχ)))
  · intro hx χ hχ
    simpa [chord, hx χ hχ] using h₀

theorem bohr_eq_perp_of_lt_eta {S : Action G} {Γ : Set (Dual G)} (hΓ : Stable S Γ)
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (hρ : ρ < eta S) : bohr Γ ρ = (perp Γ : Set G) :=
  bohr_eq_perp hΓ h₀ (hρ.trans_le (min_le_right _ _))

end OrbitGap
