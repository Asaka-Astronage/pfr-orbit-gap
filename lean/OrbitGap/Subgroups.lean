module

public import OrbitGap.Entropy
public import Mathlib.GroupTheory.Index

@[expose] public section
noncomputable section
namespace OrbitGap
open MeasureTheory ProbabilityTheory

universe u
variable {G : Type u} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem push_subgroupLaw (c : AddAut G) (V : AddSubgroup G) :
    push c (subgroupLaw V) = subgroupLaw (V.map c.toAddMonoidHom) := by
  apply Subtype.ext
  exact map_uniformOn Measurable.of_discrete c.injective

private theorem uniform_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] (f : A →+ B) :
    IsUniform (Set.range f) f (uniformOn Set.univ) := by
  classical
  let := Fintype.ofFinite A
  constructor
  · intro x hx y hy
    rw [uniformOn_apply Set.finite_univ, uniformOn_apply Set.finite_univ,
      Set.univ_inter, Set.univ_inter]
    congr 2
    change Nat.card {a : A // f a = x} = Nat.card {a : A // f a = y}
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      AddMonoidHom.card_fiber_eq_of_mem_range f hx hy
  · simp

theorem subgroup_pair_distance (H K : AddSubgroup G) :
    distance (subgroupLaw H) (subgroupLaw K) =
      Real.log (K.relIndex H) + (Real.log (Nat.card K) - Real.log (Nat.card H)) / 2 := by
  let φ := QuotientAddGroup.mk' K
  let f := φ.comp H.subtype
  have hmap : (uniformOn (Set.univ : Set H)).map H.subtype = (subgroupLaw H).toMeasure := by
    rw [map_uniformOn Measurable.of_discrete H.subtype_injective]
    congr 1
    ext x; simp
  have : MeasurableSingletonClass (G ⧸ K) :=
    ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  have he : H[φ ; (subgroupLaw H).toMeasure] = H[f ; uniformOn (Set.univ : Set H)] := by
    rw [entropy_def, entropy_def, ← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hr : Nat.card f.range = K.relIndex H := by
    rw [← AddSubgroup.index_ker, AddSubgroup.relIndex]
    congr 1
    ext x
    exact QuotientAddGroup.eq_zero_iff _
  have hcard : (Set.range f).ncard = K.relIndex H := by
    rw [← Nat.card_coe_set_eq]; exact hr
  rw [subgroup_distance, ← show φ = QuotientAddGroup.mk' K from rfl, he,
    (uniform_hom f).entropy_eq' (Set.toFinite _) Measurable.of_discrete, hcard]
  have hH : shannon (subgroupLaw H) = Real.log (Nat.card H) := by
    have hu : IsUniform (H : Set G) id (subgroupLaw H).toMeasure := isUniform_uniformOn
    exact (hu.entropy_eq' (Set.toFinite _) measurable_id).trans (by rw [← Nat.card_coe_set_eq]; rfl)
  rw [hH]

theorem equal_size_subgroup_rigidity {H K : AddSubgroup G} (hc : Nat.card H = Nat.card K)
    (hd : distance (subgroupLaw H) (subgroupLaw K) < Real.log 2) : H = K := by
  rw [subgroup_pair_distance, hc, sub_self, zero_div, add_zero] at hd
  have hn : K.relIndex H ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hl : (K.relIndex H : ℝ) < 2 := (Real.log_lt_log_iff (by positivity) (by norm_num)).mp hd
  have hi : K.relIndex H < 2 := by exact_mod_cast hl
  exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.relIndex_eq_one.mp (by omega)) hc.ge

/-- The two diagonal specializations used in §2.3. One epsilon serves all groups
in the universe. Source: Green–Manners–Tao, arXiv:2306.13403v3, (1.5) and Prop. 1.3. -/
structure ExternalInputs where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  uniform_set : ∀ {A : Type u} [AddCommGroup A] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (F : Law A), ∃ (D : Set A) (h : D.Nonempty),
      distance F (uniform D h) ≤ 6 * distance F F + Real.log 2
  small_self : ∀ {A : Type u} [AddCommGroup A] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (Y : Law A), distance Y Y ≤ epsilon →
      ∃ H : AddSubgroup A, distance Y (subgroupLaw H) ≤ 12 * distance Y Y

theorem small_Q (E : ExternalInputs.{u}) (S : Action G) (Y : Law G)
    (hq : Q S Y ≤ min (E.epsilon / 2) (Real.log 2 / 100)) :
    ∃ V : InvariantSubgroup S, distance Y (subgroupLaw V.val) ≤ 24 * Q S Y := by
  have hk : distance Y Y ≤ 2 * Q S Y := self_le_two_q S Y Y
  have h₁ := hq.trans (min_le_left _ _)
  have h₂ := hq.trans (min_le_right _ _)
  obtain ⟨H, hH⟩ := E.small_self Y (by linarith)
  have hbound : distance Y (subgroupLaw H) ≤ 24 * Q S Y := by linarith
  refine ⟨⟨H, ?_⟩, hbound⟩
  intro c x hx
  let K := H.map c.val.toAddMonoidHom
  have hc : Nat.card K = Nat.card H := AddSubgroup.card_map_of_injective c.val.injective
  have hu : push c.val (subgroupLaw H) = subgroupLaw K := push_subgroupLaw _ _
  have hd := distance_triangle (subgroupLaw H) Y (subgroupLaw K)
  have hy := distance_triangle Y (push c.val Y) (subgroupLaw K)
  rw [distance_symm (subgroupLaw H) Y] at hd
  rw [← hu, distance_push, hu] at hy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : H = K := equal_size_subgroup_rigidity hc.symm (by linarith [orbit_distance_le S c Y])
  exact heq.symm ▸ (show c.val x ∈ K from ⟨x, hx, rfl⟩)

theorem zero_Q (E : ExternalInputs.{u}) (S : Action G) (Y : Law G) (hq : Q S Y = 0) :
    ∃ V : InvariantSubgroup S, distance Y (subgroupLaw V.val) = 0 := by
  obtain ⟨V, hV⟩ := small_Q E S Y (by
    rw [hq]
    exact le_min (by linarith [E.epsilon_pos]) (by positivity))
  exact ⟨V, le_antisymm (by simpa [hq] using hV) (distance_nonneg _ _)⟩

end OrbitGap
