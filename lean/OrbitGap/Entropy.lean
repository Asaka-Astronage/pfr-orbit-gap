module

public import OrbitGap.Basic
public import PFR.SumDifference
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OrbitGap
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
abbrev Law (G : Type*) [MeasurableSpace G] := ProbabilityMeasure G

def shannon (Y : Law G) := H[id ; Y.toMeasure]
def distance (X Y : Law G) := d[id ; X.toMeasure # id ; Y.toMeasure]
def push (c : AddAut G) (Y : Law G) := Y.map c

def uniform (D : Set G) (h : D.Nonempty) : Law G :=
  ⟨uniformOn D, isProbabilityMeasure_uniformOn (Set.toFinite _) h⟩

def subgroupLaw (V : AddSubgroup G) := uniform (V : Set G) ⟨0, V.zero_mem⟩

theorem distance_nonneg (X Y : Law G) : 0 ≤ distance X Y := rdist_nonneg measurable_id measurable_id
theorem distance_symm (X Y : Law G) : distance X Y = distance Y X := rdist_symm
theorem distance_triangle (X Y Z : Law G) : distance X Z ≤ distance X Y + distance Y Z :=
  rdist_triangle measurable_id measurable_id measurable_id
theorem entropy_difference (X Y : Law G) : |shannon X - shannon Y| ≤ 2 * distance X Y :=
  diff_ent_le_rdist measurable_id measurable_id

theorem distance_push (c : AddAut G) (X Y : Law G) :
    distance (push c X) (push c Y) = distance X Y := by
  change d[id ; X.toMeasure.map c # id ; Y.toMeasure.map c] = _
  rw [← rdist_eq_rdist_id_map]
  exact rdist_of_inj (X := id) (Y := id) measurable_id measurable_id c.toAddMonoidHom c.injective

omit [Finite G] [MeasurableSingletonClass G] in
@[simp] theorem push_zero (X : Law G) : push 0 X = X :=
  Subtype.ext Measure.map_id

theorem push_add (g h : AddAut G) (X : Law G) : push (g + h) X = push g (push h X) := by
  apply Subtype.ext
  exact (Measure.map_map (.of_discrete : Measurable g) (.of_discrete : Measurable h)).symm

omit [AddCommGroup G] in
theorem uniform_entropy (D : Set G) (h : D.Nonempty) : shannon (uniform D h) = Real.log D.ncard := by
  let _ := isProbabilityMeasure_uniformOn (Set.toFinite D) h
  exact (isUniform_uniformOn (A := D)).entropy_eq' (Set.toFinite _) measurable_id

theorem subgroup_distance (Y : Law G) (V : AddSubgroup G) :
    distance Y (subgroupLaw V) = H[QuotientAddGroup.mk' V ; Y.toMeasure] +
      (Real.log (Nat.card V) - shannon Y) / 2 := by
  have hu : IsUniform (V : Set G) id (subgroupLaw V).toMeasure := isUniform_uniformOn
  have h := rdist_uniform_eq_proj (μ := Y.toMeasure) measurable_id measurable_id (Set.toFinite _) hu
  change distance Y (subgroupLaw V) = _ at h
  rw [hu.entropy_eq' (Set.toFinite _) measurable_id] at h
  simpa [shannon, ← Nat.card_coe_set_eq] using h

variable (S : Action G)

def q (X Y : Law G) := 𝔼 c : S, distance X (push c.val Y)
def Q (Y : Law G) := q S Y Y

theorem q_nonneg (X Y : Law G) : 0 ≤ q S X Y :=
  Finset.le_expect Finset.univ_nonempty fun _ _ => distance_nonneg _ _

theorem q_symm (X Y : Law G) : q S X Y = q S Y X := by
  apply Fintype.expect_equiv (Equiv.neg S)
  intro c
  change distance X (push c.val Y) = distance Y (push (-c.val) X)
  rw [distance_symm, ← distance_push (-c.val) (push c.val Y) X, ← push_add, neg_add_cancel, push_zero]

theorem q_push_right (c : S) (X Y : Law G) : q S X (push c.val Y) = q S X Y := by
  apply Fintype.expect_equiv (Equiv.addRight c)
  intro b
  exact congrArg (distance X) (push_add b.val c.val Y).symm

theorem q_push_left (c : S) (X Y : Law G) : q S (push c.val X) Y = q S X Y := by
  rw [q_symm, q_push_right, q_symm]

theorem distance_le_q_add (X Y Z : Law G) : distance X Y ≤ q S X Z + q S Y Z := by
  unfold q
  rw [← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro c _
  rw [distance_symm Y]
  exact distance_triangle _ _ _

theorem self_le_two_q (X Y : Law G) : distance X X ≤ 2 * q S X Y := by
  simpa [two_mul] using distance_le_q_add S X X Y

theorem orbit_distance_le (c : S) (Y : Law G) : distance Y (push c.val Y) ≤ 2 * Q S Y := by
  simpa [q_push_left, Q, two_mul] using distance_le_q_add S Y (push c.val Y) Y

instance finiteSubgroups : Finite (AddSubgroup G) := Finite.of_injective
  (fun V : AddSubgroup G => (V : Set G)) SetLike.coe_injective

abbrev InvariantSubgroup (S : Action G) := {V : AddSubgroup G // Invariant S V}

instance : Nonempty (InvariantSubgroup S) := ⟨⟨⊤, fun _ _ _ => trivial⟩⟩

def b (Y : Law G) := minimum fun V : AddSubgroup G => distance Y (subgroupLaw V)
def bS (Y : Law G) := minimum fun V : InvariantSubgroup S => distance Y (subgroupLaw V.val)

theorem b_le_bS (Y : Law G) : b Y ≤ bS S Y := by
  obtain ⟨V, hV⟩ := minimum_attained fun V : InvariantSubgroup S => distance Y (subgroupLaw V.val)
  exact (minimum_le _ V.val).trans hV.ge

theorem bS_attained (Y : Law G) : ∃ V : InvariantSubgroup S, bS S Y = distance Y (subgroupLaw V.val) :=
  minimum_attained _

end OrbitGap
