module

public import OrbitGap.Basic
public import Mathlib.GroupTheory.Exponent

@[expose] public section
noncomputable section

namespace OrbitGap
open Real

variable {G : Type*} [AddCommGroup G] [Finite G]

def phase (χ : Dual G) (x : G) := (χ x).arg

theorem exp_phase (χ : Dual G) (x : G) :
    (Circle.exp (phase χ x) : ℂ) = χ x := by
  simpa [phase, Circle.coe_exp, χ.norm_apply] using Complex.norm_mul_exp_arg_mul_I (χ x)

theorem chord_eq (χ : Dual G) (x : G) :
    chord χ x = 2 * sin (|phase χ x| / 2) := by
  have hp := Complex.abs_arg_le_pi (χ x)
  have h : |phase χ x / 2| ≤ π := by
    rw [abs_div, abs_two]; dsimp [phase]; linarith [pi_pos]
  rw [chord, norm_sub_rev, ← exp_phase χ x, Circle.coe_exp, mul_comm,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    abs_sin_eq_sin_abs_of_abs_le_pi h, abs_div, abs_two]

private theorem unwrap {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (hxy : |x - y| < 2 * π) : x = y := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  have he : x - y = (k : ℝ) * (2 * π) := by linarith
  rw [he, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
  have hk₁ : |(k : ℝ)| < 1 := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp (by simpa using hxy)
  have hk₂ : |k| < 1 := by exact_mod_cast hk₁
  have : k = 0 := by rcases abs_lt.mp hk₂ with ⟨_, _⟩; omega
  simpa [this] using hk

private theorem chord_lower {χ : Dual G} {x : G} {u : ℝ} (hu : 0 ≤ u)
    (h : 2 * u ≤ |phase χ x|) : 2 * sin u ≤ chord χ x := by
  rw [chord_eq]
  have hp := Complex.abs_arg_le_pi (χ x)
  exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos]) (by dsimp [phase]; linarith) (by linarith)) (by norm_num)

variable [Nontrivial G]

/-- Applies to the generated cyclic action and to any larger automorphism group. -/
theorem multiplier_delta (S : Action G) {a : ℕ} (ha : 2 ≤ a)
    (g : S) (hg : ∀ x, g.val x = a • x) :
    2 * sin (π / (a + 1)) ≤ delta S := by
  obtain ⟨p, hp⟩ := minimum_attained fun p : Pair G => orbitMax S p.val.1 p.val.2
  change _ ≤ minimum _
  rw [hp]
  let χ := p.val.1
  let x := p.val.2
  let θ (c : S) := phase χ (c.val x)
  obtain ⟨c, hc⟩ := maximum_attained fun b : S => |θ b|
  have hm (b : S) : |θ b| ≤ |θ c| := hc ▸ le_maximum (fun b : S => |θ b|) b
  have hn : θ (0 : S) ≠ 0 := by
    intro h
    have hz : phase χ x = 0 := h
    exact p.property (by simpa [hz] using (exp_phase χ x).symm)
  have ht : 0 < |θ c| := (abs_pos.mpr hn).trans_le (hm 0)
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  apply le_trans _ (le_maximum (fun b : S => chord χ (b.val x)) c)
  apply chord_lower (by positivity)
  change 2 * (π / (a + 1)) ≤ |θ c|
  by_contra! h
  have hb : |θ c| * ((a : ℝ) + 1) < 2 * π := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < a + 1)).mp
    linarith [mul_div_assoc (2 : ℝ) π (a + 1)]
  have he : Circle.exp ((a : ℝ) * θ c) = Circle.exp (θ (g + c)) := by
    apply Subtype.ext
    rw [Circle.exp_natCast_mul, Circle.coe_pow]
    change (Circle.exp (phase χ (c.val x)) : ℂ) ^ a =
      (Circle.exp (phase χ (g.val (c.val x))) : ℂ)
    rw [exp_phase, exp_phase, hg, AddChar.map_nsmul_eq_pow]
  have hs : |(a : ℝ) * θ c - θ (g + c)| < 2 * π := calc
    _ ≤ |(a : ℝ) * θ c| + |θ (g + c)| := abs_sub _ _
    _ ≤ (a : ℝ) * |θ c| + |θ c| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
      exact add_le_add_right (hm _) _
    _ < _ := by linarith
  have h' := congrArg abs (unwrap he hs)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)] at h'
  nlinarith [hm (g + c), mul_pos (by linarith : 0 < (a : ℝ) - 1) ht]

def multiplier (a : ℕ) (h : (Nat.card G).Coprime a) : AddAut G :=
  AddEquiv.ofBijective (nsmulAddMonoidHom (α := G) a) h.nsmul_right_bijective

def cyclicMultiplier (a : ℕ) (h : (Nat.card G).Coprime a) : Action G :=
  AddSubgroup.zmultiples (multiplier a h)

theorem cyclic_multiplier_delta {a : ℕ} (ha : 2 ≤ a) (h : (Nat.card G).Coprime a) :
    2 * sin (π / (a + 1)) ≤ delta (cyclicMultiplier a h) :=
  multiplier_delta _ ha ⟨_, AddSubgroup.mem_zmultiples _⟩ fun _ => rfl

theorem multiplier_collapse {a : ℕ} (ha : 2 ≤ a) (h : (Nat.card G).Coprime a)
    {Γ : Set (Dual G)} (hΓ : Stable (cyclicMultiplier a h) Γ) {ρ : ℝ}
    (h₀ : 0 ≤ ρ) (hρ : ρ < 2 * sin (π / (a + 1))) : bohr Γ ρ = (perp Γ : Set G) :=
  bohr_eq_perp hΓ h₀ (hρ.trans_le (cyclic_multiplier_delta ha h))

theorem doubling_delta (h : Odd (Nat.card G)) :
    √3 ≤ delta (cyclicMultiplier 2 h.coprime_two_right) := by
  convert cyclic_multiplier_delta (G := G) (by decide : 2 ≤ 2) h.coprime_two_right using 1
  norm_num [Real.sin_pi_div_three]
  ring

theorem doubling_eta (h : Odd (Nat.card G)) : eta (cyclicMultiplier 2 h.coprime_two_right) = 1 :=
  min_eq_left ((by norm_num : (1 : ℝ) ≤ √3).trans (doubling_delta h))

theorem tripling_delta (h : (Nat.card G).Coprime 3) :
    √2 ≤ delta (cyclicMultiplier 3 h) := by
  convert cyclic_multiplier_delta (G := G) (by decide : 2 ≤ 3) h using 1
  norm_num [Real.sin_pi_div_four]
  ring

theorem tripling_eta (h : (Nat.card G).Coprime 3) : eta (cyclicMultiplier 3 h) = 1 :=
  min_eq_left ((by norm_num : (1 : ℝ) ≤ √2).trans (tripling_delta h))

omit [AddCommGroup G] [Finite G] [Nontrivial G] in
theorem twoGroup_coprime_three {n : ℕ} (h : Nat.card G = 2 ^ n) : (Nat.card G).Coprime 3 := by
  rw [h]; exact Nat.Coprime.pow_left _ (by decide)

theorem identity_delta (m : ℕ) (hm : 1 < m) (hexp : ∀ x : G, m • x = 0) :
    2 * sin (π / m) ≤ delta (⊥ : Action G) := by
  obtain ⟨p, hp⟩ := minimum_attained fun p : Pair G => orbitMax (⊥ : Action G) p.val.1 p.val.2
  change _ ≤ minimum _
  rw [hp]
  let χ := p.val.1
  let x := p.val.2
  apply le_trans _ (le_maximum (fun c : (⊥ : Action G) => chord χ (c.val x)) 0)
  change _ ≤ chord χ x
  apply chord_lower (by positivity)
  by_contra! h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he : Circle.exp ((m : ℝ) * phase χ x) = Circle.exp 0 := by
    apply Subtype.ext
    rw [Circle.exp_natCast_mul, Circle.coe_pow, exp_phase, ← AddChar.map_nsmul_eq_pow, hexp]
    simp
  have hs : |(m : ℝ) * phase χ x - 0| < 2 * π := by
    rw [sub_zero, abs_mul, abs_of_pos hm', mul_comm]
    apply (lt_div_iff₀ hm').mp
    rwa [mul_div_assoc]
  have hz := (mul_eq_zero.mp (unwrap he hs)).resolve_left hm'.ne'
  exact p.property (by simpa [hz] using (exp_phase χ x).symm)

/-- Bounded real lifts cannot expand by a fixed factor along a finite orbit. -/
private theorem no_expanding_lift {ι : Type*} [Finite ι] [Nonempty ι] (t : ι → ℝ) (g : ι → ι)
    {r : ℝ} (hr : 1 < r) (ht : ∀ i, t (g i) = r*t i) : ∀ i, t i = 0 := by
  obtain ⟨c, hc⟩ := maximum_attained fun i => |t i|
  have h (i) : |t i| ≤ |t c| := hc ▸ le_maximum (fun j => |t j|) i
  have hgc := h (g c)
  rw [ht, abs_mul, abs_of_pos (by linarith : 0 < r)] at hgc
  have hz : |t c| = 0 := by
    by_contra! hn
    nlinarith [mul_pos (by linarith : 0 < r-1) (lt_of_le_of_ne (abs_nonneg _) hn.symm)]
  intro i
  exact abs_eq_zero.mp (le_antisymm ((h i).trans_eq hz) (abs_nonneg _))

/-- A scalar equal to 2 and 3 on complementary CRT factors has a cyclic absolute gap.
The recurrence has characteristic polynomial (X-2)(X-3). -/
theorem quadratic_multiplier_delta (g : AddAut G)
    (hpoly : ∀ x, g (g x) + 6 • x = 5 • g x) :
    2*sin (π/12) ≤ delta (AddSubgroup.zmultiples g) := by
  let S := AddSubgroup.zmultiples g
  let a : S := ⟨g, AddSubgroup.mem_zmultiples g⟩
  obtain ⟨p,hp⟩ := minimum_attained fun p : Pair G => orbitMax S p.val.1 p.val.2
  change _ ≤ minimum _
  rw [hp]
  let χ := p.val.1
  let z := p.val.2
  let t (c : S) := phase χ (c.val z)
  obtain ⟨c,hc⟩ := maximum_attained fun c : S => |t c|
  apply le_trans _ (le_maximum (fun b : S => chord χ (b.val z)) c)
  apply chord_lower (by positivity)
  by_contra! h
  have hsmall (b : S) : |t b| < π/6 := by
    have hb := le_maximum (fun j : S => |t j|) b
    rw [hc] at hb
    change |t c| < 2*(π/12) at h
    linarith
  have heq (b : S) : t (a+(a+b)) + 6*t b = 5*t (a+b) := by
    apply unwrap
    · apply Subtype.ext
      rw [Circle.exp_add]
      change (Circle.exp (t (a+(a+b))) : ℂ) * (Circle.exp ((6:ℕ)*t b) : ℂ) = (Circle.exp ((5:ℕ)*t (a+b)) : ℂ)
      rw [Circle.exp_natCast_mul, Circle.exp_natCast_mul, Circle.coe_pow, Circle.coe_pow]
      dsimp only [t]
      rw [exp_phase, exp_phase, exp_phase, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
        ← AddChar.map_add_eq_mul]
      exact congrArg χ (hpoly (b.val z))
    · have h₁ := abs_lt.mp (hsmall (a+(a+b)))
      have h₂ := abs_lt.mp (hsmall b)
      have h₃ := abs_lt.mp (hsmall (a+b))
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h₃ := no_expanding_lift (fun b => t (a+b)-2*t b) (a+·) (by norm_num : (1:ℝ)<3)
    (fun b => by linarith [heq b])
  have h₂ := no_expanding_lift t (a+·) (by norm_num : (1:ℝ)<2) (fun b => sub_eq_zero.mp (h₃ b))
  have hz : phase χ z = 0 := h₂ 0
  exact p.property (by simpa [hz] using (exp_phase χ z).symm)

end OrbitGap
