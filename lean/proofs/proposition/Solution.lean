import Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open BardakovElectric

private theorem eventually_regular (f : RationalCoordinate) :
    ∀ᶠ x : ℝ in Filter.cofinite, f.denom.eval x ≠ 0 :=
  Polynomial.eventually_cofinite_not_isRoot f.denom_ne_zero

private theorem eventually_different (f g : RationalCoordinate)
    (h : InverseAfter f g) (c : ℝ) :
    ∀ᶠ x : ℝ in Filter.cofinite, f.value x ≠ c := by
  have hne : ∀ᶠ x : ℝ in Filter.cofinite, x ≠ g.value c :=
    (Set.finite_singleton (g.value c)).compl_mem_cofinite
  filter_upwards [h, hne] with x hx hxc
  intro heq
  exact hxc (hx.2.2.symm.trans (congrArg g.value heq))

private theorem eventually_preimage {P : ℝ → Prop} {u : ℝ → ℝ}
    (hu : Function.Injective u) (h : ∀ᶠ x in Filter.cofinite, P x) :
    ∀ᶠ x in Filter.cofinite, P (u x) := by
  rw [Filter.eventually_cofinite] at h ⊢
  exact h.preimage hu.injOn

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨f, g, L, hInv, _, _, hConj⟩
  let : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have middle (x y z : ℝ) := hConj x y z (1 : Fin 3) (by
    simp [BardakovElectric.denominator])
  simp only [BardakovElectric.numerator, BardakovElectric.denominator, Matrix.cons_val_one,
    Matrix.cons_val_zero, div_one] at middle
  have q0 : f.denom.eval 0 ≠ 0 := by
    intro hq
    have hp : f.num.eval 0 ≠ 0 := by
      intro hp
      obtain ⟨a, b, hab⟩ := f.reduced
      have evaluated := congrArg (fun p : Polynomial ℝ => p.eval 0) hab
      simp [hp, hq] at evaluated
    have inverseInjective : Function.Injective (fun t : ℝ => -2 / t) := by
      intro a b hab
      simp only [div_eq_mul_inv] at hab
      exact inv_injective (mul_left_cancel₀ (by norm_num) hab)
    have hnz : ∀ᶠ t : ℝ in Filter.cofinite, t ≠ 0 :=
      (Set.finite_singleton (0 : ℝ)).compl_mem_cofinite
    obtain ⟨t, ht, hyt, ht0⟩ :=
      ((eventually_regular f).and
        ((eventually_preimage inverseInjective (eventually_regular f)).and hnz)).exists
    have hD : BardakovElectric.D t (-2 / t) t = 0 := by
      unfold BardakovElectric.D
      field_simp
      ring
    have heq := middle t (-2 / t) t
    rw [hD, hq, zero_mul] at heq
    exact (mul_ne_zero hp (mul_ne_zero (mul_ne_zero ht hyt) ht)) heq
  have regularEquation (x y z : ℝ) (hx : f.denom.eval x ≠ 0)
      (hy : f.denom.eval y ≠ 0) (hz : f.denom.eval z ≠ 0)
      (hD : f.denom.eval (BardakovElectric.D x y z) ≠ 0) :
      f.value (BardakovElectric.D x y z) =
        L 1 0 * f.value x + L 1 1 * f.value y + L 1 2 * f.value z := by
    unfold RationalCoordinate.value
    field_simp
    linear_combination middle x y z
  obtain ⟨y, hy, hyne⟩ :=
    ((eventually_regular f).and (eventually_different f g hInv (f.value 0))).exists
  have e0 := regularEquation 0 0 0 q0 q0 q0 (by simpa [BardakovElectric.D] using q0)
  have ey := regularEquation 0 y 0 q0 hy q0 (by simpa [BardakovElectric.D] using q0)
  simp only [BardakovElectric.D, zero_add, mul_zero, zero_mul] at e0 ey
  have hcoeff : L 1 1 = 0 := by
    have hprod : L 1 1 * (f.value y - f.value 0) = 0 := by
      linear_combination e0 - ey
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hyne)
  have htNonzero : ∀ᶠ t : ℝ in Filter.cofinite, t ≠ 0 :=
    (Set.finite_singleton (0 : ℝ)).compl_mem_cofinite
  obtain ⟨t, ht, ht0⟩ := ((eventually_regular f).and htNonzero).exists
  have affineInjective : Function.Injective (fun v : ℝ => BardakovElectric.D t v t) := by
    intro a b hab
    have hprod : (t * t) * (a - b) = 0 := by
      unfold BardakovElectric.D at hab
      linear_combination hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ht0 ht0))
  obtain ⟨v, hv, hD, hne⟩ :=
    ((eventually_regular f).and (eventually_preimage affineInjective
      ((eventually_regular f).and
        (eventually_different f g hInv (L 1 0 * f.value t + L 1 2 * f.value t))))).exists
  exact hne (by simpa [hcoeff] using regularEquation t v t ht hv ht hD)
