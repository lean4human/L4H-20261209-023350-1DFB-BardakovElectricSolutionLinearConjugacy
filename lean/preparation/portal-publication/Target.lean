import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Cofinite

/-- The common denominator in the electric solution of Example 5.1. -/
def BardakovElectric.D (x y z : ℝ) : ℝ := x + z + x * y * z

def BardakovElectric.numerator (x y z : ℝ) : Fin 3 → ℝ :=
  ![x * y, BardakovElectric.D x y z, y * z]

def BardakovElectric.denominator (x y z : ℝ) : Fin 3 → ℝ :=
  ![BardakovElectric.D x y z, 1, BardakovElectric.D x y z]

/-- Apply the matrix to the three indicated slots and leave the other slots fixed. -/
def BardakovElectric.onSlots (L : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k : Fin 6) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let w := L.mulVec ![v i, v j, v k]
  Function.update (Function.update (Function.update v i (w 0)) j (w 1)) k (w 2)

/-- The tetrahedron equation, with slot indices starting at zero. -/
def BardakovElectric.IsSolution (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let S := BardakovElectric.onSlots L
  S 0 1 2 ∘ S 0 3 4 ∘ S 1 3 5 ∘ S 2 4 5 =
    S 2 4 5 ∘ S 1 3 5 ∘ S 0 3 4 ∘ S 0 1 2

/-- A real rational function written as a reduced fraction. -/
structure BardakovElectric.RationalCoordinate where
  num : Polynomial ℝ
  denom : Polynomial ℝ
  denom_ne_zero : denom ≠ 0
  reduced : IsCoprime num denom

noncomputable def BardakovElectric.RationalCoordinate.value (f : BardakovElectric.RationalCoordinate)
    (x : ℝ) : ℝ :=
  f.num.eval x / f.denom.eval x

/-- A univariate rational identity can be tested away from finitely many real points. -/
def BardakovElectric.InverseAfter (f g : BardakovElectric.RationalCoordinate) : Prop :=
  ∀ᶠ x : ℝ in Filter.cofinite,
    f.denom.eval x ≠ 0 ∧ g.denom.eval (f.value x) ≠ 0 ∧ g.value (f.value x) = x

/-- The three coordinates of f^3 ∘ R_E = L ∘ f^3, after clearing the
denominators of f. Each electric coordinate is taken on its own domain. -/
def BardakovElectric.Intertwines (f : BardakovElectric.RationalCoordinate)
    (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (x y z : ℝ) (i : Fin 3), BardakovElectric.denominator x y z i ≠ 0 →
    let p := f.num.eval
    let q := f.denom.eval
    let s := BardakovElectric.numerator x y z i / BardakovElectric.denominator x y z i
    p s * (q x * q y * q z) =
      q s * (L i 0 * p x * q y * q z + L i 1 * q x * p y * q z +
        L i 2 * q x * q y * p z)

/-- Bardakov et al., arXiv:2206.08906v1, Question 4.20. -/
def wishpool_target_prop : Prop :=
  ∃ (f g : BardakovElectric.RationalCoordinate) (L : Matrix (Fin 3) (Fin 3) ℝ),
    BardakovElectric.InverseAfter f g ∧ BardakovElectric.InverseAfter g f ∧
      BardakovElectric.IsSolution L ∧
      BardakovElectric.Intertwines f L
