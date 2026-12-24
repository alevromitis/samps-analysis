import AnalysisProofs.II.Definitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Tauto

/-! Multiple integrals, curves and surfaces. -/
namespace Course

/-- `f` is continuous on the rectangle `[a, b] × [c, d]`. -/
def CtsRect (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
    |u - x| < δ → |v - y| < δ → |f u v - f x y| < ε

/-- `f` is bounded on the rectangle `[a, b] × [c, d]`. -/
def Bdd2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : Prop := ∃ K : ℝ, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K

/-- The values of `f` on the rectangle `[x, x'] × [y, y']`. -/
def vals2 (f : ℝ → ℝ → ℝ) (x x' y y' : ℝ) : Set ℝ := {z | ∃ u ∈ Set.Icc x x', ∃ v ∈ Set.Icc y y', z = f u v}

/-- Lower Darboux sum of `f` for the grid of two partitions. -/
noncomputable def lowerSum2 {a b c d : ℝ} (f : ℝ → ℝ → ℝ) (P : Partition a b) (Q : Partition c d) : ℝ :=
  ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d, sInf (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y))

/-- Upper Darboux sum of `f` for the grid of two partitions. -/
noncomputable def upperSum2 {a b c d : ℝ} (f : ℝ → ℝ → ℝ) (P : Partition a b) (Q : Partition c d) : ℝ :=
  ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d, sSup (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y))

/-- Lower double integral. -/
noncomputable def lowerInt2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2

/-- Upper double integral. -/
noncomputable def upperInt2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := ⨅ p : Partition a b × Partition c d, upperSum2 f p.1 p.2

/-- `f` is (Darboux) integrable on `[a, b] × [c, d]`. -/
def Integrable2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : Prop := Bdd2 a b c d f ∧ lowerInt2 a b c d f = upperInt2 a b c d f

/-- The double integral of an integrable function. -/
noncomputable def integral2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := lowerInt2 a b c d f

/-- `f` is continuous on the box `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]`. -/
def CtsBox (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, ∀ ε > 0, ∃ δ > 0,
    ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃,
      |u - x| < δ → |v - y| < δ → |w - z| < δ → |f u v w - f x y z| < ε

/-- The values of `f` on the box `[x, x'] × [y, y'] × [z, z']`. -/
def vals3 (f : ℝ → ℝ → ℝ → ℝ) (x x' y y' z z' : ℝ) : Set ℝ :=
  {r | ∃ u ∈ Set.Icc x x', ∃ v ∈ Set.Icc y y', ∃ w ∈ Set.Icc z z', r = f u v w}

/-- Lower Darboux sum of `f` for the grid of three partitions. -/
noncomputable def lowerSum3 {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (f : ℝ → ℝ → ℝ → ℝ) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : ℝ :=
  ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
    sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z)) * ((P.next x - x) * (Q.next y - y) * (R.next z - z))

/-- Upper Darboux sum of `f` for the grid of three partitions. -/
noncomputable def upperSum3 {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (f : ℝ → ℝ → ℝ → ℝ) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : ℝ :=
  ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
    sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) * ((P.next x - x) * (Q.next y - y) * (R.next z - z))

/-- `I` is the triple integral of `f`: the only number between all lower and all upper sums. -/
def HasInt3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃), lowerSum3 f P Q R ≤ I ∧ I ≤ upperSum3 f P Q R) ∧
  ∀ ε > 0, ∃ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃), upperSum3 f P Q R - lowerSum3 f P Q R < ε

/-- A function of three real variables is continuous at `(a, b, c)`. -/
def Cts3 (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y z, |x - a| < δ → |y - b| < δ → |z - c| < δ → |g x y z - g a b c| < ε

/-- `f` has the continuous partial derivatives `fx`, `fy` at every point of `U`. -/
def C1On (U : Set (ℝ × ℝ)) (f fx fy : ℝ → ℝ → ℝ) : Prop := ∀ x y, (x, y) ∈ U →
  HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ Cts2 fx x y ∧ Cts2 fy x y

/-- `f` has the continuous partial derivatives `fx`, `fy`, `fz` at every point of `U`. -/
def C1On3 (U : Set (ℝ × ℝ × ℝ)) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ x y z, (x, y, z) ∈ U →
  HasDer Set.univ (fun s => f s y z) x (fx x y z) ∧ HasDer Set.univ (fun t => f x t z) y (fy x y z) ∧
  HasDer Set.univ (fun r => f x y r) z (fz x y z) ∧ Cts3 fx x y z ∧ Cts3 fy x y z ∧ Cts3 fz x y z

/-- `U` is an open subset of the plane. -/
def Open2 (U : Set (ℝ × ℝ)) : Prop := ∀ x y, (x, y) ∈ U → ∃ r > 0, ∀ u v, |u - x| < r → |v - y| < r → (u, v) ∈ U

/-- `U` is an open subset of space. -/
def Open3 (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y z, (x, y, z) ∈ U → ∃ r > 0, ∀ u v w, |u - x| < r → |v - y| < r → |w - z| < r → (u, v, w) ∈ U

/-- `t ↦ (X t, Y t)`, `t ∈ [α, β]`, is a curve in `U` with the continuous derivative `(X', Y')`. -/
def Curve2 (U : Set (ℝ × ℝ)) (α β : ℝ) (X Y X' Y' : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc α β, (X t, Y t) ∈ U ∧ HasDer (Set.Icc α β) X t (X' t) ∧ HasDer (Set.Icc α β) Y t (Y' t)) ∧
  ContOn (Set.Icc α β) X' ∧ ContOn (Set.Icc α β) Y'

/-- Line integral of the second kind: `∫ P dx + Q dy` along the curve. -/
noncomputable def lineInt (α β : ℝ) (P Q : ℝ → ℝ → ℝ) (X Y X' Y' : ℝ → ℝ) : ℝ :=
  integral α β (fun t => P (X t) (Y t) * X' t + Q (X t) (Y t) * Y' t)

/-- Line integral of the first kind: `∫ f ds` along the curve. -/
noncomputable def arcInt (α β : ℝ) (f : ℝ → ℝ → ℝ) (X Y X' Y' : ℝ → ℝ) : ℝ :=
  integral α β (fun t => f (X t) (Y t) * Real.sqrt (X' t ^ 2 + Y' t ^ 2))

/-- `f` on the region `φ x ≤ y ≤ ψ x`, and zero elsewhere. -/
noncomputable def onRegion (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  open Classical in if φ x ≤ y ∧ y ≤ ψ x then f x y else 0

/-- `f` on the set `D`, and zero elsewhere. -/
noncomputable def cut2 (D : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  open Classical in if (x, y) ∈ D then f x y else 0

/-- `f` on the set `D` in space, and zero elsewhere. -/
noncomputable def cut3 (D : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  open Classical in if (x, y, z) ∈ D then f x y z else 0

/-- Determinant with the rows `(a₁, a₂, a₃)`, `(b₁, b₂, b₃)`, `(c₁, c₂, c₃)`. -/
def det3 (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) : ℝ :=
  a₁ * (b₂ * c₃ - b₃ * c₂) + a₂ * (b₃ * c₁ - b₁ * c₃) + a₃ * (b₁ * c₂ - b₂ * c₁)

/-- `f` has the continuous first and second partial derivatives with the given names on `U`. -/
def C2On3 (U : Set (ℝ × ℝ × ℝ)) (f fx fy fz fxx fxy fxz fyx fyy fyz fzx fzy fzz : ℝ → ℝ → ℝ → ℝ) : Prop :=
  C1On3 U f fx fy fz ∧ C1On3 U fx fxx fxy fxz ∧ C1On3 U fy fyx fyy fyz ∧ C1On3 U fz fzx fzy fzz

/-- `t ↦ (X t, Y t, Z t)`, `t ∈ [α, β]`, is a curve in `U` with the continuous derivative `(X', Y', Z')`. -/
def Curve3 (U : Set (ℝ × ℝ × ℝ)) (α β : ℝ) (X Y Z X' Y' Z' : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc α β, (X t, Y t, Z t) ∈ U ∧ HasDer (Set.Icc α β) X t (X' t) ∧ HasDer (Set.Icc α β) Y t (Y' t) ∧
    HasDer (Set.Icc α β) Z t (Z' t)) ∧ ContOn (Set.Icc α β) X' ∧ ContOn (Set.Icc α β) Y' ∧ ContOn (Set.Icc α β) Z'

/-- Length of the normal vector `(Xu, Yu, Zu) × (Xv, Yv, Zv)`: the area element of a surface. -/
noncomputable def areaEl (Xu Xv Yu Yv Zu Zv : ℝ) : ℝ :=
  Real.sqrt ((Yu * Zv - Zu * Yv) ^ 2 + (Zu * Xv - Xu * Zv) ^ 2 + (Xu * Yv - Yu * Xv) ^ 2)

/-- Surface integral of the first kind of `f` over the surface `(X, Y, Z)` with parameters in `[a, b] × [c, d]`. -/
noncomputable def surfInt (a b c d : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) : ℝ :=
  integral2 a b c d (fun u v => f (X u v) (Y u v) (Z u v) * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v))

/-- Surface integral of the second kind: flux of `(A, B, C)` through the surface. -/
noncomputable def fluxInt (a b c d : ℝ) (A B C : ℝ → ℝ → ℝ → ℝ) (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) : ℝ :=
  integral2 a b c d (fun u v => det3 (A (X u v) (Y u v) (Z u v)) (B (X u v) (Y u v) (Z u v)) (C (X u v) (Y u v) (Z u v))
    (Xu u v) (Yu u v) (Zu u v) (Xv u v) (Yv u v) (Zv u v))

end Course
