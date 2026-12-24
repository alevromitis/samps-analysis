import AnalysisProofs.I.Definitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Bound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Tauto

/-! Several variables. -/
namespace Course

/-- Euclidean space `ℝⁿ`. `x i` is the i-th coordinate and `‖x‖` the Euclidean norm. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The i-th unit vector. -/
noncomputable def unit {n : ℕ} (i : Fin n) : Rn n := EuclideanSpace.single i 1

/-- The inner product `x · y`. -/
noncomputable def dot {n : ℕ} (x y : Rn n) : ℝ := ∑ i, x i * y i

/-- `x k → l` in `ℝⁿ`. -/
def SeqTo {n : ℕ} (x : ℕ → Rn n) (l : Rn n) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ‖x k - l‖ < ε

/-- `U` is open: with every point it contains a ball around that point. -/
def OpenR {n : ℕ} (U : Set (Rn n)) : Prop := ∀ x ∈ U, ∃ r > 0, ∀ y, ‖y - x‖ < r → y ∈ U

/-- `A` is closed: its complement is open. -/
def ClosedR {n : ℕ} (A : Set (Rn n)) : Prop := OpenR Aᶜ

/-- `S` is bounded. -/
def BddR {n : ℕ} (S : Set (Rn n)) : Prop := ∃ K : ℝ, ∀ x ∈ S, ‖x‖ ≤ K

/-- `x₀` is an accumulation point of `S`. -/
def AccR {n : ℕ} (S : Set (Rn n)) (x₀ : Rn n) : Prop := ∀ δ > 0, ∃ x ∈ S, x ≠ x₀ ∧ ‖x - x₀‖ < δ

/-- `S` contains the segment between any two of its points. -/
def ConvexR {n : ℕ} (S : Set (Rn n)) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ S

/-- `f(x) → L` as `x → x₀` within `S \ {x₀}`. -/
def LimAt {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (S : Set E) (f : E → F) (x₀ : E) (L : F) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, x ≠ x₀ → ‖x - x₀‖ < δ → ‖f x - L‖ < ε

/-- `f` is continuous at `x₀` as a function on `S`. -/
def CtsAt {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (S : Set E) (f : E → F) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ‖x - x₀‖ < δ → ‖f x - f x₀‖ < ε

/-- `f` is continuous on `S`. -/
def CtsOn {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (S : Set E) (f : E → F) : Prop :=
  ∀ x₀ ∈ S, CtsAt S f x₀

/-- `f` has the directional derivative `d` at `x` along `v`. -/
def HasDir {n : ℕ} (f : Rn n → ℝ) (x v : Rn n) (d : ℝ) : Prop := HasDer Set.univ (fun t => f (x + t • v)) 0 d

/-- `f` has the i-th partial derivative `d` at `x`. -/
def HasPart {n : ℕ} (f : Rn n → ℝ) (i : Fin n) (x : Rn n) (d : ℝ) : Prop := HasDir f x (unit i) d

/-- `f` is differentiable at `x` with gradient `g`: `f (x + h) = f x + g · h + o(‖h‖)`. -/
def HasGrad {n : ℕ} (f : Rn n → ℝ) (x g : Rn n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : Rn n, ‖h‖ < δ → |f (x + h) - f x - dot g h| ≤ ε * ‖h‖

/-- `f : ℝⁿ → ℝᵐ` is differentiable at `x`; row `i` of its Jacobian matrix is `J i`. -/
def HasJac {n m : ℕ} (f : Rn n → Rn m) (x : Rn n) (J : Fin m → Rn n) : Prop := ∀ i, HasGrad (fun y => f y i) x (J i)

/-- A function of two real variables is continuous at `(a, b)`. -/
def Cts2 (g : ℝ → ℝ → ℝ) (a b : ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - a| < δ → |y - b| < δ → |g x y - g a b| < ε

/-- A function of a point of `ℝⁿ` and a real number is continuous at `(a, b)`. -/
def CtsP {n : ℕ} (g : Rn n → ℝ → ℝ) (a : Rn n) (b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - a‖ < δ → |y - b| < δ → |g x y - g a b| < ε

end Course
