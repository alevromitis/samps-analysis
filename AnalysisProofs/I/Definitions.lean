import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Peel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Bound

/-! Definitions of the course, written out with ε, δ and N instead of Mathlib's filters. -/
namespace Course

/-- `a n → l` -/
def Lim (a : ℕ → ℝ) (l : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - l| < ε

/-- `a n → +∞` -/
def LimTop (a : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M < a n

/-- `a n → -∞` -/
def LimBot (a : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, a n < M

/-- `x₀` is an accumulation point of `X`. -/
def IsAcc (X : Set ℝ) (x₀ : ℝ) : Prop := ∀ δ > 0, ∃ x ∈ X, x ≠ x₀ ∧ |x - x₀| < δ

/-- The sequence is bounded. -/
def BddSeq (a : ℕ → ℝ) : Prop := ∃ K : ℝ, ∀ n, |a n| ≤ K

/-- The sequence is Cauchy. -/
def Cauchy (a : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

/-- `f : X → ℝ` is continuous at `x₀`; values of `f` outside `X` play no role. -/
def ContAt (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → |f x - f x₀| < ε

/-- `f : X → ℝ` is continuous. -/
def ContOn (X : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ x₀ ∈ X, ContAt X f x₀

/-- `f : X → ℝ` is uniformly continuous. -/
def UnifContOn (X : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, |x - y| < δ → |f x - f y| < ε

/-- `f(x) → L` as `x → x₀` within `X \ {x₀}`. -/
def FunLim (X : Set ℝ) (f : ℝ → ℝ) (x₀ L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, x ≠ x₀ → |x - x₀| < δ → |f x - L| < ε

/-- `f : I → ℝ` has derivative `d` at `x₀`. -/
def HasDer (I : Set ℝ) (f : ℝ → ℝ) (x₀ d : ℝ) : Prop :=
  FunLim I (fun x => (f x - f x₀) / (x - x₀)) x₀ d

/-- An interval of the real line, possibly infinite. -/
def IsInterval (I : Set ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I

/-- A real number, `+∞` or `-∞`. -/
inductive Pt where
  | fin (r : ℝ)
  | top
  | bot

/-- The points near `p`: closer than `ε` to a real number, above `1/ε` for `+∞`, below `-1/ε` for `-∞`. -/
def Near : Pt → ℝ → Set ℝ
  | .fin r, ε => {x | |x - r| < ε}
  | .top, ε => {x | 1 / ε < x}
  | .bot, ε => {x | x < -(1 / ε)}

/-- `a n → L`, where `L` may be infinite. -/
def SeqLim (a : ℕ → ℝ) (L : Pt) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, a n ∈ Near L ε

/-- `p` is an accumulation point of `X`, possibly infinite. -/
def GenAcc (X : Set ℝ) (p : Pt) : Prop := ∀ δ > 0, ∃ x ∈ X, Pt.fin x ≠ p ∧ x ∈ Near p δ

/-- `f(x) → L` as `x → p` within `X`, where `p` and `L` may be infinite. -/
def GenLim (X : Set ℝ) (f : ℝ → ℝ) (p L : Pt) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, Pt.fin x ≠ p → x ∈ Near p δ → f x ∈ Near L ε

/-- `p` is an end of the open interval `I`. -/
def IsEnd (I : Set ℝ) (p : Pt) : Prop :=
  (∃ a b, a < b ∧ I = Set.Ioo a b ∧ (p = .fin a ∨ p = .fin b)) ∨
  (∃ b, I = Set.Iio b ∧ p = .bot) ∨ (∃ a, I = Set.Ioi a ∧ p = .top)

/-- A partition of `[a, b]`: finitely many points of `[a, b]`, among them `a` and `b`. -/
structure Partition (a b : ℝ) where
  points : Finset ℝ
  left_mem : a ∈ points
  right_mem : b ∈ points
  subset : ∀ x ∈ points, a ≤ x ∧ x ≤ b

/-- The point of the partition that follows `x`. -/
noncomputable def Partition.next {a b : ℝ} (P : Partition a b) (x : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ P.points ∧ x < y}

/-- The partition with one more point. -/
noncomputable def Partition.insert {a b : ℝ} (P : Partition a b) (y : ℝ) (hy : a ≤ y ∧ y ≤ b) : Partition a b where
  points := Insert.insert y P.points
  left_mem := Finset.mem_insert_of_mem P.left_mem
  right_mem := Finset.mem_insert_of_mem P.right_mem
  subset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hy
    · exact P.subset x h

/-- The common refinement of two partitions. -/
noncomputable def Partition.union {a b : ℝ} (P Q : Partition a b) : Partition a b where
  points := P.points ∪ Q.points
  left_mem := Finset.mem_union_left _ P.left_mem
  right_mem := Finset.mem_union_left _ P.right_mem
  subset := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact P.subset x h
    · exact Q.subset x h

/-- All steps of the partition are at most `δ`. -/
def Partition.MeshLe {a b : ℝ} (P : Partition a b) (δ : ℝ) : Prop := ∀ x ∈ P.points.erase b, P.next x - x ≤ δ

/-- The mesh of `P n` tends to zero. -/
def MeshToZero {a b : ℝ} (P : ℕ → Partition a b) : Prop := ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).MeshLe δ

/-- Lower Darboux sum. -/
noncomputable def lowerSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ x ∈ P.points.erase b, sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)

/-- Upper Darboux sum. -/
noncomputable def upperSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ x ∈ P.points.erase b, sSup (f '' Set.Icc x (P.next x)) * (P.next x - x)

/-- `f` is bounded on `[a, b]`. -/
def BddOn (a b : ℝ) (f : ℝ → ℝ) : Prop := ∃ K : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ K

/-- Lower and upper Darboux integral. -/
noncomputable def lowerInt (a b : ℝ) (f : ℝ → ℝ) : ℝ := ⨆ P : Partition a b, lowerSum f P
noncomputable def upperInt (a b : ℝ) (f : ℝ → ℝ) : ℝ := ⨅ P : Partition a b, upperSum f P

/-- `f` is (Darboux) integrable on `[a, b]`. -/
def Integrable (a b : ℝ) (f : ℝ → ℝ) : Prop := BddOn a b f ∧ lowerInt a b f = upperInt a b f

/-- The integral of an integrable function; it is `0` when `a = b`. -/
noncomputable def integral (a b : ℝ) (f : ℝ → ℝ) : ℝ := lowerInt a b f

/-- A choice of intermediate points: `t x` lies in the step that starts at `x`. -/
def IsChoice {a b : ℝ} (P : Partition a b) (t : ℝ → ℝ) : Prop := ∀ x ∈ P.points.erase b, x ≤ t x ∧ t x ≤ P.next x

/-- Riemann sum. -/
noncomputable def riemannSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) (t : ℝ → ℝ) : ℝ :=
  ∑ x ∈ P.points.erase b, f (t x) * (P.next x - x)

/-- `E` contains `1` and, with every `x`, also `x + 1`. -/
def IsInductive (E : Set ℝ) : Prop := (1 : ℝ) ∈ E ∧ ∀ x ∈ E, x + 1 ∈ E

/-- The natural numbers `1, 2, 3, …` as a subset of the real line: the intersection of all inductive sets. -/
def NatR : Set ℝ := {x | ∀ E : Set ℝ, IsInductive E → x ∈ E}

/-- The integers as a subset of the real line. -/
def IntR : Set ℝ := {x | x ∈ NatR ∨ x = 0 ∨ -x ∈ NatR}

/-- The rational numbers as a subset of the real line. -/
def RatR : Set ℝ := {x | ∃ m ∈ IntR, ∃ n ∈ NatR, x = m / n}

/-- The series `∑ a n` has the sum `s`: its partial sums tend to `s`. -/
def SumsTo (a : ℕ → ℝ) (s : ℝ) : Prop := Lim (fun n => ∑ k ∈ Finset.range n, a k) s

/-- The series `∑ a n` converges. -/
def Conv (a : ℕ → ℝ) : Prop := ∃ s, SumsTo a s

/-- The series `∑ a n` converges absolutely. -/
def AbsConv (a : ℕ → ℝ) : Prop := Conv (fun n => |a n|)

/-- `F n → f` uniformly on `S`. -/
def UnifLim (S : Set ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, |F n x - f x| < ε

/-- The improper integral of `f` over `[a, ∞)` converges to `l`. -/
def ImpInt (a : ℝ) (f : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ b, a ≤ b → Integrable a b f) ∧ ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ b, B ≤ b → |integral a b f - l| < ε

/-- The improper integral of `f` over `(a, b]`, singular at `a`, converges to `l`. -/
def ImpIntL (a b : ℝ) (f : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ c, a < c → c ≤ b → Integrable c b f) ∧ ∀ ε > 0, ∃ c₀, a < c₀ ∧ c₀ ≤ b ∧ ∀ c, a < c → c ≤ c₀ → |integral c b f - l| < ε

end Course
