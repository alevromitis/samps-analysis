import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Sequences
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

/-! # Euclidean space -/

open Course
set_option linter.all false

/- II.4.1: Coordinates and the Euclidean norm -/
namespace P_tII_4_1
theorem tII_4_1 (n : ℕ) (x y : Rn n) (c : ℝ) : (∀ i, (x + y) i = x i + y i) ∧ (∀ i, (x - y) i = x i - y i) ∧ (∀ i, (c • x) i = c * x i) ∧ ‖x‖ = Real.sqrt (∑ i, x i ^ 2) ∧ ‖x‖ ^ 2 = dot x x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · intro i
    simp
  · rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  · have hnorm : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hsum : 0 ≤ ∑ i, x i ^ 2 :=
      Finset.sum_nonneg fun i hi => sq_nonneg (x i)
    rw [hnorm, Real.sq_sqrt hsum]
    simp [dot, pow_two]
end P_tII_4_1
alias tII_4_1 := P_tII_4_1.tII_4_1

/- II.4.0f: A common radius for finitely many conditions -/
namespace P_tII_4_0f
theorem tII_4_0f (n : ℕ) (P : Fin n → ℝ → Prop) (hP : ∀ i, ∃ δ > 0, P i δ) (hm : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') : ∃ δ > 0, ∀ i, P i δ := by
  induction n with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      -- Choose a positive radius for the condition at zero.
      obtain ⟨d0, hd0, hzero⟩ := hP 0
      -- Restrict the remaining conditions to the successor indices.
      have hPt : ∀ i : Fin n, ∃ δ > 0, P i.succ δ := by
        intro i
        exact hP i.succ
      -- The successor-indexed conditions retain downward closure.
      have hmt : ∀ i δ δ', 0 < δ' → δ' ≤ δ →
          (fun i : Fin n => fun δ => P i.succ δ) i δ →
          (fun i : Fin n => fun δ => P i.succ δ) i δ' := by
        intro i δ δ' hδ' hle hp
        exact hm i.succ δ δ' hδ' hle hp
      -- Obtain a common positive radius for those successor indices.
      obtain ⟨dt, hdt, htail⟩ := ih
        (fun i : Fin n => fun δ => P i.succ δ) hPt hmt
      -- The minimum of the two radii works for every index.
      refine ⟨min d0 dt, lt_min hd0 hdt, ?_⟩
      simp only [Fin.forall_fin_succ]
      constructor
      · exact hm 0 d0 (min d0 dt) (lt_min hd0 hdt) (min_le_left _ _) hzero
      · intro i
        exact hm i.succ dt (min d0 dt) (lt_min hd0 hdt) (min_le_right _ _) (htail i)
end P_tII_4_0f
alias tII_4_0f := P_tII_4_0f.tII_4_0f

/- II.4.1u: Unit vectors -/
namespace P_tII_4_1u
theorem tII_4_1u (n : ℕ) (x : Rn n) (i : Fin n) : (∀ j, (unit i : Rn n) j = if j = i then 1 else 0) ∧ ‖(unit i : Rn n)‖ = 1 ∧ dot x (unit i) = x i ∧ x = ∑ j, x j • unit j := by
  -- The coordinates of the unit vector are zero except at index i.
  have h1 : ∀ j, (unit i : Rn n) j = if j = i then 1 else 0 := by
    intro j
    simp [unit, PiLp.single_apply]
  -- The unit vector has norm one.
  have h2 : ‖(unit i : Rn n)‖ = 1 := by
    simp [unit]
  -- Taking the dot product with the unit vector selects coordinate i.
  have h3 : dot x (unit i) = x i := by
    simp [dot, h1]
  -- Each vector is the sum of its coordinates times the unit vectors.
  have h4 : x = ∑ j, x j • unit j := by
    ext k
    simp [unit, PiLp.single_apply, Pi.single_apply]
  exact ⟨h1, h2, h3, h4⟩
end P_tII_4_1u
alias tII_4_1u := P_tII_4_1u.tII_4_1u

/- II.4.1d: Rules for the inner product -/
namespace P_tII_4_1d
theorem tII_4_1d (n : ℕ) (x y z : Rn n) (c : ℝ) : dot x y = dot y x ∧ dot (x + y) z = dot x z + dot y z ∧ dot (c • x) y = c * dot x y ∧ dot x (y + z) = dot x y + dot x z ∧ dot x (c • y) = c * dot x y ∧ dot x (y - z) = dot x y - dot x z := by
  -- Take the componentwise rules for addition, subtraction and scalar multiplication.
  obtain ⟨haddXY, hsubXY, hsmulX, _, _⟩ := tII_4_1 n x y c
  obtain ⟨haddYZ, hsubYZ, hsmulY, _, _⟩ := tII_4_1 n y z c
  -- The inner product is symmetric, since each term commutes.
  have h1 : dot x y = dot y x := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- Addition in the first slot distributes over the sum of products.
  have h2 : dot (x + y) z = dot x z + dot y z := by
    unfold dot
    simp only [haddXY, add_mul, Finset.sum_add_distrib]
  -- A scalar in the first slot factors out of the sum.
  have h3 : dot (c • x) y = c * dot x y := by
    unfold dot
    simp only [hsmulX, mul_assoc, Finset.mul_sum]
  -- Addition in the second slot distributes over the sum of products.
  have h4 : dot x (y + z) = dot x y + dot x z := by
    unfold dot
    simp only [haddYZ, mul_add, Finset.sum_add_distrib]
  -- A scalar in the second slot factors out of the sum.
  have h5 : dot x (c • y) = c * dot x y := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsmulY]
    ring
  -- Subtraction in the second slot splits into a difference of sums.
  have h6 : dot x (y - z) = dot x y - dot x z := by
    unfold dot
    simp only [hsubYZ, mul_sub, Finset.sum_sub_distrib]
  -- Combine the six rules.
  exact ⟨h1, h2, h3, h4, h5, h6⟩
end P_tII_4_1d
alias tII_4_1d := P_tII_4_1d.tII_4_1d

/- II.4.2: Coordinates against the norm -/
namespace P_tII_4_2
theorem tII_4_2 (n : ℕ) (x : Rn n) : (∀ i, |x i| ≤ ‖x‖) ∧ ‖x‖ ≤ ∑ i, |x i| := by
  -- The norm is the square root of the sum of the squared coordinates.
  have hnorm : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) :=
    (tII_4_1 n x x 0).2.2.2.1
  -- The sum of squared coordinates is nonnegative.
  have hS : 0 ≤ ∑ i, x i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  -- The square of the square root returns the sum of squares.
  have hroot : (Real.sqrt (∑ i, x i ^ 2)) ^ 2 = ∑ i, x i ^ 2 :=
    Real.sq_sqrt hS
  -- The square root is nonnegative.
  have hrnn : 0 ≤ Real.sqrt (∑ i, x i ^ 2) :=
    Real.sqrt_nonneg _
  constructor
  · intro i
    -- One squared coordinate is at most the sum of all squared coordinates.
    have hcoord : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    -- So the absolute value of the coordinate is at most the square root of the sum.
    have habs : |x i| ≤ Real.sqrt (∑ j, x j ^ 2) :=
      Real.abs_le_sqrt hcoord
    rw [hnorm]
    exact habs
  · -- The sum of squares is at most the square of the sum of absolute values.
    have hsumSq : (∑ i, x i ^ 2) ≤ (∑ i, |x i|) ^ 2 := by
      have h : ∑ i, |x i| ^ 2 ≤ (∑ i, |x i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (x i))
      simpa only [sq_abs] using h
    -- The sum of absolute values is nonnegative.
    have hA : 0 ≤ ∑ i, |x i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
    -- Compare the nonnegative square root with the sum of absolute values through their squares.
    rw [hnorm]
    nlinarith [sq_nonneg (Real.sqrt (∑ i, x i ^ 2) - ∑ i, |x i|), hroot, hsumSq, hrnn, hA]
end P_tII_4_2
alias tII_4_2 := P_tII_4_2.tII_4_2

/- II.4.3: Cauchy–Schwarz inequality -/
namespace P_tII_4_3
theorem csl_comm (n : ℕ) (x y : Rn n) : dot x y = dot y x :=
  (tII_4_1d n x y 0 0).1

theorem csl_smul_left (n : ℕ) (c : ℝ) (x y : Rn n) : dot (c • x) y = c * dot x y :=
  (tII_4_1d n x y 0 c).2.2.1

theorem csl_smul_right (n : ℕ) (c : ℝ) (x y : Rn n) : dot x (c • y) = c * dot x y :=
  (tII_4_1d n x y 0 c).2.2.2.2.1

theorem csl_sub_right (n : ℕ) (x y z : Rn n) : dot x (y - z) = dot x y - dot x z :=
  (tII_4_1d n x y z 0).2.2.2.2.2

theorem csl_sub_left (n : ℕ) (x y z : Rn n) : dot (x - y) z = dot x z - dot y z := by
  rw [csl_comm n (x - y) z, csl_sub_right n z x y, csl_comm n z x, csl_comm n z y]

theorem tII_4_3 (n : ℕ) (x y : Rn n) : |dot x y| ≤ ‖x‖ * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy, dot]
  · -- A nonzero vector has positive norm, so dot y y is positive.
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hy2 : ‖y‖ ^ 2 = dot y y := (tII_4_1 n y x 0).2.2.2.2
    have hx2 : ‖x‖ ^ 2 = dot x x := (tII_4_1 n x y 0).2.2.2.2
    have hd : 0 < dot y y := by
      rw [← hy2]
      exact pow_pos hyn 2
    have hd' : dot y y ≠ 0 := ne_of_gt hd
    -- Choose the minimizing scalar t = dot x y / dot y y.
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = dot x y / dot y y := ⟨_, rfl⟩
    -- Show t * dot y y equals dot x y.
    have htd : t * dot y y = dot x y := by
      rw [ht]
      field_simp
    -- Expand the squared norm of the residual x - t • y.
    have hexp : dot (x - t • y) (x - t • y)
        = dot x x - 2 * t * dot x y + t ^ 2 * dot y y := by
      have h1 := csl_sub_left n x (t • y) (x - t • y)
      have h2 := csl_sub_right n x x (t • y)
      have h3 := csl_sub_right n (t • y) x (t • y)
      have h4 := csl_smul_right n t x y
      have h5 := csl_smul_left n t y x
      have h6 := csl_comm n y x
      have h7 := csl_smul_left n t y (t • y)
      have h8 := csl_smul_right n t y y
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      ring
    -- The residual has nonnegative squared norm, so the quadratic is nonnegative.
    have hpoly : 0 ≤ dot x x - 2 * t * dot x y + t ^ 2 * dot y y := by
      have hv2 : ‖x - t • y‖ ^ 2 = dot (x - t • y) (x - t • y) :=
        (tII_4_1 n (x - t • y) (x - t • y) 0).2.2.2.2
      rw [← hexp, ← hv2]
      positivity
    -- Multiply the quadratic by dot y y and use t * dot y y = dot x y.
    have e : dot y y * (dot x x - 2 * t * dot x y + t ^ 2 * dot y y)
        = dot x x * dot y y - dot x y ^ 2 := by
      linear_combination (t * dot y y - dot x y) * htd
    -- Hence the product-of-squares bound holds.
    have hnum : dot x y ^ 2 ≤ dot x x * dot y y := by
      have hm := mul_nonneg hd.le hpoly
      linarith [e, hm]
    -- Rewrite the bound in terms of the norms.
    have hsq : dot x y ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      rw [mul_pow, hx2, hy2]
      exact hnum
    have hM : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    have habs : |dot x y| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      rw [sq_abs]
      exact hsq
    -- Both sides are nonnegative, so the squared bound gives the result.
    nlinarith [abs_nonneg (dot x y), habs, hM]
end P_tII_4_3
alias tII_4_3 := P_tII_4_3.tII_4_3

/- II.4.4: Triangle inequality -/
namespace P_tII_4_4
theorem tII_4_4 (n : ℕ) (x y : Rn n) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  -- The inner product is symmetric.
  have hsym : dot x y = dot y x :=
    (tII_4_1d n x y (x + y) 0).1
  -- The inner product expands over addition in its first argument.
  have hleft : dot (x + y) (x + y) = dot x (x + y) + dot y (x + y) :=
    (tII_4_1d n x y (x + y) 0).2.1
  -- The inner product expands over addition for the first term.
  have hxright : dot x (x + y) = dot x x + dot x y :=
    (tII_4_1d n x x y 0).2.2.2.1
  -- The inner product expands over addition for the second term.
  have hyright : dot y (x + y) = dot y x + dot y y :=
    (tII_4_1d n y x y 0).2.2.2.1
  -- The inner product of the sum expands into its four terms.
  have hdotexpand : dot (x + y) (x + y) = dot x x + 2 * dot x y + dot y y := by
    rw [hleft, hxright, hyright, ← hsym]
    ring
  -- The squared norm of the sum equals its inner product with itself.
  have hzn : ‖x + y‖ ^ 2 = dot (x + y) (x + y) :=
    (tII_4_1 n (x + y) (x + y) 0).2.2.2.2
  -- The squared norm of x equals its inner product with itself.
  have hxx : ‖x‖ ^ 2 = dot x x :=
    (tII_4_1 n x x 0).2.2.2.2
  -- The squared norm of y equals its inner product with itself.
  have hyy : ‖y‖ ^ 2 = dot y y :=
    (tII_4_1 n y y 0).2.2.2.2
  -- Cauchy–Schwarz bounds the inner product of x and y.
  have hcauchy : |dot x y| ≤ ‖x‖ * ‖y‖ := tII_4_3 n x y
  -- The inner product is at most the product of the norms.
  have hcross : dot x y ≤ ‖x‖ * ‖y‖ :=
    le_trans (le_abs_self (dot x y)) hcauchy
  -- The square of the norm of the sum is bounded by the squared sum of norms.
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [hzn, hdotexpand]
    nlinarith [hxx, hyy, hcross]
  -- Both sides of the desired inequality are nonnegative.
  have hnonneg : 0 ≤ ‖x + y‖ := norm_nonneg (x + y)
  have hsum_nonneg : 0 ≤ ‖x‖ + ‖y‖ :=
    add_nonneg (norm_nonneg x) (norm_nonneg y)
  -- The bound on squares gives the triangle inequality.
  nlinarith
end P_tII_4_4
alias tII_4_4 := P_tII_4_4.tII_4_4

/- II.4.5: Sequences converge coordinate by coordinate -/
namespace P_tII_4_5
theorem tII_4_5 (n : ℕ) (x : ℕ → Rn n) (l : Rn n) : SeqTo x l ↔ ∀ i, Lim (fun k => x k i) (l i) := by
  constructor
  · intro hx i ε hε
    -- Convergence in norm gives a common bound for this coordinate.
    have hseq : ∃ N : ℕ, ∀ k ≥ N, ‖x k - l‖ < ε := hx ε hε
    rcases hseq with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    -- The coordinate difference is bounded by the norm.
    have hcoord : (x k - l) i = x k i - l i :=
      (tII_4_1 n (x k) l 1).2.1 i
    have hbound : |x k i - l i| ≤ ‖x k - l‖ := by
      rw [← hcoord]
      exact (tII_4_2 n (x k - l)).1 i
    -- The coordinate therefore converges with the same tolerance.
    exact lt_of_le_of_lt hbound (hN k hk)
  · intro h ε hε
    -- Choose a smaller tolerance so the sum of coordinate errors is small.
    let δ : ℝ := ε / (n + 1 : ℝ)
    -- This smaller tolerance is positive.
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    -- Each coordinate supplies an index for the smaller tolerance.
    have hlim (i : Fin n) :
        ∃ N : ℕ, ∀ k ≥ N, |x k i - l i| < δ := by
      exact h i δ hδ
    -- Collect all the coordinate indices into one index.
    choose N hN using hlim
    let M : ℕ := Finset.univ.sup N
    -- Every chosen index is at most their supremum.
    have hM (i : Fin n) : N i ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_univ i)
    -- The dimension factor times the smaller tolerance is below ε.
    have hncast : (n : ℝ) < (n + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_self n
    have hprod : (n : ℝ) * δ < ε := by
      calc
        (n : ℝ) * δ < (n + 1 : ℝ) * δ :=
          mul_lt_mul_of_pos_right hncast hδ
        _ = ε := by
          dsimp [δ]
          field_simp [ne_of_gt (show (0 : ℝ) < (n + 1 : ℝ) by positivity)]
    refine ⟨M, ?_⟩
    intro k hk
    -- Every coordinate error is below the smaller tolerance after M.
    have hterm (i : Fin n) : |(x k - l) i| < δ := by
      have hcoord : (x k - l) i = x k i - l i :=
        (tII_4_1 n (x k) l 1).2.1 i
      have hi := hN i k (le_trans (hM i) hk)
      rw [hcoord]
      exact hi
    -- Summing the coordinate bounds gives a bound by dimension times δ.
    have hsum : (∑ i : Fin n, |(x k - l) i|) ≤ (n : ℝ) * δ := by
      calc
        (∑ i : Fin n, |(x k - l) i|) ≤ ∑ _i : Fin n, δ :=
          Finset.sum_le_sum (fun i _ => le_of_lt (hterm i))
        _ = (Fintype.card (Fin n) : ℝ) * δ := by simp
        _ = (n : ℝ) * δ := by simp
    -- The norm is bounded by the sum of the coordinate errors.
    have hnorm : ‖x k - l‖ ≤ ∑ i : Fin n, |(x k - l) i| :=
      (tII_4_2 n (x k - l)).2
    -- These bounds give the required norm convergence.
    exact lt_of_le_of_lt (le_trans hnorm hsum) hprod
end P_tII_4_5
alias tII_4_5 := P_tII_4_5.tII_4_5

/- II.4.6: Cauchy sequences in ℝⁿ converge -/
namespace P_tII_4_6
theorem tII_4_6 (n : ℕ) (x : ℕ → Rn n) (h : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ‖x j - x k‖ < ε) : ∃ l, SeqTo x l := by
  -- Each coordinate sequence is Cauchy.
  have hc : ∀ i : Fin n, Cauchy (fun k => x k i) := by
    intro i ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro j hj k hk
    have hcoord := (tII_4_2 n (x j - x k)).1 i
    have heq := (tII_4_1 n (x j) (x k) 1).2.1 i
    rw [← heq]
    exact lt_of_le_of_lt hcoord (hN j hj k hk)
  -- Each coordinate Cauchy sequence has a real limit.
  have hl : ∀ i : Fin n, ∃ r, Lim (fun k => x k i) r := by
    intro i
    exact t2_12_4 (fun k => x k i) (hc i)
  -- Choose the coordinate limits.
  let q : Fin n → ℝ := fun i =>
    Classical.choose (t2_12_4 (fun k => x k i) (hc i))
  -- The chosen values are limits of their coordinate sequences.
  have hq : ∀ i : Fin n, Lim (fun k => x k i) (q i) := by
    intro i
    exact Classical.choose_spec (t2_12_4 (fun k => x k i) (hc i))
  -- Assemble the coordinate limits into a vector.
  let l : Rn n := WithLp.toLp 2 q
  -- The coordinates of the assembled vector are the chosen limits.
  have hcoord : ∀ i : Fin n, l i = q i := by
    intro i
    simp [l, q]
  -- Coordinatewise convergence gives convergence in Rn.
  refine ⟨l, (tII_4_5 n x l).2 ?_⟩
  intro i
  rw [hcoord i]
  exact hq i
end P_tII_4_6
alias tII_4_6 := P_tII_4_6.tII_4_6

/- II.4.7a: A subsequence for the first m coordinates -/
namespace P_tII_4_7a
theorem tII_4_7a (n : ℕ) (x : ℕ → Rn n) (K : ℝ) (hK : ∀ k, ‖x k‖ ≤ K) (m : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin n, (i : ℕ) < m → ∃ l, Lim (fun k => x (φ k) i) l := by
  induction m with
  | zero =>
      refine ⟨fun k => k, ?_, ?_⟩
      · intro a b hab
        exact hab
      · intro i hi
        omega
  | succ m ih =>
      by_cases hmn : m < n
      · obtain ⟨φ, hφ, hconv⟩ := ih
        -- The coordinate at index m is bounded along the existing subsequence.
        let a : ℕ → ℝ := fun j => x (φ j) ⟨m, hmn⟩
        have hb : BddSeq a := by
          refine ⟨K, ?_⟩
          intro j
          have hcoord := tII_4_2 n (x (φ j))
          exact le_trans (hcoord.1 ⟨m, hmn⟩) (hK (φ j))
        -- A further subsequence makes coordinate m converge.
        obtain ⟨k, hk, l, hl⟩ := t2_11_6 a hb
        change Lim (fun j => x (φ (k j)) ⟨m, hmn⟩) l at hl
        refine ⟨φ ∘ k, hφ.comp hk, ?_⟩
        intro i hi
        by_cases him : (i : ℕ) < m
        · obtain ⟨l', hl'⟩ := hconv i him
          exact ⟨l', t2_11_2 (fun r => x (φ r) i) l' k hk hl'⟩
        · have hieq : i = (⟨m, hmn⟩ : Fin n) := by
            apply Fin.ext
            change (i : ℕ) = m
            omega
          refine ⟨l, ?_⟩
          simpa [Function.comp, hieq] using hl
      · obtain ⟨φ, hφ, hconv⟩ := ih
        refine ⟨φ, hφ, ?_⟩
        intro i hi
        have him : (i : ℕ) < m := by omega
        exact hconv i him
end P_tII_4_7a
alias tII_4_7a := P_tII_4_7a.tII_4_7a

/- II.4.7: Bolzano–Weierstrass theorem in ℝⁿ -/
namespace P_tII_4_7
theorem tII_4_7 (n : ℕ) (x : ℕ → Rn n) (h : ∃ K : ℝ, ∀ k, ‖x k‖ ≤ K) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, SeqTo (fun k => x (φ k)) l := by
  -- Choose a bound for the sequence.
  obtain ⟨K, hK⟩ := h
  -- Find a subsequence whose coordinates all converge.
  obtain ⟨φ, hφ, hlim⟩ := tII_4_7a n x K hK n
  -- Record the limit of each coordinate.
  have hcoord : ∀ i : Fin n, Lim (fun k => x (φ k) i) (Classical.choose (hlim i i.is_lt)) := by
    intro i
    exact Classical.choose_spec (hlim i i.is_lt)
  -- Assemble the coordinate limits into a vector.
  let l : Rn n := WithLp.toLp 2 (fun i => Classical.choose (hlim i i.is_lt))
  -- Coordinate convergence gives convergence in the vector norm.
  refine ⟨φ, hφ, l, (tII_4_5 n (fun k => x (φ k)) l).2 ?_⟩
  intro i
  simpa [l] using hcoord i
end P_tII_4_7
alias tII_4_7 := P_tII_4_7.tII_4_7

/- II.4.8: Open sets -/
namespace P_tII_4_8
theorem tII_4_8 (n : ℕ) : OpenR (Set.univ : Set (Rn n)) ∧ OpenR (∅ : Set (Rn n)) ∧ (∀ C : Set (Set (Rn n)), (∀ U ∈ C, OpenR U) → OpenR (⋃₀ C)) ∧ (∀ U V : Set (Rn n), OpenR U → OpenR V → OpenR (U ∩ V)) ∧ ∀ (x : Rn n) (r : ℝ), OpenR {y | ‖y - x‖ < r} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The whole space is open: every point has a ball of radius 1 inside the space.
    intro x hx
    exact ⟨1, by norm_num, by
      intro y hy
      exact Set.mem_univ y⟩
  · -- The empty set is open: there are no points to check.
    intro x hx
    simp at hx
  · -- A union of open sets is open: a point in the union lies in some member U,
    -- and the ball around it inside U is also inside the union.
    intro C hC x hx
    obtain ⟨U, hUC, hxU⟩ := Set.mem_sUnion.mp hx
    obtain ⟨r, hr, hopen⟩ := hC U hUC x hxU
    refine ⟨r, hr, ?_⟩
    intro y hy
    exact Set.mem_sUnion.mpr ⟨U, hUC, hopen y hy⟩
  · -- A finite intersection of open sets is open: take the smaller of the two radii.
    intro U V hU hV x hx
    obtain ⟨hxU, hxV⟩ := hx
    obtain ⟨r, hr, hopenU⟩ := hU x hxU
    obtain ⟨s, hs, hopenV⟩ := hV x hxV
    refine ⟨min r s, lt_min_iff.mpr ⟨hr, hs⟩, ?_⟩
    intro y hy
    -- The distance from y to x is below both radii, since min r s is at most each.
    have hyr : ‖y - x‖ < r := lt_of_lt_of_le hy (min_le_left r s)
    have hys : ‖y - x‖ < s := lt_of_lt_of_le hy (min_le_right r s)
    exact ⟨hopenU y hyr, hopenV y hys⟩
  · -- An open ball is open: if p is within r of x, a small ball around p stays within r of x,
    -- by the triangle inequality.
    intro x r p hp
    change ‖p - x‖ < r at hp
    -- The leftover room r - ‖p - x‖ is positive.
    have hrad : 0 < r - ‖p - x‖ := by linarith
    refine ⟨r - ‖p - x‖, hrad, ?_⟩
    intro q hq
    -- Split q - x as (q - p) + (p - x).
    have hdecomp : q - x = (q - p) + (p - x) := by abel
    -- The triangle inequality bounds ‖q - x‖ by ‖q - p‖ + ‖p - x‖.
    have hbound : ‖q - x‖ ≤ ‖q - p‖ + ‖p - x‖ := by
      rw [hdecomp]
      exact tII_4_4 n (q - p) (p - x)
    change ‖q - x‖ < r
    linarith
end P_tII_4_8
alias tII_4_8 := P_tII_4_8.tII_4_8

/- II.4.9: Closed sets contain the limits of their sequences -/
namespace P_tII_4_9
theorem tII_4_9 (n : ℕ) (A : Set (Rn n)) : ClosedR A ↔ ∀ (x : ℕ → Rn n) (l : Rn n), (∀ k, x k ∈ A) → SeqTo x l → l ∈ A := by
  constructor
  · intro h x l hx hconv
    -- Closedness means the complement is open, so l ∉ A has a ball inside the complement.
    change OpenR Aᶜ at h
    by_contra hl
    obtain ⟨r, hr, hball⟩ := h l hl
    -- Convergence puts the tail of the sequence inside that ball.
    obtain ⟨N, hN⟩ := hconv r hr
    have hclose : ‖x N - l‖ < r := hN N le_rfl
    -- So x N lies in the complement, but x N ∈ A by assumption.
    have hcomp : x N ∈ Aᶜ := hball (x N) hclose
    exact hcomp (hx N)
  · intro h
    -- Show the complement is open: take any l outside A and find a ball around it avoiding A.
    change OpenR Aᶜ
    intro l hl
    by_contra hgood
    -- If no such ball exists, every radius 1/(k+1) contains a point of A near l.
    have hex : ∀ k : ℕ, ∃ y, ‖y - l‖ < 1 / ((k : ℝ) + 1) ∧ y ∈ A := by
      intro k
      by_contra hno
      apply hgood
      refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
      intro y hy
      by_contra hyA
      have hyA' : y ∈ A := by simpa using hyA
      exact hno ⟨y, hy, hyA'⟩
    -- Choose such points x k ∈ A with ‖x k - l‖ < 1/(k+1).
    choose x hxd hxA using hex
    -- The chosen points converge to l.
    have hconv : SeqTo x l := by
      intro ε hε
      -- Pick N larger than 1/ε; every k ≥ N then has 1/(k+1) < ε.
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hN hkN
      -- Turn 1/ε < k into 1 < k * ε.
      have h2 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      -- Then 1/(k+1) < ε.
      have h3 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [h2, hε]
      exact lt_trans (hxd k) h3
    -- Each x k is in A, so the sequence hypothesis forces l into A.
    have hlim : l ∈ A := h x l hxA hconv
    -- This contradicts l ∈ Aᶜ.
    have hlA : l ∉ A := by simpa using hl
    exact hlA hlim
end P_tII_4_9
alias tII_4_9 := P_tII_4_9.tII_4_9

/- II.4.10: Closed and bounded sets, and subsequences -/
namespace P_tII_4_10
-- Helper: a subsequence of a convergent sequence converges to the same limit.
lemma seqTo_subseq {n : ℕ} (x : ℕ → Rn n) (l : Rn n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (h : SeqTo x l) :
    SeqTo (fun k => x (φ k)) l := by
  -- A strictly increasing sequence of naturals satisfies k ≤ φ k.
  have hle : ∀ k, k ≤ φ k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hs : φ k < φ (k + 1) := hφ (Nat.lt_succ_self k)
        omega
  -- Tails of the subsequence lie in the tail of the original sequence.
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun k hk => ?_⟩
  exact hN (φ k) (le_trans hk (hle k))

-- Helper: the limit of a sequence is unique.
lemma seqTo_unique {n : ℕ} (x : ℕ → Rn n) (l l' : Rn n)
    (h : SeqTo x l) (h' : SeqTo x l') : l = l' := by
  by_contra hne
  -- The distance ‖l - l'‖ is positive, since l ≠ l'.
  have hdpos : 0 < ‖l - l'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ‖l - l'‖ / 3 := div_pos hdpos (by norm_num)
  obtain ⟨N, hN⟩ := h _ hε
  obtain ⟨N', hN'⟩ := h' _ hε
  -- Both estimates hold at a common index.
  have ha := hN (max N N') (le_max_left _ _)
  have hb := hN' (max N N') (le_max_right _ _)
  -- Triangle inequality: ‖l - l'‖ ≤ ‖l - x k‖ + ‖x k - l'‖.
  have hsum : (l - x (max N N')) + (x (max N N') - l') = l - l' := by
    abel
  have htri := tII_4_4 n (l - x (max N N')) (x (max N N') - l')
  rw [hsum] at htri
  have hrev : ‖l - x (max N N')‖ = ‖x (max N N') - l‖ := norm_sub_rev _ _
  linarith

theorem tII_4_10 (n : ℕ) (A : Set (Rn n)) : (ClosedR A ∧ BddR A) ↔ ∀ x : ℕ → Rn n, (∀ k, x k ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l ∈ A, SeqTo (fun k => x (φ k)) l := by
  constructor
  · -- Closed and bounded: a bounded sequence has a convergent subsequence, whose limit lies in A.
    rintro ⟨hclosed, ⟨K, hK⟩⟩ x hx
    obtain ⟨φ, hφ, l, hl⟩ :=
      tII_4_7 n x ⟨K, fun k => hK (x k) (hx k)⟩
    have hclosed' := (tII_4_9 n A).mp hclosed
    have hlA : l ∈ A := hclosed' (fun k => x (φ k)) l (fun k => hx (φ k)) hl
    exact ⟨φ, hφ, l, hlA, hl⟩
  · intro hp
    constructor
    · -- Closedness: a limit of points of A is in A, via the subsequence property.
      apply (tII_4_9 n A).mpr
      intro x l hx hconv
      obtain ⟨φ, hφ, l', hl'A, hsub⟩ := hp x hx
      have hsub' : SeqTo (fun k => x (φ k)) l :=
        seqTo_subseq x l φ hφ hconv
      have heq : l' = l :=
        seqTo_unique (fun k => x (φ k)) l' l hsub hsub'
      rw [heq] at hl'A
      exact hl'A
    · -- Boundedness, by contradiction: if A is unbounded, pick points of A with large norm.
      by_contra hnot
      have hex : ∀ k : ℕ, ∃ y ∈ A, (k : ℝ) < ‖y‖ := by
        intro k
        by_contra hn
        apply hnot
        refine ⟨(k : ℝ), fun y hy => ?_⟩
        by_contra hgt
        exact hn ⟨y, hy, not_le.mp hgt⟩
      choose x hxA hxn using hex
      -- The sequence x has no convergent subsequence, contradicting the hypothesis.
      obtain ⟨φ, hφ, l, hlA, hconv⟩ := hp x hxA
      -- Again k ≤ φ k for a strictly increasing φ.
      have hle : ∀ k, k ≤ φ k := by
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            have hs : φ k < φ (k + 1) := hφ (Nat.lt_succ_self k)
            omega
      -- Far out in the subsequence, its terms are within distance 1 of l.
      obtain ⟨N, hN⟩ := hconv 1 (by norm_num)
      have hN' : ∀ k ≥ N, ‖x (φ k) - l‖ < 1 := hN
      obtain ⟨m, hm⟩ := exists_nat_gt (‖l‖ + 1)
      have hkN : N ≤ max N m := le_max_left _ _
      have hkm : m ≤ max N m := le_max_right _ _
      -- The norm of x (φ k) is bounded above, using the triangle inequality.
      have ha := hN' (max N m) hkN
      have htri := tII_4_4 n (x (φ (max N m)) - l) l
      have hsum : x (φ (max N m)) - l + l = x (φ (max N m)) := sub_add_cancel _ _
      rw [hsum] at htri
      have hupper : ‖x (φ (max N m))‖ < 1 + ‖l‖ := by
        linarith
      -- The norm of x (φ k) is also bounded below by k, since k ≤ φ k.
      have hlower : ((max N m : ℕ) : ℝ) < ‖x (φ (max N m))‖ := by
        have hreal : ((max N m : ℕ) : ℝ) ≤ ((φ (max N m) : ℕ) : ℝ) := by
          exact_mod_cast hle (max N m)
        exact lt_of_le_of_lt hreal (hxn (φ (max N m)))
      have hmreal : (m : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast hkm
      -- Combining the bounds gives k < ‖x (φ k)‖ < 1 + ‖l‖ < m ≤ k, a contradiction.
      linarith
end P_tII_4_10
alias tII_4_10 := P_tII_4_10.tII_4_10

/- II.4.11: Nested closed bounded sets have a common point -/
namespace P_tII_4_11
theorem tII_4_11 (n : ℕ) (A : ℕ → Set (Rn n)) (hA : ∀ k, ClosedR (A k) ∧ (A k).Nonempty) (hb : BddR (A 0)) (hn : ∀ k, A (k + 1) ⊆ A k) : ∃ p, ∀ k, p ∈ A k := by
  -- Every set is nonempty, so we can choose one point from each set.
  have hne : ∀ k, ∃ y, y ∈ A k := fun k => (hA k).2
  choose x hx using hne
  -- Every later set is contained in each earlier set.
  have hsubset : ∀ i j, i ≤ j → A j ⊆ A i := by
    intro i j
    induction j generalizing i with
    | zero =>
        intro hij
        have hi : i = 0 := by omega
        subst hi
        exact Set.Subset.rfl
    | succ j ih =>
        intro hij
        by_cases h : i ≤ j
        · exact (hn j).trans (ih i h)
        · have hi : i = j + 1 := by omega
          subst hi
          exact Set.Subset.rfl
  -- All chosen points lie in the first set.
  have hx0 : ∀ k, x k ∈ A 0 := by
    intro k
    exact hsubset 0 k (Nat.zero_le k) (hx k)
  -- Extract a convergent subsequence from the closed bounded first set.
  rcases (tII_4_10 n (A 0)).mp ⟨(hA 0).1, hb⟩ x hx0 with
    ⟨φ, hφ, l, hl, hconv⟩
  -- A subsequence index is at least its position: j ≤ φ j.
  have hle : ∀ j, j ≤ φ j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        -- The subsequence is strictly increasing, so φ j < φ (j + 1).
        have hs : φ j < φ (j + 1) := hφ (show j < j + 1 by omega)
        show j + 1 ≤ φ (j + 1)
        omega
  -- The limit l lies in every set A m.
  refine ⟨l, ?_⟩
  intro m
  -- Shifted subsequence terms lie in A m, since their indices are at least m.
  have hmem : ∀ k, x (φ (k + m)) ∈ A m := by
    intro k
    have hidx : m ≤ φ (k + m) := by
      have hsum : m ≤ k + m := by omega
      exact hsum.trans (hle (k + m))
    exact hsubset m (φ (k + m)) hidx (hx (φ (k + m)))
  -- Shifting the subsequence preserves its convergence to l.
  have hconvShift : SeqTo (fun k => x (φ (k + m))) l := by
    intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    exact hN (k + m) (by omega)
  -- Closedness of A m puts the limit l in A m.
  exact (tII_4_9 n (A m)).mp (hA m).1
    (fun k => x (φ (k + m))) l hmem hconvShift
end P_tII_4_11
alias tII_4_11 := P_tII_4_11.tII_4_11

/- II.4.12a: Small balls lie in one set of an open cover -/
namespace P_tII_4_12a
theorem tII_4_12a (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A) (hb : BddR A) (ι : Type) (U : ι → Set (Rn n)) (hU : ∀ i, OpenR (U i)) (hc : ∀ x ∈ A, ∃ i, x ∈ U i) : ∃ δ > 0, ∀ x ∈ A, ∃ i, ∀ y, ‖y - x‖ < δ → y ∈ U i := by
  classical
  by_contra h
  -- Every positive radius has a point whose ball is not contained in any cover set.
  have hbad : ∀ δ > 0, ∃ x ∈ A, ∀ i, ∃ y, ‖y - x‖ < δ ∧ y ∉ U i := by
    intro δ hδ
    have hf : ¬ ∀ x ∈ A, ∃ i, ∀ y, ‖y - x‖ < δ → y ∈ U i := by
      intro hcover
      exact h ⟨δ, hδ, hcover⟩
    push_neg at hf
    exact hf
  -- Choose bad centers at radii tending to zero.
  have hseq : ∀ k : ℕ, ∃ x ∈ A, ∀ i, ∃ y,
      ‖y - x‖ < 1 / ((k : ℝ) + 1) ∧ y ∉ U i := by
    intro k
    apply hbad
    positivity
  let x : ℕ → Rn n := fun k => Classical.choose (hseq k)
  -- Each chosen center belongs to A.
  have hxmem : ∀ k, x k ∈ A := by
    intro k
    exact (Classical.choose_spec (hseq k)).1
  -- Each chosen center has a witness outside every cover set.
  have hxbad : ∀ k i, ∃ y, ‖y - x k‖ < 1 / ((k : ℝ) + 1) ∧ y ∉ U i := by
    intro k i
    exact (Classical.choose_spec (hseq k)).2 i
  -- Extract a convergent subsequence with its limit in A.
  obtain ⟨φ, hφ, l, hl, hlim⟩ :=
    (tII_4_10 n A).mp ⟨hA, hb⟩ x hxmem
  -- The limit belongs to one of the open sets of the cover.
  obtain ⟨i, hil⟩ := hc l hl
  obtain ⟨ρ, hρ, hball⟩ := hU i l hil
  -- A strictly increasing sequence of natural numbers is at least its index.
  have hindex : ∀ j, j ≤ φ j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hs : φ j < φ (j + 1) := hφ (Nat.lt_succ_self j)
        omega
  -- The subsequence is eventually within half the open-ball radius of its limit.
  obtain ⟨N, hN⟩ := hlim (ρ / 2) (by linarith)
  -- Choose a sufficiently large index so the bad-ball radius is also small.
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ρ)
  obtain ⟨k, hkN, hkM⟩ : ∃ k : ℕ, N ≤ k ∧ M ≤ k :=
    ⟨max N M, le_max_left _ _, le_max_right _ _⟩
  -- The index k is large enough that 2 / ρ < k.
  have hkreal : 2 / ρ < (k : ℝ) := by
    exact lt_of_lt_of_le hM (by exact_mod_cast hkM)
  -- The subsequence term at index k is close to the limit.
  have hlimk : ‖x (φ k) - l‖ < ρ / 2 := hN k hkN
  -- Since φ k ≥ k, the product (φ k) * ρ is large.
  have hcast : (k : ℝ) ≤ (φ k : ℝ) := by
    exact_mod_cast hindex k
  have hkprod : 2 < (k : ℝ) * ρ := (div_lt_iff₀ hρ).mp hkreal
  have hlow : (k : ℝ) * ρ ≤ (φ k : ℝ) * ρ :=
    mul_le_mul_of_nonneg_right hcast (le_of_lt hρ)
  have hprod : 2 < ρ * ((φ k : ℝ) + 1) := by
    nlinarith [hkprod, hlow]
  have hden : 0 < (φ k : ℝ) + 1 := by positivity
  -- So the bad-ball radius at index φ k is smaller than ρ / 2.
  have heps : 1 / ((φ k : ℝ) + 1) < ρ / 2 := by
    apply (div_lt_iff₀ hden).2
    nlinarith [hprod]
  -- Take a witness outside the selected cover set near this subsequence point.
  obtain ⟨y, hynear, hyout⟩ := hxbad (φ k) i
  -- Triangle inequality: the distance from y to the limit l.
  have hdist : ‖y - l‖ ≤ ‖y - x (φ k)‖ + ‖x (φ k) - l‖ := by
    calc
      ‖y - l‖ = ‖(y - x (φ k)) + (x (φ k) - l)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖y - x (φ k)‖ + ‖x (φ k) - l‖ := norm_add_le _ _
  -- So y lies in the ball of radius ρ about l, hence in U i.
  have hyball : ‖y - l‖ < ρ := by
    calc
      ‖y - l‖ ≤ ‖y - x (φ k)‖ + ‖x (φ k) - l‖ := hdist
      _ < ρ := by
        have hnear' : ‖y - x (φ k)‖ < ρ / 2 := by
          exact lt_trans hynear heps
        linarith
  -- This contradicts that y lies outside U i.
  exact hyout (hball y hyball)
end P_tII_4_12a
alias tII_4_12a := P_tII_4_12a.tII_4_12a

/- II.4.12b: Closed bounded sets are covered by finitely many small balls -/
namespace P_tII_4_12b
theorem tII_4_12b (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A) (hb : BddR A) (δ : ℝ) (hδ : 0 < δ) : ∃ t : Finset (Rn n), (∀ p ∈ t, p ∈ A) ∧ ∀ x ∈ A, ∃ p ∈ t, ‖x - p‖ < δ := by
  -- Suppose, for contradiction, that no finite set of points of A is a δ-net for A.
  by_contra h
  push_neg at h
  -- Every finite subset s of A misses some point y of A, which is at distance ≥ δ from all of s.
  have key : ∀ s : Finset (Rn n), (∀ p ∈ s, p ∈ A) →
      ∃ y, y ∈ A ∧ ∀ p ∈ s, δ ≤ ‖y - p‖ := by
    intro s hs
    obtain ⟨x, hxA, hx⟩ := h s hs
    exact ⟨x, hxA, hx⟩
  -- Build a sequence in A whose later terms are always at distance ≥ δ from earlier ones.
  obtain ⟨f, hfA, hfr⟩ := exists_seq_of_forall_finset_exists
    (fun y : Rn n => y ∈ A) (fun a b : Rn n => δ ≤ ‖b - a‖) key
  -- A closed bounded set is sequentially compact, so some subsequence converges to a limit l.
  obtain ⟨φ, hφ, l, hlA, hlim⟩ := (tII_4_10 n A).mp ⟨hA, hb⟩ f hfA
  have hlim2 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ‖f (φ k) - l‖ < ε := hlim
  -- Take ε = δ/3: far enough out, consecutive terms of the subsequence are within 2δ/3 of each other.
  obtain ⟨N, hN⟩ := hlim2 (δ / 3) (by linarith)
  -- Two consecutive late terms are closer than δ, by the triangle inequality through l.
  have hclose : ‖f (φ (N + 1)) - f (φ N)‖ < δ := by
    have h1 : ‖f (φ (N + 1)) - l‖ < δ / 3 := hN (N + 1) (by omega)
    have h2 : ‖f (φ N) - l‖ < δ / 3 := hN N (by omega)
    have e : f (φ (N + 1)) - f (φ N) = (f (φ (N + 1)) - l) - (f (φ N) - l) := by
      abel
    have htri : ‖f (φ (N + 1)) - f (φ N)‖ ≤
        ‖f (φ (N + 1)) - l‖ + ‖f (φ N) - l‖ := by
      rw [e]
      exact norm_sub_le _ _
    linarith
  -- The subsequence indices increase, so the sequence terms are at distance at least δ.
  have hlt : φ N < φ (N + 1) := hφ (by omega)
  have hfar : δ ≤ ‖f (φ (N + 1)) - f (φ N)‖ := hfr _ _ hlt
  linarith
end P_tII_4_12b
alias tII_4_12b := P_tII_4_12b.tII_4_12b

/- II.4.12: Heine–Borel theorem -/
namespace P_tII_4_12
theorem tII_4_12 (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A) (hb : BddR A) (ι : Type) (U : ι → Set (Rn n)) (hU : ∀ i, OpenR (U i)) (hc : ∀ x ∈ A, ∃ i, x ∈ U i) : ∃ s : Finset ι, ∀ x ∈ A, ∃ i ∈ s, x ∈ U i := by
  classical
  obtain ⟨δ, hδ, hδball⟩ := tII_4_12a n A hA hb ι U hU hc
  obtain ⟨t, htA, htnet⟩ := tII_4_12b n A hA hb δ hδ
  let f : {p : Rn n // p ∈ t} → ι :=
    fun p => Classical.choose (hδball p.1 (htA p.1 p.2))
  let s : Finset ι := t.attach.image f
  refine ⟨s, ?_⟩
  intro x hx
  obtain ⟨p, hpt, hxp⟩ := htnet x hx
  -- The chosen center belongs to A.
  have hpA : p ∈ A := htA p hpt
  -- The selected open set contains the ball around this center.
  have hi : ∀ y, ‖y - p‖ < δ → y ∈ U (f ⟨p, hpt⟩) := by
    dsimp [f]
    exact Classical.choose_spec (hδball p hpA)
  -- The point x lies in the selected open set.
  have hxin : x ∈ U (f ⟨p, hpt⟩) := hi x hxp
  -- The selected index belongs to the finite image.
  have his : f ⟨p, hpt⟩ ∈ s := by
    dsimp [s]
    apply Finset.mem_image.mpr
    exact ⟨⟨p, hpt⟩, Finset.mem_attach t ⟨p, hpt⟩, rfl⟩
  exact ⟨f ⟨p, hpt⟩, his, hxin⟩
end P_tII_4_12
alias tII_4_12 := P_tII_4_12.tII_4_12

/- II.4.13: Points and closed balls are closed sets -/
namespace P_tII_4_13
theorem tII_4_13 (n : ℕ) (x : Rn n) (r : ℝ) : ClosedR ({x} : Set (Rn n)) ∧ ClosedR {y | ‖y - x‖ ≤ r} ∧ BddR {y | ‖y - x‖ ≤ r} := by
  constructor
  · apply (tII_4_9 n ({x} : Set (Rn n))).2
    intro a l ha hseq
    -- Every term of the sequence is the point x.
    have hxa : ∀ k, a k = x := by
      intro k
      simpa using ha k
    -- The distance from x to the limit must be zero.
    have hdist : ‖x - l‖ = 0 := by
      by_contra hn
      -- A nonzero norm is positive.
      have hpos : 0 < ‖x - l‖ := by
        by_contra hnot
        have hzero : ‖x - l‖ = 0 :=
          le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
        exact hn hzero
      obtain ⟨N, hN⟩ := hseq ‖x - l‖ hpos
      have hlt := hN N le_rfl
      simpa [hxa N] using (lt_irrefl ‖x - l‖ (by simpa [hxa N] using hlt))
    -- A zero distance gives equality with x.
    have hxeq : x = l := sub_eq_zero.mp (norm_eq_zero.mp hdist)
    simpa [hxeq] using hxeq
  constructor
  · apply (tII_4_9 n {y | ‖y - x‖ ≤ r}).2
    intro a l ha hseq
    by_contra hnot
    change ¬ ‖l - x‖ ≤ r at hnot
    -- The limit lies at distance strictly greater than r.
    have hgt : r < ‖l - x‖ := lt_of_not_ge hnot
    -- The excess distance is positive.
    let ε : ℝ := ‖l - x‖ - r
    have heps : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨N, hN⟩ := hseq ε heps
    have hclose := hN N le_rfl
    -- The triangle inequality bounds the limit's distance by two distances.
    have htri : ‖l - x‖ ≤ ‖l - a N‖ + ‖a N - x‖ := by
      calc
        ‖l - x‖ = ‖(l - a N) + (a N - x)‖ := by
          congr 1
          abel
        _ ≤ ‖l - a N‖ + ‖a N - x‖ := tII_4_4 n _ _
    -- Reversing the first difference preserves its norm.
    have hrev : ‖l - a N‖ = ‖a N - l‖ := by
      rw [show l - a N = -(a N - l) by abel, norm_neg]
    -- The chosen sequence term belongs to the ball.
    have hball := ha N
    change ‖a N - x‖ ≤ r at hball
    -- Combining convergence and membership bounds the limit distance.
    have hsum : ‖l - x‖ ≤ ε + r := by
      calc
        ‖l - x‖ ≤ ‖l - a N‖ + ‖a N - x‖ := htri
        _ ≤ ε + r :=
          add_le_add (le_of_lt (by simpa [hrev] using hclose)) hball
    dsimp [ε] at hsum
    linarith
  · refine ⟨r + ‖x‖, ?_⟩
    intro y hy
    change ‖y - x‖ ≤ r at hy
    -- Adding x to y - x and applying the triangle inequality bounds ‖y‖.
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by
          congr 1
          abel
        _ ≤ ‖y - x‖ + ‖x‖ := tII_4_4 n _ _
    linarith
end P_tII_4_13
alias tII_4_13 := P_tII_4_13.tII_4_13

/- II.4.14: Closed sets contain their accumulation points -/
namespace P_tII_4_14
theorem tII_4_14 (n : ℕ) (A : Set (Rn n)) : ClosedR A ↔ ∀ x, AccR A x → x ∈ A := by
  constructor
  · -- If a point of the complement were an accumulation point, the complement's ball would miss A, a contradiction.
    intro h x hx
    by_contra hnot
    obtain ⟨r, hr, hball⟩ := h x hnot
    obtain ⟨y, hyA, hyn, hyd⟩ := hx r hr
    have hcomp : y ∈ Aᶜ := hball y hyd
    exact hcomp hyA
  · -- Assume every accumulation point lies in A. Take a sequence in A converging to l, and show l ∈ A.
    intro h
    apply (tII_4_9 n A).2
    intro s l hs hseq
    -- Suppose l ∉ A, then derive a contradiction.
    by_contra hl
    -- If l ∉ A, the terms of the sequence are never equal to l, so l is an accumulation point of A.
    have hacc : AccR A l := by
      intro δ hδ
      obtain ⟨N, hN⟩ := hseq δ hδ
      refine ⟨s N, hs N, ?_, hN N le_rfl⟩
      intro heq
      apply hl
      rw [← heq]
      exact hs N
    -- Then l is an accumulation point, so by hypothesis l ∈ A, contradicting l ∉ A.
    exact hl (h l hacc)
end P_tII_4_14
alias tII_4_14 := P_tII_4_14.tII_4_14

/- II.4.15: Subsequences have the same limit -/
namespace P_tII_4_15
-- A strictly increasing sequence of naturals satisfies k ≤ φ k for every k.
-- Proved by induction, since the argument form of `StrictMono.le_apply` differs in this version.
theorem strictMono_nat_le_self (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) : k ≤ φ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    -- φ m < φ (m+1), since φ is strictly increasing.
    have hstep : φ m < φ (m + 1) := hφ (Nat.lt_succ_self m)
    omega

theorem tII_4_15 (n : ℕ) (x : ℕ → Rn n) (l : Rn n) (h : SeqTo x l) (φ : ℕ → ℕ) (hφ : StrictMono φ) : SeqTo (fun k => x (φ k)) l := by
  -- Get the index N after which the original sequence is within ε of l.
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  -- Take the same N for the subsequence.
  refine ⟨N, ?_⟩
  -- For k ≥ N, we have φ k ≥ k ≥ N, so the term x (φ k) is within ε of l.
  intro k hk
  have hkφ : k ≤ φ k := strictMono_nat_le_self φ hφ k
  exact hN (φ k) (le_trans hk hkφ)
end P_tII_4_15
alias tII_4_15 := P_tII_4_15.tII_4_15

/- II.4.16a: The steps of a contraction -/
namespace P_tII_4_16a
theorem tII_4_16a (n : ℕ) (x : ℕ → Rn n) (θ : ℝ) (h0 : 0 ≤ θ) (h : ∀ k, ‖x (k + 2) - x (k + 1)‖ ≤ θ * ‖x (k + 1) - x k‖) : ∀ k, ‖x (k + 1) - x k‖ ≤ θ ^ k * ‖x 1 - x 0‖ := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      -- The contraction hypothesis bounds the next step.
      have hstep : ‖x (k + 2) - x (k + 1)‖ ≤ θ * ‖x (k + 1) - x k‖ := by
        exact h k
      -- Multiplication by the nonnegative contraction factor preserves the induction bound.
      have hmul : θ * ‖x (k + 1) - x k‖ ≤ θ * (θ ^ k * ‖x 1 - x 0‖) :=
        mul_le_mul_of_nonneg_left ih h0
      -- Combine the contraction bound with the induction bound.
      calc
        ‖x ((k + 1) + 1) - x (k + 1)‖ ≤ θ * ‖x (k + 1) - x k‖ := by
          simpa [Nat.add_assoc] using hstep
        _ ≤ θ * (θ ^ k * ‖x 1 - x 0‖) := hmul
        _ = θ ^ (k + 1) * ‖x 1 - x 0‖ := by
          rw [pow_succ]
          ring
end P_tII_4_16a
alias tII_4_16a := P_tII_4_16a.tII_4_16a

/- II.4.16b: The distance after m steps -/
namespace P_tII_4_16b
theorem tII_4_16b (n : ℕ) (x : ℕ → Rn n) (θ K : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (h : ∀ k, ‖x (k + 1) - x k‖ ≤ θ ^ k * K) : ∀ k m, ‖x (k + m) - x k‖ ≤ K * θ ^ k * (1 - θ ^ m) / (1 - θ) := by
  intro k m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      -- The successor index is the previous index plus one.
      have hindex : k + (m + 1) = (k + m) + 1 := by omega
      -- Split the displacement into its last step and the earlier displacement.
      have hvec :
          x (k + (m + 1)) - x k =
            (x ((k + m) + 1) - x (k + m)) + (x (k + m) - x k) := by
        rw [hindex]
        abel
      -- Bound the norm of the split displacement.
      have hnorm :
          ‖x (k + (m + 1)) - x k‖ ≤
            ‖x ((k + m) + 1) - x (k + m)‖ + ‖x (k + m) - x k‖ := by
        rw [hvec]
        exact norm_add_le _ _
      -- Apply the given bound to the last step.
      have hstep : ‖x ((k + m) + 1) - x (k + m)‖ ≤ θ ^ (k + m) * K := by
        simpa using h (k + m)
      -- The geometric expression for the successor is the previous expression plus one step.
      have hgeom :
          θ ^ (k + m) * K + K * θ ^ k * (1 - θ ^ m) / (1 - θ) =
            K * θ ^ k * (1 - θ ^ (m + 1)) / (1 - θ) := by
        have hden : (1 : ℝ) - θ ≠ 0 := by linarith
        field_simp [hden]
        simp only [pow_succ, pow_add]
        ring
      -- Combine the last-step bound with the induction hypothesis.
      have hsum :
          ‖x (k + (m + 1)) - x k‖ ≤
            θ ^ (k + m) * K + K * θ ^ k * (1 - θ ^ m) / (1 - θ) := by
        calc
          ‖x (k + (m + 1)) - x k‖ ≤
              ‖x ((k + m) + 1) - x (k + m)‖ + ‖x (k + m) - x k‖ := hnorm
          _ ≤ θ ^ (k + m) * K + K * θ ^ k * (1 - θ ^ m) / (1 - θ) :=
            add_le_add hstep ih
      simpa [hgeom] using hsum
end P_tII_4_16b
alias tII_4_16b := P_tII_4_16b.tII_4_16b

/- II.4.16: Banach's fixed point theorem -/
namespace P_tII_4_16
theorem tII_4_16 (n : ℕ) (f : Rn n → Rn n) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hf : ∀ x y, ‖f y - f x‖ ≤ θ * ‖y - x‖) : ∃! x, f x = x := by
  -- Define the Picard iterates x k = f^[k] 0 and record their recursion.
  obtain ⟨x, hxrec⟩ : ∃ x : ℕ → Rn n, ∀ k, x (k + 1) = f (x k) :=
    ⟨fun k => Nat.rec (motive := fun _ => Rn n) 0 (fun _ y => f y) k, fun k => rfl⟩
  -- Consecutive differences contract by the factor θ.
  have hstep : ∀ k, ‖x (k + 2) - x (k + 1)‖ ≤ θ * ‖x (k + 1) - x k‖ := by
    intro k
    have e1 : x (k + 2) = f (x (k + 1)) := hxrec (k + 1)
    have e2 : x (k + 2) - x (k + 1) = f (x (k + 1)) - f (x k) := by
      rw [e1, ← hxrec k]
    rw [e2]
    exact hf (x k) (x (k + 1))
  -- The differences are bounded by a geometric sequence.
  have hinc := tII_4_16a n x θ h0.le hstep
  -- The tail estimate for every pair of iterates.
  have htail := tII_4_16b n x θ ‖x 1 - x 0‖ h0.le h1 hinc
  -- The constant C = K / (1 - θ) is nonnegative.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖x 1 - x 0‖ / (1 - θ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact div_nonneg (norm_nonneg _) (by linarith)
  -- The distance between iterates is bounded by C times a power of θ.
  have hgeom : ∀ k m, ‖x (k + m) - x k‖ ≤ C * θ ^ k := by
    intro k m
    have hbase := htail k m
    have hA : 0 ≤ C * θ ^ k := mul_nonneg hC0 (pow_nonneg h0.le k)
    have hfac : 0 ≤ θ ^ m := pow_nonneg h0.le m
    have heq : ‖x 1 - x 0‖ * θ ^ k * (1 - θ ^ m) / (1 - θ) = C * θ ^ k * (1 - θ ^ m) := by
      rw [hC]
      ring
    have hle : C * θ ^ k * (1 - θ ^ m) ≤ C * θ ^ k := by
      nlinarith [mul_nonneg hA hfac]
    linarith [hbase, heq, hle]
  -- The powers of θ tend to zero.
  have hpow : Filter.Tendsto (fun k : ℕ => θ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  -- The iterates satisfy the Cauchy criterion.
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ‖x j - x k‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (C + 1) := ⟨_, rfl⟩
    have hC1 : C + 1 ≠ 0 := ne_of_gt (by linarith)
    have hδ : 0 < δ := by
      rw [hδdef]
      exact div_pos hε (by linarith)
    have key : δ * (C + 1) = ε := by
      rw [hδdef]
      field_simp
    have hCδ : C * δ < ε := by
      nlinarith
    have hev : ∀ᶠ k : ℕ in Filter.atTop, θ ^ k < δ :=
      hpow.eventually (Iio_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hbound : ∀ a, N ≤ a → C * θ ^ a < ε := by
      intro a ha
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt (hN a ha)) hC0) hCδ
    refine ⟨N, ?_⟩
    intro j hj k hk
    rcases le_total j k with hjk | hkj
    · have hrepr : j + (k - j) = k := by omega
      have hdist := hgeom j (k - j)
      rw [hrepr] at hdist
      rw [norm_sub_rev]
      exact lt_of_le_of_lt hdist (hbound j hj)
    · have hrepr : k + (j - k) = j := by omega
      have hdist := hgeom k (j - k)
      rw [hrepr] at hdist
      exact lt_of_le_of_lt hdist (hbound k hk)
  -- The Cauchy sequence has a limit l.
  obtain ⟨l, hl⟩ := tII_4_6 n x hcauchy
  -- The limit satisfies ‖f l - l‖ < ε for every ε > 0.
  have hfl : ∀ ε > 0, ‖f l - l‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (θ + 1) := ⟨_, rfl⟩
    have hθ1 : θ + 1 ≠ 0 := ne_of_gt (by linarith)
    have hδ : 0 < δ := by
      rw [hδdef]
      exact div_pos hε (by linarith)
    have key : δ * (θ + 1) = ε := by
      rw [hδdef]
      field_simp
    obtain ⟨N, hN⟩ := hl δ hδ
    have h1N : ‖x N - l‖ < δ := hN N le_rfl
    have h2N : ‖x (N + 1) - l‖ < δ := hN (N + 1) (by omega)
    have hcon : ‖f l - f (x N)‖ ≤ θ * ‖l - x N‖ := hf (x N) l
    have hdist : ‖l - x N‖ = ‖x N - l‖ := norm_sub_rev _ _
    have hsplit : f l - l = (f l - f (x N)) + (x (N + 1) - l) := by
      rw [hxrec N]
      abel
    have htri : ‖f l - l‖ ≤ ‖f l - f (x N)‖ + ‖x (N + 1) - l‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hθl : θ * ‖l - x N‖ ≤ θ * δ := by
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      rw [hdist]
      exact le_of_lt h1N
    nlinarith [htri, hcon, hθl, h2N, key]
  -- The limit is a fixed point of f.
  have hzero : ‖f l - l‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖f l - l‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hfl (‖f l - l‖) hpos)
  have hfix : f l = l := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  -- Uniqueness: any fixed point y equals l.
  refine ⟨l, hfix, ?_⟩
  intro y hy
  have hyl : ‖f y - f l‖ ≤ θ * ‖y - l‖ := hf l y
  rw [hy, hfix] at hyl
  have hle : ‖y - l‖ ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (norm_nonneg (y - l)), norm_nonneg (y - l)]
  have hz : ‖y - l‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)
end P_tII_4_16
alias tII_4_16 := P_tII_4_16.tII_4_16

