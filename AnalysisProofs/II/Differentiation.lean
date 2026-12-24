import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Continuity
import AnalysisProofs.I.Derivatives
import AnalysisProofs.II.Space
import AnalysisProofs.II.Limits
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

/-! # Differentiation in several variables -/

open Course
set_option linter.all false

/- II.6.1: The gradient is unique -/
namespace P_tII_6_1
theorem tII_6_1 (n : ℕ) (f : Rn n → ℝ) (x g g' : Rn n) (hg : HasGrad f x g) (hg' : HasGrad f x g') : g = g' := by
  by_contra hne
  -- Introduce the difference vector v = g - g' as a fresh variable.
  obtain ⟨v, hvdef⟩ : ∃ v : Rn n, v = g - g' := ⟨_, rfl⟩
  -- The difference vector is nonzero, since g ≠ g'.
  have hvne : v ≠ 0 := by
    intro hz
    apply hne
    rw [hvdef] at hz
    exact sub_eq_zero.mp hz
  -- A nonzero vector has strictly positive norm.
  have hv : 0 < ‖v‖ := (norm_pos_iff).2 hvne
  -- Write g as g' + v.
  have hg_eq : g = g' + v := by
    rw [hvdef]
    abel
  -- Dot product is additive in the first argument: dot g w = dot g' w + dot v w.
  have key : ∀ w : Rn n, dot g w = dot g' w + dot v w := by
    intro w
    have h := (tII_4_1d n g' v w 1).2.1
    rw [← hg_eq] at h
    exact h
  -- Choose a common radius δ that works for both gradient estimates.
  rcases hg (‖v‖ / 4) (by linarith) with ⟨δ1, hδ1, hb1⟩
  rcases hg' (‖v‖ / 4) (by linarith) with ⟨δ2, hδ2, hb2⟩
  obtain ⟨δ, hδ, hδ1', hδ2'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ1 ∧ δ ≤ δ2 :=
    ⟨min δ1 δ2, lt_min hδ1 hδ2, min_le_left _ _, min_le_right _ _⟩
  -- Choose a positive scalar t so that t‖v‖ < δ.
  have hts0 : δ / (‖v‖ + 1) * ‖v‖ < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [hδ, hv]
  obtain ⟨t, ht, hts⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖v‖ < δ :=
    ⟨δ / (‖v‖ + 1), div_pos hδ (by linarith), hts0⟩
  -- The norm of the test increment t • v is t‖v‖.
  have hnorm : ‖t • v‖ = t * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  -- The test increment is within both radii.
  have hsmall : ‖t • v‖ < δ := by
    rw [hnorm]
    exact hts
  have hs1 : ‖t • v‖ < δ1 := lt_of_lt_of_le hsmall hδ1'
  have hs2 : ‖t • v‖ < δ2 := lt_of_lt_of_le hsmall hδ2'
  -- Both gradient remainders are bounded by (‖v‖/4)‖t • v‖.
  have hA := hb1 (t • v) hs1
  have hB := hb2 (t • v) hs2
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  -- The dot product of v with t • v is the difference of the two dot products with g and g'.
  have hdot : dot v (t • v) = dot g (t • v) - dot g' (t • v) := by
    rw [key (t • v)]
    ring
  -- Upper bound: dot v (t • v) ≤ 2 (‖v‖/4) ‖t • v‖, from the two remainder bounds.
  have hlin : dot v (t • v) ≤ 2 * (‖v‖ / 4) * (t * ‖v‖) := by
    rw [← hnorm]
    have e : dot v (t • v) = (f (x + t • v) - f x - dot g' (t • v)) - (f (x + t • v) - f x - dot g (t • v)) := by
      rw [hdot]
      ring
    rw [e]
    linarith [hA'.1, hB'.2]
  -- Scalar pull-out: dot v (t • v) = t * dot v v, and dot v v = ‖v‖^2.
  have hsmul : dot v (t • v) = t * dot v v := (tII_4_1d n v v v t).2.2.2.2.1
  have hsq : ‖v‖ ^ 2 = dot v v := (tII_4_1 n v v 0).2.2.2.2
  have h2 : t * ‖v‖ ^ 2 = dot v (t • v) := by
    rw [hsmul, hsq]
  -- Positivity of t‖v‖^2.
  have hpos : 0 < t * ‖v‖ ^ 2 := mul_pos ht (pow_pos hv 2)
  -- Combine: t‖v‖^2 ≤ (‖v‖/2)(t‖v‖) = t‖v‖^2/2, which forces t‖v‖^2 ≤ 0, a contradiction.
  nlinarith [hlin, h2, hpos]
end P_tII_6_1
alias tII_6_1 := P_tII_6_1.tII_6_1

/- II.6.2: Differentiable functions are continuous -/
namespace P_tII_6_2
theorem tII_6_2 (n : ℕ) (f : Rn n → ℝ) (x g : Rn n) (hg : HasGrad f x g) : CtsAt Set.univ f x := by
  intro ε hε
  -- The factor controlling the change in the function is positive.
  have hfactor : 0 < 1 + ‖g‖ := by positivity
  -- Differentiability supplies a radius for a unit error bound.
  obtain ⟨δ₀, hδ₀, hgrad⟩ := hg 1 (by norm_num)
  -- Choose a radius that also makes the resulting change smaller than ε.
  let δ := min δ₀ (ε / (1 + ‖g‖))
  -- This radius is positive.
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₀ (div_pos hε hfactor)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  -- The chosen radius bounds the displacement by the differentiability radius.
  have hsmall : ‖y - x‖ < δ₀ := lt_of_lt_of_le hdist (min_le_left _ _)
  -- The chosen radius also bounds the displacement by ε divided by the factor.
  have hdist' : ‖y - x‖ < ε / (1 + ‖g‖) :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  -- Apply the differentiability estimate to the displacement from x to y.
  have hrem :
      |f (x + (y - x)) - f x - dot g (y - x)| ≤ ‖y - x‖ := by
    simpa using hgrad (y - x) hsmall
  -- The displacement vector reconstructs y.
  have hyx : x + (y - x) = y := by abel
  -- Bound the function difference by the remainder and the inner product.
  have hbound : |f y - f x| ≤ (1 + ‖g‖) * ‖y - x‖ := by
    calc
      |f y - f x| =
          |(f (x + (y - x)) - f x - dot g (y - x)) + dot g (y - x)| := by
            rw [hyx]
            congr 1
            ring
      _ ≤ |f (x + (y - x)) - f x - dot g (y - x)| + |dot g (y - x)| :=
        abs_add_le _ _
      _ ≤ ‖y - x‖ + ‖g‖ * ‖y - x‖ :=
        add_le_add hrem (tII_4_3 n g (y - x))
      _ = (1 + ‖g‖) * ‖y - x‖ := by ring
  -- Multiplication by the positive factor preserves the displacement bound.
  have hmul :
      (1 + ‖g‖) * ‖y - x‖ < (1 + ‖g‖) * (ε / (1 + ‖g‖)) :=
    mul_lt_mul_of_pos_left hdist' hfactor
  -- Cancel the positive factor to obtain the desired ε bound.
  have hcancel : (1 + ‖g‖) * (ε / (1 + ‖g‖)) = ε := by
    field_simp [ne_of_gt hfactor]
  -- The function difference is strictly smaller than ε.
  rw [hcancel] at hmul
  exact lt_of_le_of_lt hbound hmul
end P_tII_6_2
alias tII_6_2 := P_tII_6_2.tII_6_2

/- II.6.3: Directional and partial derivatives of a differentiable function -/
namespace P_tII_6_3
theorem tII_6_3_dir_aux (n : ℕ) (f : Rn n → ℝ) (x g : Rn n) (hg : HasGrad f x g) (v : Rn n) :
    HasDir f x v (dot g v) := by
  unfold HasDir HasDer FunLim
  intro ε hε
  -- Scaled tolerance η = ε / (‖v‖ + 1), which is positive.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (‖v‖ + 1) := ⟨_, rfl⟩
  have hpos : 0 < ‖v‖ + 1 := by positivity
  have hne : ‖v‖ + 1 ≠ 0 := ne_of_gt hpos
  have hηpos : 0 < η := by
    rw [hηdef]
    exact div_pos hε hpos
  -- η times (‖v‖ + 1) equals ε.
  have hηmul : η * (‖v‖ + 1) = ε := by
    rw [hηdef]
    field_simp
  -- Hence η · ‖v‖ is strictly less than ε.
  have hlt : η * ‖v‖ < ε := by
    nlinarith [norm_nonneg v]
  -- Use the gradient estimate with tolerance η.
  obtain ⟨δ, hδ, hgood⟩ := hg η hηpos
  refine ⟨δ / (‖v‖ + 1), div_pos hδ hpos, ?_⟩
  intro t _ htne ht
  have ht' : |t| < δ / (‖v‖ + 1) := by
    simpa using ht
  -- The main estimate for the difference quotient.
  have hmain : |(f (x + t • v) - f x) / t - dot g v| < ε := by
    have htpos : 0 < |t| := abs_pos.mpr htne
    -- |t| · (‖v‖ + 1) < δ
    have ht'' : |t| * (‖v‖ + 1) < δ := (lt_div_iff₀ hpos).mp ht'
    -- Norm of the scaled direction.
    have hnorm : ‖t • v‖ = |t| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    -- The scaled direction lies within δ.
    have hsmall : ‖t • v‖ < δ := by
      rw [hnorm]
      nlinarith [abs_nonneg t, norm_nonneg v]
    -- Scaling rule for the dot product.
    have hdot : dot g (t • v) = t * dot g v :=
      (tII_4_1d n g v 0 t).2.2.2.2.1
    -- Rewrite the difference quotient as the remainder divided by t.
    have hq : (f (x + t • v) - f x) / t - dot g v
        = (f (x + t • v) - f x - dot g (t • v)) / t := by
      rw [hdot]
      field_simp <;> ring
    -- The gradient estimate bounds the remainder by η · ‖v‖ · |t|.
    have hbound : |f (x + t • v) - f x - dot g (t • v)| ≤ η * ‖v‖ * |t| := by
      have h1 := hgood (t • v) hsmall
      rw [hnorm] at h1
      calc |f (x + t • v) - f x - dot g (t • v)| ≤ η * (|t| * ‖v‖) := h1
        _ = η * ‖v‖ * |t| := by ring
    -- Divide through by |t| and conclude.
    rw [hq, abs_div, div_lt_iff₀ htpos]
    nlinarith [mul_pos (sub_pos.mpr hlt) htpos]
  -- Match the unfolded goal with the estimate above.
  show |(f (x + t • v) - f (x + (0:ℝ) • v)) / (t - 0) - dot g v| < ε
  simp only [zero_smul, add_zero, sub_zero]
  exact hmain

theorem tII_6_3 (n : ℕ) (f : Rn n → ℝ) (x g : Rn n) (hg : HasGrad f x g) : (∀ v, HasDir f x v (dot g v)) ∧ ∀ i, HasPart f i x (g i) := by
  refine ⟨fun v => tII_6_3_dir_aux n f x g hg v, fun i => ?_⟩
  -- The i-th partial is the directional derivative along the i-th unit vector.
  have h := tII_6_3_dir_aux n f x g hg (unit i)
  have hu : dot g (unit i) = g i := (tII_4_1u n g i).2.2.1
  rw [hu] at h
  exact h
end P_tII_6_3
alias tII_6_3 := P_tII_6_3.tII_6_3

/- II.6.0m: Mean value theorem between two points in any order -/
namespace P_tII_6_0m
theorem tII_6_0m (f f' : ℝ → ℝ) (u v : ℝ) (h : ∀ t, min u v ≤ t → t ≤ max u v → HasDer Set.univ f t (f' t)) : ∃ ξ, min u v ≤ ξ ∧ ξ ≤ max u v ∧ f v - f u = f' ξ * (v - u) := by
  by_cases huv : u = v
  · refine ⟨u, ?_, ?_, ?_⟩
    · simp [huv]
    · simp [huv]
    · simp [huv]
  · have hI : IsInterval (Set.Icc (min u v) (max u v)) := by
      intro x hx y hy z hxz hzy
      exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
    -- The interval is contained in the real line.
    have hsub : Set.Icc (min u v) (max u v) ⊆ Set.univ :=
      Set.subset_univ _
    -- Restrict the derivative hypothesis to the closed interval.
    have hd : ∀ x ∈ Set.Icc (min u v) (max u v),
        HasDer (Set.Icc (min u v) (max u v)) f x (f' x) := by
      intro x hx
      have hxder : HasDer Set.univ f x (f' x) := h x hx.1 hx.2
      exact (t4_1_0m Set.univ (Set.Icc (min u v) (max u v)) hsub f x (f' x)).2 hxder
    -- Both points belong to the closed interval.
    have hvI : v ∈ Set.Icc (min u v) (max u v) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    have huI : u ∈ Set.Icc (min u v) (max u v) :=
      ⟨min_le_left _ _, le_max_left _ _⟩
    -- The two points are distinct in the order required by the theorem.
    have hvu : v ≠ u := by
      intro hvu
      exact huv hvu.symm
    -- Apply the mean value theorem to the points v and u.
    obtain ⟨ξ, hξ, heq⟩ :=
      t4_3_4i (Set.Icc (min u v) (max u v)) hI f f' hd v u hvI huI hvu
    refine ⟨ξ, ?_, ?_, heq⟩
    · simpa [min_comm] using le_of_lt hξ.1
    · simpa [max_comm] using le_of_lt hξ.2
end P_tII_6_0m
alias tII_6_0m := P_tII_6_0m.tII_6_0m

/- II.6.4a: Mean value theorem along a coordinate direction -/
namespace P_tII_6_4a
theorem tII_6_4a (n : ℕ) (f : Rn n → ℝ) (i : Fin n) (y : Rn n) (s : ℝ) (D : ℝ → ℝ) (h : ∀ t, |t| ≤ |s| → HasPart f i (y + t • unit i) (D t)) : ∃ t, |t| ≤ |s| ∧ f (y + s • unit i) - f y = D t * s := by
  -- If s = 0, the point t = 0 works trivially.
  by_cases hs : s = 0
  · subst s
    refine ⟨0, by simp, ?_⟩
    simp
  · -- Set up the coordinate-line function φ r = f (y + r • u) on I = [-|s|, |s|].
    let u := unit i
    let I : Set ℝ := Set.Icc (-|s|) |s|
    let φ : ℝ → ℝ := fun r => f (y + r • u)
    -- The closed interval is an interval.
    have hI : IsInterval I := by
      intro a ha b hb z haz hzb
      change -|s| ≤ a ∧ a ≤ |s| at ha
      change -|s| ≤ b ∧ b ≤ |s| at hb
      change -|s| ≤ z ∧ z ≤ |s|
      constructor <;> linarith
    -- Zero belongs to the interval.
    have hzero : (0 : ℝ) ∈ I := by
      change -|s| ≤ 0 ∧ 0 ≤ |s|
      exact ⟨neg_nonpos.mpr (abs_nonneg s), abs_nonneg s⟩
    -- s belongs to the interval.
    have hsI : s ∈ I := by
      change -|s| ≤ s ∧ s ≤ |s|
      exact ⟨neg_abs_le s, le_abs_self s⟩
    -- φ has derivative D x at every point x of I.
    have hder : ∀ x ∈ I, HasDer I φ x (D x) := by
      intro x hx
      have hx' : -|s| ≤ x ∧ x ≤ |s| := hx
      -- Since x lies in I, |x| ≤ |s|, so the partial derivative exists at x.
      have habs : |x| ≤ |s| := abs_le.mpr hx'
      have hp : FunLim Set.univ
          (fun r => (f ((y + x • u) + r • u) - f (y + x • u)) / r) 0 (D x) := by
        simpa [HasPart, HasDir, HasDer, u] using h x habs
      change FunLim I (fun z => (φ z - φ x) / (z - x)) x (D x)
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := hp ε hε
      refine ⟨δ, hδ, ?_⟩
      intro z hz hzx hdist
      -- Shifting along the same coordinate adds the scalar parameters.
      have hv : (y + x • u) + (z - x) • u = y + z • u := by
        calc
          (y + x • u) + (z - x) • u = y + (x + (z - x)) • u := by
            rw [add_assoc, ← add_smul]
          _ = y + z • u := by
            congr 1
            ring
      have hquot := hlim (z - x) (Set.mem_univ _) (sub_ne_zero.mpr hzx) (by simpa using hdist)
      simpa [φ, hv] using hquot
    -- Mean value theorem for φ between 0 and s.
    obtain ⟨ξ, hξ, hmv⟩ := t4_3_4i I hI φ D hder 0 s hzero hsI (fun h0 => hs h0.symm)
    -- The intermediate point ξ satisfies |ξ| ≤ |s|.
    have hξbound : |ξ| ≤ |s| := by
      change min 0 s < ξ ∧ ξ < max 0 s at hξ
      rcases le_or_gt (0 : ℝ) s with hsnonneg | hsneg
      · -- Case s ≥ 0: the interval between 0 and s is [0, s].
        rw [min_eq_left hsnonneg, max_eq_right hsnonneg] at hξ
        rw [abs_of_nonneg hsnonneg]
        exact abs_le.mpr ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩
      · -- Case s < 0: the interval between 0 and s is [s, 0].
        have hsnonpos : s ≤ 0 := le_of_lt hsneg
        rw [min_eq_right hsnonpos, max_eq_left hsnonpos] at hξ
        rw [abs_of_nonpos hsnonpos]
        exact abs_le.mpr ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩
    -- Rearrange the mean value equation into the desired form.
    have heq : φ s - φ 0 = D ξ * s := by
      calc
        φ s - φ 0 = -(φ 0 - φ s) := by ring
        _ = -(D ξ * (0 - s)) := by rw [hmv]
        _ = D ξ * s := by ring
    exact ⟨ξ, hξbound, by simpa [φ, u] using heq⟩
end P_tII_6_4a
alias tII_6_4a := P_tII_6_4a.tII_6_4a

/- II.6.4b: Removing one coordinate of a vector -/
namespace P_tII_6_4b
theorem tII_6_4b (n : ℕ) (h : Rn n) (m : Fin n) : ∃ h' : Rn n, h' m = 0 ∧ (∀ k, k ≠ m → h' k = h k) ∧ h = h' + h m • unit m ∧ ∀ g : Rn n, dot g h = dot g h' + g m * h m := by
  -- Coordinates of the scaled unit vector h m • unit m.
  have hsm := (tII_4_1 n (unit m) h (h m)).2.2.1
  -- Coordinates of the difference h - h m • unit m.
  have hsb := (tII_4_1 n h (h m • unit m) 0).2.1
  -- The m-th coordinate of the unit vector is one.
  have hu_m : (unit m : Rn n) m = 1 := by
    have hu := (tII_4_1u n h m).1 m
    simpa using hu
  refine ⟨h - h m • unit m, ?_, ?_, ?_, ?_⟩
  · -- The removed coordinate becomes zero.
    rw [hsb m, hsm m, hu_m]
    ring
  · -- Every other coordinate is unchanged.
    intro k hk
    have hu_k : (unit m : Rn n) k = 0 := by
      have hu := (tII_4_1u n h m).1 k
      simpa [hk] using hu
    rw [hsb k, hsm k, hu_k]
    ring
  · -- Adding back h m • unit m recovers h.
    exact (sub_add_cancel h (h m • unit m)).symm
  · -- The inner product splits into the retained part and the removed coordinate.
    intro g
    -- Splitting dot g (h - c • unit m) into dot g h minus dot g (c • unit m).
    have hdsub := (tII_4_1d n g h (h m • unit m) 0).2.2.2.2.2
    -- Pulling the scalar out of dot g (c • unit m).
    have hdsmul := (tII_4_1d n g (unit m) g (h m)).2.2.2.2.1
    -- The inner product with a unit vector picks out the coordinate.
    have hdu : dot g (unit m) = g m := (tII_4_1u n g m).2.2.1
    rw [hdsub, hdsmul, hdu]
    ring
end P_tII_6_4b
alias tII_6_4b := P_tII_6_4b.tII_6_4b

/- II.6.4c: Larger coordinates give a larger norm -/
namespace P_tII_6_4c
theorem tII_6_4c (n : ℕ) (x y : Rn n) (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  -- Express each norm as the square root of a sum of squares.
  have hx : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) :=
    (tII_4_1 n x x 0).2.2.2.1
  have hy : ‖y‖ = Real.sqrt (∑ i, y i ^ 2) :=
    (tII_4_1 n y y 0).2.2.2.1
  -- Compare the sums term by term using the coordinate bounds.
  have hsum : (∑ i, x i ^ 2) ≤ ∑ i, y i ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact (sq_le_sq.mpr (h i))
  -- The square root preserves this inequality.
  rw [hx, hy]
  exact Real.sqrt_le_sqrt hsum
end P_tII_6_4c
alias tII_6_4c := P_tII_6_4c.tII_6_4c

/- II.6.4d: Changing one coordinate -/
namespace P_tII_6_4d
theorem tII_6_4d (n : ℕ) (f : Rn n → ℝ) (x₀ : Rn n) (r : ℝ) (hr : 0 < r) (m : Fin n) (D : Rn n → ℝ) (hD : ∀ x, ‖x - x₀‖ < r → HasPart f m x (D x)) (hc : CtsAt Set.univ D x₀) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h h' : Rn n, ‖h‖ < δ → h' m = 0 → (∀ k, k ≠ m → h' k = h k) → |f (x₀ + h) - f (x₀ + h') - D x₀ * h m| ≤ ε * ‖h‖ := by
  -- Continuity of D gives a radius on which its values are ε-close to D x₀.
  obtain ⟨δc, hδc, hclose⟩ := hc ε hε
  -- Choose a radius that also keeps the changing-coordinate segment inside the ball of radius r.
  refine ⟨min r δc, lt_min hr hδc, ?_⟩
  intro h h' hh h'm hothers
  -- Coordinates of a sum are the sums of coordinates.
  have hadd_c : ∀ (a b : Rn n) (k : Fin n), (a + b) k = a k + b k :=
    fun a b k => (tII_4_1 n a b 0).1 k
  -- Coordinates of a scalar multiple.
  have hsmul_c : ∀ (c : ℝ) (a : Rn n) (k : Fin n), (c • a) k = c * a k :=
    fun c a k => (tII_4_1 n a a c).2.2.1 k
  -- Coordinates of the unit vector in direction m.
  have hunit_c : ∀ k : Fin n, (unit m : Rn n) k = if k = m then 1 else 0 :=
    fun k => (tII_4_1u n h' m).1 k
  -- The displacement h is the sum of h' and its missing m-coordinate.
  have hrep : h = h' + h m • unit m := by
    ext k
    simp only [hadd_c, hsmul_c, hunit_c]
    by_cases hk : k = m
    · simp [hk, h'm]
    · simp [hk, hothers k hk]
  -- The m-coordinate of h is bounded by its norm.
  have hmbound : |h m| ≤ ‖h‖ := (tII_4_2 n h).1 m
  -- Every point on the changing-coordinate segment has coordinates bounded by those of h.
  have hcoord : ∀ t, |t| ≤ |h m| → ∀ k, |(h' + t • unit m) k| ≤ |h k| := by
    intro t ht k
    simp only [hadd_c, hsmul_c, hunit_c]
    by_cases hk : k = m
    · simpa [hk, h'm] using ht
    · simp [hk, hothers k hk]
  -- The norm of each segment displacement is therefore at most ‖h‖.
  have hpath_le : ∀ t : ℝ, |t| ≤ |h m| → ‖h' + t • unit m‖ ≤ ‖h‖ :=
    fun t ht => tII_6_4c n (h' + t • unit m) h (hcoord t ht)
  -- The displacement from x₀ to a segment point simplifies to the segment displacement.
  have hdist_eq : ∀ t : ℝ, (x₀ + h' + t • unit m) - x₀ = h' + t • unit m := by
    intro t
    abel
  -- Segment points are within the chosen radius.
  have hpath_lt : ∀ t : ℝ, |t| ≤ |h m| → ‖h' + t • unit m‖ < min r δc :=
    fun t ht => lt_of_le_of_lt (hpath_le t ht) hh
  -- The partial derivative is available at every point on the segment.
  have hparts : ∀ t : ℝ, |t| ≤ |h m| →
      HasPart f m (x₀ + h' + t • unit m) (D (x₀ + h' + t • unit m)) := by
    intro t ht
    apply hD
    rw [hdist_eq]
    exact lt_of_lt_of_le (hpath_lt t ht) (min_le_left r δc)
  -- The one-coordinate mean value theorem gives a segment point controlling the difference.
  obtain ⟨z, hz, hmean⟩ :=
    tII_6_4a n f m (x₀ + h') (h m) (fun t => D (x₀ + h' + t • unit m)) hparts
  have hmean' : f (x₀ + h' + h m • unit m) - f (x₀ + h') =
      D (x₀ + h' + z • unit m) * h m := hmean
  -- The endpoint x₀ + h equals x₀ + h' + h m • unit m.
  have hx : x₀ + h = x₀ + h' + h m • unit m := by
    rw [add_assoc, ← hrep]
  -- The function difference equals the derivative at z times the m-displacement.
  have hchange :
      f (x₀ + h) - f (x₀ + h') = D (x₀ + h' + z • unit m) * h m := by
    rw [hx]
    exact hmean'
  -- At that point, D is close to D x₀ by continuity.
  have hDclose : |D (x₀ + h' + z • unit m) - D x₀| < ε := by
    have hdist : ‖(x₀ + h' + z • unit m) - x₀‖ < δc := by
      rw [hdist_eq]
      exact lt_of_lt_of_le (hpath_lt z hz) (min_le_right r δc)
    have h2 := hclose _ (Set.mem_univ _) hdist
    rwa [Real.norm_eq_abs] at h2
  -- Multiplying the derivative error by the coordinate displacement gives the desired bound.
  calc
    |f (x₀ + h) - f (x₀ + h') - D x₀ * h m|
        = |(D (x₀ + h' + z • unit m) - D x₀) * h m| := by
          rw [hchange, sub_mul]
    _ = |D (x₀ + h' + z • unit m) - D x₀| * |h m| := abs_mul _ _
    _ ≤ ε * ‖h‖ := by
      calc
        |D (x₀ + h' + z • unit m) - D x₀| * |h m|
            ≤ ε * |h m| :=
              mul_le_mul_of_nonneg_right (le_of_lt hDclose) (abs_nonneg _)
        _ ≤ ε * ‖h‖ :=
              mul_le_mul_of_nonneg_left hmbound (le_of_lt hε)
end P_tII_6_4d
alias tII_6_4d := P_tII_6_4d.tII_6_4d

/- II.6.4e: Changing the first m coordinates -/
namespace P_tII_6_4e
theorem tII_6_4e (n : ℕ) (f : Rn n → ℝ) (x₀ : Rn n) (r : ℝ) (hr : 0 < r) (D : Fin n → Rn n → ℝ) (hD : ∀ i, ∀ x, ‖x - x₀‖ < r → HasPart f i x (D i x)) (hc : ∀ i, CtsAt Set.univ (D i) x₀) (g : Rn n) (hg : ∀ i, g i = D i x₀) (m : ℕ) (hm : m ≤ n) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h : Rn n, ‖h‖ < δ → (∀ k : Fin n, m ≤ (k : ℕ) → h k = 0) → |f (x₀ + h) - f x₀ - dot g h| ≤ ε * ‖h‖ := by
  revert hm
  induction m generalizing ε with
  | zero =>
      intro hm
      -- With no coordinates allowed to change, h is the zero vector.
      refine ⟨1, by norm_num, ?_⟩
      intro h hh hzero
      have hz : h = 0 := by
        ext k
        exact hzero k (by omega)
      simp [hz, dot]
  | succ m ih =>
      intro hm
      -- The first m coordinates lie within the dimension.
      have hmn : m ≤ n := by omega
      -- Half of ε is positive.
      have hεhalf : 0 < ε / 2 := half_pos hε
      -- The induction hypothesis controls the first m coordinates.
      obtain ⟨δ₁, hδ₁, hmain⟩ := ih (ε / 2) hεhalf hmn
      -- Name the coordinate m as an element of Fin n.
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, (k₀ : ℕ) = m := ⟨⟨m, by omega⟩, rfl⟩
      -- The coordinate estimate applies at k₀.
      obtain ⟨δ₂, hδ₂, hcoord⟩ :=
        tII_6_4d n f x₀ r hr k₀ (D k₀)
          (by
            intro x hx
            exact hD k₀ x hx)
          (hc k₀) (ε / 2) hεhalf
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      intro h hh hzero
      have hhδ₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
      have hhδ₂ : ‖h‖ < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
      -- Split off the coordinate k₀ from h.
      obtain ⟨h', h'm, h'other, hdecomp, hdot⟩ := tII_6_4b n h k₀
      -- Removing one coordinate does not increase the norm.
      have hnorm : ‖h'‖ ≤ ‖h‖ := by
        apply tII_6_4c n h' h
        intro i
        by_cases hi : i = k₀
        · simp [hi, h'm]
        · rw [h'other i hi]
      -- The vector h' vanishes on the first m+1 coordinates.
      have hsupport : ∀ k : Fin n, m ≤ (k : ℕ) → h' k = 0 := by
        intro k hk
        by_cases hkeq : k = k₀
        · rw [hkeq]
          exact h'm
        · rw [h'other k hkeq]
          have hne : (k : ℕ) ≠ m := by
            intro heq
            apply hkeq
            exact Fin.ext (by omega)
          apply hzero k
          omega
      have hh'δ₁ : ‖h'‖ < δ₁ := lt_of_le_of_lt hnorm hhδ₁
      -- The induction estimate for h'.
      have hmain' :
          |f (x₀ + h') - f x₀ - dot g h'| ≤ ε / 2 * ‖h'‖ :=
        hmain h' hh'δ₁ hsupport
      -- The coordinate estimate comparing h with h'.
      have hcoord' :
          |f (x₀ + h) - f (x₀ + h') - D k₀ x₀ * h k₀| ≤ ε / 2 * ‖h‖ :=
        hcoord h h' hhδ₂ h'm h'other
      -- Rewrite the error as the sum of the two pieces.
      have hrewrite :
          f (x₀ + h) - f x₀ - dot g h =
            (f (x₀ + h) - f (x₀ + h') - D k₀ x₀ * h k₀) +
              (f (x₀ + h') - f x₀ - dot g h') := by
        rw [hdot g, hg k₀]
        ring
      rw [hrewrite]
      -- Bound the sum using the triangle inequality and the two estimates.
      have htri := abs_add_le (f (x₀ + h) - f (x₀ + h') - D k₀ x₀ * h k₀)
        (f (x₀ + h') - f x₀ - dot g h')
      have hfin := mul_le_mul_of_nonneg_left hnorm (le_of_lt hεhalf)
      nlinarith [htri, hcoord', hmain', hfin, norm_nonneg h', norm_nonneg h]
end P_tII_6_4e
alias tII_6_4e := P_tII_6_4e.tII_6_4e

/- II.6.4: Continuous partial derivatives make a function differentiable -/
namespace P_tII_6_4
theorem tII_6_4 (n : ℕ) (f : Rn n → ℝ) (x₀ : Rn n) (r : ℝ) (hr : 0 < r) (D : Fin n → Rn n → ℝ) (hD : ∀ i, ∀ x, ‖x - x₀‖ < r → HasPart f i x (D i x)) (hc : ∀ i, CtsAt Set.univ (D i) x₀) (g : Rn n) (hg : ∀ i, g i = D i x₀) : HasGrad f x₀ g := by
  intro ε hε
  -- Apply the estimate with all coordinates beyond dimension n.
  obtain ⟨δ, hδ, hbound⟩ :=
    tII_6_4e n f x₀ r hr D hD hc g hg n (Nat.le_refl n) ε hε
  -- Use that estimate for every sufficiently small increment.
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  apply hbound h hh
  intro k hk
  -- Every index in Fin n is strictly less than n.
  have hklt : (k : ℕ) < n := k.isLt
  omega
end P_tII_6_4
alias tII_6_4 := P_tII_6_4.tII_6_4

/- II.6.5: Gradients of sums and products -/
namespace P_tII_6_5
theorem tII_6_5 (n : ℕ) (f g : Rn n → ℝ) (x a b : Rn n) (hf : HasGrad f x a) (hg : HasGrad g x b) : HasGrad (fun y => f y + g y) x (a + b) ∧ HasGrad (fun y => f y * g y) x (f x • b + g x • a) := by
  constructor
  · -- Sum rule: the remainders of f and g add up, and dot is additive in its first slot.
    intro ε hε
    obtain ⟨df, hdfpos, hdf⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨dg, hdgpos, hdg⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨min df dg, lt_min hdfpos hdgpos, ?_⟩
    intro h hh
    have hhf : ‖h‖ < df := lt_of_lt_of_le hh (min_le_left _ _)
    have hhg : ‖h‖ < dg := lt_of_lt_of_le hh (min_le_right _ _)
    have hfe := hdf h hhf
    have hge := hdg h hhg
    -- dot (a + b) h = dot a h + dot b h
    have hlin : dot (a + b) h = dot a h + dot b h := (tII_4_1d n a b h 0).2.1
    -- the remainder of f + g splits into the remainders of f and g
    have hsum : f (x + h) + g (x + h) - (f x + g x) - dot (a + b) h =
        (f (x + h) - f x - dot a h) + (g (x + h) - g x - dot b h) := by
      rw [hlin]
      ring
    show |f (x + h) + g (x + h) - (f x + g x) - dot (a + b) h| ≤ ε * ‖h‖
    rw [hsum]
    -- triangle inequality for the two remainders
    have tri := abs_add_le (f (x + h) - f x - dot a h) (g (x + h) - g x - dot b h)
    have e2 : ε / 2 * ‖h‖ + ε / 2 * ‖h‖ = ε * ‖h‖ := by ring
    linarith
  · -- Product rule, via the splitting identity from the hint.
    intro ε hε
    -- auxiliary scale factors with e * (size) = ε / 3
    obtain ⟨eG, heG, heGm⟩ : ∃ e : ℝ, 0 < e ∧ e * (|f x| + 1) = ε / 3 := by
      refine ⟨ε / (3 * (|f x| + 1)), div_pos hε (by positivity), ?_⟩
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    obtain ⟨eF, heF, heFm⟩ : ∃ e : ℝ, 0 < e ∧ e * (|g x| + 1) = ε / 3 := by
      refine ⟨ε / (3 * (|g x| + 1)), div_pos hε (by positivity), ?_⟩
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    obtain ⟨eC, heC, heCm⟩ : ∃ e : ℝ, 0 < e ∧ e * (‖b‖ + 1) = ε / 3 := by
      refine ⟨ε / (3 * (‖b‖ + 1)), div_pos hε (by positivity), ?_⟩
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    obtain ⟨dG, hdGpos, hdG⟩ := hg eG heG
    obtain ⟨dF, hdFpos, hdF⟩ := hf eF heF
    -- f is continuous at x, so it is close to f x near x
    have hc := tII_6_2 n f x a hf
    obtain ⟨d1, hd1pos, hd1⟩ := hc 1 one_pos
    obtain ⟨dC, hdCpos, hdC⟩ := hc eC heC
    have hδ : 0 < min dG (min dF (min d1 dC)) :=
      lt_min hdGpos (lt_min hdFpos (lt_min hd1pos hdCpos))
    refine ⟨min dG (min dF (min d1 dC)), hδ, ?_⟩
    intro h hh
    have hhG : ‖h‖ < dG := lt_of_lt_of_le hh (min_le_left _ _)
    have hhF : ‖h‖ < dF :=
      lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh1 : ‖h‖ < d1 :=
      lt_of_lt_of_le hh (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hhC : ‖h‖ < dC :=
      lt_of_lt_of_le hh (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hG : |g (x + h) - g x - dot b h| ≤ eG * ‖h‖ := hdG h hhG
    have hF : |f (x + h) - f x - dot a h| ≤ eF * ‖h‖ := hdF h hhF
    -- |f(x+h) - f x| < 1 and |f(x+h) - f x| < eC
    have h1' := hd1 (x + h) (Set.mem_univ _) (by simpa using hh1)
    have hC' := hdC (x + h) (Set.mem_univ _) (by simpa using hhC)
    have h1a : |f (x + h) - f x| < 1 := by simpa [Real.norm_eq_abs] using h1'
    have hCa : |f (x + h) - f x| < eC := by simpa [Real.norm_eq_abs] using hC'
    -- |f(x+h)| ≤ |f x| + 1
    have hfy : |f (x + h)| ≤ |f x| + 1 := by
      have htmp : |f x + (f (x + h) - f x)| ≤ |f x| + |f (x + h) - f x| := abs_add_le _ _
      have hsimp : f x + (f (x + h) - f x) = f (x + h) := by ring
      rw [hsimp] at htmp
      linarith
    -- |dot b h| ≤ ‖b‖ ‖h‖
    have hBb : |dot b h| ≤ ‖b‖ * ‖h‖ := tII_4_3 n b h
    -- dot (f x • b + g x • a) h = f x * dot b h + g x * dot a h
    have hdotlin : dot (f x • b + g x • a) h = f x * dot b h + g x * dot a h := by
      have k1 : dot (f x • b + g x • a) h = dot (f x • b) h + dot (g x • a) h :=
        (tII_4_1d n (f x • b) (g x • a) h 0).2.1
      have k2 : dot (f x • b) h = f x * dot b h := (tII_4_1d n b h 0 (f x)).2.2.1
      have k3 : dot (g x • a) h = g x * dot a h := (tII_4_1d n a h 0 (g x)).2.2.1
      rw [k1, k2, k3]
    show |f (x + h) * g (x + h) - f x * g x - dot (f x • b + g x • a) h| ≤ ε * ‖h‖
    -- splitting identity
    have hid : f (x + h) * g (x + h) - f x * g x - dot (f x • b + g x • a) h =
        f (x + h) * (g (x + h) - g x - dot b h) + (f (x + h) - f x) * dot b h +
          g x * (f (x + h) - f x - dot a h) := by
      rw [hdotlin]
      ring
    -- first term is at most ε/3 ‖h‖
    have t1 : |f (x + h) * (g (x + h) - g x - dot b h)| ≤ ε / 3 * ‖h‖ := by
      rw [abs_mul]
      calc |f (x + h)| * |g (x + h) - g x - dot b h|
          ≤ (|f x| + 1) * (eG * ‖h‖) :=
            mul_le_mul hfy hG (abs_nonneg _) (by positivity)
        _ = ε / 3 * ‖h‖ := by rw [← heGm]; ring
    -- second term is at most ε/3 ‖h‖
    have t2 : |(f (x + h) - f x) * dot b h| ≤ ε / 3 * ‖h‖ := by
      rw [abs_mul]
      calc |f (x + h) - f x| * |dot b h|
          ≤ eC * (‖b‖ * ‖h‖) :=
            mul_le_mul (le_of_lt hCa) hBb (abs_nonneg _) (le_of_lt heC)
        _ ≤ eC * ((‖b‖ + 1) * ‖h‖) :=
            mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg h]) (le_of_lt heC)
        _ = ε / 3 * ‖h‖ := by rw [← heCm]; ring
    -- third term is at most ε/3 ‖h‖
    have t3 : |g x * (f (x + h) - f x - dot a h)| ≤ ε / 3 * ‖h‖ := by
      rw [abs_mul]
      calc |g x| * |f (x + h) - f x - dot a h|
          ≤ (|g x| + 1) * (eF * ‖h‖) :=
            mul_le_mul (by linarith) hF (abs_nonneg _) (by positivity)
        _ = ε / 3 * ‖h‖ := by rw [← heFm]; ring
    -- combine the three bounds with the triangle inequality
    rw [hid]
    have s1 := abs_add_le (f (x + h) * (g (x + h) - g x - dot b h) + (f (x + h) - f x) * dot b h)
      (g x * (f (x + h) - f x - dot a h))
    have s2 := abs_add_le (f (x + h) * (g (x + h) - g x - dot b h)) ((f (x + h) - f x) * dot b h)
    have e3 : ε / 3 * ‖h‖ + ε / 3 * ‖h‖ + ε / 3 * ‖h‖ = ε * ‖h‖ := by ring
    linarith
end P_tII_6_5
alias tII_6_5 := P_tII_6_5.tII_6_5

/- II.6.6a: A differentiable curve near a point -/
namespace P_tII_6_6a
theorem tII_6_6a (n : ℕ) (γ : ℝ → Rn n) (t₀ : ℝ) (v : Rn n) (hγ : ∀ i, HasDer Set.univ (fun t => γ t i) t₀ (v i)) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ t, |t - t₀| < δ → ‖γ t - γ t₀ - (t - t₀) • v‖ ≤ ε * |t - t₀| := by
  -- Introduce the per-coordinate tolerance e = ε / (n + 1) as a variable with a defining equation.
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = ε / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- The coordinate tolerance e is positive.
  have he : 0 < e := by
    rw [he_def]
    positivity
  -- Each coordinate has a radius on which its error is at most e * |t - t₀|.
  have hP : ∀ i : Fin n, ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      |γ t i - γ t₀ i - (t - t₀) * v i| ≤ e * |t - t₀| := by
    intro i
    have hlim := hγ i
    change FunLim Set.univ (fun t => (γ t i - γ t₀ i) / (t - t₀)) t₀ (v i) at hlim
    obtain ⟨η, hη, hquot⟩ := hlim e he
    refine ⟨η, hη, ?_⟩
    intro t hdist
    by_cases ht : t = t₀
    · -- At t = t₀ both sides are zero.
      rw [ht]
      simp
    · -- Away from t₀, the difference quotient is within e of v i.
      have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
      have hq : |(γ t i - γ t₀ i) / (t - t₀) - v i| < e :=
        hquot t (Set.mem_univ t) ht hdist
      -- Rewrite the coordinate error as (t - t₀) times the quotient error.
      have hres : γ t i - γ t₀ i - (t - t₀) * v i
          = (t - t₀) * ((γ t i - γ t₀ i) / (t - t₀) - v i) := by
        field_simp <;> ring
      -- Take absolute values and use the quotient bound.
      rw [hres, abs_mul, mul_comm e]
      exact le_of_lt (mul_lt_mul_of_pos_left hq (abs_pos.mpr hne))
  -- A smaller positive radius keeps the coordinate estimate.
  have hm : ∀ (i : Fin n) (δ δ' : ℝ), 0 < δ' → δ' ≤ δ →
      (∀ t : ℝ, |t - t₀| < δ → |γ t i - γ t₀ i - (t - t₀) * v i| ≤ e * |t - t₀|) →
      (∀ t : ℝ, |t - t₀| < δ' → |γ t i - γ t₀ i - (t - t₀) * v i| ≤ e * |t - t₀|) := by
    intro i δ δ' _ hle hPi t ht
    exact hPi t (lt_of_lt_of_le ht hle)
  -- One radius works for all coordinates at once.
  obtain ⟨δ, hδ, hall⟩ := tII_4_0f n
    (fun i δ => ∀ t : ℝ, |t - t₀| < δ → |γ t i - γ t₀ i - (t - t₀) * v i| ≤ e * |t - t₀|) hP hm
  refine ⟨δ, hδ, ?_⟩
  intro t hdist
  -- Each coordinate of γ t - γ t₀ - (t - t₀) • v is bounded by e * |t - t₀|.
  have hcoordbound : ∀ i : Fin n,
      |(γ t - γ t₀ - (t - t₀) • v) i| ≤ e * |t - t₀| := by
    intro i
    have h1 := (tII_4_1 n (γ t) (γ t₀) (t - t₀)).2.1 i
    have h2 := (tII_4_1 n (γ t - γ t₀) ((t - t₀) • v) (t - t₀)).2.1 i
    have h3 := (tII_4_1 n v v (t - t₀)).2.2.1 i
    rw [h2, h1, h3]
    exact hall i t hdist
  -- The n coordinate tolerances add up to n * e, which is at most ε.
  have hratio : (n : ℝ) * e ≤ ε := by
    rw [he_def, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [mul_nonneg hε.le (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  -- Combine: the norm is at most the sum of absolute coordinates, which is at most n * e * |t - t₀|.
  calc ‖γ t - γ t₀ - (t - t₀) • v‖
      ≤ ∑ i : Fin n, |(γ t - γ t₀ - (t - t₀) • v) i| :=
        (tII_4_2 n (γ t - γ t₀ - (t - t₀) • v)).2
    _ ≤ ∑ i : Fin n, e * |t - t₀| :=
        Finset.sum_le_sum (fun i _ => hcoordbound i)
    _ = (n : ℝ) * (e * |t - t₀|) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((n : ℝ) * e) * |t - t₀| := by ring
    _ ≤ ε * |t - t₀| :=
        mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
end P_tII_6_6a
alias tII_6_6a := P_tII_6_6a.tII_6_6a

/- II.6.6b: The derivative as a linear approximation -/
namespace P_tII_6_6b
theorem tII_6_6b (f : ℝ → ℝ) (t₀ d : ℝ) : HasDer Set.univ f t₀ d ↔ ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → |f t - f t₀ - (t - t₀) * d| ≤ ε * |t - t₀| := by
  constructor
  · intro h
    unfold HasDer FunLim at h
    intro ε hε
    rcases h ε hε with ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, ?_⟩
    intro t ht
    by_cases hne : t = t₀
    · -- At t = t₀ both sides vanish.
      subst hne
      simp
    · -- The distance |t - t₀| is positive.
      have hdist : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      -- The derivative limit bounds the difference quotient.
      have hq : |(f t - f t₀) / (t - t₀) - d| < ε :=
        hbound t (Set.mem_univ t) hne ht
      have hne' : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
      -- The quotient difference equals the linear-approximation error divided by t - t₀.
      have hid :
          (f t - f t₀) / (t - t₀) - d =
            (f t - f t₀ - (t - t₀) * d) / (t - t₀) := by
        field_simp <;> ring
      -- Taking absolute values turns the quotient into an absolute value divided by the distance.
      rw [hid, abs_div] at hq
      -- Multiplying through by the positive distance gives the desired bound.
      have hstrict :
          |f t - f t₀ - (t - t₀) * d| < ε * |t - t₀| :=
        (div_lt_iff₀ hdist).mp hq
      exact le_of_lt hstrict
  · intro h
    unfold HasDer FunLim
    intro ε hε
    -- Half the tolerance is still positive.
    have hhalf : 0 < ε / 2 := by linarith
    rcases h (ε / 2) hhalf with ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, ?_⟩
    intro t _ hne ht
    show |(f t - f t₀) / (t - t₀) - d| < ε
    -- The distance from t to t₀ is positive.
    have hdist : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    -- The linear-approximation bound controls the error by ε/2 times the distance.
    have hlin : |f t - f t₀ - (t - t₀) * d| ≤ (ε / 2) * |t - t₀| :=
      hbound t ht
    have hne' : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
    -- Same algebraic identity as in the other direction.
    have hid :
        (f t - f t₀) / (t - t₀) - d =
          (f t - f t₀ - (t - t₀) * d) / (t - t₀) := by
      field_simp <;> ring
    -- Rewrite the quotient error and reduce to a bound on the linear error.
    rw [hid, abs_div, div_lt_iff₀ hdist]
    -- Since ε/2 · distance < ε · distance, the bound follows.
    nlinarith [mul_pos hε hdist, hlin]
end P_tII_6_6b
alias tII_6_6b := P_tII_6_6b.tII_6_6b

/- II.6.6: Chain rule along a curve -/
namespace P_tII_6_6
theorem tII_6_6 (n : ℕ) (f : Rn n → ℝ) (γ : ℝ → Rn n) (t₀ : ℝ) (v g : Rn n) (hγ : ∀ i, HasDer Set.univ (fun t => γ t i) t₀ (v i)) (hf : HasGrad f (γ t₀) g) : HasDer Set.univ (fun t => f (γ t)) t₀ (dot g v) := by
  -- Reduce the claim to the epsilon-delta form of the derivative.
  apply (tII_6_6b (fun t => f (γ t)) t₀ (dot g v)).2
  intro ε hε
  -- Basic nonnegativity and positivity facts about the norms.
  have hG : 0 ≤ ‖g‖ := norm_nonneg g
  have hV : 0 ≤ ‖v‖ := norm_nonneg v
  have hGp : 0 < ‖g‖ + 1 := by linarith
  have hVp : 0 < ‖v‖ + 1 := by linarith
  have hVne : ‖v‖ + 1 ≠ 0 := hVp.ne'
  -- Choose the two error tolerances e₁ (for the curve) and e₂ (for the gradient).
  obtain ⟨e₁, he₁def⟩ : ∃ e : ℝ, e = min 1 (ε / (2 * (‖g‖ + 1))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂def⟩ : ∃ e : ℝ, e = ε / (2 * (‖v‖ + 1)) := ⟨_, rfl⟩
  -- The tolerance e₁ is positive.
  have he₁pos : 0 < e₁ := by
    rw [he₁def]
    exact lt_min one_pos (div_pos hε (by linarith))
  -- The tolerance e₁ is at most 1.
  have he₁le : e₁ ≤ 1 := by
    rw [he₁def]
    exact min_le_left _ _
  -- The tolerance e₂ is positive.
  have he₂pos : 0 < e₂ := by
    rw [he₂def]
    exact div_pos hε (by linarith)
  -- The product ‖g‖ * e₁ is at most ε/2.
  have he₁G : ‖g‖ * e₁ ≤ ε / 2 := by
    have h1' : e₁ ≤ ε / (2 * (‖g‖ + 1)) := by
      rw [he₁def]
      exact min_le_right _ _
    have key : e₁ * (2 * (‖g‖ + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp h1'
    nlinarith [key, he₁pos, hG]
  -- The product e₂ * (‖v‖ + 1) equals ε/2.
  have key2 : e₂ * (2 * (‖v‖ + 1)) = ε := by
    rw [he₂def]
    field_simp
  have key3 : e₂ * (‖v‖ + 1) = ε / 2 := by
    linarith [key2]
  -- Get the curve tolerance radius δ₁ from the first-order curve estimate.
  obtain ⟨δ₁, hδ₁pos, hcurve⟩ := tII_6_6a n γ t₀ v hγ e₁ he₁pos
  -- Get the gradient radius δ₂ from the gradient estimate.
  obtain ⟨δ₂, hδ₂pos, hgrad⟩ := hf e₂ he₂pos
  -- The final radius is the minimum of the two radii.
  have hδpos : 0 < min δ₁ (δ₂ / (‖v‖ + 1)) := lt_min hδ₁pos (div_pos hδ₂pos hVp)
  refine ⟨min δ₁ (δ₂ / (‖v‖ + 1)), hδpos, ?_⟩
  intro t ht
  show |f (γ t) - f (γ t₀) - (t - t₀) * dot g v| ≤ ε * |t - t₀|
  -- Both radius conditions hold for |t - t₀|.
  have ht₁ : |t - t₀| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t - t₀| < δ₂ / (‖v‖ + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  -- Introduce the increment h = γ t - γ t₀ and the remainder w = h - (t - t₀) • v.
  obtain ⟨h, hh⟩ : ∃ h : Rn n, h = γ t - γ t₀ := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Rn n, w = γ t - γ t₀ - (t - t₀) • v := ⟨_, rfl⟩
  -- Split the increment into its linear part and the remainder.
  have hdec : h = (t - t₀) • v + w := by
    rw [hh, hwdef]
    abel
  -- The remainder is at most e₁ times the parameter increment.
  have hwb : ‖w‖ ≤ e₁ * |t - t₀| := by
    rw [hwdef]
    exact hcurve t ht₁
  -- The norm of the linear part is |t - t₀| * ‖v‖.
  have hnorm_smul : ‖(t - t₀) • v‖ = |t - t₀| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  -- Since e₁ ≤ 1, the remainder contributes at most |t - t₀|.
  have h2 : e₁ * |t - t₀| ≤ |t - t₀| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he₁le) (abs_nonneg (t - t₀))]
  -- Triangle inequality gives a uniform bound ‖h‖ ≤ (‖v‖ + 1) * |t - t₀|.
  have h1 : ‖h‖ ≤ ‖(t - t₀) • v‖ + ‖w‖ := by
    rw [hdec]
    exact tII_4_4 n _ _
  have hhb : ‖h‖ ≤ (‖v‖ + 1) * |t - t₀| := by
    nlinarith [h1, hnorm_smul, hwb, h2]
  -- The increment is smaller than δ₂, so the gradient estimate applies.
  have hnlt : ‖h‖ < δ₂ :=
    calc ‖h‖ ≤ (‖v‖ + 1) * |t - t₀| := hhb
      _ < (‖v‖ + 1) * (δ₂ / (‖v‖ + 1)) := mul_lt_mul_of_pos_left ht₂ hVp
      _ = δ₂ := by field_simp
  -- Gradient estimate for the increment h.
  have hgerr : |f (γ t₀ + h) - f (γ t₀) - dot g h| ≤ e₂ * ‖h‖ := hgrad h hnlt
  -- The inner product splits along the decomposition of h.
  have hdot : dot g h = (t - t₀) * dot g v + dot g w := by
    rw [hdec, (tII_4_1d n g ((t - t₀) • v) w (t - t₀)).2.2.2.1,
      (tII_4_1d n g v w (t - t₀)).2.2.2.2.1]
  -- The curve value is γ t₀ plus the increment h.
  have hcv : γ t = γ t₀ + h := by
    rw [hh]
    abel
  -- Rewrite the target as the gradient remainder plus the remainder term.
  have hid : f (γ t) - f (γ t₀) - (t - t₀) * dot g v
      = (f (γ t₀ + h) - f (γ t₀) - dot g h) + dot g w := by
    rw [hcv, hdot]
    ring
  -- The gradient remainder is at most ε/2 times |t - t₀|.
  have hA2 : e₂ * ((‖v‖ + 1) * |t - t₀|) = ε / 2 * |t - t₀| := by
    rw [← mul_assoc, key3]
  have hA : e₂ * ‖h‖ ≤ ε / 2 * |t - t₀| := by
    have h6 := mul_le_mul_of_nonneg_left hhb he₂pos.le
    linarith [hA2]
  -- The inner product with the remainder is at most ε/2 times |t - t₀|.
  have hW : |dot g w| ≤ ε / 2 * |t - t₀| := by
    have h7 := tII_4_3 n g w
    have h3 := mul_le_mul_of_nonneg_left hwb hG
    have h4 : ‖g‖ * (e₁ * |t - t₀|) = (‖g‖ * e₁) * |t - t₀| := by ring
    have h5 : (‖g‖ * e₁) * |t - t₀| ≤ ε / 2 * |t - t₀| :=
      mul_le_mul_of_nonneg_right he₁G (abs_nonneg _)
    linarith
  -- Combine the two bounds with the triangle inequality.
  rw [hid]
  calc |(f (γ t₀ + h) - f (γ t₀) - dot g h) + dot g w|
      ≤ |f (γ t₀ + h) - f (γ t₀) - dot g h| + |dot g w| := abs_add_le _ _
    _ ≤ e₂ * ‖h‖ + ε / 2 * |t - t₀| := add_le_add hgerr hW
    _ ≤ ε / 2 * |t - t₀| + ε / 2 * |t - t₀| := by linarith [hA]
    _ = ε * |t - t₀| := by ring
end P_tII_6_6
alias tII_6_6 := P_tII_6_6.tII_6_6

/- II.6.7a: One radius for all components -/
namespace P_tII_6_7a
theorem tII_6_7a (n m : ℕ) (f : Rn n → Rn m) (x : Rn n) (J : Fin m → Rn n) (hf : HasJac f x J) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h, ‖h‖ < δ → ∀ i, |f (x + h) i - f x i - dot (J i) h| ≤ ε * ‖h‖ := by
  let P : Fin m → ℝ → Prop :=
    fun i δ => ∀ h : Rn n, ‖h‖ < δ →
      |f (x + h) i - f x i - dot (J i) h| ≤ ε * ‖h‖
  -- Each component has a radius from differentiability.
  have hP : ∀ i, ∃ δ > 0, P i δ := by
    intro i
    exact hf i ε hε
  -- A radius remains valid when it is decreased.
  have hmono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ' := by
    intro i δ δ' hδ' hle hbound h hh
    exact hbound h (lt_of_lt_of_le hh hle)
  -- Choose one radius that works for every component.
  obtain ⟨δ, hδ, hbound⟩ := tII_4_0f m P hP hmono
  exact ⟨δ, hδ, fun h hh i => hbound i h hh⟩
end P_tII_6_7a
alias tII_6_7a := P_tII_6_7a.tII_6_7a

/- II.6.7b: The increment of a differentiable map -/
namespace P_tII_6_7b
theorem tII_6_7b (n m : ℕ) (f : Rn n → Rn m) (x : Rn n) (J : Fin m → Rn n) (hf : HasJac f x J) : ∃ δ > 0, ∀ h, ‖h‖ < δ → ‖f (x + h) - f x‖ ≤ (∑ i, (‖J i‖ + 1)) * ‖h‖ := by
  -- Obtain a uniform coordinate remainder bound with error tolerance one.
  obtain ⟨δ, hδpos, hδ⟩ := tII_6_7a n m f x J hf 1 (by norm_num)
  refine ⟨δ, hδpos, ?_⟩
  intro h hh
  -- Bound each coordinate of the increment.
  have hcoord : ∀ i, |(f (x + h) - f x) i| ≤ (‖J i‖ + 1) * ‖h‖ := by
    intro i
    -- The coordinate of a difference is the difference of the coordinates.
    have hsub : (f (x + h) - f x) i = f (x + h) i - f x i :=
      (tII_4_1 m (f (x + h)) (f x) 1).2.1 i
    -- The remainder in coordinate i is bounded by ‖h‖.
    have hrem : |f (x + h) i - f x i - dot (J i) h| ≤ ‖h‖ := by
      have := hδ h hh i
      rw [one_mul] at this
      exact this
    -- The linear term is bounded by ‖J i‖ * ‖h‖.
    have hdot : |dot (J i) h| ≤ ‖J i‖ * ‖h‖ := tII_4_3 n (J i) h
    -- Write the coordinate as remainder plus linear term.
    have hk : (f (x + h) - f x) i = (f (x + h) i - f x i - dot (J i) h) + dot (J i) h := by
      rw [hsub]; ring
    -- Apply the triangle inequality and the two bounds.
    have htri := abs_add_le (f (x + h) i - f x i - dot (J i) h) (dot (J i) h)
    have hfac : (‖J i‖ + 1) * ‖h‖ = ‖h‖ + ‖J i‖ * ‖h‖ := by ring
    rw [hk, hfac]
    linarith
  -- Sum the coordinate bounds.
  have hsum : ∑ i, |(f (x + h) - f x) i| ≤ ∑ i, ((‖J i‖ + 1) * ‖h‖) :=
    Finset.sum_le_sum (fun i _ => hcoord i)
  -- The norm is at most the sum of the absolute values of the coordinates.
  calc ‖f (x + h) - f x‖ ≤ ∑ i, |(f (x + h) - f x) i| := (tII_4_2 m (f (x + h) - f x)).2
    _ ≤ ∑ i, ((‖J i‖ + 1) * ‖h‖) := hsum
    _ = (∑ i, (‖J i‖ + 1)) * ‖h‖ := by rw [Finset.sum_mul]
end P_tII_6_7b
alias tII_6_7b := P_tII_6_7b.tII_6_7b

/- II.6.7c: The inner product with a linear combination -/
namespace P_tII_6_7c
theorem tII_6_7c (n m : ℕ) (J : Fin m → Rn n) (w : Rn m) (h : Rn n) : dot (∑ i, w i • J i) h = ∑ i, w i * dot (J i) h := by
  -- Expand the inner product and the coordinates of the linear combination.
  have h1 : dot (∑ i, w i • J i) h =
      ∑ k : Fin n, (∑ i : Fin m, w i * J i k) * h k := by
    simp [dot]
  -- Distribute multiplication by each coordinate of h.
  have h2 : (∑ k : Fin n, (∑ i : Fin m, w i * J i k) * h k) =
      ∑ k : Fin n, ∑ i : Fin m, w i * (J i k * h k) := by
    simp_rw [Finset.sum_mul, mul_assoc]
  -- Exchange the order of the two finite sums.
  have h3 : (∑ k : Fin n, ∑ i : Fin m, w i * (J i k * h k)) =
      ∑ i : Fin m, ∑ k : Fin n, w i * (J i k * h k) := by
    rw [Finset.sum_comm]
  -- Factor each coefficient out of the inner sum and fold the inner product.
  have h4 : (∑ i : Fin m, ∑ k : Fin n, w i * (J i k * h k)) =
      ∑ i : Fin m, w i * dot (J i) h := by
    simp [dot, Finset.mul_sum]
  exact h1.trans (h2.trans (h3.trans h4))
end P_tII_6_7c
alias tII_6_7c := P_tII_6_7c.tII_6_7c

/- II.6.7: Chain rule -/
namespace P_tII_6_7
theorem tII_6_7 (n m : ℕ) (f : Rn n → Rn m) (g : Rn m → ℝ) (x : Rn n) (J : Fin m → Rn n) (w : Rn m) (hf : HasJac f x J) (hg : HasGrad g (f x) w) : HasGrad (fun y => g (f y)) x (∑ i, w i • J i) := by
  intro ε hε
  -- Abbreviate the two constants from the hint.
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ i, (‖J i‖ + 1) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ i, |w i| := ⟨_, rfl⟩
  -- C and A are nonnegative, since they are sums of nonnegative terms.
  have hC : 0 ≤ C := by
    rw [hCdef]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  -- Tolerances for the outer function and the inner linear part.
  obtain ⟨eta, hetadef⟩ : ∃ eta : ℝ, eta = ε / (2 * (C + 1)) := ⟨_, rfl⟩
  obtain ⟨rho, hrhodef⟩ : ∃ rho : ℝ, rho = ε / (2 * (A + 1)) := ⟨_, rfl⟩
  have heta : 0 < eta := by
    rw [hetadef]
    exact div_pos hε (by linarith)
  have hrho : 0 < rho := by
    rw [hrhodef]
    exact div_pos hε (by linarith)
  -- Clearing denominators in the two tolerances.
  have hne1 : (2 * (C + 1)) ≠ 0 := (by linarith : (0:ℝ) < 2 * (C + 1)).ne'
  have hne2 : (2 * (A + 1)) ≠ 0 := (by linarith : (0:ℝ) < 2 * (A + 1)).ne'
  have hetaM : eta * (2 * (C + 1)) = ε := by
    rw [hetadef]
    field_simp
  have hrhoM : rho * (2 * (A + 1)) = ε := by
    rw [hrhodef]
    field_simp
  -- Each error coefficient is at most ε/2.
  have hetaC : eta * C ≤ ε / 2 := by nlinarith [hetaM, heta]
  have hArho : A * rho ≤ ε / 2 := by nlinarith [hrhoM, hrho]
  -- Obtain the three radii.
  obtain ⟨δg, hδg, hgBound⟩ := hg eta heta
  obtain ⟨δf, hδf, hfBound⟩ := tII_6_7b n m f x J hf
  obtain ⟨δlin, hδlin, hlin⟩ := tII_6_7a n m f x J hf rho hrho
  have hCpos : 0 < C + 1 := by linarith
  refine ⟨min δlin (min δf (δg / (C + 1))), lt_min hδlin (lt_min hδf (div_pos hδg hCpos)), ?_⟩
  intro h hh
  have hhlin : ‖h‖ < δlin := lt_of_lt_of_le hh (min_le_left _ _)
  have hhf : ‖h‖ < δf :=
    lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhr : ‖h‖ < δg / (C + 1) :=
    lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Write f (x + h) = f x + k with k the increment of the inner function.
  obtain ⟨k, hkdef⟩ : ∃ k : Rn m, f (x + h) = f x + k := ⟨f (x + h) - f x, by abel⟩
  have hkeq : k = f (x + h) - f x := by
    rw [hkdef]
    abel
  -- Coordinates of k are the coordinate differences of f.
  have hki : ∀ i, k i = f (x + h) i - f x i := by
    intro i
    rw [hkeq]
    exact (tII_4_1 m _ _ 1).2.1 i
  -- The norm of k is at most C times the norm of h.
  have hknorm : ‖k‖ ≤ C * ‖h‖ := by
    rw [hkeq, hCdef]
    exact hfBound h hhf
  -- The norm of k is below the radius for the outer function.
  have hkg : ‖k‖ < δg := by
    have h1 : ‖h‖ * (C + 1) < δg := (lt_div_iff₀ hCpos).mp hhr
    have h2 : C * ‖h‖ ≤ ‖h‖ * (C + 1) := by nlinarith [norm_nonneg h]
    linarith
  -- The outer remainder at the increment k.
  have hgk := hgBound k hkg
  -- Each inner coordinate remainder is at most rho times the norm of h.
  have hcoord : ∀ i, |k i - dot (J i) h| ≤ rho * ‖h‖ := by
    intro i
    rw [hki i]
    exact hlin h hhlin i
  -- Rewrite the dot product as a sum of coordinate terms.
  have hdot : ∑ i, w i * k i - ∑ i, w i * dot (J i) h
      = ∑ i, w i * (k i - dot (J i) h) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdk : dot w k = ∑ i, w i * k i := rfl
  -- Split the remainder into the outer part and the inner part.
  have hsplit :
      g (f x + k) - g (f x) - ∑ i, w i * dot (J i) h =
        (g (f x + k) - g (f x) - dot w k) + ∑ i, w i * (k i - dot (J i) h) := by
    rw [hdk]
    linarith [hdot]
  -- The inner part is bounded by A times rho times the norm of h.
  have hQ : |∑ i, w i * (k i - dot (J i) h)| ≤ A * (rho * ‖h‖) := by
    calc |∑ i, w i * (k i - dot (J i) h)|
        ≤ ∑ i, |w i * (k i - dot (J i) h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * (rho * ‖h‖) :=
          Finset.sum_le_sum (fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _))
      _ = A * (rho * ‖h‖) := by
          rw [hAdef, Finset.sum_mul]
  -- Bound the outer part by eta times C times the norm of h.
  have e1 : eta * ‖k‖ ≤ (eta * C) * ‖h‖ := by
    calc eta * ‖k‖ ≤ eta * (C * ‖h‖) := mul_le_mul_of_nonneg_left hknorm heta.le
      _ = (eta * C) * ‖h‖ := by ring
  have e3 : (eta * C) * ‖h‖ ≤ ε / 2 * ‖h‖ :=
    mul_le_mul_of_nonneg_right hetaC (norm_nonneg h)
  have e4 : A * (rho * ‖h‖) ≤ ε / 2 * ‖h‖ := by
    calc A * (rho * ‖h‖) = (A * rho) * ‖h‖ := by ring
      _ ≤ ε / 2 * ‖h‖ := mul_le_mul_of_nonneg_right hArho (norm_nonneg h)
  -- Combine the two bounds with the triangle inequality.
  show |g (f (x + h)) - g (f x) - dot (∑ i, w i • J i) h| ≤ ε * ‖h‖
  rw [hkdef, tII_6_7c n m J w h, hsplit]
  have key := abs_add_le (g (f x + k) - g (f x) - dot w k) (∑ i, w i * (k i - dot (J i) h))
  linarith [key, hgk, hQ, e1, e3, e4]
end P_tII_6_7
alias tII_6_7 := P_tII_6_7.tII_6_7

/- II.6.8: The gradient points in the direction of steepest ascent -/
namespace P_tII_6_8
theorem tII_6_8 (n : ℕ) (f : Rn n → ℝ) (x g : Rn n) (hg : HasGrad f x g) (hne : g ≠ 0) : (∀ v, ‖v‖ = 1 → dot g v ≤ ‖g‖) ∧ HasDir f x (‖g‖⁻¹ • g) ‖g‖ := by
  constructor
  · -- Cauchy–Schwarz: the inner product is at most the product of the norms, and ‖v‖ = 1.
    intro v hv
    have hbound : |dot g v| ≤ ‖g‖ * ‖v‖ := tII_4_3 n g v
    calc
      dot g v ≤ |dot g v| := le_abs_self _
      _ ≤ ‖g‖ * ‖v‖ := hbound
      _ = ‖g‖ := by rw [hv, mul_one]
  · -- The gradient is nonzero, so its norm is positive and hence nonzero.
    have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hne
    have hn : ‖g‖ ≠ 0 := ne_of_gt hpos
    -- Scaling rule: dot g (c • g) = c * dot g g.
    obtain ⟨_, _, _, _, hscale, _⟩ := tII_4_1d n g g g (‖g‖⁻¹)
    -- The squared norm equals the inner product of g with itself.
    obtain ⟨_, _, _, _, hnorm2⟩ := tII_4_1 n g g 0
    have hgg : dot g g = ‖g‖ ^ 2 := hnorm2.symm
    -- The inner product of g with the unit vector g / ‖g‖ equals ‖g‖.
    have hvalue : dot g (‖g‖⁻¹ • g) = ‖g‖ := by
      calc
        dot g (‖g‖⁻¹ • g) = ‖g‖⁻¹ * dot g g := hscale
        _ = ‖g‖⁻¹ * ‖g‖ ^ 2 := by rw [hgg]
        _ = ‖g‖ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    -- The directional derivative along v equals dot g v, by the earlier theorem.
    have hdir : HasDir f x (‖g‖⁻¹ • g) (dot g (‖g‖⁻¹ • g)) :=
      (tII_6_3 n f x g hg).1 (‖g‖⁻¹ • g)
    rw [hvalue] at hdir
    exact hdir
end P_tII_6_8
alias tII_6_8 := P_tII_6_8.tII_6_8

/- II.6.9: Mean value theorem on a segment -/
namespace P_tII_6_9
lemma affineHasDer (c d x₀ : ℝ) :
    HasDer Set.univ (fun t => c + t * d) x₀ d := by
  unfold HasDer FunLim
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x _ hne _
  dsimp only
  have hne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  -- The difference quotient of a affine function is exactly its slope d.
  have hq : (c + x * d - (c + x₀ * d)) / (x - x₀) = d := by
    rw [div_eq_iff hne']
    ring
  rw [hq]
  simpa using hε

theorem tII_6_9 (n : ℕ) (f : Rn n → ℝ) (G : Rn n → Rn n) (a b : Rn n) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → HasGrad f (a + t • (b - a)) (G (a + t • (b - a)))) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f b - f a = dot (G (a + t • (b - a))) (b - a) := by
  let φ : ℝ → ℝ := fun t => f (a + t • (b - a))

  -- The gradient hypothesis gives the derivative of φ along the segment.
  have hder (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      HasDer Set.univ φ t (dot (G (a + t • (b - a))) (b - a)) := by
    -- Each coordinate of the segment is affine in the parameter.
    have hcoords : ∀ i, HasDer Set.univ
        (fun s => (a + s • (b - a)) i) t ((b - a) i) := by
      intro i
      have hcoord : ∀ s : ℝ, (a + s • (b - a)) i = a i + s * (b - a) i := fun s => by
        rw [(tII_4_1 n a (s • (b - a)) s).1 i, (tII_4_1 n (b - a) (b - a) s).2.2.1 i]
      have e : (fun s => (a + s • (b - a)) i) = (fun s => a i + s * (b - a) i) :=
        funext hcoord
      rw [e]
      exact affineHasDer (a i) ((b - a) i) t
    -- Chain rule along the segment.
    exact tII_6_6 n f (fun s => a + s • (b - a)) t (b - a)
      (G (a + t • (b - a))) hcoords (h t ht0 ht1)

  -- φ is continuous on the closed segment [0, 1].
  have hcont : ContOn (Set.Icc (0 : ℝ) 1) φ := by
    intro x hx
    have hcx := t4_1_2 Set.univ φ x
      (dot (G (a + x • (b - a))) (b - a)) (hder x hx.1 hx.2)
    exact (t4_1_0m Set.univ (Set.Icc (0 : ℝ) 1)
      (Set.subset_univ _) φ x
      (dot (G (a + x • (b - a))) (b - a))).1 hcx

  -- φ is differentiable on the open segment (0, 1).
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDer (Set.Icc (0 : ℝ) 1) φ x
        (dot (G (a + x • (b - a))) (b - a)) := by
    intro x hx
    exact (t4_1_0m Set.univ (Set.Icc (0 : ℝ) 1)
      (Set.subset_univ _) φ x
      (dot (G (a + x • (b - a))) (b - a))).2
        (hder x (le_of_lt hx.1) (le_of_lt hx.2))

  -- Mean value theorem for φ on [0, 1].
  obtain ⟨ξ, hξ, hmean⟩ :=
    t4_3_4 0 1 (by norm_num) φ
      (fun t => dot (G (a + t • (b - a))) (b - a)) hcont hdiff

  -- The endpoint values of φ are f a and f b.
  have hzero : φ 0 = f a := by
    show f (a + (0 : ℝ) • (b - a)) = f a
    rw [zero_smul, add_zero]
  have hone : φ 1 = f b := by
    show f (a + (1 : ℝ) • (b - a)) = f b
    rw [one_smul, show a + (b - a) = b by abel]

  -- Rewrite the mean value identity in terms of f a and f b.
  have hmean2 : dot (G (a + ξ • (b - a))) (b - a) = (φ 1 - φ 0) / (1 - 0) := hmean
  have h1 : (φ 1 - φ 0) / (1 - 0) = φ 1 - φ 0 := by norm_num
  rw [h1, hone, hzero] at hmean2

  refine ⟨ξ, hξ, ?_⟩
  exact hmean2.symm
end P_tII_6_9
alias tII_6_9 := P_tII_6_9.tII_6_9

/- II.6.10: Functions with zero gradient on a convex set are constant -/
namespace P_tII_6_10
theorem tII_6_10 (n : ℕ) (S : Set (Rn n)) (hS : ConvexR S) (f : Rn n → ℝ) (h : ∀ x ∈ S, HasGrad f x 0) (x y : Rn n) (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  -- The gradient is zero at every point on the segment from x to y.
  have hgrad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      HasGrad f (x + t • (y - x)) (0 : Rn n) := by
    intro t ht0 ht1
    have hmem : x + t • (y - x) ∈ S := hS x hx y hy t ht0 ht1
    exact h _ hmem
  -- The mean-value theorem gives the difference in function values.
  have hmv := tII_6_9 n f (fun _ : Rn n => (0 : Rn n)) x y hgrad
  rcases hmv with ⟨t, ht, heq⟩
  -- The inner product with the zero gradient is zero.
  have hdiff : f y - f x = 0 := by
    simpa [dot] using heq
  -- Therefore the function values at x and y are equal.
  linarith
end P_tII_6_10
alias tII_6_10 := P_tII_6_10.tII_6_10

/- II.6.10b: Functions with zero gradient are constant along polygons -/
namespace P_tII_6_10b
theorem tII_6_10b (n : ℕ) (S : Set (Rn n)) (f : Rn n → ℝ) (h : ∀ x ∈ S, HasGrad f x 0) (p : ℕ → Rn n) (N : ℕ) (hp : ∀ k < N, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p k + t • (p (k + 1) - p k) ∈ S) : f (p 0) = f (p N) := by
  induction N with
  | zero =>
      -- With zero segments, both endpoints are the same point.
      simp
  | succ N ih =>
      -- By the induction hypothesis, the values at p 0 and p N agree.
      have hprev : f (p 0) = f (p N) :=
        ih (fun k hk => hp k (by omega))
      -- On the last segment, the mean value identity gives f (p (N+1)) - f (p N) = dot G (p (N+1) - p N).
      have hstep : f (p N) = f (p (N + 1)) := by
        obtain ⟨t, ht, heq⟩ :=
          tII_6_9 n f (fun _ => (0 : Rn n)) (p N) (p (N + 1)) (by
            intro t ht0 ht1
            exact h (p N + t • (p (N + 1) - p N))
              (hp N (by omega) t ht0 ht1))
        -- The difference of endpoint values is zero, since the inner product with the zero gradient vanishes.
        have key : f (p (N + 1)) - f (p N) = 0 := by
          rw [heq]
          simp [dot]
        linarith
      -- Chaining the previous segments with the last one proves the result.
      exact hprev.trans hstep
end P_tII_6_10b
alias tII_6_10b := P_tII_6_10b.tII_6_10b

/- II.6.11a: The second difference and a mixed derivative -/
namespace P_tII_6_11a
theorem tII_6_11a (f fx fxy : ℝ → ℝ → ℝ) (a b r h : ℝ) (hh : 0 < h) (hr : h < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y)) : ∃ x y, |x - a| ≤ h ∧ |y - b| ≤ h ∧ f (a + h) (b + h) - f (a + h) b - f a (b + h) + f a b = h ^ 2 * fxy x y := by
  let φ : ℝ → ℝ := fun s => f s (b + h) + ((-1) * f s b + 0 * s)
  let φ' : ℝ → ℝ := fun s => fx s (b + h) + ((-1) * fx s b + 0)
  -- The endpoints of the first interval are ordered.
  have hab : a ≤ a + h := by linarith
  -- The interval bounds simplify to the usual bounds.
  have hmin : min a (a + h) = a := min_eq_left hab
  have hmax : max a (a + h) = a + h := max_eq_right hab
  -- The endpoint values of the second variable lie within radius r.
  have hbh : |(b + h) - b| < r := by
    rw [show (b + h) - b = h by ring, abs_of_pos hh]
    exact hr
  have hbb : |b - b| < r := by
    rw [sub_self, abs_zero]
    linarith
  -- The mixed function has derivative φ' throughout the first interval.
  have hφ : ∀ t, min a (a + h) ≤ t → t ≤ max a (a + h) →
      HasDer Set.univ φ t (φ' t) := by
    intro t hlow hhigh
    rw [hmin] at hlow
    rw [hmax] at hhigh
    have htclose : |t - a| < r := by
      have htbound : |t - a| ≤ h := by
        apply abs_le.mpr
        constructor <;> linarith
      exact lt_of_le_of_lt htbound hr
    have hdtop := hd t (b + h) htclose hbh
    have hdbot := hd t b htclose hbb
    exact t4_1_4a Set.univ
      (fun s => f s (b + h))
      (fun s => (-1) * f s b + 0 * s)
      t (fx t (b + h)) ((-1) * fx t b + 0)
      hdtop.1
      (t4_1_0n Set.univ (fun s => f s b) t (fx t b) (-1) 0 hdbot.1)
  -- Apply the mean value theorem in the first variable.
  obtain ⟨ξ, hξmin, hξmax, hmean⟩ :=
    tII_6_0m φ φ' a (a + h) hφ
  -- The selected first coordinate lies within distance h of a.
  have hξlo : a ≤ ξ := by
    rw [hmin] at hξmin
    exact hξmin
  have hξhi : ξ ≤ a + h := by
    rw [hmax] at hξmax
    exact hξmax
  have hξabs : |ξ - a| ≤ h := by
    apply abs_le.mpr
    constructor <;> linarith
  -- The endpoints of the second interval are ordered.
  have hbbound : b ≤ b + h := by linarith
  have hminb : min b (b + h) = b := min_eq_left hbbound
  have hmaxb : max b (b + h) = b + h := max_eq_right hbbound
  -- The second function has derivative fxy ξ t at each t in that interval.
  have hsecond : ∀ t, min b (b + h) ≤ t → t ≤ max b (b + h) →
      HasDer Set.univ (fun s => fx ξ s) t (fxy ξ t) := by
    intro t hlow hhigh
    rw [hminb] at hlow
    rw [hmaxb] at hhigh
    have htclose : |t - b| < r := by
      have htbound : |t - b| ≤ h := by
        apply abs_le.mpr
        constructor <;> linarith
      exact lt_of_le_of_lt htbound hr
    have hξclose : |ξ - a| < r := lt_of_le_of_lt hξabs hr
    exact (hd ξ t hξclose htclose).2
  -- Apply the mean value theorem in the second variable.
  obtain ⟨η, hηmin, hηmax, hmean2⟩ :=
    tII_6_0m (fun s => fx ξ s) (fun s => fxy ξ s) b (b + h) hsecond
  -- The selected second coordinate lies within distance h of b.
  have hηlo : b ≤ η := by
    rw [hminb] at hηmin
    exact hηmin
  have hηhi : η ≤ b + h := by
    rw [hmaxb] at hηmax
    exact hηmax
  have hηabs : |η - b| ≤ h := by
    apply abs_le.mpr
    constructor <;> linarith
  -- The first mean-value equality is the second difference.
  have hfirst :
      f (a + h) (b + h) - f (a + h) b - f a (b + h) + f a b =
        (fx ξ (b + h) - fx ξ b) * h := by
    calc
      _ = (f (a + h) (b + h) + ((-1) * f (a + h) b + 0 * (a + h))) -
          (f a (b + h) + ((-1) * f a b + 0 * a)) := by ring
      _ = (fx ξ (b + h) + ((-1) * fx ξ b + 0)) * ((a + h) - a) := by
        exact hmean
      _ = (fx ξ (b + h) - fx ξ b) * h := by ring
  -- The second mean-value equality supplies the mixed derivative.
  have hfx :
      fx ξ (b + h) - fx ξ b = fxy ξ η * h := by
    calc
      fx ξ (b + h) - fx ξ b = fxy ξ η * ((b + h) - b) := hmean2
      _ = fxy ξ η * h := by ring
  -- Combining the two equalities gives the desired identity.
  refine ⟨ξ, η, hξabs, hηabs, ?_⟩
  rw [hfirst, hfx]
  ring
end P_tII_6_11a
alias tII_6_11a := P_tII_6_11a.tII_6_11a

/- II.6.11: Schwarz's theorem on mixed derivatives -/
namespace P_tII_6_11
theorem tII_6_11 (f fx fy fxy fyx : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (h : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y)) (h₁ : Cts2 fxy a b) (h₂ : Cts2 fyx a b) : fxy a b = fyx a b := by
  -- Assume the mixed derivatives differ.
  by_contra hne
  have hneq : fxy a b ≠ fyx a b := by
    intro heq
    exact hne heq
  -- Their absolute difference is positive.
  have hc : 0 < |fxy a b - fyx a b| := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr hneq
  let c : ℝ := |fxy a b - fyx a b|
  have hc' : 0 < c := by
    exact hc
  -- Choose continuity radii for an error less than half this difference.
  rcases h₁ (c / 2) (by linarith) with ⟨δ₁, hδ₁, hcont₁⟩
  rcases h₂ (c / 2) (by linarith) with ⟨δ₂, hδ₂, hcont₂⟩
  -- Take a positive step smaller than all three radii.
  let k : ℝ := min r (min δ₁ δ₂) / 2
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hkr : k < r := by
    have hm : min r (min δ₁ δ₂) ≤ r := min_le_left _ _
    dsimp [k]
    linarith
  have hkδ₁ : k < δ₁ := by
    have hm : min r (min δ₁ δ₂) ≤ δ₁ :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [k]
    linarith
  have hkδ₂ : k < δ₂ := by
    have hm : min r (min δ₁ δ₂) ≤ δ₂ :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [k]
    linarith
  -- The hypotheses provide derivatives for the first rectangle.
  have hd₁ : ∀ x y, |x - a| < r → |y - b| < r →
      HasDer Set.univ (fun s => f s y) x (fx x y) ∧
      HasDer Set.univ (fun t => fx x t) y (fxy x y) := by
    intro x y hx hy
    have hh := h x y hx hy
    exact ⟨hh.1, hh.2.2.1⟩
  -- The same hypotheses provide derivatives for the transposed rectangle.
  have hd₂ : ∀ x y, |x - b| < r → |y - a| < r →
      HasDer Set.univ (fun s => f y s) x (fy y x) ∧
      HasDer Set.univ (fun t => fy t x) y (fyx y x) := by
    intro x y hx hy
    have hh := h y x hy hx
    exact ⟨hh.2.1, hh.2.2.2⟩
  -- The rectangle identity for f gives a point controlled by fxy.
  rcases tII_6_11a f fx fxy a b r k hk hkr hd₁ with
    ⟨x, y, hx, hy, hrect₁⟩
  -- The transposed rectangle identity gives a point controlled by fyx.
  rcases tII_6_11a (fun s t => f t s) (fun s t => fy t s)
      (fun s t => fyx t s) b a r k hk hkr hd₂ with
    ⟨u, v, hu, hv, hrect₂⟩
  -- The two rectangle expressions are equal, so the mixed derivative values agree.
  have hprod : k ^ 2 * (fxy x y - fyx v u) = 0 := by
    nlinarith [hrect₁, hrect₂]
  have hk2 : k ^ 2 ≠ 0 := by
    positivity
  have hmixed : fxy x y = fyx v u := by
    rcases mul_eq_zero.mp hprod with hz | hz
    · exact (hk2 hz).elim
    · linarith
  -- Continuity makes both values close to their values at (a,b).
  have hcx : |fxy x y - fxy a b| < c / 2 :=
    hcont₁ x y (lt_of_le_of_lt hx hkδ₁) (lt_of_le_of_lt hy hkδ₁)
  have hcy : |fyx v u - fyx a b| < c / 2 :=
    hcont₂ v u (lt_of_le_of_lt hv hkδ₂) (lt_of_le_of_lt hu hkδ₂)
  -- The first continuity estimate also bounds the reversed difference.
  have hcx' : |fxy a b - fyx v u| < c / 2 := by
    calc
      |fxy a b - fyx v u| = |fxy a b - fxy x y| := by rw [← hmixed]
      _ = |fxy x y - fxy a b| := abs_sub_comm _ _
      _ < c / 2 := hcx
  -- The triangle inequality contradicts the definition of c.
  have htri := abs_sub_le (fxy a b) (fyx v u) (fyx a b)
  change |fxy a b - fyx a b| ≤
      |fxy a b - fyx v u| + |fyx v u - fyx a b| at htri
  dsimp [c] at hc'
  linarith
end P_tII_6_11
alias tII_6_11 := P_tII_6_11.tII_6_11

/- II.6.12a: The coordinates of a straight line -/
namespace P_tII_6_12a
theorem tII_6_12a (n : ℕ) (a h : Rn n) (t₀ : ℝ) (i : Fin n) : HasDer Set.univ (fun t => (a + t • h) i) t₀ (h i) := by
  change FunLim Set.univ (fun t => ((a + t • h) i - (a + t₀ • h) i) / (t - t₀)) t₀ (h i)
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x hx hxne hdist
  -- The coordinate of the line at x has the expected scalar form.
  have hcoord : (a + x • h) i = a i + x * h i := by
    simp
  -- The coordinate of the line at t₀ has the expected scalar form.
  have hcoord₀ : (a + t₀ • h) i = a i + t₀ * h i := by
    simp
  -- The difference quotient equals the slope h i whenever x ≠ t₀.
  have hquot : ((a + x • h) i - (a + t₀ • h) i) / (x - t₀) = h i := by
    rw [hcoord, hcoord₀]
    have hden : x - t₀ ≠ 0 := sub_ne_zero.mpr hxne
    field_simp [hden] <;> ring
  -- Beta-reduce the goal so the quotient appears syntactically.
  show |((a + x • h) i - (a + t₀ • h) i) / (x - t₀) - h i| < ε
  -- The quotient minus the slope is zero, so the distance is zero, which is below ε.
  rw [hquot, sub_self, abs_zero]
  exact hε
end P_tII_6_12a
alias tII_6_12a := P_tII_6_12a.tII_6_12a

/- II.6.12d: The derivative along a straight line -/
namespace P_tII_6_12d
theorem tII_6_12d (n : ℕ) (f : Rn n → ℝ) (a h g : Rn n) (t : ℝ) (hf : HasGrad f (a + t • h) g) : HasDer Set.univ (fun s => f (a + s • h)) t (dot g h) := by
  -- Each coordinate of the line has derivative given by the corresponding coordinate of h.
  have hγ : ∀ i, HasDer Set.univ (fun s => (a + s • h) i) t (h i) := by
    intro i
    exact tII_6_12a n a h t i
  exact tII_6_6 n f (fun s => a + s • h) t h g hγ hf
end P_tII_6_12d
alias tII_6_12d := P_tII_6_12d.tII_6_12d

/- II.6.12b: Taylor's formula of order two between 0 and 1 -/
namespace P_tII_6_12b
theorem tII_6_12b (φ ψ χ : ℝ → ℝ) (h₁ : ∀ t, -1 ≤ t → t ≤ 1 → HasDer Set.univ φ t (ψ t)) (h₂ : ∀ t, -1 ≤ t → t ≤ 1 → HasDer Set.univ ψ t (χ t)) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, φ 1 = φ 0 + ψ 0 + 1 / 2 * χ θ := by
  let I : Set ℝ := Set.Icc (-1) 1
  let F : ℕ → ℝ → ℝ := fun k => if k = 0 then φ else if k = 1 then ψ else χ
  -- The closed interval is an interval.
  have hI : IsInterval I := by
    intro x hx y hy z hxz hzy
    exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
  -- Zero lies in the interval.
  have hzero : (0 : ℝ) ∈ I := by
    norm_num [I]
  -- One lies in the interval.
  have hone : (1 : ℝ) ∈ I := by
    norm_num [I]
  -- The two required derivatives hold throughout the interval.
  have hF : ∀ k ≤ 1, ∀ x ∈ I, HasDer I (F k) x (F (k + 1) x) := by
    intro k hk x hx
    interval_cases k
    · have hder := (t4_1_0m Set.univ I (Set.subset_univ I) φ x (ψ x)).2
        (h₁ x (by linarith [hx.1]) (by linarith [hx.2]))
      simpa [F] using hder
    · have hder := (t4_1_0m Set.univ I (Set.subset_univ I) ψ x (χ x)).2
        (h₂ x (by linarith [hx.1]) (by linarith [hx.2]))
      simpa [F] using hder
  -- Taylor's theorem gives the formula at some interior point.
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    t4_7_4 1 I hI F hF 0 1 hzero hone (by norm_num)
  -- The point lies strictly between zero and one.
  have hξ' : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa using hξ
  -- Simplifying Taylor's formula gives the desired equality.
  norm_num [F, Finset.sum_range_succ, Nat.factorial] at hTaylor
  refine ⟨ξ, hξ', ?_⟩
  linarith [hTaylor]
end P_tII_6_12b
alias tII_6_12b := P_tII_6_12b.tII_6_12b

/- II.6.12c: The derivative of a finite sum -/
namespace P_tII_6_12c
theorem tII_6_12c (n : ℕ) (F : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (t₀ : ℝ) (h : ∀ i, HasDer Set.univ (F i) t₀ (d i)) : HasDer Set.univ (fun t => ∑ i, F i t) t₀ (∑ i, d i) := by
  induction n with
  | zero =>
      -- For no summands, the sum is identically 0, so every difference quotient is 0.
      unfold HasDer FunLim
      intro ε hε
      refine ⟨1, one_pos, ?_⟩
      intro x _ _ _
      simpa using hε
  | succ n ih =>
      -- The tail sum over the remaining n indices has the sum of the tail derivatives.
      have htail : HasDer Set.univ (fun t => ∑ i : Fin n, F i.succ t) t₀
          (∑ i : Fin n, d i.succ) := by
        apply ih
        intro i
        exact h i.succ
      -- The first summand has its stated derivative.
      have hfirst : HasDer Set.univ (F 0) t₀ (d 0) := h 0
      -- Adding the first summand and the tail gives the derivative of the full sum.
      have key : HasDer Set.univ (fun t => F 0 t + ∑ i : Fin n, F i.succ t) t₀
          (d 0 + ∑ i : Fin n, d i.succ) :=
        t4_1_4a Set.univ (F 0) (fun t => ∑ i : Fin n, F i.succ t) t₀
          (d 0) (∑ i : Fin n, d i.succ) hfirst htail
      -- Splitting off the first index in the function sum.
      have e1 : (fun t => ∑ i : Fin (n + 1), F i t)
          = (fun t => F 0 t + ∑ i : Fin n, F i.succ t) := by
        funext t
        rw [Fin.sum_univ_succ]
      -- Splitting off the first index in the derivative sum.
      have e2 : ∑ i : Fin (n + 1), d i = d 0 + ∑ i : Fin n, d i.succ :=
        Fin.sum_univ_succ d
      rw [e1, e2]
      exact key
end P_tII_6_12c
alias tII_6_12c := P_tII_6_12c.tII_6_12c

/- II.6.12: Taylor's formula of order two -/
namespace P_tII_6_12
theorem tII_6_12 (n : ℕ) (f : Rn n → ℝ) (G : Rn n → Rn n) (H : Rn n → Fin n → Rn n) (a h : Rn n) (hG : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → HasGrad f (a + t • h) (G (a + t • h))) (hH : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → ∀ i, HasGrad (fun y => G y i) (a + t • h) (H (a + t • h) i)) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, f (a + h) = f a + dot (G a) h + 1 / 2 * ∑ i, h i * dot (H (a + θ • h) i) h := by
  let φ : ℝ → ℝ := fun t => f (a + t • h)
  let ψ : ℝ → ℝ := fun t => dot (G (a + t • h)) h
  let χ : ℝ → ℝ := fun t => ∑ i, h i * dot (H (a + t • h) i) h

  -- The path through f has derivative given by its gradient.
  have hφ : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → HasDer Set.univ φ t (ψ t) := by
    intro t ht₁ ht₂
    have hg : HasGrad f (a + t • h) (G (a + t • h)) := hG t ht₁ ht₂
    have hd := tII_6_12d n f a h (G (a + t • h)) t hg
    simpa [φ, ψ] using hd

  -- Each component of the gradient path has the indicated derivative.
  have hcomponents :
      ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
        ∀ i, HasDer Set.univ
          (fun s => h i * G (a + s • h) i) t
          (h i * dot (H (a + t • h) i) h) := by
    intro t ht₁ ht₂ i
    have hd : HasDer Set.univ
        (fun s => (fun y => G y i) (a + s • h)) t
        (dot (H (a + t • h) i) h) :=
      tII_6_12d n (fun y => G y i) a h (H (a + t • h) i) t
        (hH t ht₁ ht₂ i)
    have hs := t4_1_0n Set.univ
      (fun s => G (a + s • h) i) t
      (dot (H (a + t • h) i) h) (h i) 0 hd
    simpa using hs

  -- The sum of the scaled components has derivative χ.
  have hψ : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → HasDer Set.univ ψ t (χ t) := by
    intro t ht₁ ht₂
    have hs := tII_6_12c n
      (fun i s => h i * G (a + s • h) i)
      (fun i => h i * dot (H (a + t • h) i) h) t
      (hcomponents t ht₁ ht₂)
    simpa [ψ, χ, dot, mul_comm] using hs

  -- The one-variable Taylor formula gives an intermediate point.
  obtain ⟨θ, hθ, heq⟩ := tII_6_12b φ ψ χ hφ hψ
  refine ⟨θ, hθ, ?_⟩
  simpa [φ, ψ, χ] using heq
end P_tII_6_12
alias tII_6_12 := P_tII_6_12.tII_6_12

/- II.6.13: At a local extremum the gradient is zero -/
namespace P_tII_6_13
theorem tII_6_13 (n : ℕ) (f : Rn n → ℝ) (x g : Rn n) (r : ℝ) (hr : 0 < r) (hg : HasGrad f x g) (h : (∀ y, ‖y - x‖ < r → f x ≤ f y) ∨ ∀ y, ‖y - x‖ < r → f y ≤ f x) : g = 0 := by
  -- Each unit vector has norm one.
  have hunitnorm (i : Fin n) : ‖unit i‖ = 1 := by
    have hnormsq := (tII_4_1 n (unit i) (unit i) 1).2.2.2.2
    have hdot : dot (unit i) (unit i) = 1 := by
      first
        | simp [dot, unit, EuclideanSpace.single_apply]
        | simp [dot, unit]
    nlinarith [norm_nonneg (unit i), hnormsq]
  -- Moving along the unit vector by t changes the point by distance |t|.
  have hdist (i : Fin n) (t : ℝ) : ‖(x + t • unit i) - x‖ = |t| := by
    have hv : (x + t • unit i) - x = t • unit i := by
      abel
    rw [hv, norm_smul, hunitnorm i]
    simp
  -- For each coordinate i, the one-variable curve has a local extremum at 0.
  have key : ∀ i : Fin n, g i = 0 := by
    intro i
    have hext :
        (∀ t ∈ Set.Ioo (0 - r) (0 + r), f (x + t • unit i) ≤ f (x + (0:ℝ) • unit i)) ∨
        (∀ t ∈ Set.Ioo (0 - r) (0 + r), f (x + (0:ℝ) • unit i) ≤ f (x + t • unit i)) := by
      rcases h with hmin | hmax
      · right
        intro t ht
        have htabs : |t| < r := by
          rw [abs_lt]
          rcases ht with ⟨hlt, hgt⟩
          constructor <;> linarith
        have hy := hmin (x + t • unit i) (by rw [hdist i t]; exact htabs)
        simpa using hy
      · left
        intro t ht
        have htabs : |t| < r := by
          rw [abs_lt]
          rcases ht with ⟨hlt, hgt⟩
          constructor <;> linarith
        have hy := hmax (x + t • unit i) (by rw [hdist i t]; exact htabs)
        simpa using hy
    -- The derivative of the curve at 0 is g i.
    have hder : HasDer Set.univ (fun t => f (x + t • unit i)) 0 (g i) :=
      (tII_6_3 n f x g hg).2 i
    -- A derivative at a local extremum vanishes.
    exact t4_3_1 Set.univ (fun t => f (x + t • unit i)) 0 (g i) r hr
      (fun t _ => Set.mem_univ t) hext hder
  -- All coordinates vanish, so the gradient is zero.
  ext i
  simp [key i]
end P_tII_6_13
alias tII_6_13 := P_tII_6_13.tII_6_13

/- II.6.14a: A positive quadratic form is bounded below on the sphere -/
namespace P_tII_6_14a
lemma tII_6_14a_q_smul (n : ℕ) (Q : Fin n → Rn n) (h : Rn n) (c : ℝ) :
    (∑ i, (c • h) i * dot (Q i) (c • h)) =
      c ^ 2 * (∑ i, h i * dot (Q i) h) := by
  classical
  have hcoord (x : Rn n) : ∀ i, (c • x) i = c * x i :=
    (tII_4_1 n x x c).2.2.1
  have hdot (i : Fin n) :
      dot (Q i) (c • h) = c * dot (Q i) h := by
    unfold dot
    calc
      ∑ j, (Q i) j * (c • h) j =
          ∑ j, c * ((Q i) j * h j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hcoord h j]
            ring
      _ = c * ∑ j, (Q i) j * h j := by rw [Finset.mul_sum]
  calc
    ∑ i, (c • h) i * dot (Q i) (c • h) =
        ∑ i, (c * h i) * (c * dot (Q i) h) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcoord h i, hdot i]
    _ = c ^ 2 * ∑ i, h i * dot (Q i) h := by
          rw [show c ^ 2 = c * c by ring, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring

theorem tII_6_14a (n : ℕ) (Q : Fin n → Rn n) (hQ : ∀ h : Rn n, h ≠ 0 → 0 < ∑ i, h i * dot (Q i) h) : ∃ m > 0, ∀ h : Rn n, m * ‖h‖ ^ 2 ≤ ∑ i, h i * dot (Q i) h := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro h
    have hh : h = 0 := Subsingleton.elim _ _
    subst h
    simp [dot]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hnpos⟩
    -- there is a nonzero vector in ℝⁿ (the basis vector e₀)
    have hex : ∃ e : Rn n, e ≠ 0 := by
      first
      | (refine ⟨WithLp.toLp 2 (Pi.single i₀ (1:ℝ)), ?_⟩
         intro heq
         have h1 := congrArg (fun x : Rn n => x i₀) heq
         simp at h1)
      | (refine ⟨EuclideanSpace.single i₀ (1:ℝ), ?_⟩
         intro heq
         have h1 := congrArg (fun x : Rn n => x i₀) heq
         simp at h1)
    obtain ⟨e, he⟩ := hex
    have henorm : 0 < ‖e‖ := norm_pos_iff.mpr he
    -- normalise e to get a point of the unit sphere
    obtain ⟨u, hudef⟩ : ∃ u : Rn n, u = ‖e‖⁻¹ • e := ⟨_, rfl⟩
    have hunorm : ‖u‖ = 1 := by
      first
      | rw [hudef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos henorm, inv_mul_cancel₀ henorm.ne']
      | simp [hudef, norm_smul, henorm.ne']
    -- the unit sphere S is closed
    let S : Set (Rn n) := {x | ‖x‖ = 1}
    have hSclosed : ClosedR S := by
      rw [tII_4_9]
      intro x l hx hseq
      have hnormconv : ∀ ε > 0, ∃ N, ∀ k ≥ N, |‖x k‖ - ‖l‖| < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hseq ε hε
        refine ⟨N, ?_⟩
        intro k hk
        have hle := abs_norm_sub_norm_le (x k) l
        exact lt_of_le_of_lt hle (hN k hk)
      by_contra hne
      have hl1 : ‖l‖ ≠ 1 := hne
      have habs : 0 < |‖l‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hl1)
      obtain ⟨N, hN⟩ := hnormconv |‖l‖ - 1| habs
      have hlt := hN N le_rfl
      have hxN : ‖x N‖ = 1 := hx N
      rw [hxN, abs_sub_comm] at hlt
      exact lt_irrefl _ hlt
    -- the unit sphere is bounded
    have hSbdd : BddR S := by
      refine ⟨1, ?_⟩
      intro x hx
      exact le_of_eq (hx : ‖x‖ = 1)
    have hSne : S.Nonempty := ⟨u, hunorm⟩
    -- the map x ↦ ∑ xᵢ (Q i · x) is continuous
    have hcont : Continuous (fun x : Rn n => ∑ i, x i * dot (Q i) x) := by
      first
      | fun_prop
      | (unfold dot; fun_prop)
      | continuity
    -- so it is continuous on S
    have hcts : CtsOn S (fun x : Rn n => ∑ i, x i * dot (Q i) x) := by
      intro x _ ε hε
      obtain ⟨δ, hδ, hmap⟩ := Metric.continuous_iff.mp hcont x ε hε
      refine ⟨δ, hδ, fun y _ hy => ?_⟩
      have h2 := hmap y (by rw [dist_eq_norm]; exact hy)
      rw [dist_eq_norm] at h2
      exact h2
    -- a compact sphere gives a minimiser p of the form on S
    obtain ⟨p, hp, q, hq, hmin⟩ :=
      tII_5_7 n S hSclosed hSbdd hSne (fun x : Rn n => ∑ i, x i * dot (Q i) x) hcts
    have hp1 : ‖p‖ = 1 := hp
    -- the minimum value is positive, since p ≠ 0
    have hmpos : 0 < ∑ i, p i * dot (Q i) p := by
      apply hQ p
      intro hp0
      rw [hp0, norm_zero] at hp1
      norm_num at hp1
    refine ⟨∑ i, p i * dot (Q i) p, hmpos, ?_⟩
    intro h
    by_cases hh : h = 0
    · -- the zero vector: both sides are 0
      subst hh
      simp
    · have hhnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
      have hne : ‖h‖ ≠ 0 := hhnorm.ne'
      -- rescale h to a unit vector v = ‖h‖⁻¹ • h
      have hvnorm : ‖‖h‖⁻¹ • h‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hhnorm, inv_mul_cancel₀ hne]
      -- minimality of p gives the bound for v
      have hminv : ∑ i, p i * dot (Q i) p ≤ ∑ i, (‖h‖⁻¹ • h) i * dot (Q i) (‖h‖⁻¹ • h) :=
        (hmin _ hvnorm).1
      -- the quadratic form scales by ‖h‖⁻¹ ^ 2
      have hscale := tII_6_14a_q_smul n Q h ‖h‖⁻¹
      rw [hscale] at hminv
      -- (‖h‖⁻¹)^2 * ‖h‖^2 = 1
      have hc : (‖h‖⁻¹) ^ 2 * ‖h‖ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
      have hmul := mul_le_mul_of_nonneg_left hminv (sq_nonneg ‖h‖)
      have key : ∀ s : ℝ, ‖h‖ ^ 2 * ((‖h‖⁻¹) ^ 2 * s) = s := by
        intro s
        calc ‖h‖ ^ 2 * ((‖h‖⁻¹) ^ 2 * s) = ((‖h‖⁻¹) ^ 2 * ‖h‖ ^ 2) * s := by ring
          _ = s := by rw [hc, one_mul]
      -- combine the inequalities
      calc (∑ i, p i * dot (Q i) p) * ‖h‖ ^ 2
          = ‖h‖ ^ 2 * ∑ i, p i * dot (Q i) p := by ring
        _ ≤ ‖h‖ ^ 2 * ((‖h‖⁻¹) ^ 2 * ∑ i, h i * dot (Q i) h) := hmul
        _ = ∑ i, h i * dot (Q i) h := key _
end P_tII_6_14a
alias tII_6_14a := P_tII_6_14a.tII_6_14a

/- II.6.14: Sufficient condition for a local minimum -/
namespace P_tII_6_14
lemma tII_dot_sub_left {n : ℕ} (x y z : Rn n) : dot (x - y) z = dot x z - dot y z := by
  unfold dot
  simp [sub_mul, Finset.sum_sub_distrib]

theorem tII_6_14 (n : ℕ) (f : Rn n → ℝ) (G : Rn n → Rn n) (H : Rn n → Fin n → Rn n) (a : Rn n) (r : ℝ) (hr : 0 < r) (hG : ∀ x, ‖x - a‖ < r → HasGrad f x (G x)) (hH : ∀ x, ‖x - a‖ < r → ∀ i, HasGrad (fun y => G y i) x (H x i)) (hc : ∀ i, CtsAt Set.univ (fun x => H x i) a) (h0 : G a = 0) (hpos : ∀ h : Rn n, h ≠ 0 → 0 < ∑ i, h i * dot (H a i) h) : ∃ δ > 0, ∀ x, x ≠ a → ‖x - a‖ < δ → f a < f x := by
  -- Step 1: a uniform lower bound m > 0 for the quadratic form of the Hessian at a
  obtain ⟨m, hm, hmQ⟩ := tII_6_14a n (H a) hpos
  -- Step 2: choose a tolerance ε with n·ε ≤ m/2
  have hn1 : (0:ℝ) < 2 * ((n:ℝ) + 1) := by positivity
  obtain ⟨ε, hεdef, hεpos⟩ : ∃ ε : ℝ, ε * (2 * ((n:ℝ) + 1)) = m ∧ 0 < ε :=
    ⟨m / (2 * ((n:ℝ) + 1)), by field_simp [hn1.ne'], div_pos hm hn1⟩
  have hεn : (n:ℝ) * ε ≤ m / 2 := by
    nlinarith [hεdef, hεpos]
  -- Step 3: near a, every entry H x i is within ε of H a i
  have hev : ∀ᶠ x in nhds a, ∀ i, ‖H x i - H a i‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨d, hd, hi⟩ := hc i ε hεpos
    rw [Metric.eventually_nhds_iff]
    refine ⟨d, hd, ?_⟩
    intro y hy
    exact hi y (Set.mem_univ _) (by rw [← dist_eq_norm]; exact hy)
  obtain ⟨δ1, hδ1, hball⟩ := Metric.eventually_nhds_iff.mp hev
  -- Step 4: take x = a + h with h small
  refine ⟨min r δ1, lt_min hr hδ1, ?_⟩
  intro x hxa hx
  obtain ⟨h, rfl⟩ : ∃ h, x = a + h := ⟨x - a, by abel⟩
  have e : a + h - a = h := by abel
  rw [e] at hx
  have hhr : ‖h‖ < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hhδ : ‖h‖ < δ1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hh0 : h ≠ 0 := by
    intro hh
    apply hxa
    rw [hh, add_zero]
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  -- Points a + t•h on the segment are no farther from a than ‖h‖
  have hsmall : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → ‖a + t • h - a‖ ≤ ‖h‖ := by
    intro t ht1 ht2
    have e2 : a + t • h - a = t • h := by abel
    rw [e2, norm_smul, Real.norm_eq_abs]
    have habs : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
    nlinarith [norm_nonneg h, abs_nonneg t]
  -- Step 5: Taylor expansion of f along the segment from a to a + h
  obtain ⟨θ, hθ, hT⟩ := tII_6_12 n f G H a h
    (fun t ht1 ht2 => hG (a + t • h) (lt_of_le_of_lt (hsmall t ht1 ht2) hhr))
    (fun t ht1 ht2 i => hH (a + t • h) (lt_of_le_of_lt (hsmall t ht1 ht2) hhr) i)
  obtain ⟨hθ0, hθ1⟩ := hθ
  -- The intermediate point a + θ•h is within δ1 of a
  have hyδ : ‖a + θ • h - a‖ < δ1 := lt_of_le_of_lt (hsmall θ (by linarith) (by linarith)) hhδ
  have hHε : ∀ i, ‖H (a + θ • h) i - H a i‖ < ε :=
    hball (show dist (a + θ • h) a < δ1 by rw [dist_eq_norm]; exact hyδ)
  -- Step 6: bound each term of the error sum
  have hterm : ∀ i : Fin n, |h i * dot (H (a + θ • h) i - H a i) h| ≤ ε * ‖h‖ ^ 2 := by
    intro i
    rw [abs_mul]
    have h1 : |h i| ≤ ‖h‖ := (tII_4_2 n h).1 i
    have h2 : |dot (H (a + θ • h) i - H a i) h| ≤ ε * ‖h‖ :=
      le_trans (tII_4_3 n _ h) (mul_le_mul_of_nonneg_right (hHε i).le (norm_nonneg h))
    have h3 : |h i| * |dot (H (a + θ • h) i - H a i) h| ≤ ‖h‖ * (ε * ‖h‖) :=
      mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have h4 : ‖h‖ * (ε * ‖h‖) = ε * ‖h‖ ^ 2 := by ring
    linarith [h3, h4]
  -- Step 7: sum the error bounds; n·ε‖h‖² ≤ (m/2)‖h‖²
  have hsum1 : |∑ i, h i * dot (H (a + θ • h) i - H a i) h|
      ≤ ∑ i, |h i * dot (H (a + θ • h) i - H a i) h| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum2 : ∑ i, |h i * dot (H (a + θ • h) i - H a i) h|
      ≤ ∑ _i : Fin n, ε * ‖h‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsum3 : ∑ _i : Fin n, ε * ‖h‖ ^ 2 = (n:ℝ) * (ε * ‖h‖ ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum4 : (n:ℝ) * (ε * ‖h‖ ^ 2) ≤ m / 2 * ‖h‖ ^ 2 := by
    have e3 : (n:ℝ) * (ε * ‖h‖ ^ 2) = ((n:ℝ) * ε) * ‖h‖ ^ 2 := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right hεn (sq_nonneg _)
  have hsum5 : m / 2 * ‖h‖ ^ 2 = m * ‖h‖ ^ 2 / 2 := by ring
  have hbound : |∑ i, h i * dot (H (a + θ • h) i - H a i) h| ≤ m * ‖h‖ ^ 2 / 2 := by
    linarith [hsum1, hsum2, hsum3, hsum4, hsum5]
  -- Step 8: split the Hessian sum at a plus the error term
  have hsplit : ∑ i, h i * dot (H (a + θ • h) i) h
      = ∑ i, h i * dot (H a i) h + ∑ i, h i * dot (H (a + θ • h) i - H a i) h := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [tII_dot_sub_left]
    ring
  -- Step 9: the Hessian sum at a is at least m‖h‖²
  have hQ : m * ‖h‖ ^ 2 ≤ ∑ i, h i * dot (H a i) h := hmQ h
  have hEl := (abs_le.mp hbound).1
  have hS : m * ‖h‖ ^ 2 / 2 ≤ ∑ i, h i * dot (H (a + θ • h) i) h := by
    linarith [hsplit, hQ, hEl]
  -- Step 10: the gradient term vanishes at a, so the Taylor formula gives f(a+h) - f a = S/2
  have hd0 : dot (G a) h = 0 := by
    rw [h0]
    simp [dot]
  have hfinal : f (a + h) - f a = 1 / 2 * ∑ i, h i * dot (H (a + θ • h) i) h := by
    linarith [hT, hd0]
  -- Step 11: conclude f a < f (a + h)
  have hpos2 : 0 < m * ‖h‖ ^ 2 := mul_pos hm (pow_pos hnorm 2)
  linarith [hfinal, hS, hpos2]
end P_tII_6_14
alias tII_6_14 := P_tII_6_14.tII_6_14

/- II.6.14d: The quadratic form depends continuously on the point -/
namespace P_tII_6_14d
-- Helper: the dot product is symmetric (from the earlier algebra facts).
theorem dot_symm_aux {n : ℕ} (x y : Rn n) : dot x y = dot y x :=
  (tII_4_1d n x y y 0).1

theorem tII_6_14d (n : ℕ) (H : Rn n → Fin n → Rn n) (a u : Rn n) (hc : ∀ i, CtsAt Set.univ (fun x => H x i) a) (η : ℝ) (hη : 0 < η) : ∃ ρ > 0, ∀ x, ‖x - a‖ < ρ → |∑ i, u i * dot (H x i) u - ∑ i, u i * dot (H a i) u| < η := by
  -- Introduce K = (∑ |u i|) * ‖u‖ as a plain real variable with its defining equation.
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (∑ i, |u i|) * ‖u‖ := ⟨_, rfl⟩

  -- K is nonnegative, being a product of nonnegative sums and norms.
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (norm_nonneg _)

  -- K + 1 is strictly positive.
  have hpos : 0 < K + 1 := by linarith

  -- Introduce the tolerance e = η / (K + 1).
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = η / (K + 1) := ⟨_, rfl⟩

  -- The tolerance e is positive.
  have he : 0 < e := by
    rw [hedef]
    exact div_pos hη hpos

  -- Multiplying e by K + 1 gives exactly η.
  have heq : e * (K + 1) = η := by
    rw [hedef]
    have hden : K + 1 ≠ 0 := hpos.ne'
    field_simp

  -- Hence e * K is strictly less than η.
  have heK : e * K < η := by
    nlinarith [heq, he]

  -- Each component has a continuity radius for the tolerance e.
  have hP : ∀ i, ∃ δ > 0,
      ∀ x, ‖x - a‖ < δ → ‖H x i - H a i‖ ≤ e := by
    intro i
    obtain ⟨δ, hδ, hcont⟩ := hc i e he
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    have hlt : ‖H x i - H a i‖ < e :=
      hcont x (Set.mem_univ x) hx
    exact le_of_lt hlt

  -- A smaller radius keeps the componentwise bound.
  have hmono : ∀ i δ δ', 0 < δ' → δ' ≤ δ →
      (∀ x, ‖x - a‖ < δ → ‖H x i - H a i‖ ≤ e) →
      (∀ x, ‖x - a‖ < δ' → ‖H x i - H a i‖ ≤ e) := by
    intro i δ δ' hδ' hle hbound x hx
    exact hbound x (lt_of_lt_of_le hx hle)

  -- One common radius ρ works for all components.
  obtain ⟨ρ, hρ, hr⟩ := tII_4_0f n
    (fun i δ => ∀ x, ‖x - a‖ < δ → ‖H x i - H a i‖ ≤ e) hP hmono

  refine ⟨ρ, hρ, ?_⟩
  intro x hx

  -- The dot product with u distributes over the difference H x i - H a i.
  have hdot : ∀ i, dot (H x i - H a i) u = dot (H x i) u - dot (H a i) u := by
    intro i
    have h1 := (tII_4_1d n (H x i - H a i) u u 0).1
    have h2 := (tII_4_1d n u (H x i) (H a i) 0).2.2.2.2.2
    have h3 := (tII_4_1d n (H x i) u u 0).1
    have h4 := (tII_4_1d n (H a i) u u 0).1
    linarith

  -- The difference of the two sums is the sum of componentwise differences.
  have hdiff :
      (∑ i, u i * dot (H x i) u) - (∑ i, u i * dot (H a i) u) =
        ∑ i, u i * dot (H x i - H a i) u := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hdot i]
    ring

  -- The absolute value of that sum is at most e * K.
  have hsum :
      |∑ i, u i * dot (H x i - H a i) u| ≤ e * K := by
    calc
      |∑ i, u i * dot (H x i - H a i) u| ≤
          ∑ i, |u i * dot (H x i - H a i) u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |u i| * (e * ‖u‖) := by
        apply Finset.sum_le_sum
        intro i _
        have hnorm : ‖H x i - H a i‖ ≤ e := hr i x hx
        have hdotbound :
            |dot (H x i - H a i) u| ≤ e * ‖u‖ :=
          le_trans (tII_4_3 n (H x i - H a i) u)
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
        calc
          |u i * dot (H x i - H a i) u| =
              |u i| * |dot (H x i - H a i) u| := abs_mul _ _
          _ ≤ |u i| * (e * ‖u‖) :=
            mul_le_mul_of_nonneg_left hdotbound (abs_nonneg _)
      _ = e * K := by
        rw [hKdef, ← Finset.sum_mul]
        ring

  -- Conclude the strict bound using the difference identity.
  rw [hdiff]
  exact lt_of_le_of_lt hsum heK
end P_tII_6_14d
alias tII_6_14d := P_tII_6_14d.tII_6_14d

/- II.6.14e: The sign of the increment in one direction -/
namespace P_tII_6_14e
theorem tII_6_14e (n : ℕ) (f : Rn n → ℝ) (G : Rn n → Rn n) (H : Rn n → Fin n → Rn n) (a : Rn n) (r : ℝ) (hr : 0 < r) (hG : ∀ x, ‖x - a‖ < r → HasGrad f x (G x)) (hH : ∀ x, ‖x - a‖ < r → ∀ i, HasGrad (fun y => G y i) x (H x i)) (hc : ∀ i, CtsAt Set.univ (fun x => H x i) a) (h0 : G a = 0) (u : Rn n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hu : 0 < σ * ∑ i, u i * dot (H a i) u) (δ : ℝ) (hδ : 0 < δ) : ∃ x, ‖x - a‖ < δ ∧ 0 < σ * (f x - f a) := by
  -- Obtain a radius ρ on which the quadratic form stays close to its value at a.
  obtain ⟨ρ, hρpos, hρ⟩ := tII_6_14d n H a u hc (σ * ∑ i, u i * dot (H a i) u) hu
  -- Introduce a common radius m below δ, r and ρ.
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min δ (min r ρ) := ⟨_, rfl⟩
  -- The common radius is positive.
  have hm : 0 < m := by
    rw [hmdef]
    exact lt_min hδ (lt_min hr hρpos)
  -- The common radius is at most δ.
  have hmδ : m ≤ δ := by
    rw [hmdef]
    exact min_le_left _ _
  -- The common radius is at most r.
  have hmr : m ≤ r := by
    rw [hmdef]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  -- The common radius is at most ρ.
  have hmρ : m ≤ ρ := by
    rw [hmdef]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- Choose the step size t = m / (‖u‖ + 1).
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = m / (‖u‖ + 1) := ⟨_, rfl⟩
  -- The denominator is positive.
  have hu1 : (0 : ℝ) < ‖u‖ + 1 := by positivity
  have hne : ‖u‖ + 1 ≠ 0 := ne_of_gt hu1
  -- The step size satisfies t * (‖u‖ + 1) = m.
  have key : t * (‖u‖ + 1) = m := by
    rw [htdef]
    field_simp
  -- The step size is positive.
  have htpos : 0 < t := by
    rw [htdef]
    exact div_pos hm hu1
  -- The vector t • u has norm strictly less than m.
  have hnorm : ‖t • u‖ < m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    nlinarith [key, htpos, norm_nonneg u]
  -- Every point a + s • (t • u) with s in [-1, 1] is within ‖t • u‖ of a.
  have hseg_le : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → ‖a + s • (t • u) - a‖ ≤ ‖t • u‖ := by
    intro s hs1 hs2
    have habs : |s| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩
    have e : a + s • (t • u) - a = s • (t • u) := by abel
    rw [e, norm_smul, Real.norm_eq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (norm_nonneg (t • u))]
  -- Every such point is within r of a.
  have hseg_r : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → ‖a + s • (t • u) - a‖ < r := by
    intro s hs1 hs2
    exact lt_of_le_of_lt (hseg_le s hs1 hs2) (lt_of_lt_of_le hnorm hmr)
  -- Every such point is within ρ of a.
  have hseg_ρ : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → ‖a + s • (t • u) - a‖ < ρ := by
    intro s hs1 hs2
    exact lt_of_le_of_lt (hseg_le s hs1 hs2) (lt_of_lt_of_le hnorm hmρ)
  -- Apply the second-order Taylor formula along the segment from a to a + t • u.
  obtain ⟨θ, hθ, hT⟩ := tII_6_12 n f G H a (t • u)
    (fun s hs1 hs2 => hG _ (hseg_r s hs1 hs2))
    (fun s hs1 hs2 i => hH _ (hseg_r s hs1 hs2) i)
  -- The Taylor parameter θ lies in [-1, 1].
  have hθlo : -1 ≤ θ := by
    have := hθ.1
    linarith
  have hθhi : θ ≤ 1 := by
    have := hθ.2
    linarith
  -- The Taylor point lies within ρ of a.
  have hyρ : ‖a + θ • (t • u) - a‖ < ρ := hseg_ρ θ hθlo hθhi
  -- The coordinates of t • u are t * u i.
  have hcoord : ∀ i, (t • u) i = t * u i := fun i => (tII_4_1 n u u t).2.2.1 i
  -- The dot product with t • u pulls out t.
  have hdot : ∀ x i, dot (H x i) (t • u) = t * dot (H x i) u :=
    fun x i => (tII_4_1d n (H x i) u u t).2.2.2.2.1
  -- The gradient term at a vanishes.
  have hzero : dot (G a) (t • u) = 0 := by
    rw [h0]
    simp [dot]
  -- The quadratic sum in the Taylor formula equals t^2 times the form S at the Taylor point.
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i, u i * dot (H (a + θ • (t • u)) i) u := ⟨_, rfl⟩
  have hquad : ∑ i, (t • u) i * dot (H (a + θ • (t • u)) i) (t • u) = t ^ 2 * S := by
    rw [hSdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord i, hdot]
    ring
  -- The increment f(a + t • u) - f a equals (1/2) t^2 S.
  have hfx : f (a + t • u) - f a = 1 / 2 * (t ^ 2 * S) := by
    rw [hT, hzero, hquad]
    ring
  -- The form at the Taylor point is close to its value at a.
  have hρθ : |S - ∑ i, u i * dot (H a i) u| < σ * ∑ i, u i * dot (H a i) u := by
    rw [hSdef]
    exact hρ _ hyρ
  -- The point a + t • u lies within δ of a.
  have hdist : ‖a + t • u - a‖ < δ := by
    have e : a + t • u - a = t • u := by abel
    rw [e]
    exact lt_of_lt_of_le hnorm hmδ
  refine ⟨a + t • u, hdist, ?_⟩
  -- Conclude the sign of σ * (f(a + t • u) - f a) by cases on σ.
  rw [hfx]
  rcases hσ with rfl | rfl
  · -- Case σ = 1: S is positive.
    have hS0 : 0 < S := by
      have := (abs_lt.mp hρθ).1
      linarith
    have hprod : 0 < t ^ 2 * S := mul_pos (pow_pos htpos 2) hS0
    nlinarith [hprod]
  · -- Case σ = -1: S is negative.
    have hS0 : S < 0 := by
      have := (abs_lt.mp hρθ).2
      linarith
    have hprod : t ^ 2 * S < 0 := mul_neg_of_pos_of_neg (pow_pos htpos 2) hS0
    nlinarith [hprod]
end P_tII_6_14e
alias tII_6_14e := P_tII_6_14e.tII_6_14e

/- II.6.14c: Saddle points -/
namespace P_tII_6_14c
theorem tII_6_14c (n : ℕ) (f : Rn n → ℝ) (G : Rn n → Rn n) (H : Rn n → Fin n → Rn n) (a : Rn n) (r : ℝ) (hr : 0 < r) (hG : ∀ x, ‖x - a‖ < r → HasGrad f x (G x)) (hH : ∀ x, ‖x - a‖ < r → ∀ i, HasGrad (fun y => G y i) x (H x i)) (hc : ∀ i, CtsAt Set.univ (fun x => H x i) a) (h0 : G a = 0) (u v : Rn n) (hu : 0 < ∑ i, u i * dot (H a i) u) (hv : ∑ i, v i * dot (H a i) v < 0) : ∀ δ > 0, (∃ x, ‖x - a‖ < δ ∧ f a < f x) ∧ ∃ x, ‖x - a‖ < δ ∧ f x < f a := by
  intro δ hδ
  -- Positive curvature in direction u gives a nearby larger value.
  have hpos : 0 < (1 : ℝ) * ∑ i, u i * dot (H a i) u := by
    simpa using hu
  -- Negative curvature in direction v gives positive curvature after reversing sign.
  have hneg : 0 < (-1 : ℝ) * ∑ i, v i * dot (H a i) v := by
    nlinarith [hv]
  -- Apply the earlier result with sign 1.
  obtain ⟨x₁, hx₁, hfx₁⟩ :=
    tII_6_14e n f G H a r hr hG hH hc h0 u 1 (Or.inl rfl) hpos δ hδ
  -- Convert its signed inequality to a strict increase.
  have hinc : f a < f x₁ := by
    nlinarith [hfx₁]
  -- Apply the earlier result with sign -1.
  obtain ⟨x₂, hx₂, hfx₂⟩ :=
    tII_6_14e n f G H a r hr hG hH hc h0 v (-1) (Or.inr rfl) hneg δ hδ
  -- Convert its signed inequality to a strict decrease.
  have hdec : f x₂ < f a := by
    nlinarith [hfx₂]
  exact ⟨⟨x₁, hx₁, hinc⟩, x₂, hx₂, hdec⟩
end P_tII_6_14c
alias tII_6_14c := P_tII_6_14c.tII_6_14c

/- II.6.15: The sign of a quadratic form in two variables -/
namespace P_tII_6_15
lemma tII_aux_pos (A B C x y : ℝ) (hA : A ≠ 0) (hD : 0 < A * C - B ^ 2)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by
  by_cases hy : y = 0
  · -- With y = 0 the sum is (A x)^2, and x ≠ 0 because (x, y) ≠ (0, 0).
    have hx : x ≠ 0 := by
      rcases hxy with h | h
      · exact h
      · exact absurd hy h
    subst hy
    have hne : A * x ≠ 0 := mul_ne_zero hA hx
    have hsq : 0 < (A * x) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hEq : (A * x + B * 0) ^ 2 + (A * C - B ^ 2) * 0 ^ 2 = (A * x) ^ 2 := by
      ring
    rw [hEq]
    exact hsq
  · -- With y ≠ 0 the second term is strictly positive and the first is nonnegative.
    have hy2 : 0 < y ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy))
    have hterm : 0 < (A * C - B ^ 2) * y ^ 2 := mul_pos hD hy2
    have hs : 0 ≤ (A * x + B * y) ^ 2 := sq_nonneg _
    linarith

theorem tII_6_15 (A B C : ℝ) : (0 < A ∧ 0 < A * C - B ^ 2 → ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ∧ (A < 0 ∧ 0 < A * C - B ^ 2 → ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → A * x ^ 2 + 2 * B * x * y + C * y ^ 2 < 0) ∧ (A * C - B ^ 2 < 0 → (∃ x y : ℝ, 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ∧ ∃ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Definite positive case: A * Q equals a positive sum of squares, and A > 0.
    intro h x y hxy
    obtain ⟨hA, hD⟩ := h
    have hS := tII_aux_pos A B C x y hA.ne' hD hxy
    have hid : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
        (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by
      ring
    -- If Q were nonpositive, A * Q would be nonpositive, contradicting positivity.
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg hA.le (neg_nonneg.mpr hn), hid, hS]
  · -- Definite negative case: A * Q is positive and A < 0, so Q < 0.
    intro h x y hxy
    obtain ⟨hA, hD⟩ := h
    have hS := tII_aux_pos A B C x y hA.ne hD hxy
    have hid : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
        (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by
      ring
    -- If Q were nonnegative, then -A * Q would be nonnegative, so A * Q ≤ 0, a contradiction.
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg (neg_nonneg.mpr hA.le) hn, hid, hS]
  · -- Indefinite case: the form takes both signs.
    intro hD
    by_cases hA : A = 0
    · -- With A = 0 the form is 2 B x y + C y^2; take y = 1 and solve for x.
      subst hA
      have hB2 : 0 < B ^ 2 := by nlinarith
      have hB : B ≠ 0 := by
        intro hz
        rw [hz] at hB2
        norm_num at hB2
      -- Solve 2 B x + C = 1 and 2 B x + C = -1 for x.
      have hk1 : 2 * B * ((1 - C) / (2 * B)) = 1 - C := by
        field_simp <;> ring
      have hk2 : 2 * B * ((-1 - C) / (2 * B)) = -1 - C := by
        field_simp <;> ring
      refine ⟨⟨(1 - C) / (2 * B), 1, ?_⟩, ⟨(-1 - C) / (2 * B), 1, ?_⟩⟩
      · nlinarith [hk1]
      · nlinarith [hk2]
    · -- With A ≠ 0 use the points (1, 0), with value A, and (-B, A), with value A (AC - B^2).
      have h1 : A * 1 ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by
        ring
      have h2 : A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 = A * (A * C - B ^ 2) := by
        ring
      rcases lt_or_gt_of_ne hA with hneg | hpos
      · -- If A < 0 then A (AC - B^2) > 0 and A < 0.
        have hp : 0 < A * (A * C - B ^ 2) := by nlinarith
        exact ⟨⟨-B, A, by rw [h2]; exact hp⟩, ⟨1, 0, by rw [h1]; exact hneg⟩⟩
      · -- If A > 0 then A (AC - B^2) < 0 and A > 0.
        have hn : A * (A * C - B ^ 2) < 0 := by nlinarith
        exact ⟨⟨1, 0, by rw [h1]; exact hpos⟩, ⟨-B, A, by rw [h2]; exact hn⟩⟩
end P_tII_6_15
alias tII_6_15 := P_tII_6_15.tII_6_15

/- II.6.16b: A unique zero where the derivative is positive -/
namespace P_tII_6_16b
theorem tII_6_16b (g g' : ℝ → ℝ) (u v : ℝ) (huv : u < v) (hd : ∀ t, u ≤ t → t ≤ v → HasDer Set.univ g t (g' t)) (hpos : ∀ t, u ≤ t → t ≤ v → 0 < g' t) (hu : g u < 0) (hv : 0 < g v) : ∃ y, u < y ∧ y < v ∧ g y = 0 ∧ ∀ y', u ≤ y' → y' ≤ v → g y' = 0 → y' = y := by
  -- The closed interval from u to v is an interval.
  have hI : IsInterval (Set.Icc u v) := by
    intro x hx y hy z hxz hzy
    exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
  -- Every point of the interval has the required derivative.
  have hsub : Set.Icc u v ⊆ Set.univ := by
    intro x hx
    simp
  -- The function is continuous on the closed interval.
  have hcont : ContOn (Set.Icc u v) g := by
    intro x hx
    exact (t4_1_0m Set.univ (Set.Icc u v) hsub g x (g' x)).1
      (t4_1_2 Set.univ g x (g' x) (hd x hx.1 hx.2))
  -- The intermediate value theorem gives a zero strictly between u and v.
  obtain ⟨y, hyI, hgy⟩ :=
    t3_5_4 (Set.Icc u v) hI g hcont u v
      ⟨le_rfl, le_of_lt huv⟩ ⟨le_of_lt huv, le_rfl⟩ huv 0
      (Or.inl ⟨hu, hv⟩)
  refine ⟨y, hyI.1, hyI.2, hgy, ?_⟩
  intro y' hu' hv' hgy'
  -- Both points lie in [u,v], so every point between them does too.
  have hmin : u ≤ min y' y := le_min hu' (le_of_lt hyI.1)
  have hmax : max y' y ≤ v := max_le hv' (le_of_lt hyI.2)
  -- The derivative hypothesis applies throughout the interval between the points.
  have hder : ∀ t, min y' y ≤ t → t ≤ max y' y →
      HasDer Set.univ g t (g' t) := by
    intro t hlow hhigh
    exact hd t (le_trans hmin hlow) (le_trans hhigh hmax)
  -- The mean value theorem relates the values at y' and y.
  obtain ⟨ξ, hξl, hξu, hEq⟩ := tII_6_0m g g' y' y hder
  -- The derivative at this intermediate point is positive.
  have hξpos : 0 < g' ξ :=
    hpos ξ (le_trans hmin hξl) (le_trans hξu hmax)
  -- Since both values of g are zero, the mean value theorem product vanishes.
  have hzero : 0 = g' ξ * (y - y') := by
    rw [hgy', hgy] at hEq
    linarith
  -- Positivity forces the two points to be equal.
  rcases mul_eq_zero.mp hzero.symm with hleft | hright
  · linarith
  · linarith
end P_tII_6_16b
alias tII_6_16b := P_tII_6_16b.tII_6_16b

/- II.6.16c: A continuous function stays positive near a point -/
namespace P_tII_6_16c
theorem tII_6_16c (g : ℝ → ℝ → ℝ) (a b : ℝ) (hg : Cts2 g a b) (h : 0 < g a b) : ∃ ρ > 0, ∀ x y, |x - a| < ρ → |y - b| < ρ → 0 < g x y := by
  -- Continuity gives a neighborhood where the change is smaller than the value at the point.
  obtain ⟨ρ, hρ, hnear⟩ := hg (g a b) h
  refine ⟨ρ, hρ, ?_⟩
  intro x y hx hy
  -- The change being smaller than the positive value forces the function value to stay positive.
  have hdiff : -(g a b) < g x y - g a b :=
    (abs_lt.mp (hnear x y hx hy)).1
  linarith
end P_tII_6_16c
alias tII_6_16c := P_tII_6_16c.tII_6_16c

/- II.6.16a: Implicit function theorem: existence and uniqueness -/
namespace P_tII_6_16a
theorem tII_6_16a (F Fy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 F x y) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun t => F x t) y (Fy x y)) (hFy : Cts2 Fy a b) (h0 : F a b = 0) (hne : 0 < Fy a b) (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, η ≤ ε ∧ ∃ δ > 0, ∀ x, |x - a| < δ → ∃ y, (|y - b| < η ∧ F x y = 0) ∧ ∀ y', |y' - b| < η → F x y' = 0 → y' = y := by
  -- Get a radius ρ on which Fy stays positive near (a, b).
  obtain ⟨ρ, hρ, hρpos⟩ := tII_6_16c Fy a b hFy hne
  -- Define η as a positive fraction of min ε (min r ρ).
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε (min r ρ) / 2 := ⟨_, rfl⟩
  have hm : 0 < min ε (min r ρ) := lt_min hε (lt_min hr hρ)
  -- η is positive.
  have hηpos : 0 < η := by
    rw [hηdef]; linarith
  -- η is at most ε.
  have hηle : η ≤ ε := by
    have h1 := min_le_left ε (min r ρ)
    rw [hηdef]; linarith
  -- η is strictly less than r.
  have hηr : η < r := by
    have h1 := min_le_right ε (min r ρ)
    have h2 := min_le_left r ρ
    rw [hηdef]; linarith
  -- η is strictly less than ρ.
  have hηρ : η < ρ := by
    have h1 := min_le_right ε (min r ρ)
    have h2 := min_le_right r ρ
    rw [hηdef]; linarith
  -- The base point (a, b) lies within the radii r and ρ.
  have hbase_r : |a - a| < r := by
    rw [sub_self, abs_zero]; exact hr
  have hbase_ρ : |a - a| < ρ := by
    rw [sub_self, abs_zero]; exact hρ
  -- The upper endpoint b + η lies within radius r.
  have hup : |(b + η) - b| < r :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  -- The lower endpoint b - η lies within radius r.
  have hdown : |(b - η) - b| < r :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Mean value theorem on [b, b + η]: F a (b + η) = Fy a xp * η, since F a b = 0.
  have hmin1 : min b (b + η) = b := min_eq_left (by linarith)
  have hmax1 : max b (b + η) = b + η := max_eq_right (by linarith)
  obtain ⟨xp, hxp1, hxp2, hmvtP⟩ := tII_6_0m (fun t => F a t) (fun t => Fy a t) b (b + η) (by
      intro t ht1 ht2
      rw [hmin1] at ht1
      rw [hmax1] at ht2
      exact hd a t hbase_r (abs_lt.mpr ⟨by linarith, by linarith⟩))
  rw [hmin1] at hxp1
  rw [hmax1] at hxp2
  have hP : F a (b + η) - F a b = Fy a xp * ((b + η) - b) := hmvtP
  have hFyxp : 0 < Fy a xp :=
    hρpos a xp hbase_ρ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  -- F a (b + η) is positive.
  have hFplus : 0 < F a (b + η) := by
    have e : Fy a xp * ((b + η) - b) = Fy a xp * η := by ring
    have := mul_pos hFyxp hηpos
    linarith
  -- Mean value theorem on [b - η, b]: F a (b - η) < 0.
  have hmin2 : min (b - η) b = b - η := min_eq_left (by linarith)
  have hmax2 : max (b - η) b = b := max_eq_right (by linarith)
  obtain ⟨xm, hxm1, hxm2, hmvtM⟩ := tII_6_0m (fun t => F a t) (fun t => Fy a t) (b - η) b (by
      intro t ht1 ht2
      rw [hmin2] at ht1
      rw [hmax2] at ht2
      exact hd a t hbase_r (abs_lt.mpr ⟨by linarith, by linarith⟩))
  rw [hmin2] at hxm1
  rw [hmax2] at hxm2
  have hM : F a b - F a (b - η) = Fy a xm * (b - (b - η)) := hmvtM
  have hFyxm : 0 < Fy a xm :=
    hρpos a xm hbase_ρ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hFminus : F a (b - η) < 0 := by
    have e : Fy a xm * (b - (b - η)) = Fy a xm * η := by ring
    have := mul_pos hFyxm hηpos
    linarith
  -- Continuity at (a, b + η) gives a neighbourhood where F x (b + η) > 0.
  have hCplus : Cts2 F a (b + η) := hc a (b + η) hbase_r hup
  obtain ⟨dp, hdp, hcp⟩ := hCplus (F a (b + η)) hFplus
  have hposP : ∀ x, |x - a| < dp → 0 < F x (b + η) := by
    intro x hx
    have hy : |(b + η) - (b + η)| < dp := by
      rw [sub_self, abs_zero]; exact hdp
    have h := abs_lt.mp (hcp x (b + η) hx hy)
    linarith [h.1]
  -- Continuity at (a, b - η) gives a neighbourhood where F x (b - η) < 0.
  have hCminus : Cts2 F a (b - η) := hc a (b - η) hbase_r hdown
  obtain ⟨dm, hdm, hcm⟩ := hCminus (-F a (b - η)) (by linarith)
  have hnegM : ∀ x, |x - a| < dm → F x (b - η) < 0 := by
    intro x hx
    have hy : |(b - η) - (b - η)| < dm := by
      rw [sub_self, abs_zero]; exact hdm
    have h := abs_lt.mp (hcm x (b - η) hx hy)
    linarith [h.2]
  -- Choose δ small enough for all the previous neighbourhoods and for r and ρ.
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min dp dm) (min r ρ) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min hdp hdm) (lt_min hr hρ)
  have hδle1 : δ ≤ dp := by
    rw [hδ]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδle2 : δ ≤ dm := by
    rw [hδ]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδle3 : δ ≤ r := by
    rw [hδ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδle4 : δ ≤ ρ := by
    rw [hδ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨η, hηpos, hηle, δ, hδpos, ?_⟩
  intro x hx
  -- For this x, F x changes sign on [b - η, b + η].
  have hxp : |x - a| < dp := lt_of_lt_of_le hx hδle1
  have hxm : |x - a| < dm := lt_of_lt_of_le hx hδle2
  have hxr : |x - a| < r := lt_of_lt_of_le hx hδle3
  have hxρ : |x - a| < ρ := lt_of_lt_of_le hx hδle4
  have hxpos : 0 < F x (b + η) := hposP x hxp
  have hxneg : F x (b - η) < 0 := hnegM x hxm
  -- Derivative of F x on the interval.
  have hFd : ∀ t, b - η ≤ t → t ≤ b + η → HasDer Set.univ (fun s => F x s) t (Fy x t) := by
    intro t ht1 ht2
    exact hd x t hxr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  -- Fy x is positive on the interval.
  have hFpos : ∀ t, b - η ≤ t → t ≤ b + η → 0 < Fy x t := by
    intro t ht1 ht2
    exact hρpos x t hxρ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  -- Intermediate value argument gives a unique zero y of F x in (b - η, b + η).
  obtain ⟨y, hy1, hy2, hy0, huniq⟩ :=
    tII_6_16b (fun s => F x s) (fun s => Fy x s) (b - η) (b + η) (by linarith) hFd hFpos hxneg hxpos
  refine ⟨y, ⟨?_, hy0⟩, ?_⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro y' hy' hF'
    have h := abs_lt.mp hy'
    exact huniq y' (by linarith [h.1]) (by linarith [h.2]) hF'
end P_tII_6_16a
alias tII_6_16a := P_tII_6_16a.tII_6_16a

/- II.6.16d: The implicit function is continuous -/
namespace P_tII_6_16d
theorem tII_6_16d (F Fy : ℝ → ℝ → ℝ) (a b δ η : ℝ) (φ : ℝ → ℝ) (hF : ∀ x y, |x - a| < δ → |y - b| < η → Cts2 F x y ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ Cts2 Fy x y ∧ 0 < Fy x y) (hφ : ∀ x, |x - a| < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) (x : ℝ) (hx : |x - a| < δ) (ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0, ∀ x', |x' - x| < ρ → |φ x' - φ x| < ε := by
  -- The chosen solution at x lies inside the given y-neighborhood.
  have hφx := hφ x hx
  have hφxb : |φ x - b| < η := hφx.1
  -- Both distances from the center leave a positive radius.
  let r' : ℝ := min (δ - |x - a|) (η - |φ x - b|)
  have hr' : 0 < r' := by
    dsimp [r']
    apply lt_min
    · linarith
    · linarith
  -- The radius stays within both of the original neighborhoods.
  have hrleft : r' ≤ δ - |x - a| := by
    dsimp [r']
    exact min_le_left _ _
  have hrright : r' ≤ η - |φ x - b| := by
    dsimp [r']
    exact min_le_right _ _
  -- Points within r' of (x, φ x) stay inside the original neighborhoods.
  have hin : ∀ u v, |u - x| < r' → |v - φ x| < r' → |u - a| < δ ∧ |v - b| < η := by
    intro u v hu hv
    have h1 := abs_sub_le u x a
    have h2 := abs_sub_le v (φ x) b
    constructor
    · linarith
    · linarith
  -- The function is continuous in the first variable's neighborhood.
  have hc : ∀ u v, |u - x| < r' → |v - φ x| < r' → Cts2 F u v := by
    intro u v hu hv
    obtain ⟨h1, h2⟩ := hin u v hu hv
    exact (hF u v h1 h2).1
  -- The partial derivative in y exists locally.
  have hd : ∀ u v, |u - x| < r' → |v - φ x| < r' →
      HasDer Set.univ (fun t => F u t) v (Fy u v) := by
    intro u v hu hv
    obtain ⟨h1, h2⟩ := hin u v hu hv
    exact (hF u v h1 h2).2.1
  -- Continuity of Fy and positivity at (x, φ x).
  have hFy : Cts2 Fy x (φ x) := (hF x (φ x) hx hφxb).2.2.1
  have hzero : F x (φ x) = 0 := hφx.2.1
  have hpos : 0 < Fy x (φ x) := (hF x (φ x) hx hφxb).2.2.2
  -- The local implicit-function result gives a nearby unique zero for each nearby x'.
  obtain ⟨e, he, hebound, q, hq, hchoose⟩ :=
    tII_6_16a F Fy x (φ x) r' hr' hc hd hFy hzero hpos
      (min ε r') (lt_min hε hr')
  -- Radius that keeps x' close enough to x for the local result and for the original neighborhood.
  have hρ : 0 < min q r' := lt_min hq hr'
  refine ⟨min q r', hρ, ?_⟩
  intro x' hdist
  have hdist' : |x' - x| < min q r' := hdist
  -- Distances from x' to x are below q and r'.
  have hxq : |x' - x| < q := lt_of_lt_of_le hdist' (min_le_left _ _)
  have hxr : |x' - x| < r' := lt_of_lt_of_le hdist' (min_le_right _ _)
  -- Choose the zero supplied by the local result.
  obtain ⟨y, ⟨hyclose, hyzero⟩, hyunique⟩ := hchoose x' hxq
  -- This zero remains inside the original y-neighborhood.
  have hyb : |y - b| < η := by
    have htri := abs_sub_le y (φ x) b
    have her : e ≤ r' := le_trans hebound (min_le_right _ _)
    linarith
  -- The nearby x' remains inside the original x-neighborhood.
  have hxa : |x' - a| < δ := by
    have htri := abs_sub_le x' x a
    linarith
  -- The assumed uniqueness identifies the supplied zero with φ(x').
  have hyEq : y = φ x' := (hφ x' hxa).2.2 y hyb hyzero
  -- Its distance from φ(x) is bounded by ε.
  have heps : e ≤ ε := le_trans hebound (min_le_left _ _)
  rw [← hyEq]
  exact lt_of_lt_of_le hyclose heps
end P_tII_6_16d
alias tII_6_16d := P_tII_6_16d.tII_6_16d

/- II.6.16e: Quotients of nearby numbers -/
namespace P_tII_6_16e
theorem tII_6_16e (c d : ℝ) (hc : c ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, ∀ c' d', |c' - c| ≤ η → |d' - d| ≤ η → c' ≠ 0 ∧ |-d' / c' - -d / c| < ε := by
  -- The nonzero number c has positive absolute value.
  have hca : 0 < |c| := abs_pos.mpr hc
  -- Hence c ^ 2 is positive.
  have hc2 : 0 < c ^ 2 := by
    rw [← sq_abs]
    exact pow_pos hca 2
  -- The denominator 4 * (|c| + |d| + 1) is positive.
  have hs4 : 0 < 4 * (|c| + |d| + 1) := by positivity
  have hpos' : 0 < ε * c ^ 2 := mul_pos hε hc2
  -- The radius defined as the minimum is positive.
  have hpos : 0 < min (|c| / 2) (ε * c ^ 2 / (4 * (|c| + |d| + 1))) :=
    lt_min (by linarith) (div_pos hpos' hs4)
  -- Name the radius so that it stays opaque in later steps.
  obtain ⟨η, hη⟩ : ∃ η, η = min (|c| / 2) (ε * c ^ 2 / (4 * (|c| + |d| + 1))) := ⟨_, rfl⟩
  rw [← hη] at hpos
  refine ⟨η, hpos, ?_⟩
  -- The radius is at most |c| / 2.
  have hηc : η ≤ |c| / 2 := by
    rw [hη]
    exact min_le_left _ _
  -- The radius is at most ε c² / (4 (|c| + |d| + 1)).
  have hηb : η ≤ ε * c ^ 2 / (4 * (|c| + |d| + 1)) := by
    rw [hη]
    exact min_le_right _ _
  intro c' d' hcc' hdd'
  -- Split c as (c - c') + c' and apply the triangle inequality.
  have e : c = (c - c') + c' := by ring
  have htri : |c| ≤ |c - c'| + |c'| := by
    calc |c| = |(c - c') + c'| := by rw [← e]
      _ ≤ |c - c'| + |c'| := abs_add_le _ _
  -- The distance |c - c'| equals |c' - c|.
  have hcabs : |c - c'| = |c' - c| := abs_sub_comm c c'
  -- Hence |c'| is at least |c| / 2.
  have hc'lower : |c| / 2 ≤ |c'| := by linarith
  -- So c' is nonzero.
  have hc'0 : c' ≠ 0 := by
    intro h
    rw [h, abs_zero] at hc'lower
    linarith
  refine ⟨hc'0, ?_⟩
  -- The numerator d (c' - c) - c (d' - d) is bounded by η (|d| + |c|).
  have hN : |d * (c' - c) - c * (d' - d)| ≤ η * (|d| + |c|) := by
    have h1 := mul_le_mul_of_nonneg_left hcc' (abs_nonneg d)
    have h2 := mul_le_mul_of_nonneg_left hdd' (abs_nonneg c)
    calc |d * (c' - c) - c * (d' - d)|
        = |d * (c' - c) + -(c * (d' - d))| := by simp only [sub_eq_add_neg]
      _ ≤ |d * (c' - c)| + |-(c * (d' - d))| := abs_add_le _ _
      _ = |d| * |c' - c| + |c| * |d' - d| := by simp only [abs_mul, abs_neg]
      _ ≤ η * (|d| + |c|) := by nlinarith [h1, h2]
  -- The radius times (|d| + |c|) is controlled by the second bound on η.
  have hM : |d| + |c| < |c| + |d| + 1 := by linarith
  have hq0 : 0 < ε * c ^ 2 / (4 * (|c| + |d| + 1)) := div_pos hpos' hs4
  -- Multiply the bound on η by the nonnegative factor |d| + |c|.
  have hη2 : η * (|d| + |c|) ≤ ε * c ^ 2 / (4 * (|c| + |d| + 1)) * (|d| + |c|) :=
    mul_le_mul_of_nonneg_right hηb (by positivity)
  -- The key identity: q * (4 s) = ε c² with s = |c| + |d| + 1, so q * s = ε c² / 4.
  have hqs : ε * c ^ 2 / (4 * (|c| + |d| + 1)) * (|c| + |d| + 1) = ε * c ^ 2 / 4 := by
    field_simp <;> ring
  -- Since |d| + |c| < s, the product q * (|d| + |c|) is below ε c² / 4.
  have hlt : ε * c ^ 2 / (4 * (|c| + |d| + 1)) * (|d| + |c|) <
      ε * c ^ 2 / (4 * (|c| + |d| + 1)) * (|c| + |d| + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hq0
  rw [hqs] at hlt
  -- So the numerator is strictly less than ε c² / 4.
  have hNsmall : |d * (c' - c) - c * (d' - d)| < ε * c ^ 2 / 4 := by
    linarith [hN, hη2, hlt]
  -- Rewrite the difference of quotients over the common denominator c * c'.
  have hid : -d' / c' - -d / c = (d * (c' - c) - c * (d' - d)) / (c * c') := by
    field_simp <;> ring
  -- The denominator satisfies |c| * |c'| ≥ c² / 2.
  have hden : c ^ 2 / 2 ≤ |c| * |c'| := by
    have h := mul_le_mul_of_nonneg_left hc'lower (abs_nonneg c)
    nlinarith [h, sq_abs c]
  have hdenpos : 0 < |c| * |c'| := mul_pos hca (abs_pos.mpr hc'0)
  -- Compare ε times the denominator with ε c² / 2.
  have hεden : ε * (c ^ 2 / 2) ≤ ε * (|c| * |c'|) :=
    mul_le_mul_of_nonneg_left hden hε.le
  -- Conclude the strict bound on the absolute value of the difference.
  rw [hid, abs_div, abs_mul, div_lt_iff₀ hdenpos]
  nlinarith [hNsmall, hεden, hpos']
end P_tII_6_16e
alias tII_6_16e := P_tII_6_16e.tII_6_16e

/- II.6.16f: The derivative of an implicit function at a point -/
namespace P_tII_6_16f
lemma tII_6_16f_between (a b z R : ℝ) (h : |b - a| < R)
    (h₁ : min a b ≤ z) (h₂ : z ≤ max a b) : |z - a| < R := by
  rcases le_total a b with hab | hba
  · have hz₁ : a ≤ z := by simpa [min_eq_left hab] using h₁
    have hz₂ : z ≤ b := by simpa [max_eq_right hab] using h₂
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp h]
  · have hz₁ : b ≤ z := by simpa [min_eq_right hba] using h₁
    have hz₂ : z ≤ a := by simpa [max_eq_left hba] using h₂
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp h]

theorem tII_6_16f (F Fx Fy : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x ρ : ℝ) (hρ : 0 < ρ) (h0 : ∀ x', |x' - x| < ρ → F x' (φ x') = 0) (hφ : ∀ ε > 0, ∃ δ > 0, ∀ x', |x' - x| < δ → |φ x' - φ x| < ε) (hd : ∀ x' y, |x' - x| < ρ → |y - φ x| < ρ → HasDer Set.univ (fun s => F s y) x' (Fx x' y) ∧ HasDer Set.univ (fun t => F x' t) y (Fy x' y)) (h₁ : Cts2 Fx x (φ x)) (h₂ : Cts2 Fy x (φ x)) (hne : Fy x (φ x) ≠ 0) : HasDer Set.univ φ x (-(Fx x (φ x)) / Fy x (φ x)) := by
  unfold HasDer FunLim
  intro ε hε
  -- Choose a tolerance for applying the mean value theorem's quotient estimate.
  obtain ⟨η, hη, happrox⟩ :=
    tII_6_16e (Fy x (φ x)) (Fx x (φ x)) hne ε hε
  -- Control the change in each partial derivative near the point.
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := h₁ η hη
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := h₂ η hη
  -- Keep the function values and intermediate points inside the required neighborhoods.
  have hminpos : 0 < min δ₂ ρ := lt_min hδ₂ hρ
  obtain ⟨δφ, hδφ, hφclose⟩ := hφ (min δ₂ ρ) hminpos
  let δ := min ρ (min δ₁ (min δ₂ δφ))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  intro x' hxU hxne hxδ
  -- The chosen radius bounds the change in the independent variable.
  have hxρ : |x' - x| < ρ :=
    lt_of_lt_of_le hxδ (by dsimp [δ]; exact min_le_left _ _)
  have hxδ₁ : |x' - x| < δ₁ :=
    lt_of_lt_of_le hxδ (by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hxδ₂ : |x' - x| < δ₂ :=
    lt_of_lt_of_le hxδ (by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hxδφ : |x' - x| < δφ :=
    lt_of_lt_of_le hxδ (by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Continuity of phi keeps its value close to the base value.
  have hphidist : |φ x' - φ x| < min δ₂ ρ := hφclose x' hxδφ
  have hphidist₂ : |φ x' - φ x| < δ₂ :=
    lt_of_lt_of_le hphidist (min_le_left _ _)
  have hphidistρ : |φ x' - φ x| < ρ :=
    lt_of_lt_of_le hphidist (min_le_right _ _)
  -- Apply the mean value theorem in the independent variable.
  have hderx : ∀ s, min x x' ≤ s → s ≤ max x x' →
      HasDer Set.univ (fun s => F s (φ x)) s (Fx s (φ x)) := by
    intro s hs₁ hs₂
    have hs : |s - x| < ρ := tII_6_16f_between x x' s ρ hxρ hs₁ hs₂
    exact (hd s (φ x) hs (by simpa using hρ)).1
  obtain ⟨ξ, hξ₁, hξ₂, hmeanx⟩ :=
    tII_6_0m (fun s => F s (φ x)) (fun s => Fx s (φ x)) x x' hderx
  -- Apply the mean value theorem in the dependent variable.
  have hdery : ∀ t, min (φ x) (φ x') ≤ t → t ≤ max (φ x) (φ x') →
      HasDer Set.univ (fun t => F x' t) t (Fy x' t) := by
    intro t ht₁ ht₂
    have ht : |t - φ x| < ρ :=
      tII_6_16f_between (φ x) (φ x') t ρ hphidistρ ht₁ ht₂
    exact (hd x' t hxρ ht).2
  obtain ⟨ζ, hζ₁, hζ₂, hmeany⟩ :=
    tII_6_0m (fun t => F x' t) (fun t => Fy x' t) (φ x) (φ x') hdery
  -- Bound the intermediate points so continuity controls both derivatives.
  have hξdist : |ξ - x| < δ₁ :=
    tII_6_16f_between x x' ξ δ₁ (by exact hxδ₁) hξ₁ hξ₂
  have hζdist₂ : |ζ - φ x| < δ₂ :=
    tII_6_16f_between (φ x) (φ x') ζ δ₂ hphidist₂ hζ₁ hζ₂
  have hcloseFx : |Fx ξ (φ x) - Fx x (φ x)| < η :=
    hcont₁ ξ (φ x) hξdist (by simpa using hδ₁)
  have hcloseFy : |Fy x' ζ - Fy x (φ x)| < η :=
    hcont₂ x' ζ hxδ₂ hζdist₂
  -- Record the two mean-value identities.
  have hmx : F x' (φ x) - F x (φ x) = Fx ξ (φ x) * (x' - x) := by
    simpa using hmeanx
  have hmy : F x' (φ x') - F x' (φ x) =
      Fy x' ζ * (φ x' - φ x) := by
    simpa using hmeany
  -- The two endpoint values vanish, so the mean-value terms sum to zero.
  have hfx : F x (φ x) = 0 := h0 x (by simpa using hρ)
  have hfx' : F x' (φ x') = 0 := h0 x' hxρ
  have hsum :
      (F x' (φ x') - F x' (φ x)) + (F x' (φ x) - F x (φ x)) = 0 := by
    rw [hfx', hfx]
    ring
  have hrel :
      Fy x' ζ * (φ x' - φ x) + Fx ξ (φ x) * (x' - x) = 0 := by
    rw [hmy, hmx] at hsum
    exact hsum
  -- The nearby partial derivative in the dependent variable remains nonzero.
  have happ := happrox (Fy x' ζ) (Fx ξ (φ x))
    (le_of_lt hcloseFy) (le_of_lt hcloseFx)
  have hc' : Fy x' ζ ≠ 0 := happ.1
  have hquot :
      (φ x' - φ x) / (x' - x) =
        -(Fx ξ (φ x)) / (Fy x' ζ) := by
    field_simp [hxne, hc']
    nlinarith [hrel]
  -- The quotient is close to the desired derivative.
  have hresult :
      |(φ x' - φ x) / (x' - x) -
        (-(Fx x (φ x)) / Fy x (φ x))| < ε := by
    rw [hquot]
    exact happ.2
  exact hresult
end P_tII_6_16f
alias tII_6_16f := P_tII_6_16f.tII_6_16f

/- II.6.16: Implicit function theorem -/
namespace P_tII_6_16
theorem tII_6_16 (F Fx Fy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → Cts2 F x y ∧ HasDer Set.univ (fun s => F s y) x (Fx x y) ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ Cts2 Fx x y ∧ Cts2 Fy x y) (h0 : F a b = 0) (hne : 0 < Fy a b) : ∃ δ > 0, ∃ η > 0, ∃ φ : ℝ → ℝ, φ a = b ∧ (∀ x, |x - a| < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) ∧ ∀ x, |x - a| < δ → HasDer Set.univ φ x (-(Fx x (φ x)) / Fy x (φ x)) := by
  -- Base point facts: the box around (a, b) of radius r.
  have hbase0 := hd a b (by rw [sub_self, abs_zero]; exact hr) (by rw [sub_self, abs_zero]; exact hr)
  -- Fy is positive near (a, b).
  obtain ⟨ρ, hρ, hpos⟩ := tII_6_16c Fy a b hbase0.2.2.2.2 hne
  -- Local existence and uniqueness with ε = min r ρ.
  have he : 0 < min r ρ := lt_min hr hρ
  obtain ⟨η, hη, hηle, δ₀, hδ₀, hchoose⟩ :=
    tII_6_16a F Fy a b r hr
      (fun x y hx hy => (hd x y hx hy).1)
      (fun x y hx hy => (hd x y hx hy).2.2.1)
      hbase0.2.2.2.2 h0 hne (min r ρ) he
  -- Choose a common radius δ for x, below δ₀, r and ρ.
  have hηr : η ≤ r := le_trans hηle (min_le_left _ _)
  have hηρ : η ≤ ρ := le_trans hηle (min_le_right _ _)
  obtain ⟨δ, hδ, hδ₀', hδr, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ r ∧ δ ≤ ρ :=
    ⟨min δ₀ (min r ρ), lt_min hδ₀ (lt_min hr hρ), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  -- Fy is positive and F is C^1 in the y-direction on the box.
  have hF : ∀ x y, |x - a| < δ → |y - b| < η →
      Cts2 F x y ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧
      Cts2 Fy x y ∧ 0 < Fy x y := by
    intro x y hx hy
    have hxr : |x - a| < r := lt_of_lt_of_le hx hδr
    have hyr : |y - b| < r := lt_of_lt_of_le hy hηr
    have hxρ : |x - a| < ρ := lt_of_lt_of_le hx hδρ
    have hyρ : |y - b| < ρ := lt_of_lt_of_le hy hηρ
    have h := hd x y hxr hyr
    exact ⟨h.1, h.2.2.1, h.2.2.2.2, hpos x y hxρ hyρ⟩
  -- For each x near a, there is a unique root y in the y-interval.
  have hex : ∀ x : ℝ, ∃ y : ℝ, |x - a| < δ →
      ((|y - b| < η ∧ F x y = 0) ∧ ∀ y' : ℝ, |y' - b| < η → F x y' = 0 → y' = y) := by
    intro x
    by_cases hx : |x - a| < δ
    · obtain ⟨y, hy⟩ := hchoose x (lt_of_lt_of_le hx hδ₀')
      exact ⟨y, fun _ => hy⟩
    · exact ⟨b, fun h => absurd h hx⟩
  -- Define φ as the chosen root function.
  choose φ hφ using hex
  -- Reshape the root data into the required form.
  have hφspec : ∀ x, |x - a| < δ →
      |φ x - b| < η ∧ F x (φ x) = 0 ∧
        ∀ y, |y - b| < η → F x y = 0 → y = φ x := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hφ x hx
    exact ⟨h1, h2, h3⟩
  -- Uniqueness at x = a gives φ a = b, since F a b = 0.
  have ha : |a - a| < δ := by rw [sub_self, abs_zero]; exact hδ
  have hb : |b - b| < η := by rw [sub_self, abs_zero]; exact hη
  have hφa : φ a = b := ((hφspec a ha).2.2 b hb h0).symm
  -- The derivative of φ at each x near a.
  have hderiv : ∀ x, |x - a| < δ → HasDer Set.univ φ x (-(Fx x (φ x)) / Fy x (φ x)) := by
    intro x hx
    obtain ⟨hφb, hFz, _⟩ := hφspec x hx
    have hxgap : 0 < δ - |x - a| := sub_pos.mpr hx
    have hygap : 0 < η - |φ x - b| := sub_pos.mpr hφb
    obtain ⟨σ, hσ, hσx, hσy⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ δ - |x - a| ∧ σ ≤ η - |φ x - b| :=
      ⟨min (δ - |x - a|) (η - |φ x - b|), lt_min hxgap hygap, min_le_left _ _, min_le_right _ _⟩
    -- φ stays a root for x' within σ of x.
    have hzero : ∀ x', |x' - x| < σ → F x' (φ x') = 0 := by
      intro x' hx'
      have hx'd : |x' - a| < δ := by
        have htri := abs_sub_le x' x a
        linarith
      exact (hφspec x' hx'd).2.1
    -- Partial derivatives exist on the small box around (x, φ x).
    have hd' : ∀ x' y, |x' - x| < σ → |y - φ x| < σ →
        HasDer Set.univ (fun s => F s y) x' (Fx x' y) ∧
        HasDer Set.univ (fun t => F x' t) y (Fy x' y) := by
      intro x' y hx' hy'
      have hxa : |x' - a| < r := by
        have htri := abs_sub_le x' x a
        linarith
      have hyb : |y - b| < r := by
        have htri := abs_sub_le y (φ x) b
        linarith
      have h := hd x' y hxa hyb
      exact ⟨h.2.1, h.2.2.1⟩
    have hxr : |x - a| < r := by linarith
    have hφxr : |φ x - b| < r := by linarith
    have hbase := hd x (φ x) hxr hφxr
    have hne' : Fy x (φ x) ≠ 0 := (hF x (φ x) hx hφb).2.2.2.ne'
    have hcont' : ∀ ε > 0, ∃ δ' > 0, ∀ x', |x' - x| < δ' → |φ x' - φ x| < ε :=
      fun ε hε => tII_6_16d F Fy a b δ η φ hF hφspec x hx ε hε
    exact tII_6_16f F Fx Fy φ x σ hσ hzero hcont' hd' hbase.2.2.2.1 hbase.2.2.2.2 hne'
  exact ⟨δ, hδ, η, hη, φ, hφa, fun x hx => hφspec x hx, fun x hx => hderiv x hx⟩
end P_tII_6_16
alias tII_6_16 := P_tII_6_16.tII_6_16

/- II.6.16n: Implicit function theorem, for either sign of the derivative -/
namespace P_tII_6_16n
theorem cts2_neg (g : ℝ → ℝ → ℝ) (a b : ℝ) (h : Cts2 g a b) :
    Cts2 (fun x y => -g x y) a b := by
  -- Negating a function negates the differences, and the absolute value is unchanged.
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy
  have hb := hbound x y hx hy
  show |-g x y - -g a b| < ε
  rw [show -g x y - -g a b = -(g x y - g a b) by ring, abs_neg]
  exact hb

theorem hasDer_neg (I : Set ℝ) (f : ℝ → ℝ) (x₀ d : ℝ)
    (h : HasDer I f x₀ d) : HasDer I (fun x => -f x) x₀ (-d) := by
  -- Apply the scaling lemma with c = -1 and m = 0, then simplify the coefficients.
  have h' := t4_1_0n I f x₀ d (-1) 0 h
  have e1 : (fun x => (-1 : ℝ) * f x + 0 * x) = fun x => -f x := by
    funext x
    ring
  have e2 : (-1 : ℝ) * d + 0 = -d := by ring
  rw [e1, e2] at h'
  exact h'

theorem my_neg_quot (A B : ℝ) : -(-A) / -B = -A / B := by
  -- Two sign flips in numerator and denominator cancel to a single sign in front.
  rw [neg_neg, div_neg, neg_div]

theorem tII_6_16n (F Fx Fy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → Cts2 F x y ∧ HasDer Set.univ (fun s => F s y) x (Fx x y) ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ Cts2 Fx x y ∧ Cts2 Fy x y) (h0 : F a b = 0) (hne : Fy a b ≠ 0) : ∃ δ > 0, ∃ η > 0, ∃ φ : ℝ → ℝ, φ a = b ∧ (∀ x, |x - a| < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) ∧ ∀ x, |x - a| < δ → HasDer Set.univ φ x (-(Fx x (φ x)) / Fy x (φ x)) := by
  -- Case split on the sign of the partial derivative in y.
  by_cases hp : 0 < Fy a b
  · exact tII_6_16 F Fx Fy a b r hr hd h0 hp
  · -- If it is not positive, it is nonpositive, and nonzero, so it is negative.
    have hle : Fy a b ≤ 0 := not_lt.mp hp
    have hneg : Fy a b < 0 := lt_of_le_of_ne hle hne
    -- Negating the function makes the y-derivative positive.
    have hpos : 0 < -Fy a b := by linarith
    -- The hypotheses also hold for the negated functions -F, -Fx, -Fy.
    have hd' : ∀ x y, |x - a| < r → |y - b| < r →
        Cts2 (fun x y => -F x y) x y ∧
        HasDer Set.univ (fun s => -F s y) x (-Fx x y) ∧
        HasDer Set.univ (fun t => -F x t) y (-Fy x y) ∧
        Cts2 (fun x y => -Fx x y) x y ∧
        Cts2 (fun x y => -Fy x y) x y := by
      intro x y hx hy
      obtain ⟨hF, hxs, hyt, hFx, hFy⟩ := hd x y hx hy
      exact ⟨cts2_neg F x y hF, hasDer_neg Set.univ (fun s => F s y) x (Fx x y) hxs,
        hasDer_neg Set.univ (fun t => F x t) y (Fy x y) hyt,
        cts2_neg Fx x y hFx, cts2_neg Fy x y hFy⟩
    -- The negated function vanishes at (a, b).
    have h0' : (fun x y => -F x y) a b = 0 := by
      show -F a b = 0
      rw [h0, neg_zero]
    -- Apply the positive-derivative theorem to the negated equation.
    obtain ⟨δ, hδ, η, hη, φ, hφ, hprops, hder⟩ :=
      tII_6_16 (fun x y => -F x y) (fun x y => -Fx x y)
        (fun x y => -Fy x y) a b r hr hd' h0' hpos
    refine ⟨δ, hδ, η, hη, φ, hφ, ?_, ?_⟩
    · -- The zero set of F near (a, b) is the same as that of -F.
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hprops x hx
      have h2' : -F x (φ x) = 0 := h2
      refine ⟨h1, ?_, ?_⟩
      · linarith
      · intro y hy hFy
        exact h3 y hy (by show -F x y = 0; rw [hFy, neg_zero])
    · -- The derivative of φ is the same formula, with signs cancelled.
      intro x hx
      have h : HasDer Set.univ φ x (-(-Fx x (φ x)) / -Fy x (φ x)) := hder x hx
      rw [my_neg_quot] at h
      exact h
end P_tII_6_16n
alias tII_6_16n := P_tII_6_16n.tII_6_16n

/- II.6.17c: A continuous function of a point and a number stays positive nearby -/
namespace P_tII_6_17c
theorem tII_6_17c (n : ℕ) (g : Rn n → ℝ → ℝ) (a : Rn n) (b : ℝ) (hg : CtsP g a b) (h : 0 < g a b) : ∃ ρ > 0, ∀ x y, ‖x - a‖ < ρ → |y - b| < ρ → 0 < g x y := by
  obtain ⟨δ, hδ, hclose⟩ := hg (g a b) h
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy
  -- Continuity bounds the difference by the positive value at the base point.
  have hdiff : |g x y - g a b| < g a b := hclose x y hx hy
  -- The lower bound from the absolute value estimate implies positivity.
  have hlow : -(g a b) < g x y - g a b := (abs_lt.mp hdiff).1
  linarith
end P_tII_6_17c
alias tII_6_17c := P_tII_6_17c.tII_6_17c

/- II.6.17a: Implicit functions of several variables: existence and uniqueness -/
namespace P_tII_6_17a
theorem tII_6_17a (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (a : Rn n) (b r : ℝ) (hr : 0 < r) (hc : ∀ x y, ‖x - a‖ < r → |y - b| < r → CtsP F x y) (hd : ∀ x y, ‖x - a‖ < r → |y - b| < r → HasDer Set.univ (fun t => F x t) y (Fy x y)) (hFy : CtsP Fy a b) (h0 : F a b = 0) (hne : 0 < Fy a b) (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, η ≤ ε ∧ ∃ δ > 0, ∀ x, ‖x - a‖ < δ → ∃ y, (|y - b| < η ∧ F x y = 0) ∧ ∀ y', |y' - b| < η → F x y' = 0 → y' = y := by
  -- Positivity of Fy near (a, b), from tII_6_17c.
  obtain ⟨ρ, hρ, hρpos⟩ := tII_6_17c n Fy a b hFy hne
  -- Choose η = min ε (min r ρ) / 2.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε (min r ρ) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min ε (min r ρ) := lt_min hε (lt_min hr hρ)
  have hm1 : min ε (min r ρ) ≤ ε := min_le_left _ _
  have hm2 : min ε (min r ρ) ≤ r := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : min ε (min r ρ) ≤ ρ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη : 0 < η := by rw [hηdef]; linarith
  have hηε : η ≤ ε := by rw [hηdef]; linarith
  have hηr : η < r := by rw [hηdef]; linarith
  have hηρ : η < ρ := by rw [hηdef]; linarith
  have horder : b - η ≤ b + η := by linarith
  have hleft : b - η ≤ b := by linarith
  have hright : b ≤ b + η := by linarith
  -- Derivatives of F x on [b - η, b + η] when ‖x - a‖ < r.
  have hA : ‖a - a‖ < r := by simpa using hr
  have hBp : |(b + η) - b| < r := by
    rw [show (b + η) - b = η by ring, abs_of_pos hη]; exact hηr
  have hBm : |(b - η) - b| < r := by
    rw [show (b - η) - b = -η by ring, abs_neg, abs_of_pos hη]; exact hηr
  have hDA : ∀ x : Rn n, ‖x - a‖ < r → ∀ t : ℝ, b - η ≤ t → t ≤ b + η →
      HasDer Set.univ (fun s => F x s) t (Fy x t) := by
    intro x hx t h1 h2
    exact hd x t hx (by rw [abs_lt]; constructor <;> linarith)
  -- Continuity of F at (a, b + η) and (a, b - η).
  have hcp : ∀ ε' > 0, ∃ δ' > 0, ∀ x : Rn n, ∀ y : ℝ, ‖x - a‖ < δ' →
      |y - (b + η)| < δ' → |F x y - F a (b + η)| < ε' := hc a (b + η) hA hBp
  have hcm : ∀ ε' > 0, ∃ δ' > 0, ∀ x : Rn n, ∀ y : ℝ, ‖x - a‖ < δ' →
      |y - (b - η)| < δ' → |F x y - F a (b - η)| < ε' := hc a (b - η) hA hBm
  -- Mean value theorem on [b, b + η] gives F a (b + η) > 0.
  obtain ⟨ξp, hξp1, hξp2, hξpeq⟩ := tII_6_0m (fun t => F a t) (fun t => Fy a t) b (b + η) (by
    intro t h1 h2
    rw [min_eq_left hright] at h1
    rw [max_eq_right hright] at h2
    exact hDA a hA t (by linarith) h2)
  have hξp1' : b ≤ ξp := by rw [min_eq_left hright] at hξp1; exact hξp1
  have hξp2' : ξp ≤ b + η := by rw [max_eq_right hright] at hξp2; exact hξp2
  have hξpd : |ξp - b| < ρ := by rw [abs_lt]; constructor <;> linarith
  have hFyp : 0 < Fy a ξp := hρpos a ξp (by simpa using hρ) hξpd
  have hpeq : F a (b + η) - F a b = Fy a ξp * (b + η - b) := hξpeq
  -- Conclude F a (b + η) > 0.
  have hFap : 0 < F a (b + η) := by
    have hv : F a (b + η) = Fy a ξp * η := by
      rw [show b + η - b = η by ring] at hpeq; linarith
    rw [hv]; exact mul_pos hFyp hη
  -- Mean value theorem on [b - η, b] gives F a (b - η) < 0.
  obtain ⟨ξm, hξm1, hξm2, hξmeq⟩ := tII_6_0m (fun t => F a t) (fun t => Fy a t) (b - η) b (by
    intro t h1 h2
    rw [min_eq_left hleft] at h1
    rw [max_eq_right hleft] at h2
    exact hDA a hA t h1 (by linarith))
  have hξm1' : b - η ≤ ξm := by rw [min_eq_left hleft] at hξm1; exact hξm1
  have hξm2' : ξm ≤ b := by rw [max_eq_right hleft] at hξm2; exact hξm2
  have hξmd : |ξm - b| < ρ := by rw [abs_lt]; constructor <;> linarith
  have hFym : 0 < Fy a ξm := hρpos a ξm (by simpa using hρ) hξmd
  have hmeq : F a b - F a (b - η) = Fy a ξm * (b - (b - η)) := hξmeq
  have hFam : F a (b - η) < 0 := by
    have hv : F a (b - η) = -(Fy a ξm * η) := by
      rw [show b - (b - η) = η by ring] at hmeq; linarith
    rw [hv]
    have := mul_pos hFym hη
    linarith
  -- Choose δ from the continuity bounds, r and ρ.
  obtain ⟨δp, hδp, hδpF⟩ := hcp (F a (b + η) / 2) (by linarith)
  obtain ⟨δm, hδm, hδmF⟩ := hcm (-(F a (b - η)) / 2) (by linarith)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δp δm) (min r ρ) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hδp hδm) (lt_min hr hρ)
  have hδp' : δ ≤ δp := by rw [hδdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδm' : δ ≤ δm := by rw [hδdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδr : δ ≤ r := by rw [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδρ : δ ≤ ρ := by rw [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨η, hη, hηε, δ, hδ, ?_⟩
  intro x hx
  have hxr : ‖x - a‖ < r := lt_of_lt_of_le hx hδr
  have hxρ : ‖x - a‖ < ρ := lt_of_lt_of_le hx hδρ
  have hxp : ‖x - a‖ < δp := lt_of_lt_of_le hx hδp'
  have hxm : ‖x - a‖ < δm := lt_of_lt_of_le hx hδm'
  -- F x (b + η) > 0 and F x (b - η) < 0.
  have hPos : 0 < F x (b + η) := by
    have h := hδpF x (b + η) hxp (by simp [hδp])
    rw [abs_lt] at h
    linarith [h.1]
  have hNeg : F x (b - η) < 0 := by
    have h := hδmF x (b - η) hxm (by simp [hδm])
    rw [abs_lt] at h
    linarith [h.2]
  -- Fy x is positive on the interval, so F x is strictly increasing there.
  have hposx : ∀ t, b - η ≤ t → t ≤ b + η → 0 < Fy x t := by
    intro t h1 h2
    apply hρpos x t hxρ
    rw [abs_lt]; constructor <;> linarith
  -- Intermediate value theorem gives a zero y of F x in (b - η, b + η).
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := tII_6_16b (fun s => F x s) (fun s => Fy x s) (b - η) (b + η) (by linarith)
    (fun t h1 h2 => hDA x hxr t h1 h2)
    (fun t h1 h2 => hposx t h1 h2)
    hNeg hPos
  refine ⟨y, ⟨?_, hy3⟩, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · intro y' hy' hF0
    have h1 : b - η ≤ y' := by rw [abs_lt] at hy'; linarith [hy'.1]
    have h2 : y' ≤ b + η := by rw [abs_lt] at hy'; linarith [hy'.2]
    exact hy4 y' h1 h2 hF0
end P_tII_6_17a
alias tII_6_17a := P_tII_6_17a.tII_6_17a

/- II.6.17e: An estimate for a nearly linear equation -/
namespace P_tII_6_17e
theorem tII_6_17e (c c' u p e N K : ℝ) (hc : 0 < |c|) (h₁ : |c' - c| ≤ e) (h₂ : e ≤ |c| / 2) (h₃ : |c' * u + p| ≤ e * N) (h₄ : |p| ≤ K * N) (hN : 0 ≤ N) (hK : 0 ≤ K) : |u - (-(1 / c)) * p| ≤ e * ((2 * K / |c| + 2) / |c|) * N := by
  -- The error tolerance is nonnegative.
  have he : 0 ≤ e := le_trans (abs_nonneg (c' - c)) h₁
  -- The denominator is positive and nonzero.
  have hca : 0 < |c| := hc
  have hcne : c ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  -- The difference |c - c'| equals |c' - c|, so it is at most e.
  have hdiff : |c - c'| = |c' - c| := by
    have harg : c - c' = -(c' - c) := by ring
    rw [harg, abs_neg]
  -- The perturbed coefficient |c'| stays at least |c| / 2.
  have hineq : |c| ≤ |c - c'| + |c'| := by
    have := abs_sub_le c c' 0
    simp only [sub_zero] at this
    exact this
  have hcp : |c| / 2 ≤ |c'| := by
    linarith [hineq, hdiff, h₁, h₂]
  -- Bound |c' * u| by |c' * u + p| + |p|.
  have hprod0 : |c' * u| ≤ |c' * u + p| + |p| := by
    have := abs_add_le (c' * u + p) (-p)
    rw [abs_neg] at this
    have e2 : c' * u + p + -p = c' * u := by ring
    rw [e2] at this
    exact this
  have hprod : |c' * u| ≤ e * N + K * N := by
    linarith [hprod0, h₃, h₄]
  -- Divide by the lower bound on the coefficient to bound |u|.
  have habsprod : |c'| * |u| = |c' * u| := (abs_mul c' u).symm
  have h1 : |c| / 2 * |u| ≤ |c'| * |u| := mul_le_mul_of_nonneg_right hcp (abs_nonneg u)
  have hu : |u| ≤ 2 * (K + e) * N / |c| := by
    rw [le_div_iff₀ hca]
    nlinarith [h1, habsprod, hprod]
  -- The ratio 2e / |c| is at most one.
  have hratio : 2 * e / |c| ≤ 1 := by
    rw [div_le_iff₀ hca]
    linarith [h₂]
  -- Split c * u + p into (c - c') * u + (c' * u + p) and bound each part.
  have htri : |c * u + p| ≤ |(c - c') * u| + |c' * u + p| := by
    have := abs_add_le ((c - c') * u) (c' * u + p)
    have e3 : (c - c') * u + (c' * u + p) = c * u + p := by ring
    rw [e3] at this
    exact this
  have hsmall : |(c - c') * u| ≤ e * |u| := by
    rw [abs_mul]
    have hd : |c - c'| ≤ e := by
      rw [hdiff]
      exact h₁
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg u)
  have hsum : |c * u + p| ≤ e * |u| + e * N := by
    linarith [htri, hsmall, h₃]
  -- Estimate e * |u| using the bound on |u|.
  have hu' : e * |u| ≤ e * (2 * (K + e) * N / |c|) := mul_le_mul_of_nonneg_left hu he
  have hid : e * (2 * (K + e) * N / |c|) = e * N * (2 * K / |c|) + e * N * (2 * e / |c|) := by
    ring
  have hbound : e * N * (2 * e / |c|) ≤ e * N * 1 :=
    mul_le_mul_of_nonneg_left hratio (mul_nonneg he hN)
  -- Combine to bound the residual |c * u + p|.
  have hres : |c * u + p| ≤ e * N * (2 * K / |c| + 2) := by
    have hexp : e * N * (2 * K / |c| + 2) = e * N * (2 * K / |c|) + 2 * (e * N) := by
      ring
    linarith [hsum, hu', hid, hbound, hexp]
  -- The target expression equals (c * u + p) times 1 / c.
  have hinv : c * (1 / c) = 1 := by
    field_simp
  have hid2 : u - (-(1 / c)) * p = (c * u + p) * (1 / c) := by
    linear_combination (-u) * hinv
  -- Simplify the constant that appears after dividing by |c|.
  have hca' : |c| ≠ 0 := hca.ne'
  have key : e * ((2 * K / |c| + 2) / |c|) * N * |c| = e * N * (2 * K / |c| + 2) := by
    field_simp <;> ring
  -- Conclude the bound by moving the factor 1 / |c| across the inequality.
  rw [hid2, abs_mul, abs_div, abs_one, mul_one_div, div_le_iff₀ hca, key]
  exact hres
end P_tII_6_17e
alias tII_6_17e := P_tII_6_17e.tII_6_17e

/- II.6.17f: The equation for the increment of an implicit function -/
namespace P_tII_6_17f
theorem tII_6_17f (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (φ : Rn n → ℝ) (x g : Rn n) (ρ : ℝ) (hρ : 0 < ρ) (hF : ∀ x', ‖x' - x‖ < ρ → F x' (φ x') = 0) (hφ : CtsAt Set.univ φ x) (hd : ∀ x' y, ‖x' - x‖ < ρ → |y - φ x| < ρ → HasDer Set.univ (fun t => F x' t) y (Fy x' y)) (hFy : CtsP Fy x (φ x)) (hG : HasGrad (fun s => F s (φ x)) x g) (e : ℝ) (he : 0 < e) : ∃ δ > 0, ∀ h, ‖h‖ < δ → ∃ c', |c' - Fy x (φ x)| ≤ e ∧ |c' * (φ (x + h) - φ x) + dot g h| ≤ e * ‖h‖ := by
  -- Choose the continuity bound for the partial derivative Fy at (x, φ x).
  obtain ⟨dFy, hdFy, hFybound⟩ := hFy e he
  -- Choose the gradient bound for F(·, φ x) at x.
  obtain ⟨dG, hdG, hGbound⟩ := hG e he
  -- Choose the continuity bound for φ at x, small enough to also control the Fy bound.
  obtain ⟨dφ, hdφ, hφbound⟩ := hφ (min ρ dFy) (lt_min hρ hdFy)

  -- A point between two real numbers is no farther from the first than the endpoints are.
  have hbetween : ∀ t b z : ℝ, min b z ≤ t → t ≤ max b z →
      |t - b| ≤ |z - b| := by
    intro t b z hlo hhi
    rcases le_or_gt b z with hb | hb
    · have htl : b ≤ t := by simpa [min_eq_left hb] using hlo
      have htu : t ≤ z := by simpa [max_eq_right hb] using hhi
      rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hb' : z ≤ b := le_of_lt hb
      have htl : z ≤ t := by simpa [min_eq_right hb'] using hlo
      have htu : t ≤ b := by simpa [max_eq_left hb'] using hhi
      rw [abs_of_nonpos (sub_nonpos.mpr hb')]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

  -- The increment δ works for every hypothesis at once.
  refine ⟨min ρ (min dφ (min dFy dG)), lt_min hρ (lt_min hdφ (lt_min hdFy hdG)), ?_⟩
  intro h hh

  -- Each neighbourhood radius is at least δ.
  have hhρ : ‖h‖ < ρ :=
    lt_of_lt_of_le hh (min_le_left _ _)
  have hhdφ : ‖h‖ < dφ :=
    lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhdFy : ‖h‖ < dFy :=
    lt_of_lt_of_le hh
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hhdG : ‖h‖ < dG :=
    lt_of_lt_of_le hh
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))

  -- The shift (x + h) - x equals h.
  have hxh : x + h - x = h := by abel

  -- Continuity of φ gives |φ(x+h) - φ x| < min ρ dFy.
  have hφout := hφbound (x + h) (Set.mem_univ _) (by rw [hxh]; exact hhdφ)
  have hdiff : |φ (x + h) - φ x| < min ρ dFy := by
    rw [Real.norm_eq_abs] at hφout
    exact hφout
  have hdiffρ : |φ (x + h) - φ x| < ρ :=
    lt_of_lt_of_le hdiff (min_le_left _ _)
  have hdiffFy : |φ (x + h) - φ x| < dFy :=
    lt_of_lt_of_le hdiff (min_le_right _ _)

  -- Apply the mean value theorem to t ↦ F (x + h) t between φ x and φ (x + h).
  have hder : ∀ t, min (φ x) (φ (x + h)) ≤ t →
      t ≤ max (φ x) (φ (x + h)) →
      HasDer Set.univ (fun t => F (x + h) t) t (Fy (x + h) t) := by
    intro t hlo hhi
    have htbound := hbetween t (φ x) (φ (x + h)) hlo hhi
    have htdist : |t - φ x| < ρ := lt_of_le_of_lt htbound hdiffρ
    exact hd (x + h) t (by rw [hxh]; exact hhρ) htdist
  obtain ⟨ξ, hξlo, hξhi, hmvt⟩ :=
    tII_6_0m (fun t => F (x + h) t) (fun t => Fy (x + h) t)
      (φ x) (φ (x + h)) hder
  have hmvt' : F (x + h) (φ (x + h)) - F (x + h) (φ x) = Fy (x + h) ξ * (φ (x + h) - φ x) :=
    hmvt

  -- The mean value point ξ is close enough to φ x for continuity of Fy.
  have hξdist : |ξ - φ x| < dFy := by
    have hξbound := hbetween ξ (φ x) (φ (x + h)) hξlo hξhi
    exact lt_of_le_of_lt hξbound hdiffFy

  -- Continuity of Fy gives |Fy(x+h, ξ) - Fy(x, φ x)| < e.
  have hcclose : |Fy (x + h) ξ - Fy x (φ x)| < e :=
    hFybound (x + h) ξ (by rw [hxh]; exact hhdFy) hξdist

  -- The gradient estimate for F(·, φ x) at x.
  have hg : |F (x + h) (φ x) - F x (φ x) - dot g h| ≤ e * ‖h‖ := hGbound h hhdG

  -- F vanishes on the implicit curve at x + h and at x.
  have hzero1 : F (x + h) (φ (x + h)) = 0 :=
    hF (x + h) (by rw [hxh]; exact hhρ)
  have hzero0 : F x (φ x) = 0 :=
    hF x (by rw [sub_self, norm_zero]; exact hρ)

  -- Take c' = Fy(x+h, ξ), which satisfies the first estimate.
  refine ⟨Fy (x + h) ξ, le_of_lt hcclose, ?_⟩
  -- The increment identity: c' (φ(x+h) - φ x) + g · h = -(F(x+h, φ x) - F(x, φ x) - g · h).
  have hsum :
      Fy (x + h) ξ * (φ (x + h) - φ x) + dot g h =
        -(F (x + h) (φ x) - F x (φ x) - dot g h) := by
    have hY : Fy (x + h) ξ * (φ (x + h) - φ x) =
        F (x + h) (φ (x + h)) - F (x + h) (φ x) := hmvt'.symm
    rw [hY, hzero1, hzero0]
    ring
  rw [hsum, abs_neg]
  exact hg
end P_tII_6_17f
alias tII_6_17f := P_tII_6_17f.tII_6_17f

/- II.6.17b: The gradient of an implicit function at a point -/
namespace P_tII_6_17b
theorem tII_6_17b (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (φ : Rn n → ℝ) (x g : Rn n) (ρ : ℝ) (hρ : 0 < ρ) (hF : ∀ x', ‖x' - x‖ < ρ → F x' (φ x') = 0) (hφ : CtsAt Set.univ φ x) (hd : ∀ x' y, ‖x' - x‖ < ρ → |y - φ x| < ρ → HasDer Set.univ (fun t => F x' t) y (Fy x' y)) (hFy : CtsP Fy x (φ x)) (hne : Fy x (φ x) ≠ 0) (hG : HasGrad (fun s => F s (φ x)) x g) : HasGrad φ x ((-(1 / Fy x (φ x))) • g) := by
  intro ε hε
  -- Abbreviations for the coefficient, the gradient bound, and the constant.
  let c : ℝ := Fy x (φ x)
  let K : ℝ := ‖g‖
  let C : ℝ := (2 * K / |c| + 2) / |c|
  let e : ℝ := min (|c| / 2) (ε / C)
  -- The absolute value of the nonzero coefficient is positive.
  have hc : 0 < |c| := by
    exact abs_pos.mpr hne
  -- The gradient norm is nonnegative.
  have hK : 0 ≤ K := norm_nonneg g
  -- The constant in the error estimate is positive.
  have hC : 0 < C := by
    refine div_pos ?_ hc
    have h2K : 0 ≤ 2 * K / |c| := div_nonneg (by linarith) (le_of_lt hc)
    linarith
  -- The chosen error tolerance is positive.
  have he : 0 < e := by
    exact lt_min (div_pos hc (by norm_num)) (div_pos hε hC)
  -- This tolerance is at most half the coefficient's absolute value.
  have hehalf : e ≤ |c| / 2 := min_le_left _ _
  -- This tolerance is at most ε divided by the constant.
  have heeps : e ≤ ε / C := min_le_right _ _
  -- Multiplying the tolerance by the constant gives an error at most ε.
  have heC : e * C ≤ ε := by
    calc
      e * C ≤ (ε / C) * C :=
        mul_le_mul_of_nonneg_right heeps (le_of_lt hC)
      _ = ε := by
        field_simp [ne_of_gt hC]
  -- The implicit-function estimate gives a local bound for every small increment.
  obtain ⟨δ, hδ, hδprop⟩ :=
    tII_6_17f n F Fy φ x g ρ hρ hF hφ hd hFy hG e he
  -- The required neighbourhood is the one from the implicit-function estimate.
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  -- The implicit-function estimate provides a coefficient and an error bound.
  obtain ⟨c', hc', hu⟩ := hδprop h hh
  -- The coefficient estimate is the one required by the quotient bound.
  have hc'c : |c' - c| ≤ e := hc'
  -- The increment estimate has the required form.
  have hcoef : |c' * (φ (x + h) - φ x) + dot g h| ≤ e * ‖h‖ := hu
  -- The increment norm is nonnegative.
  have hnorm : 0 ≤ ‖h‖ := norm_nonneg h
  -- Cauchy–Schwarz bounds the inner product by the gradient norm times the increment norm.
  have hp : |dot g h| ≤ K * ‖h‖ := tII_4_3 n g h
  -- The quotient estimate controls the difference of φ from its linear approximation.
  have herror :
      |(φ (x + h) - φ x) - (-(1 / c)) * dot g h| ≤ e * C * ‖h‖ := by
    have hq :=
      tII_6_17e c c' (φ (x + h) - φ x) (dot g h) e ‖h‖ K
        hc hc'c hehalf hcoef hp hnorm hK
    exact hq
  -- Scalar multiplication in the first argument of the inner product.
  have hdot :
      dot ((-(1 / Fy x (φ x))) • g) h = (-(1 / Fy x (φ x))) * dot g h :=
    (tII_4_1d n g h h (-(1 / Fy x (φ x)))).2.2.1
  -- The final error is bounded by ε times the norm of the increment.
  calc
    |φ (x + h) - φ x - dot ((-(1 / Fy x (φ x))) • g) h|
        = |(φ (x + h) - φ x) - (-(1 / c)) * dot g h| := by rw [hdot]
    _ ≤ e * C * ‖h‖ := herror
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right heC hnorm
end P_tII_6_17b
alias tII_6_17b := P_tII_6_17b.tII_6_17b

/- II.6.17d: The implicit function of several variables is continuous -/
namespace P_tII_6_17d
theorem tII_6_17d (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (a : Rn n) (b δ η : ℝ) (φ : Rn n → ℝ) (hF : ∀ x y, ‖x - a‖ < δ → |y - b| < η → CtsP F x y ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ CtsP Fy x y ∧ 0 < Fy x y) (hφ : ∀ x, ‖x - a‖ < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) (x : Rn n) (hx : ‖x - a‖ < δ) : CtsAt Set.univ φ x := by
  unfold CtsAt
  intro ε hε
  -- The value φ x lies in the allowed interval around b.
  have hφx := hφ x hx
  have h0 : F x (φ x) = 0 := hφx.2.1
  -- Both margins from the centre (x, φ x) are positive.
  have hleft : 0 < δ - ‖x - a‖ := by linarith
  have hright : 0 < η - |φ x - b| := by linarith [hφx.1]
  -- Choose a common radius r' inside both margins.
  obtain ⟨r', hr'pos, hr1, hr2⟩ : ∃ r' : ℝ, 0 < r' ∧ r' ≤ δ - ‖x - a‖ ∧ r' ≤ η - |φ x - b| :=
    ⟨min (δ - ‖x - a‖) (η - |φ x - b|), lt_min hleft hright, min_le_left _ _, min_le_right _ _⟩
  -- Points within r' of the centre stay inside the original domain (both coordinates).
  have hdist : ∀ z w, ‖z - x‖ < r' → |w - φ x| < r' → ‖z - a‖ < δ ∧ |w - b| < η := by
    intro z w hzx hwp
    have h1 : ‖z - a‖ ≤ ‖z - x‖ + ‖x - a‖ := by
      have := norm_add_le (z - x) (x - a)
      rwa [sub_add_sub_cancel] at this
    have h2 : |w - b| ≤ |w - φ x| + |φ x - b| := by
      have := abs_add_le (w - φ x) (φ x - b)
      rwa [sub_add_sub_cancel] at this
    constructor <;> linarith
  -- Continuity of F in the first variable and the derivative hypotheses hold on this neighbourhood.
  have hc : ∀ z w, ‖z - x‖ < r' → |w - φ x| < r' → CtsP F z w := by
    intro z w hzx hwp
    obtain ⟨h1, h2⟩ := hdist z w hzx hwp
    exact (hF z w h1 h2).1
  have hd : ∀ z w, ‖z - x‖ < r' → |w - φ x| < r' →
      HasDer Set.univ (fun t => F z t) w (Fy z w) := by
    intro z w hzx hwp
    obtain ⟨h1, h2⟩ := hdist z w hzx hwp
    exact (hF z w h1 h2).2.1
  -- Continuity of Fy at the centre and its positivity there.
  have hFy : CtsP Fy x (φ x) := (hF x (φ x) hx hφx.1).2.2.1
  have hne : 0 < Fy x (φ x) := (hF x (φ x) hx hφx.1).2.2.2
  -- Local implicit-function result with tolerance min ε r'.
  have hmin : 0 < min ε r' := lt_min hε hr'pos
  obtain ⟨η', hη', hη'le, ρ, hρ, hlocal⟩ :=
    tII_6_17a n F Fy x (φ x) r' hr'pos hc hd hFy h0 hne (min ε r') hmin
  have hη'ε : η' ≤ ε := le_trans hη'le (min_le_left _ _)
  have hη'r : η' ≤ r' := le_trans hη'le (min_le_right _ _)
  -- The radius for the final statement is the smaller of ρ and r'.
  refine ⟨min ρ r', lt_min hρ hr'pos, ?_⟩
  intro z _ hzx
  have hzρ : ‖z - x‖ < ρ := lt_of_lt_of_le hzx (min_le_left _ _)
  have hzr : ‖z - x‖ < r' := lt_of_lt_of_le hzx (min_le_right _ _)
  -- z lies in the original domain.
  have hpos : |φ x - φ x| < r' := by
    rw [sub_self, abs_zero]
    exact hr'pos
  have hzdom : ‖z - a‖ < δ := (hdist z (φ x) hzr hpos).1
  -- The local result gives a zero y of F z near φ x.
  obtain ⟨y, ⟨hnear, hzero⟩, _⟩ := hlocal z hzρ
  -- That zero lies in the η-interval, so uniqueness forces y = φ z.
  have hyr : |y - φ x| < r' := lt_of_lt_of_le hnear hη'r
  have hyb : |y - b| < η := (hdist z y hzr hyr).2
  have hyEq : y = φ z := (hφ z hzdom).2.2 y hyb hzero
  -- Conclude |φ z - φ x| = |y - φ x| < η' ≤ ε.
  rw [Real.norm_eq_abs, ← hyEq]
  exact lt_of_lt_of_le hnear hη'ε
end P_tII_6_17d
alias tII_6_17d := P_tII_6_17d.tII_6_17d

/- II.6.17: Implicit function theorem in several variables -/
namespace P_tII_6_17
theorem tII_6_17 (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (G : Rn n → ℝ → Rn n) (a : Rn n) (b r : ℝ) (hr : 0 < r) (hd : ∀ x y, ‖x - a‖ < r → |y - b| < r → CtsP F x y ∧ HasGrad (fun s => F s y) x (G x y) ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ CtsP Fy x y) (h0 : F a b = 0) (hne : 0 < Fy a b) : ∃ δ > 0, ∃ η > 0, ∃ φ : Rn n → ℝ, φ a = b ∧ (∀ x, ‖x - a‖ < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) ∧ ∀ x, ‖x - a‖ < δ → HasGrad φ x ((-(1 / Fy x (φ x))) • G x (φ x)) := by
  -- Fy is continuous at (a,b), since (a,b) lies in the box of radius r.
  have hFyc : CtsP Fy a b :=
    (hd a b (by rw [sub_self, norm_zero]; exact hr)
      (by rw [sub_self, abs_zero]; exact hr)).2.2.2
  -- Fy is positive on a box of some radius ρ around (a,b).
  obtain ⟨ρ, hρ, hρbox⟩ := tII_6_17c n Fy a b hFyc hne
  -- Fix a common radius r' that lies inside both boxes.
  obtain ⟨r', hr', hr'r, hr'ρ⟩ : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ r' ≤ ρ :=
    ⟨min r ρ, lt_min hr hρ, min_le_left _ _, min_le_right _ _⟩
  -- On the box of radius r', all the hypotheses hold and Fy is positive.
  have hbox' : ∀ x y, ‖x - a‖ < r' → |y - b| < r' →
      CtsP F x y ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧
        CtsP Fy x y ∧ 0 < Fy x y := by
    intro x y hx hy
    have hxR : ‖x - a‖ < r := lt_of_lt_of_le hx hr'r
    have hyR : |y - b| < r := lt_of_lt_of_le hy hr'r
    have hxρ : ‖x - a‖ < ρ := lt_of_lt_of_le hx hr'ρ
    have hyρ : |y - b| < ρ := lt_of_lt_of_le hy hr'ρ
    obtain ⟨h1, _, h3, h4⟩ := hd x y hxR hyR
    exact ⟨h1, h3, h4, hρbox x y hxρ hyρ⟩
  -- Apply the root-existence result on the box of radius r'.
  obtain ⟨η, hη, hηle, δ₀, hδ₀, hsol⟩ :=
    tII_6_17a n F Fy a b r' hr'
      (fun x y hx hy => (hbox' x y hx hy).1)
      (fun x y hx hy => (hbox' x y hx hy).2.1)
      (by
        have h := (hbox' a b (by rw [sub_self, norm_zero]; exact hr')
          (by rw [sub_self, abs_zero]; exact hr')).2.2.1
        exact h)
      h0 hne r' hr'
  -- Choose the final radius δ, small enough for the root and the box.
  obtain ⟨δ, hδ, hδle, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ r' :=
    ⟨min δ₀ r', lt_min hδ₀ hr', min_le_left _ _, min_le_right _ _⟩
  -- Pick a root for each x near a, and set it to 0 choice far away.
  have hex : ∀ x : Rn n, ∃ y : ℝ, (‖x - a‖ < δ →
      (|y - b| < η ∧ F x y = 0) ∧ ∀ y', |y' - b| < η → F x y' = 0 → y' = y) := by
    intro x
    by_cases hx : ‖x - a‖ < δ
    · obtain ⟨y, hy⟩ := hsol x (lt_of_lt_of_le hx hδle)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨b, fun h => absurd h hx⟩
  -- Define φ as the chosen root function.
  choose φ hφ using hex
  -- Record the root and uniqueness properties of φ near a.
  have hφprop : ∀ x, ‖x - a‖ < δ →
      (|φ x - b| < η ∧ F x (φ x) = 0) ∧
        ∀ y', |y' - b| < η → F x y' = 0 → y' = φ x :=
    fun x hx => hφ x hx
  -- Uniqueness at a identifies φ a with b.
  have hφa : φ a = b := by
    have ha : ‖a - a‖ < δ := by rw [sub_self, norm_zero]; exact hδ
    have hb : |b - b| < η := by rw [sub_self, abs_zero]; exact hη
    exact ((hφprop a ha).2 b hb h0).symm
  -- Continuity of φ at each point near a.
  have hcts : ∀ x, ‖x - a‖ < δ → CtsAt Set.univ φ x := by
    intro x hx
    have hF' : ∀ x y, ‖x - a‖ < δ → |y - b| < η →
        CtsP F x y ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧
          CtsP Fy x y ∧ 0 < Fy x y :=
      fun x y hx hy => hbox' x y (lt_of_lt_of_le hx hδr) (lt_of_lt_of_le hy hηle)
    have hφ' : ∀ x, ‖x - a‖ < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧
        ∀ y, |y - b| < η → F x y = 0 → y = φ x :=
      fun x hx => ⟨(hφprop x hx).1.1, (hφprop x hx).1.2, (hφprop x hx).2⟩
    exact tII_6_17d n F Fy a b δ η φ hF' hφ' x hx
  -- Assemble the root statement and the gradient statement.
  refine ⟨δ, hδ, η, hη, φ, hφa,
    fun x hx => ⟨(hφprop x hx).1.1, (hφprop x hx).1.2, (hφprop x hx).2⟩, ?_⟩
  intro x hx
  -- Radius q for the gradient argument, inside both boxes around x and φ x.
  have hxδ : 0 < δ - ‖x - a‖ := by linarith
  have hxη : 0 < η - |φ x - b| := by linarith [(hφprop x hx).1.1]
  obtain ⟨q, hq, hqδ, hqη⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ δ - ‖x - a‖ ∧ q ≤ η - |φ x - b| :=
    ⟨min (δ - ‖x - a‖) (η - |φ x - b|), lt_min hxδ hxη, min_le_left _ _, min_le_right _ _⟩
  -- The root identity holds near x.
  have hFroot : ∀ x', ‖x' - x‖ < q → F x' (φ x') = 0 := by
    intro x' hx'
    have htri : ‖x' - a‖ ≤ ‖x' - x‖ + ‖x - a‖ := by
      have e : x' - a = (x' - x) + (x - a) := by abel
      rw [e]
      exact norm_add_le _ _
    have hx'a : ‖x' - a‖ < δ := by linarith
    exact (hφprop x' hx'a).1.2
  -- The derivative hypothesis holds near x and φ x.
  have hDer : ∀ x' y, ‖x' - x‖ < q → |y - φ x| < q →
      HasDer Set.univ (fun t => F x' t) y (Fy x' y) := by
    intro x' y hx' hy
    have htri : ‖x' - a‖ ≤ ‖x' - x‖ + ‖x - a‖ := by
      have e : x' - a = (x' - x) + (x - a) := by abel
      rw [e]
      exact norm_add_le _ _
    have hx'a : ‖x' - a‖ < δ := by linarith
    have hyb : |y - b| < η := by
      have h1 : |y - b| ≤ |y - φ x| + |φ x - b| := abs_sub_le y (φ x) b
      linarith
    exact (hbox' x' y (lt_of_lt_of_le hx'a hδr) (lt_of_lt_of_le hyb hηle)).2.1
  -- Facts at the point (x, φ x).
  have hxR : ‖x - a‖ < r := lt_of_lt_of_le hx (le_trans hδr hr'r)
  have hφR : |φ x - b| < r := lt_of_lt_of_le (hφprop x hx).1.1 (le_trans hηle hr'r)
  have hFyx : CtsP Fy x (φ x) := (hbox' x (φ x) (lt_of_lt_of_le hx hδr)
    (lt_of_lt_of_le (hφprop x hx).1.1 hηle)).2.2.1
  have hposx : 0 < Fy x (φ x) := (hbox' x (φ x) (lt_of_lt_of_le hx hδr)
    (lt_of_lt_of_le (hφprop x hx).1.1 hηle)).2.2.2
  have hGx : HasGrad (fun s => F s (φ x)) x (G x (φ x)) :=
    (hd x (φ x) hxR hφR).2.1
  -- Apply the gradient result with the radius q.
  exact tII_6_17b n F Fy φ x (G x (φ x)) q hq hFroot (hcts x hx) hDer hFyx hposx.ne' hGx
end P_tII_6_17
alias tII_6_17 := P_tII_6_17.tII_6_17

/- II.6.17n: Implicit function theorem in several variables, for either sign of the derivative -/
namespace P_tII_6_17n
theorem tII_6_17n (n : ℕ) (F Fy : Rn n → ℝ → ℝ) (G : Rn n → ℝ → Rn n) (a : Rn n) (b r : ℝ) (hr : 0 < r) (hd : ∀ x y, ‖x - a‖ < r → |y - b| < r → CtsP F x y ∧ HasGrad (fun s => F s y) x (G x y) ∧ HasDer Set.univ (fun t => F x t) y (Fy x y) ∧ CtsP Fy x y) (h0 : F a b = 0) (hne : Fy a b ≠ 0) : ∃ δ > 0, ∃ η > 0, ∃ φ : Rn n → ℝ, φ a = b ∧ (∀ x, ‖x - a‖ < δ → |φ x - b| < η ∧ F x (φ x) = 0 ∧ ∀ y, |y - b| < η → F x y = 0 → y = φ x) ∧ ∀ x, ‖x - a‖ < δ → HasGrad φ x ((-(1 / Fy x (φ x))) • G x (φ x)) := by
  -- Split on the sign of Fy a b: if it is positive, use the earlier theorem directly.
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Negative case: the derivative of F is negative, so we flip the sign of F, Fy and G.
    have hnegpos : 0 < -Fy a b := by linarith
    -- Step 1: the negated data satisfies the hypotheses of the earlier theorem.
    have hdn : ∀ x y, ‖x - a‖ < r → |y - b| < r →
        CtsP (fun u v => -F u v) x y ∧
        HasGrad (fun s => -F s y) x (-G x y) ∧
        HasDer Set.univ (fun t => -F x t) y (-Fy x y) ∧
        CtsP (fun u v => -Fy u v) x y := by
      intro x y hx hy
      rcases hd x y hx hy with ⟨hcf, hg, hder, hcy⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Step 2: continuity of -F follows from continuity of F.
        unfold CtsP at hcf ⊢
        intro ε hε
        rcases hcf ε hε with ⟨δ, hδ, hbound⟩
        refine ⟨δ, hδ, ?_⟩
        intro u v hu hv
        have hvb : |F u v - F x y| < ε := hbound u v hu hv
        show |-F u v - -F x y| < ε
        have heq : -F u v - -F x y = -(F u v - F x y) := by ring
        rw [heq, abs_neg]
        exact hvb
      · -- Step 3: the gradient of -F is -G, since the dot product flips sign.
        unfold HasGrad at hg ⊢
        intro ε hε
        rcases hg ε hε with ⟨δ, hδ, hbound⟩
        refine ⟨δ, hδ, ?_⟩
        intro h hh
        have hvb : |F (x + h) y - F x y - dot (G x y) h| ≤ ε * ‖h‖ := hbound h hh
        have hdot : dot (-G x y) h = -dot (G x y) h := by
          simp [dot, Finset.sum_neg_distrib]
        show |-F (x + h) y - -F x y - dot (-G x y) h| ≤ ε * ‖h‖
        rw [hdot]
        have heq : -F (x + h) y - -F x y - -dot (G x y) h
            = -(F (x + h) y - F x y - dot (G x y) h) := by ring
        rw [heq, abs_neg]
        exact hvb
      · -- Step 4: the derivative in the second variable of -F is -Fy.
        unfold HasDer FunLim at hder ⊢
        intro ε hε
        rcases hder ε hε with ⟨δ, hδ, hbound⟩
        refine ⟨δ, hδ, ?_⟩
        intro t _ hne_t hdist
        have hvb : |(F x t - F x y) / (t - y) - Fy x y| < ε :=
          hbound t (Set.mem_univ _) hne_t hdist
        show |(-F x t - -F x y) / (t - y) - -Fy x y| < ε
        have heq : (-F x t - -F x y) / (t - y) - -Fy x y
            = -((F x t - F x y) / (t - y) - Fy x y) := by ring
        rw [heq, abs_neg]
        exact hvb
      · -- Step 5: continuity of -Fy follows from continuity of Fy.
        unfold CtsP at hcy ⊢
        intro ε hε
        rcases hcy ε hε with ⟨δ, hδ, hbound⟩
        refine ⟨δ, hδ, ?_⟩
        intro u v hu hv
        have hvb : |Fy u v - Fy x y| < ε := hbound u v hu hv
        show |-Fy u v - -Fy x y| < ε
        have heq : -Fy u v - -Fy x y = -(Fy u v - Fy x y) := by ring
        rw [heq, abs_neg]
        exact hvb
    -- Step 6: -F vanishes at (a, b).
    have h0n : -F a b = 0 := by rw [h0, neg_zero]
    -- Step 7: apply the earlier theorem to the negated data.
    rcases tII_6_17 n (fun x y => -F x y) (fun x y => -Fy x y)
        (fun x y => -G x y) a b r hr hdn h0n hnegpos with
      ⟨δ, hδ, η, hη, φ, hφ, hprops, hgrad⟩
    refine ⟨δ, hδ, η, hη, φ, hφ, ?_, ?_⟩
    · -- Step 8: the zero set and uniqueness carry over, since -F = 0 iff F = 0.
      intro x hx
      rcases hprops x hx with ⟨hclose, hzero, huniq⟩
      have hz : -F x (φ x) = 0 := hzero
      refine ⟨hclose, neg_eq_zero.mp hz, ?_⟩
      intro y hy hFy
      exact huniq y hy (by show -F x y = 0; rw [hFy, neg_zero])
    · -- Step 9: the gradient formula agrees after the sign flips cancel.
      intro x hx
      have key : HasGrad φ x ((-(1 / -Fy x (φ x))) • (-G x (φ x))) := hgrad x hx
      have hc : -(1 / -Fy x (φ x)) = 1 / Fy x (φ x) := by
        rw [div_neg, neg_neg]
      rw [hc, smul_neg, ← neg_smul] at key
      exact key
  · -- Positive case: the earlier theorem applies directly.
    exact tII_6_17 n F Fy G a b r hr hd h0 hgt
end P_tII_6_17n
alias tII_6_17n := P_tII_6_17n.tII_6_17n

/- II.6.18a: Vectors with the same orthogonal vectors -/
namespace P_tII_6_18a
theorem tII_6_18a (n : ℕ) (u w : Rn n) (hw : w ≠ 0) (h : ∀ v, dot w v = 0 → dot u v = 0) : ∃ c : ℝ, u = c • w := by
  -- The squared norm of the nonzero vector w equals dot w w, and it is positive, so dot w w ≠ 0.
  have hnormw : ‖w‖ ^ 2 = dot w w := (tII_4_1 n w w 0).2.2.2.2
  have hnormwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwwne : dot w w ≠ 0 := by
    rw [← hnormw]
    exact pow_ne_zero 2 hnormwpos.ne'

  -- Choose c with c * dot w w = dot u w (c is the usual projection coefficient).
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * dot w w = dot u w :=
    ⟨dot u w / dot w w, by field_simp [hwwne]⟩

  -- Let v be the difference u - c • w.
  obtain ⟨v, hv⟩ : ∃ v : Rn n, v = u - c • w := ⟨_, rfl⟩

  -- The difference v is orthogonal to w: dot w v = dot w u - c * dot w w = 0.
  have hwv : dot w v = 0 := by
    have h1 := (tII_4_1d n w u (c • w) c).2.2.2.2.2
    have h2 := (tII_4_1d n w u w c).1
    have h3 := (tII_4_1d n w w w c).2.2.2.2.1
    rw [hv]
    linarith

  -- The hypothesis applied to v gives dot u v = 0.
  have huv : dot u v = 0 := h v hwv

  -- Expanding dot v v shows it equals dot u v - c * dot w v, which is 0.
  have hvv : dot v v = 0 := by
    have h1 : dot v v = dot v (u - c • w) := by rw [hv]
    have h2 := (tII_4_1d n v u (c • w) c).2.2.2.2.2
    have h3 := (tII_4_1d n v w w c).2.2.2.2.1
    have h4 := (tII_4_1d n v u (c • w) c).1
    have h5 : dot v w = 0 := by
      rw [(tII_4_1d n v w w c).1]
      exact hwv
    have hvu : dot v u = 0 := by
      rw [h4]
      exact huv
    have key : dot v v = dot v u - c * dot v w := by
      rw [h1, h2, h3]
    simp [key, h5, hvu]

  -- A vector with zero squared norm is the zero vector.
  have hnormv : ‖v‖ ^ 2 = dot v v := (tII_4_1 n v v 0).2.2.2.2
  have hvnormsq : ‖v‖ ^ 2 = 0 := by
    rw [hnormv, hvv]
  have hvnorm : ‖v‖ = 0 := by
    nlinarith [norm_nonneg v]
  have hvzero : v = 0 := norm_eq_zero.mp hvnorm

  -- Conclude u = c • w from v = 0.
  refine ⟨c, ?_⟩
  have hdiff : u - c • w = 0 := by
    rw [← hv]
    exact hvzero
  exact sub_eq_zero.mp hdiff
end P_tII_6_18a
alias tII_6_18a := P_tII_6_18a.tII_6_18a

/- II.6.18b: Small steps in two directions stay in the ball -/
namespace P_tII_6_18b
theorem tII_6_18b (n : ℕ) (a v w : Rn n) (r : ℝ) (hr : 0 < r) : ∃ ρ > 0, ∀ t s : ℝ, |t| < ρ → |s| < ρ → ‖a + t • v + s • w - a‖ < r := by
  -- The chosen denominator d is positive.
  let d : ℝ := ‖v‖ + ‖w‖ + 1
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hd0 : d ≠ 0 := ne_of_gt hd
  -- The radius r / d is positive.
  have hq : 0 < r / d := div_pos hr hd
  refine ⟨r / d, hq, ?_⟩
  intro t s ht hs
  -- Scaling a vector scales its norm by the absolute value of the scalar.
  have htv : ‖t • v‖ = |t| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hsw : ‖s • w‖ = |s| * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  -- The two translations by a cancel.
  have hcancel : a + t • v + s • w - a = t • v + s • w := by
    abel
  -- Each scaled norm is at most (r / d) times the norm of its vector.
  have hfirst : |t| * ‖v‖ ≤ (r / d) * ‖v‖ :=
    mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
  have hsecond : |s| * ‖w‖ ≤ (r / d) * ‖w‖ :=
    mul_le_mul_of_nonneg_right hs.le (norm_nonneg w)
  -- The denominator d exceeds ‖v‖ + ‖w‖.
  have hden : ‖v‖ + ‖w‖ < d := by
    dsimp [d]
    linarith
  -- (r / d) * d equals r.
  have hqD : (r / d) * d = r := by
    field_simp
  -- The sum of the two scaled norms is strictly less than r.
  have hsum : |t| * ‖v‖ + |s| * ‖w‖ < r := by
    have h3 : (r / d) * (‖v‖ + ‖w‖) < (r / d) * d := by
      nlinarith [hq, hden]
    nlinarith [hfirst, hsecond, h3, hqD]
  -- The triangle inequality bounds the norm of the sum by the sum of the norms.
  have htri := tII_4_4 n (t • v) (s • w)
  rw [htv, hsw] at htri
  rw [hcancel]
  linarith
end P_tII_6_18b
alias tII_6_18b := P_tII_6_18b.tII_6_18b

/- II.6.18c: Continuity along two directions -/
namespace P_tII_6_18c
theorem tII_6_18c (n : ℕ) (q : Rn n → ℝ) (a v w : Rn n) (t s : ℝ) (hq : CtsAt Set.univ q (a + t • v + s • w)) : Cts2 (fun t' s' => q (a + t' • v + s' • w)) t s := by
  -- Unpack continuity of q at the base point, with radius δ for ε.
  intro ε hε
  obtain ⟨δ, hδ, hqδ⟩ := hq ε hε
  -- The denominator ‖v‖ + ‖w‖ + 1 is positive.
  have hM : 0 ≤ ‖v‖ + ‖w‖ := by positivity
  have hden : 0 < ‖v‖ + ‖w‖ + 1 := by linarith
  -- Choose the parameter radius η with η * (‖v‖ + ‖w‖ + 1) = δ.
  have key : ∃ η > 0, η * (‖v‖ + ‖w‖ + 1) = δ :=
    ⟨δ / (‖v‖ + ‖w‖ + 1), div_pos hδ hden, by field_simp⟩
  obtain ⟨η, hη, hηeq⟩ := key
  -- The product η * (‖v‖ + ‖w‖) is strictly less than δ.
  have hsmall : η * (‖v‖ + ‖w‖) < δ := by
    have hexp : η * (‖v‖ + ‖w‖ + 1) = η * (‖v‖ + ‖w‖) + η := by ring
    linarith
  -- Parameter bounds control the norm of the difference of the vectors.
  have hpointbound : ∀ x y : ℝ, |x - t| < η → |y - s| < η →
      ‖(x - t) • v + (y - s) • w‖ ≤ η * (‖v‖ + ‖w‖) := by
    intro x y hx hy
    have h1 : |x - t| * ‖v‖ ≤ η * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg v)
    have h2 : |y - s| * ‖w‖ ≤ η * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg w)
    have h3 : ‖(x - t) • v + (y - s) • w‖ ≤ ‖(x - t) • v‖ + ‖(y - s) • w‖ :=
      tII_4_4 n _ _
    have h4 : ‖(x - t) • v‖ + ‖(y - s) • w‖ = |x - t| * ‖v‖ + |y - s| * ‖w‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    rw [mul_add]
    linarith
  -- The moved points are within δ of the base point.
  have hpoints : ∀ x y : ℝ, |x - t| < η → |y - s| < η →
      ‖(a + x • v + y • w) - (a + t • v + s • w)‖ < δ := by
    intro x y hx hy
    have hl : (a + x • v + y • w) - (a + t • v + s • w) = (x - t) • v + (y - s) • w := by
      module
    rw [hl]
    exact lt_of_le_of_lt (hpointbound x y hx hy) hsmall
  -- Conclude the continuity bound with radius η.
  refine ⟨η, hη, ?_⟩
  intro x y hx hy
  show |q (a + x • v + y • w) - q (a + t • v + s • w)| < ε
  have hout := hqδ (a + x • v + y • w) (Set.mem_univ _) (hpoints x y hx hy)
  rw [Real.norm_eq_abs] at hout
  exact hout
end P_tII_6_18c
alias tII_6_18c := P_tII_6_18c.tII_6_18c

/- II.6.18d: The inner product with a continuous vector function -/
namespace P_tII_6_18d
theorem tII_6_18d (n : ℕ) (G : Rn n → Rn n) (v x : Rn n) (hG : CtsAt Set.univ G x) : CtsAt Set.univ (fun y => dot (G y) v) x := by
  unfold CtsAt
  unfold CtsAt at hG
  -- Take an arbitrary tolerance ε > 0 for the output.
  intro ε hε
  -- Positive bound on ‖v‖ + 1, which avoids division by zero.
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  -- Choose an input tolerance ε / (‖v‖ + 1) for G, which is positive.
  have htol : 0 < ε / (‖v‖ + 1) := div_pos hε hv1
  obtain ⟨δ, hδpos, hδ⟩ := hG (ε / (‖v‖ + 1)) htol
  -- The chosen tolerance multiplied by ‖v‖ stays below ε.
  have hprod : ε / (‖v‖ + 1) * ‖v‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hv1]
    nlinarith [norm_nonneg v, hε]
  -- Rewrite the difference of the two inner products as one inner product.
  have hsub (y : Rn n) : dot (G y - G x) v = dot (G y) v - dot (G x) v := by
    have e1 := (tII_4_1d n (G y - G x) v v 1).1
    have e2 := (tII_4_1d n v (G y) (G x) 1).2.2.2.2.2
    have e3 := (tII_4_1d n (G y) v v 1).1
    have e4 := (tII_4_1d n (G x) v v 1).1
    linarith [e1, e2, e3, e4]
  -- Use the continuity of G at x with the chosen tolerance.
  refine ⟨δ, hδpos, ?_⟩
  intro y hy hdist
  have hclose : ‖G y - G x‖ < ε / (‖v‖ + 1) := hδ y hy hdist
  -- Bound the norm of the difference of G-values times ‖v‖.
  have hbound : ‖G y - G x‖ * ‖v‖ < ε := by
    have hmul : 0 ≤ (ε / (‖v‖ + 1) - ‖G y - G x‖) * ‖v‖ :=
      mul_nonneg (sub_nonneg.mpr hclose.le) (norm_nonneg v)
    nlinarith [hmul, hprod]
  -- Bound the absolute difference of the inner products.
  have hfinal : |dot (G y) v - dot (G x) v| < ε := by
    have h1 : |dot (G y) v - dot (G x) v| = |dot (G y - G x) v| := by
      rw [hsub y]
    have h2 := tII_4_3 n (G y - G x) v
    linarith [h1, h2, hbound]
  show ‖dot (G y) v - dot (G x) v‖ < ε
  rw [Real.norm_eq_abs]
  exact hfinal
end P_tII_6_18d
alias tII_6_18d := P_tII_6_18d.tII_6_18d

/- II.6.18e: A curve in the surface g = 0 -/
namespace P_tII_6_18e
theorem tII_6_18e (n : ℕ) (g : Rn n → ℝ) (G : Rn n → Rn n) (a : Rn n) (r : ℝ) (hr : 0 < r) (hg : ∀ x, ‖x - a‖ < r → HasGrad g x (G x)) (hc : ∀ x, ‖x - a‖ < r → CtsAt Set.univ G x) (h0 : g a = 0) (hne : G a ≠ 0) (v : Rn n) (hv : dot (G a) v = 0) : ∃ δ > 0, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ HasDer Set.univ φ 0 0 ∧ ∀ t, |t| < δ → ‖a + t • v + φ t • G a - a‖ < r ∧ g (a + t • v + φ t • G a) = 0 := by
  -- A small parameter box keeps the curve inside the region where the hypotheses hold.
  obtain ⟨ρ, hρ, hρbox⟩ := tII_6_18b n a v (G a) r hr
  -- The normal vector G a is nonzero, so its norm is positive.
  have hn : 0 < ‖G a‖ := norm_pos_iff.mpr hne
  -- The squared norm equals the dot product with itself.
  have hnsq : ‖G a‖ ^ 2 = dot (G a) (G a) := (tII_4_1 n (G a) (G a) 1).2.2.2.2
  -- Hence the dot product of the normal with itself is positive.
  have hdotpos : 0 < dot (G a) (G a) := by
    rw [← hnsq]
    exact pow_pos hn 2
  -- The defining function vanishes at the center of the parameter box.
  have hFzero : g (a + (0:ℝ) • v + (0:ℝ) • G a) = 0 := by
    simp [h0]
  -- The normal derivative is positive at the center.
  have hFypos : 0 < dot (G (a + (0:ℝ) • v + (0:ℝ) • G a)) (G a) := by
    simpa using hdotpos
  -- The implicit-function hypotheses hold on the box around (0, 0).
  have hbox : ∀ x y : ℝ, |x - 0| < ρ → |y - 0| < ρ →
      Cts2 (fun t s => g (a + t • v + s • G a)) x y ∧
      HasDer Set.univ (fun s => g (a + s • v + y • G a)) x (dot (G (a + x • v + y • G a)) v) ∧
      HasDer Set.univ (fun t => g (a + x • v + t • G a)) y (dot (G (a + x • v + y • G a)) (G a)) ∧
      Cts2 (fun t s => dot (G (a + t • v + s • G a)) v) x y ∧
      Cts2 (fun t s => dot (G (a + t • v + s • G a)) (G a)) x y := by
    intro x y hx0 hy0
    have hx : |x| < ρ := by simpa using hx0
    have hy : |y| < ρ := by simpa using hy0
    -- The point a + x v + y G a stays within radius r.
    have hp : ‖a + x • v + y • G a - a‖ < r := hρbox x y hx hy
    -- Reordering the sum puts the point in the form needed for the line in direction v.
    have hpoint : (a + y • G a) + x • v = a + x • v + y • G a :=
      add_right_comm a (y • G a) (x • v)
    have hpc : ‖(a + y • G a) + x • v - a‖ < r := by
      rw [hpoint]
      exact hp
    -- Continuity of g at the point gives continuity of the first parameter function.
    have hcg : CtsAt Set.univ g (a + x • v + y • G a) :=
      tII_6_2 n g _ _ (hg _ hp)
    have hcontF : Cts2 (fun t s => g (a + t • v + s • G a)) x y :=
      tII_6_18c n g a v (G a) x y hcg
    -- Continuity of G gives continuity of the other two parameter functions.
    have hcontFx : Cts2 (fun t s => dot (G (a + t • v + s • G a)) v) x y :=
      tII_6_18c n (fun q => dot (G q) v) a v (G a) x y (tII_6_18d n G v _ (hc _ hp))
    have hcontFy : Cts2 (fun t s => dot (G (a + t • v + s • G a)) (G a)) x y :=
      tII_6_18c n (fun q => dot (G q) (G a)) a v (G a) x y (tII_6_18d n G (G a) _ (hc _ hp))
    -- The derivative in the first variable is the derivative along the line in direction v.
    have hderx : HasDer Set.univ (fun s => g (a + s • v + y • G a)) x
        (dot (G (a + x • v + y • G a)) v) := by
      have e : (fun s : ℝ => g (a + s • v + y • G a)) =
          (fun s : ℝ => g ((a + y • G a) + s • v)) := by
        funext s
        congr 1
        exact add_right_comm a (s • v) (y • G a)
      rw [e, ← hpoint]
      exact tII_6_12d n g (a + y • G a) v (G (a + y • G a + x • v)) x (hg _ hpc)
    -- The derivative in the second variable is the derivative along the normal line.
    have hdery : HasDer Set.univ (fun t => g (a + x • v + t • G a)) y
        (dot (G (a + x • v + y • G a)) (G a)) :=
      tII_6_12d n g (a + x • v) (G a) (G (a + x • v + y • G a)) y (hg _ hp)
    exact ⟨hcontF, hderx, hdery, hcontFx, hcontFy⟩
  -- The implicit function theorem gives a local zero curve φ with φ 0 = 0.
  obtain ⟨δ, hδ, η, hη, φ, hφ0, hφprops, hφder⟩ :=
    tII_6_16 (fun t s => g (a + t • v + s • G a))
      (fun t s => dot (G (a + t • v + s • G a)) v)
      (fun t s => dot (G (a + t • v + s • G a)) (G a))
      0 0 ρ hρ hbox hFzero hFypos
  -- Its derivative at 0 is zero, since v is tangent to the level surface.
  have hd0 : HasDer Set.univ φ 0 0 := by
    have h := hφder 0 (by simp [hδ])
    convert h using 1
    simp [hφ0, hv]
  -- Differentiability gives continuity of φ at 0.
  have hcontφ : ContAt Set.univ φ 0 := t4_1_2 Set.univ φ 0 0 hd0
  -- Continuity gives a radius in which φ stays within ρ of 0.
  obtain ⟨δ₁, hδ₁, hcont⟩ := hcontφ ρ hρ
  refine ⟨min (min δ δ₁) ρ, lt_min (lt_min hδ hδ₁) hρ, φ, hφ0, hd0, ?_⟩
  intro t ht
  have htδ : |t| < δ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have htδ₁ : |t| < δ₁ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have htρ : |t| < ρ := lt_of_lt_of_le ht (min_le_right _ _)
  -- So φ t lies in the box, which keeps the point inside the radius r.
  have hφt : |φ t| < ρ := by
    have h := hcont t (Set.mem_univ t) (by simpa using htδ₁)
    simpa [hφ0] using h
  exact ⟨hρbox t (φ t) htρ hφt, (hφprops t (by simpa using htδ)).2.1⟩
end P_tII_6_18e
alias tII_6_18e := P_tII_6_18e.tII_6_18e

/- II.6.18f: A function along the curve -/
namespace P_tII_6_18f
theorem tII_6_18f (n : ℕ) (f : Rn n → ℝ) (a v w g : Rn n) (φ : ℝ → ℝ) (hf : HasGrad f a g) (h0 : φ 0 = 0) (hφ : HasDer Set.univ φ 0 0) : HasDer Set.univ (fun t => f (a + t • v + φ t • w)) 0 (dot g v) := by
  -- Define the curve whose derivative will be used in the chain rule.
  let γ : ℝ → Rn n := fun t => a + t • v + φ t • w

  -- A constant function has derivative zero.
  have hconst (i : Fin n) : HasDer Set.univ (fun _ : ℝ => a i) 0 0 := by
    unfold HasDer FunLim
    intro ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro t ht hne hdist
    simpa using hε

  -- The function t ↦ w i * φ t + v i * t has derivative v i at 0.
  have hψ (i : Fin n) :
      HasDer Set.univ (fun t => w i * φ t + v i * t) 0 (v i) := by
    have hlin := t4_1_0n Set.univ φ 0 0 (w i) (v i) hφ
    have e : w i * 0 + v i = v i := by ring
    rw [e] at hlin
    exact hlin

  -- Adding the constant coordinate a i keeps the derivative v i.
  have hsum (i : Fin n) :
      HasDer Set.univ (fun t => a i + (w i * φ t + v i * t)) 0 (v i) := by
    have hadd := t4_1_4a Set.univ (fun _ : ℝ => a i)
      (fun t => w i * φ t + v i * t) 0 0 (v i) (hconst i) (hψ i)
    have e : (0:ℝ) + v i = v i := zero_add _
    rw [e] at hadd
    exact hadd

  -- The i-th coordinate of the curve is a i + (w i * φ t + v i * t).
  have hγcoord (i : Fin n) (t : ℝ) :
      γ t i = a i + (w i * φ t + v i * t) := by
    have e1 := (tII_4_1 n (a + t • v) (φ t • w) 1).1 i
    have e2 := (tII_4_1 n a (t • v) 1).1 i
    have e3 := (tII_4_1 n w w (φ t)).2.2.1 i
    have e4 := (tII_4_1 n v v t).2.2.1 i
    show (a + t • v + φ t • w) i = _
    rw [e1, e2, e4, e3]
    ring

  -- Each coordinate of the curve has derivative v i at 0.
  have hγ : ∀ i, HasDer Set.univ (fun t => γ t i) 0 (v i) := by
    intro i
    have hfun : (fun t => γ t i) = fun t => a i + (w i * φ t + v i * t) :=
      funext (fun t => hγcoord i t)
    rw [hfun]
    exact hsum i

  -- The curve passes through a at time 0.
  have hγ0 : γ 0 = a := by
    simp [γ, h0]

  -- The gradient hypothesis is stated at γ 0, so transport it along hγ0.
  have hf' : HasGrad f (γ 0) g := by
    rw [hγ0]
    exact hf

  -- Chain rule along the curve.
  exact tII_6_6 n f γ 0 v g hγ hf'
end P_tII_6_18f
alias tII_6_18f := P_tII_6_18f.tII_6_18f

/- II.6.18: Lagrange multipliers -/
namespace P_tII_6_18
theorem tII_6_18 (n : ℕ) (f g : Rn n → ℝ) (Gf Gg : Rn n → Rn n) (a : Rn n) (r : ℝ) (hr : 0 < r) (hf : ∀ x, ‖x - a‖ < r → HasGrad f x (Gf x)) (hg : ∀ x, ‖x - a‖ < r → HasGrad g x (Gg x)) (hc : ∀ x, ‖x - a‖ < r → CtsAt Set.univ Gg x) (h0 : g a = 0) (hne : Gg a ≠ 0) (hext : (∀ x, ‖x - a‖ < r → g x = 0 → f a ≤ f x) ∨ ∀ x, ‖x - a‖ < r → g x = 0 → f x ≤ f a) : ∃ c : ℝ, Gf a = c • Gg a := by
  -- The gradient of f at a satisfies its gradient hypothesis, since ‖a - a‖ = 0 < r.
  have hfa : HasGrad f a (Gf a) := by
    apply hf a
    rw [sub_self, norm_zero]
    exact hr
  -- Every vector orthogonal to Gg a is also orthogonal to Gf a.
  have horth : ∀ v, dot (Gg a) v = 0 → dot (Gf a) v = 0 := by
    intro v hv
    -- The constraint provides a curve through a along the tangent direction.
    obtain ⟨δ, hδ, φ, hφ0, hφder, hφ⟩ :=
      tII_6_18e n g Gg a r hr hg hc h0 hne v hv
    -- Restrict f to the curve supplied by the constraint.
    let F : ℝ → ℝ := fun t => f (a + t • v + φ t • Gg a)
    -- At zero the curve has value a.
    have hF0 : F 0 = f a := by
      simp [F, hφ0]
    -- The restricted function has derivative dot (Gf a) v at zero.
    have hder : HasDer Set.univ F 0 (dot (Gf a) v) := by
      exact tII_6_18f n f a v (Gg a) (Gf a) φ hfa hφ0 hφder
    -- The local extremum of f on the constraint transfers to the curve.
    have hlocal :
        (∀ t ∈ Set.Ioo (0 - δ) (0 + δ), F t ≤ F 0) ∨
        (∀ t ∈ Set.Ioo (0 - δ) (0 + δ), F 0 ≤ F t) := by
      rcases hext with hmin | hmax
      · right
        intro t ht
        rcases ht with ⟨hlt, hgt⟩
        have habs : |t| < δ := by
          apply abs_lt.mpr
          constructor <;> linarith
        have hpath := hφ t habs
        have hfx :
            f a ≤ f (a + t • v + φ t • Gg a) :=
          hmin _ hpath.1 hpath.2
        change F 0 ≤ F t
        rw [hF0]
        exact hfx
      · left
        intro t ht
        rcases ht with ⟨hlt, hgt⟩
        have habs : |t| < δ := by
          apply abs_lt.mpr
          constructor <;> linarith
        have hpath := hφ t habs
        have hfx :
            f (a + t • v + φ t • Gg a) ≤ f a :=
          hmax _ hpath.1 hpath.2
        change F t ≤ F 0
        rw [hF0]
        exact hfx
    -- A derivative at a local extremum must vanish.
    have hzero := t4_3_1 Set.univ F 0 (dot (Gf a) v) δ hδ
      (Set.subset_univ _) hlocal hder
    exact hzero
  -- The orthogonality condition implies the claimed scalar-multiple relation.
  exact tII_6_18a n (Gf a) (Gg a) hne horth
end P_tII_6_18
alias tII_6_18 := P_tII_6_18.tII_6_18

/- II.6.19: The gradient is perpendicular to level curves -/
namespace P_tII_6_19
theorem tII_6_19 (n : ℕ) (f : Rn n → ℝ) (γ : ℝ → Rn n) (t₀ c δ : ℝ) (hδ : 0 < δ) (v g : Rn n) (hγ : ∀ i, HasDer Set.univ (fun t => γ t i) t₀ (v i)) (hf : HasGrad f (γ t₀) g) (hc : ∀ t, |t - t₀| < δ → f (γ t) = c) : dot g v = 0 := by
  -- By the chain rule lemma, t ↦ f (γ t) has derivative dot g v at t₀.
  have hder : HasDer Set.univ (fun t => f (γ t)) t₀ (dot g v) :=
    tII_6_6 n f γ t₀ v g hγ hf
  -- Unfold the derivative into its epsilon-delta limit form.
  have hder' : FunLim Set.univ (fun x => (f (γ x) - f (γ t₀)) / (x - t₀)) t₀ (dot g v) := hder
  -- Show that |dot g v| < ε for every positive ε.
  have hsmall : ∀ ε, 0 < ε → |dot g v| < ε := by
    intro ε hε
    obtain ⟨η, hη, hbound⟩ := hder' ε hε
    -- A positive step size smaller than both δ and η.
    have hstep : 0 < min δ η / 2 := half_pos (lt_min hδ hη)
    -- The distance from the chosen point to t₀ equals the step size.
    have habs : |t₀ + min δ η / 2 - t₀| = min δ η / 2 := by
      rw [show t₀ + min δ η / 2 - t₀ = min δ η / 2 by ring]
      exact abs_of_pos hstep
    -- The chosen point lies within δ of t₀.
    have hnearδ : |t₀ + min δ η / 2 - t₀| < δ := by
      rw [habs]
      linarith [min_le_left δ η]
    -- The chosen point lies within η of t₀.
    have hnearη : |t₀ + min δ η / 2 - t₀| < η := by
      rw [habs]
      linarith [min_le_right δ η]
    -- The chosen point is different from t₀.
    have hneq : t₀ + min δ η / 2 ≠ t₀ := by
      intro h
      linarith
    -- The function takes the constant value c at the chosen point and at t₀.
    have htval : f (γ (t₀ + min δ η / 2)) = c := hc _ hnearδ
    have ht₀val : f (γ t₀) = c := by
      apply hc t₀
      rw [sub_self, abs_zero]
      exact hδ
    -- The difference quotient at the chosen point is therefore 0.
    have hq : |(f (γ (t₀ + min δ η / 2)) - f (γ t₀)) / (t₀ + min δ η / 2 - t₀) - dot g v| < ε :=
      hbound _ (Set.mem_univ _) hneq hnearη
    rw [htval, ht₀val, sub_self, zero_div, zero_sub, abs_neg] at hq
    exact hq
  -- If dot g v were nonzero, taking ε = |dot g v| gives a contradiction.
  by_contra hne
  have hpos : 0 < |dot g v| := abs_pos.mpr hne
  have hcontra := hsmall |dot g v| hpos
  exact lt_irrefl _ hcontra
end P_tII_6_19
alias tII_6_19 := P_tII_6_19.tII_6_19

/- II.6.20a: The second difference with two step sizes -/
namespace P_tII_6_20a
lemma tII_6_20a_interval_abs (a h t : ℝ)
    (ht₁ : min a (a + h) ≤ t) (ht₂ : t ≤ max a (a + h)) :
    |t - a| ≤ |h| := by
  by_cases hh : 0 ≤ h
  · -- For h ≥ 0 the interval is [a, a + h], so |t - a| ≤ h = |h|.
    have hmin : min a (a + h) = a := min_eq_left (by linarith)
    have hmax : max a (a + h) = a + h := max_eq_right (by linarith)
    rw [hmin] at ht₁
    rw [hmax] at ht₂
    rw [abs_of_nonneg hh, abs_le]
    constructor <;> linarith
  · -- For h < 0 the interval is [a + h, a], so |t - a| ≤ -h = |h|.
    have hlt : h < 0 := not_le.mp hh
    have hmin : min a (a + h) = a + h := min_eq_right (by linarith)
    have hmax : max a (a + h) = a := max_eq_left (by linarith)
    rw [hmin] at ht₁
    rw [hmax] at ht₂
    rw [abs_of_neg hlt, abs_le]
    constructor <;> linarith

lemma tII_6_20a_hasDer_sub (I : Set ℝ) (f g : ℝ → ℝ) (x d e : ℝ)
    (hf : HasDer I f x d) (hg : HasDer I g x e) :
    HasDer I (fun z => f z - g z) x (d - e) := by
  change FunLim I (fun z => (f z - g z - (f x - g x)) / (z - x)) x (d - e)
  change FunLim I (fun z => (f z - f x) / (z - x)) x d at hf
  change FunLim I (fun z => (g z - g x) / (z - x)) x e at hg
  -- Split the difference quotient into two quotients and use the two limits with ε/2.
  intro ε hε
  obtain ⟨δf, hδf, hflim⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δg, hδg, hglim⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro z hz hzx hdist
  have hdistf : |z - x| < δf := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistg : |z - x| < δg := lt_of_lt_of_le hdist (min_le_right _ _)
  -- Bounds on each quotient, stated with beta-reduced terms.
  have hfl : -(ε / 2) < (f z - f x) / (z - x) - d ∧ (f z - f x) / (z - x) - d < ε / 2 :=
    abs_lt.mp (hflim z hz hzx hdistf)
  have hgl : -(ε / 2) < (g z - g x) / (z - x) - e ∧ (g z - g x) / (z - x) - e < ε / 2 :=
    abs_lt.mp (hglim z hz hzx hdistg)
  -- Algebraic splitting of the combined quotient.
  have hquot : (f z - g z - (f x - g x)) / (z - x)
      = (f z - f x) / (z - x) - (g z - g x) / (z - x) := by
    ring
  show |(f z - g z - (f x - g x)) / (z - x) - (d - e)| < ε
  rw [hquot, abs_lt]
  constructor <;> linarith [hfl.1, hfl.2, hgl.1, hgl.2]

theorem tII_6_20a (f fx fxy : ℝ → ℝ → ℝ) (a b r h k : ℝ) (hh : |h| < r) (hk : |k| < r) (h0 : h ≠ 0) (k0 : k ≠ 0) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y)) : ∃ x y, |x - a| ≤ |h| ∧ |y - b| ≤ |k| ∧ f (a + h) (b + k) - f (a + h) b - f a (b + k) + f a b = h * k * fxy x y := by
  -- Step 1: the x-difference G(s) = f s (b+k) - f s b has derivative fx t (b+k) - fx t b on the interval between a and a + h.
  have hfirst_deriv : ∀ t, min a (a + h) ≤ t → t ≤ max a (a + h) →
      HasDer Set.univ (fun s => f s (b + k) - f s b) t (fx t (b + k) - fx t b) := by
    intro t ht₁ ht₂
    have hrad := tII_6_20a_interval_abs a h t ht₁ ht₂
    have hta : |t - a| < r := lt_of_le_of_lt hrad hh
    have hy : |(b + k) - b| < r := by
      rw [show (b + k) - b = k by ring]
      exact hk
    have hy0 : |b - b| < r := by
      rw [sub_self, abs_zero]
      exact lt_of_le_of_lt (abs_nonneg h) hh
    have htop := (hd t (b + k) hta hy).1
    have hbottom := (hd t b hta hy0).1
    exact tII_6_20a_hasDer_sub Set.univ (fun s => f s (b + k)) (fun s => f s b)
      t (fx t (b + k)) (fx t b) htop hbottom
  -- Step 2: the mean value theorem in x gives ξ with the first difference equal to a derivative times h.
  obtain ⟨ξ, hξ₁, hξ₂, heq₁⟩ :=
    tII_6_0m (fun s => f s (b + k) - f s b) (fun t => fx t (b + k) - fx t b) a (a + h) hfirst_deriv
  have hξrad := tII_6_20a_interval_abs a h ξ hξ₁ hξ₂
  have hξa : |ξ - a| < r := lt_of_le_of_lt hξrad hh
  have e1 : f (a + h) (b + k) - f (a + h) b - (f a (b + k) - f a b)
      = (fx ξ (b + k) - fx ξ b) * (a + h - a) := heq₁
  -- Step 3: the y-derivative of fx ξ on the interval between b and b + k.
  have hsecond_deriv : ∀ t, min b (b + k) ≤ t → t ≤ max b (b + k) →
      HasDer Set.univ (fun s => fx ξ s) t (fxy ξ t) := by
    intro t ht₁ ht₂
    have hrad := tII_6_20a_interval_abs b k t ht₁ ht₂
    have htb : |t - b| < r := lt_of_le_of_lt hrad hk
    exact (hd ξ t hξa htb).2
  -- Step 4: the mean value theorem in y gives η with fx ξ (b+k) - fx ξ b = fxy ξ η * k.
  obtain ⟨η, hη₁, hη₂, heq₂⟩ :=
    tII_6_0m (fun s => fx ξ s) (fun t => fxy ξ t) b (b + k) hsecond_deriv
  have hηrad := tII_6_20a_interval_abs b k η hη₁ hη₂
  have e2 : fx ξ (b + k) - fx ξ b = fxy ξ η * (b + k - b) := heq₂
  have hb : b + k - b = k := by ring
  rw [hb] at e2
  -- Step 5: combine both mean value identities; the mixed difference is h * k * fxy ξ η.
  refine ⟨ξ, η, hξrad, hηrad, ?_⟩
  linear_combination e1 + h * e2
end P_tII_6_20a
alias tII_6_20a := P_tII_6_20a.tII_6_20a

/- II.6.20b: Letting one step size tend to zero -/
namespace P_tII_6_20b
theorem tII_6_20b (g : ℝ → ℝ → ℝ) (a b h A ε δ d₁ d₀ : ℝ) (h0 : h ≠ 0) (hδ : 0 < δ) (h₁ : HasDer Set.univ (fun t => g (a + h) t) b d₁) (h₂ : HasDer Set.univ (fun t => g a t) b d₀) (hk : ∀ k, k ≠ 0 → |k| < δ → |(g (a + h) (b + k) - g (a + h) b - g a (b + k) + g a b) / (h * k) - A| ≤ ε) : |(d₁ - d₀) / h - A| ≤ ε := by
  by_contra hn
  -- The assumed failure gives a strictly positive gap above ε.
  have hgt : ε < |(d₁ - d₀) / h - A| := not_le.mp hn
  -- Name the gap η and record that it is positive.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = |(d₁ - d₀) / h - A| - ε := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    linarith
  -- The step h is nonzero, so |h| is positive.
  have habs : 0 < |h| := abs_pos.mpr h0
  -- Restate the derivative limit of the first function in epsilon-delta form.
  have H1 : ∀ ε' > 0, ∃ δ' > 0, ∀ x ∈ Set.univ, x ≠ b → |x - b| < δ' →
      |(g (a + h) x - g (a + h) b) / (x - b) - d₁| < ε' := h₁
  -- Restate the derivative limit of the second function in epsilon-delta form.
  have H0 : ∀ ε' > 0, ∃ δ' > 0, ∀ x ∈ Set.univ, x ≠ b → |x - b| < δ' →
      |(g a x - g a b) / (x - b) - d₀| < ε' := h₂
  -- Choose a tolerance r = η|h|/4 for both quotients.
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = η * |h| / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact div_pos (mul_pos hη habs) (by norm_num)
  obtain ⟨δ₁, hδ₁, hlim₁⟩ := H1 r hr
  obtain ⟨δ₀, hδ₀, hlim₀⟩ := H0 r hr
  -- Take a common radius ρ below δ, δ₁ and δ₀.
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min δ (min δ₁ δ₀) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min hδ (lt_min hδ₁ hδ₀)
  have hρδ : ρ ≤ δ := by
    rw [hρdef]
    exact min_le_left _ _
  have hρδ₁ : ρ ≤ δ₁ := by
    rw [hρdef]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρδ₀ : ρ ≤ δ₀ := by
    rw [hρdef]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- Pick a positive step k = ρ/2 smaller than all three radii.
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = ρ / 2 := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    rw [hkdef]
    linarith
  have hkρ : k < ρ := by
    rw [hkdef]
    linarith
  have hkne : k ≠ 0 := hkpos.ne'
  have hkδ : |k| < δ := by
    rw [abs_of_pos hkpos]
    linarith
  have hkδ₁ : |k| < δ₁ := by
    rw [abs_of_pos hkpos]
    linarith
  have hkδ₀ : |k| < δ₀ := by
    rw [abs_of_pos hkpos]
    linarith
  -- The point b + k differs from b and lies within both derivative radii.
  have hneq : b + k ≠ b := by
    intro heq
    apply hkne
    linarith
  have e : b + k - b = k := by ring
  have hdist₁ : |b + k - b| < δ₁ := by
    rw [e]
    exact hkδ₁
  have hdist₀ : |b + k - b| < δ₀ := by
    rw [e]
    exact hkδ₀
  -- The first quotient at the point b + k is within r of d₁.
  have hc₁ : |(g (a + h) (b + k) - g (a + h) b) / (b + k - b) - d₁| < r :=
    hlim₁ (b + k) (Set.mem_univ _) hneq hdist₁
  -- The second quotient at the point b + k is within r of d₀.
  have hc₀ : |(g a (b + k) - g a b) / (b + k - b) - d₀| < r :=
    hlim₀ (b + k) (Set.mem_univ _) hneq hdist₀
  rw [e] at hc₁ hc₀
  -- Name the two quotients U and V.
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (g (a + h) (b + k) - g (a + h) b) / k := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (g a (b + k) - g a b) / k := ⟨_, rfl⟩
  have hc₁' : |U - d₁| < r := by
    rw [hU]
    exact hc₁
  have hc₀' : |V - d₀| < r := by
    rw [hV]
    exact hc₀
  -- The hypothesis quotient equals (U - V)/h.
  have hnum : g (a + h) (b + k) - g (a + h) b - g a (b + k) + g a b
      = (g (a + h) (b + k) - g (a + h) b) - (g a (b + k) - g a b) := by
    ring
  have hcross : (g (a + h) (b + k) - g (a + h) b - g a (b + k) + g a b) / (h * k)
      = (U - V) / h := by
    rw [hU, hV, hnum, div_sub_div_same, div_div, mul_comm k h]
  -- The hypothesis therefore bounds |(U - V)/h - A| by ε.
  have hkb : |(U - V) / h - A| ≤ ε := by
    rw [← hcross]
    exact hk k hkne hkδ
  -- The numerator (d₁ - d₀) - (U - V) is bounded by the two errors.
  have htri : |(d₁ - d₀) - (U - V)| ≤ |U - d₁| + |V - d₀| := by
    have e3 : (d₁ - d₀) - (U - V) = (d₁ - U) + (V - d₀) := by ring
    rw [e3]
    have h1 := abs_add_le (d₁ - U) (V - d₀)
    rw [abs_sub_comm d₁ U] at h1
    exact h1
  -- Dividing by |h| makes this difference smaller than η/2.
  have hbound : |(d₁ - d₀) / h - (U - V) / h| < η / 2 := by
    have e2 : (d₁ - d₀) / h - (U - V) / h = ((d₁ - d₀) - (U - V)) / h := by ring
    rw [e2, abs_div, div_lt_iff₀ habs]
    nlinarith [htri, hc₁', hc₀', hrdef]
  -- Triangle inequality: the target gap is bounded by the two pieces.
  have hmain : |(d₁ - d₀) / h - A| ≤ |(d₁ - d₀) / h - (U - V) / h| + |(U - V) / h - A| :=
    abs_sub_le _ _ _
  -- Combine the bounds to contradict the choice of η.
  linarith [hmain, hbound, hkb, hηdef, hη]
end P_tII_6_20b
alias tII_6_20b := P_tII_6_20b.tII_6_20b

/- II.6.20: Schwarz's theorem with one mixed derivative -/
namespace P_tII_6_20
theorem tII_6_20 (f fx fy fxy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (h : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y)) (hc : Cts2 fxy a b) : HasDer Set.univ (fun s => fy s b) a (fxy a b) := by
  unfold HasDer FunLim
  intro ε hε
  -- Continuity of the mixed derivative gives a radius δc with error ε/2.
  obtain ⟨δc, hδc, hcε⟩ := hc (ε / 2) (by linarith)
  -- Take the radius min δc r so that the rectangle hypotheses also apply.
  refine ⟨min δc r, lt_min hδc hr, ?_⟩
  intro x _ hxne hxδ
  -- Write x as a + q, so the displacement is q.
  obtain ⟨q, rfl⟩ : ∃ q, x = a + q := ⟨x - a, by ring⟩
  -- The displacement q is nonzero.
  have hq0 : q ≠ 0 := fun hq => hxne (by rw [hq, add_zero])
  have hqa : a + q - a = q := by ring
  rw [hqa] at hxδ
  -- The displacement is small compared with δc and r.
  have hqδc : |q| < δc := lt_of_lt_of_le hxδ (min_le_left _ _)
  have hqr : |q| < r := lt_of_lt_of_le hxδ (min_le_right _ _)
  -- The hypothesis h gives the vertical derivative at a + q.
  have hb : |b - b| < r := by rw [sub_self, abs_zero]; exact hr
  have ha : |a - a| < r := by rw [sub_self, abs_zero]; exact hr
  have hcoord : |a + q - a| < r := by rw [hqa]; exact hqr
  have h1 : HasDer Set.univ (fun t => f (a + q) t) b (fy (a + q) b) :=
    (h (a + q) b hcoord hb).2.1
  -- The hypothesis h gives the vertical derivative at a.
  have h2 : HasDer Set.univ (fun t => f a t) b (fy a b) :=
    (h a b ha hb).2.1
  -- The first and third derivative hypotheses give the rectangle hypothesis.
  have hd : ∀ u v, |u - a| < r → |v - b| < r →
      HasDer Set.univ (fun s => f s v) u (fx u v) ∧
      HasDer Set.univ (fun t => fx u t) v (fxy u v) :=
    fun u v hu hv => ⟨(h u v hu hv).1, (h u v hu hv).2.2⟩
  -- Each mixed difference quotient is within ε/2 of fxy a b.
  have hkbound : ∀ k : ℝ, k ≠ 0 → |k| < min δc r →
      |(f (a + q) (b + k) - f (a + q) b - f a (b + k) + f a b) /
        (q * k) - fxy a b| ≤ ε / 2 := by
    intro k hk0 hkδ
    have hkδc : |k| < δc := lt_of_lt_of_le hkδ (min_le_left _ _)
    have hkr : |k| < r := lt_of_lt_of_le hkδ (min_le_right _ _)
    -- The rectangle theorem gives a point (u, v) where the quotient equals fxy u v.
    obtain ⟨u, v, hu, hv, heq⟩ :=
      tII_6_20a f fx fxy a b r q k hqr hkr hq0 hk0 hd
    -- The point (u, v) lies within the continuity radius.
    have huδ : |u - a| < δc := lt_of_le_of_lt hu hqδc
    have hvδ : |v - b| < δc := lt_of_le_of_lt hv hkδc
    have hcont := hcε u v huδ hvδ
    -- The quotient is exactly fxy u v.
    have hquot :
        (f (a + q) (b + k) - f (a + q) b - f a (b + k) + f a b) /
          (q * k) = fxy u v := by
      rw [heq]
      field_simp
    -- Hence the quotient is within ε/2 of fxy a b.
    rw [hquot]
    exact le_of_lt hcont
  -- The one-variable derivative theorem transfers the bound to the derivative of fy.
  have hmix := tII_6_20b f a b q (fxy a b) (ε / 2) (min δc r)
    (fy (a + q) b) (fy a b) hq0 (lt_min hδc hr) h1 h2 hkbound
  -- Conclude the required strict bound at the point a + q.
  show |(fy (a + q) b - fy a b) / (a + q - a) - fxy a b| < ε
  rw [hqa]
  linarith [hmix]
end P_tII_6_20
alias tII_6_20 := P_tII_6_20.tII_6_20

/- II.6.21d: Functions of two variables with continuous partial derivatives -/
namespace P_tII_6_21d
theorem tII_6_21d (f fx fy : ℝ → ℝ → ℝ) (x y r : ℝ) (hr : 0 < r) (hd : ∀ u v, |u - x| < r → |v - y| < r → HasDer Set.univ (fun s => f s v) u (fx u v) ∧ HasDer Set.univ (fun t => f u t) v (fy u v)) (hx : Cts2 fx x y) (hy : Cts2 fy x y) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h k, |h| < δ → |k| < δ → |f (x + h) (y + k) - f x y - fx x y * h - fy x y * k| ≤ ε * (|h| + |k|) := by
  -- Continuity of the first partial derivative gives a radius δx.
  obtain ⟨δx, hδxpos, hxclose⟩ := hx ε hε
  -- Continuity of the second partial derivative gives a radius δy.
  obtain ⟨δy, hδypos, hyclose⟩ := hy ε hε
  -- Choose one radius δ that is at most r, δx and δy.
  obtain ⟨δ, hδpos, hδr, hδx, hδy⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ δx ∧ δ ≤ δy :=
    ⟨min r (min δx δy), lt_min hr (lt_min hδxpos hδypos), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  refine ⟨δ, hδpos, ?_⟩
  intro h k hhδ hkδ
  -- The endpoints x and x+h lie within |h| of x, so every point between them does too.
  have hmin_x : x - |h| ≤ min x (x + h) :=
    le_min (by linarith [abs_nonneg h]) (by linarith [neg_abs_le h])
  have hmax_x : max x (x + h) ≤ x + |h| :=
    max_le (by linarith [abs_nonneg h]) (by linarith [le_abs_self h])
  have hinterval : ∀ t, min x (x + h) ≤ t → t ≤ max x (x + h) → |t - x| ≤ |h| := by
    intro t hlo hhi
    rw [abs_le]
    constructor <;> linarith
  -- The endpoints y and y+k lie within |k| of y, so every point between them does too.
  have hmin_y : y - |k| ≤ min y (y + k) :=
    le_min (by linarith [abs_nonneg k]) (by linarith [neg_abs_le k])
  have hmax_y : max y (y + k) ≤ y + |k| :=
    max_le (by linarith [abs_nonneg k]) (by linarith [le_abs_self k])
  have kinterval : ∀ t, min y (y + k) ≤ t → t ≤ max y (y + k) → |t - y| ≤ |k| := by
    intro t hlo hhi
    rw [abs_le]
    constructor <;> linarith
  -- The second coordinate y+k is inside the differentiability region.
  have hv : |(y + k) - y| < r := by
    have e : (y + k) - y = k := by ring
    rw [e]
    exact lt_of_lt_of_le hkδ hδr
  -- The first coordinate x is inside the differentiability region.
  have hx_r : |x - x| < r := by
    rw [sub_self, abs_zero]
    exact hr
  -- Distance from x to itself is below δy.
  have hxδy : |x - x| < δy := by
    rw [sub_self, abs_zero]
    exact hδypos
  -- The horizontal derivative exists at every point between x and x+h.
  have hderx : ∀ t, min x (x + h) ≤ t → t ≤ max x (x + h) →
      HasDer Set.univ (fun s => f s (y + k)) t (fx t (y + k)) := by
    intro t hlo hhi
    have htδ : |t - x| < δ := lt_of_le_of_lt (hinterval t hlo hhi) hhδ
    have htr : |t - x| < r := lt_of_lt_of_le htδ hδr
    exact (hd t (y + k) htr hv).1
  -- Mean value theorem in the first variable: a point ξ between x and x+h.
  obtain ⟨ξ, hξlo, hξhi, hξeq⟩ :=
    tII_6_0m (fun s => f s (y + k)) (fun u => fx u (y + k)) x (x + h) hderx
  have hξnear : |ξ - x| < δ := lt_of_le_of_lt (hinterval ξ hξlo hξhi) hhδ
  -- The vertical derivative exists at every point between y and y+k.
  have hdery : ∀ t, min y (y + k) ≤ t → t ≤ max y (y + k) →
      HasDer Set.univ (fun s => f x s) t (fy x t) := by
    intro t hlo hhi
    have htδ : |t - y| < δ := lt_of_le_of_lt (kinterval t hlo hhi) hkδ
    have htr : |t - y| < r := lt_of_lt_of_le htδ hδr
    exact (hd x t hx_r htr).2
  -- Mean value theorem in the second variable: a point ζ between y and y+k.
  obtain ⟨ζ, hζlo, hζhi, hζeq⟩ :=
    tII_6_0m (fun s => f x s) (fun t => fy x t) y (y + k) hdery
  have hζnear : |ζ - y| < δ := lt_of_le_of_lt (kinterval ζ hζlo hζhi) hkδ
  -- The mean value points are close enough to use continuity.
  have hξx : |ξ - x| < δx := lt_of_lt_of_le hξnear hδx
  have hyk : |(y + k) - y| < δx := by
    rw [show (y + k) - y = k by ring]
    exact lt_of_lt_of_le hkδ hδx
  -- The first partial derivative at (ξ, y+k) is within ε of its value at (x, y).
  have hA : |fx ξ (y + k) - fx x y| < ε := hxclose ξ (y + k) hξx hyk
  have hζy : |ζ - y| < δy := lt_of_lt_of_le hζnear hδy
  -- The second partial derivative at (x, ζ) is within ε of its value at (x, y).
  have hB : |fy x ζ - fy x y| < ε := hyclose x ζ hxδy hζy
  -- Mean value identity for the horizontal increment.
  have e1 : f (x + h) (y + k) - f x (y + k) = fx ξ (y + k) * h := by
    have h1 : f (x + h) (y + k) - f x (y + k) = fx ξ (y + k) * (x + h - x) := hξeq
    linear_combination h1
  -- Mean value identity for the vertical increment.
  have e2 : f x (y + k) - f x y = fy x ζ * k := by
    have h2 : f x (y + k) - f x y = fy x ζ * (y + k - y) := hζeq
    linear_combination h2
  -- Split the total increment into the two linear terms and their errors.
  have key : f (x + h) (y + k) - f x y - fx x y * h - fy x y * k
      = (fx ξ (y + k) - fx x y) * h + (fy x ζ - fy x y) * k := by
    linear_combination e1 + e2
  rw [key]
  have hA' : |fx ξ (y + k) - fx x y| ≤ ε := hA.le
  have hB' : |fy x ζ - fy x y| ≤ ε := hB.le
  -- Bound each error term by ε times the size of its increment.
  calc |(fx ξ (y + k) - fx x y) * h + (fy x ζ - fy x y) * k|
      ≤ |(fx ξ (y + k) - fx x y) * h| + |(fy x ζ - fy x y) * k| := abs_add_le _ _
    _ = |fx ξ (y + k) - fx x y| * |h| + |fy x ζ - fy x y| * |k| := by
        rw [abs_mul, abs_mul]
    _ ≤ ε * |h| + ε * |k| :=
        add_le_add (mul_le_mul_of_nonneg_right hA' (abs_nonneg h))
          (mul_le_mul_of_nonneg_right hB' (abs_nonneg k))
    _ = ε * (|h| + |k|) := by ring
end P_tII_6_21d
alias tII_6_21d := P_tII_6_21d.tII_6_21d

/- II.6.21e: Such functions are continuous -/
namespace P_tII_6_21e
theorem tII_6_21e (f fx fy : ℝ → ℝ → ℝ) (x y r : ℝ) (hr : 0 < r) (hd : ∀ u v, |u - x| < r → |v - y| < r → HasDer Set.univ (fun s => f s v) u (fx u v) ∧ HasDer Set.univ (fun t => f u t) v (fy u v)) (hx : Cts2 fx x y) (hy : Cts2 fy x y) : Cts2 f x y := by
  intro ε hε
  -- Introduce the constant C = |fx x y| + |fy x y| + 1, which is positive.
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = |fx x y| + |fy x y| + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    positivity
  -- Apply the differentiability estimate with ε = 1 to get a radius δ₀.
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    tII_6_21d f fx fy x y r hr hd hx hy 1 (by norm_num)
  -- Choose δ as the minimum of δ₀ and ε / (2C).
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ₀ (ε / (2 * C)) := ⟨_, rfl⟩
  -- δ is positive.
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min hδ₀ (div_pos hε (by linarith))
  -- δ is at most δ₀.
  have hδ0 : δ ≤ δ₀ := by
    rw [hδdef]
    exact min_le_left _ _
  -- δ is at most ε / (2C).
  have hδle : δ ≤ ε / (2 * C) := by
    rw [hδdef]
    exact min_le_right _ _
  -- Equivalently, 2Cδ ≤ ε.
  have hδ2 : δ * (2 * C) ≤ ε := (le_div_iff₀ (by linarith)).mp hδle
  refine ⟨δ, hδpos, ?_⟩
  intro u v hu hv
  -- The increments are below δ₀, so the estimate from hbound applies.
  have hsmall0 : |u - x| < δ₀ := lt_of_lt_of_le hu hδ0
  have ksmall0 : |v - y| < δ₀ := lt_of_lt_of_le hv hδ0
  -- Apply the remainder estimate at the increments u - x and v - y.
  have ht := hbound (u - x) (v - y) hsmall0 ksmall0
  have e1 : x + (u - x) = u := by ring
  have e2 : y + (v - y) = v := by ring
  rw [e1, e2] at ht
  -- The remainder is bounded by S = |u - x| + |v - y|.
  have hrem : |f u v - f x y - fx x y * (u - x) - fy x y * (v - y)| ≤ |u - x| + |v - y| := by
    simpa using ht
  -- The linear part is bounded by (|fx x y| + |fy x y|) * S.
  have hlin : |fx x y * (u - x) + fy x y * (v - y)| ≤
      (|fx x y| + |fy x y|) * (|u - x| + |v - y|) := by
    have h1 := abs_add_le (fx x y * (u - x)) (fy x y * (v - y))
    have h2 : |fx x y * (u - x)| = |fx x y| * |u - x| := abs_mul _ _
    have h3 : |fy x y * (v - y)| = |fy x y| * |v - y| := abs_mul _ _
    have hA := abs_nonneg (fx x y)
    have hB := abs_nonneg (fy x y)
    have hP := abs_nonneg (u - x)
    have hQ := abs_nonneg (v - y)
    nlinarith [mul_nonneg hA hQ, mul_nonneg hB hP]
  -- Split f u v - f x y into the remainder plus the linear part, then bound it by C * S.
  have hsplit : f u v - f x y =
      (f u v - f x y - fx x y * (u - x) - fy x y * (v - y)) +
        (fx x y * (u - x) + fy x y * (v - y)) := by ring
  have hCS : C * (|u - x| + |v - y|) =
      (|u - x| + |v - y|) + (|fx x y| + |fy x y|) * (|u - x| + |v - y|) := by
    rw [hCdef]
    ring
  have hdiff : |f u v - f x y| ≤ C * (|u - x| + |v - y|) := by
    rw [hsplit]
    have h4 := abs_add_le (f u v - f x y - fx x y * (u - x) - fy x y * (v - y))
      (fx x y * (u - x) + fy x y * (v - y))
    linarith
  -- The increments satisfy |u - x| + |v - y| < 2δ.
  have hS : |u - x| + |v - y| < 2 * δ := by
    have := add_lt_add hu hv
    linarith
  -- Multiply by C > 0 to bound C * S by 2Cδ.
  have hCS2 : C * (|u - x| + |v - y|) < C * (2 * δ) :=
    mul_lt_mul_of_pos_left hS hC
  -- Conclude that |f u v - f x y| < ε.
  have hfinal : C * (2 * δ) = δ * (2 * C) := by ring
  have hlt : |f u v - f x y| < ε := by
    have := lt_of_le_of_lt hdiff hCS2
    linarith
  exact hlt
end P_tII_6_21e
alias tII_6_21e := P_tII_6_21e.tII_6_21e

/- II.6.21a: The derivative along a straight line in the plane -/
namespace P_tII_6_21a
theorem tII_6_21a (f fx fy : ℝ → ℝ → ℝ) (x y r : ℝ) (hr : 0 < r) (hd : ∀ u v, |u - x| < r → |v - y| < r → HasDer Set.univ (fun s => f s v) u (fx u v) ∧ HasDer Set.univ (fun t => f u t) v (fy u v)) (hx : Cts2 fx x y) (hy : Cts2 fy x y) (a b h k t : ℝ) (ha : a + t * h = x) (hb : b + t * k = y) : HasDer Set.univ (fun s => f (a + s * h) (b + s * k)) t (h * fx x y + k * fy x y) := by
  -- Fix ε > 0 and unfold the difference-quotient limit.
  intro ε hε
  -- Positivity of the auxiliary constant c + 1, where c = |h| + |k|.
  have hpos : (0:ℝ) < |h| + |k| + 1 := by positivity
  have hη : 0 < ε / (|h| + |k| + 1) := div_pos hε hpos
  -- Apply the two-variable estimate with η = ε / (c + 1).
  obtain ⟨δ₀, hδ₀, hnear⟩ :=
    tII_6_21d f fx fy x y r hr hd hx hy (ε / (|h| + |k| + 1)) hη
  -- Choose the radius for the parameter.
  refine ⟨δ₀ / (|h| + |k| + 1), div_pos hδ₀ hpos, ?_⟩
  intro s _ hsneq hdist
  show |(f (a + s * h) (b + s * k) - f (a + t * h) (b + t * k)) / (s - t) - (h * fx x y + k * fy x y)| < ε
  have hτne : s - t ≠ 0 := sub_ne_zero.mpr hsneq
  have hp : 0 < |s - t| := abs_pos.mpr hτne
  have hτ : |s - t| < δ₀ / (|h| + |k| + 1) := hdist
  -- Scaling: |s - t| * (c + 1) < δ₀.
  have hA : |s - t| * (|h| + |k| + 1) < δ₀ := (lt_div_iff₀ hpos).1 hτ
  have h1 : |h| ≤ |h| + |k| + 1 := by linarith [abs_nonneg k]
  have h2 : |k| ≤ |h| + |k| + 1 := by linarith [abs_nonneg h]
  -- The scaled increments (s - t) * h and (s - t) * k are both inside the radius of hnear.
  have hτh : |(s - t) * h| < δ₀ := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (s - t))
    linarith
  have hτk : |(s - t) * k| < δ₀ := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (s - t))
    linarith
  -- The points on the line are the base point (x, y) plus the scaled increments.
  have e1 : a + s * h = x + (s - t) * h := by linear_combination ha
  have e2 : b + s * k = y + (s - t) * k := by linear_combination hb
  -- The numerator on the line equals the two-variable increment from (x, y).
  have hnum : f (a + s * h) (b + s * k) - f (a + t * h) (b + t * k)
      = f (x + (s - t) * h) (y + (s - t) * k) - f x y := by
    rw [e1, e2, ha, hb]
  -- Apply the two-variable estimate at the scaled increments.
  have hest := hnear ((s - t) * h) ((s - t) * k) hτh hτk
  -- Rewrite the remainder in terms of the difference quotient numerator.
  have hR : f (x + (s - t) * h) (y + (s - t) * k) - f x y - fx x y * ((s - t) * h)
      - fy x y * ((s - t) * k)
      = (f (a + s * h) (b + s * k) - f (a + t * h) (b + t * k))
        - (h * fx x y + k * fy x y) * (s - t) := by
    rw [hnum]; ring
  rw [hR] at hest
  have hsum : |(s - t) * h| + |(s - t) * k| = |s - t| * (|h| + |k|) := by
    rw [abs_mul, abs_mul]; ring
  rw [hsum] at hest
  -- Name the numerator and the limit candidate to keep the algebra readable.
  set N := f (a + s * h) (b + s * k) - f (a + t * h) (b + t * k) with hN
  set L := h * fx x y + k * fy x y with hL
  -- Dividing by s - t and multiplying back recovers the numerator.
  have hQ : N / (s - t) * (s - t) = N := by
    field_simp
  have key : (N / (s - t) - L) * (s - t) = N - L * (s - t) := by
    rw [sub_mul, hQ]
  have hprod : |N / (s - t) - L| * |s - t| = |N - L * (s - t)| := by
    rw [← key, abs_mul]
  -- Bound the quotient error times |s - t|.
  have h3 : |N / (s - t) - L| * |s - t|
      ≤ ε / (|h| + |k| + 1) * (|s - t| * (|h| + |k|)) := by
    rw [hprod]; exact hest
  have h4 : |N / (s - t) - L| * |s - t|
      ≤ (ε / (|h| + |k| + 1) * (|h| + |k|)) * |s - t| := by
    calc |N / (s - t) - L| * |s - t|
        ≤ ε / (|h| + |k| + 1) * (|s - t| * (|h| + |k|)) := h3
      _ = (ε / (|h| + |k| + 1) * (|h| + |k|)) * |s - t| := by ring
  -- Cancel |s - t| > 0 to bound the quotient error.
  have h5 : |N / (s - t) - L| ≤ ε / (|h| + |k| + 1) * (|h| + |k|) :=
    le_of_mul_le_mul_right h4 hp
  -- The bound ε * c / (c + 1) is strictly less than ε.
  have h6 : ε / (|h| + |k| + 1) * (|h| + |k|) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  exact lt_of_le_of_lt h5 h6
end P_tII_6_21a
alias tII_6_21a := P_tII_6_21a.tII_6_21a

/- II.6.21b: Pascal's rule under a sum -/
namespace P_tII_6_21b
theorem tII_6_21b (h k : ℝ) (E : ℕ → ℕ → ℝ) (p : ℕ) : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * h ^ i * k ^ (p - i) * (h * E (i + 1) (p - i) + k * E i (p - i + 1)) = ∑ i ∈ Finset.range (p + 2), ((p + 1).choose i : ℝ) * h ^ i * k ^ (p + 1 - i) * E i (p + 1 - i) := by
  classical
  let Q (i : ℕ) : ℝ :=
    ((p + 1).choose i : ℝ) * h ^ i * k ^ (p + 1 - i) * E i (p + 1 - i)
  let G (i : ℕ) : ℝ :=
    ((p + 1).choose (i + 1) : ℝ) * h ^ (i + 1) * k ^ (p - i) *
      E (i + 1) (p - i)
  let A (i : ℕ) : ℝ :=
    (p.choose i : ℝ) * h ^ (i + 1) * k ^ (p - i) * E (i + 1) (p - i)
  let B (i : ℕ) : ℝ :=
    (p.choose (i + 1) : ℝ) * h ^ (i + 1) * k ^ (p - i) *
      E (i + 1) (p - i)
  let H (i : ℕ) : ℝ :=
    (p.choose i : ℝ) * h ^ i * k ^ (p - i) * (h * E (i + 1) (p - i))
  let K (i : ℕ) : ℝ :=
    (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
      (k * E i (p - i + 1))

  -- Splitting the right-hand sum separates its zeroth term.
  have hQsplit :
      (∑ i ∈ Finset.range (p + 2), Q i) =
        Q 0 + ∑ i ∈ Finset.range (p + 1), Q (i + 1) := by
    rw [show p + 2 = (p + 1) + 1 by omega, Finset.sum_range_succ']
    ring

  -- Shifting the index gives the exponent and coefficient for Pascal's rule.
  have hQshift :
      (∑ i ∈ Finset.range (p + 1), Q (i + 1)) =
        ∑ i ∈ Finset.range (p + 1), G i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ p := by
      simp only [Finset.mem_range] at hi
      omega
    have he : p + 1 - (i + 1) = p - i := by omega
    simp only [Q, G]
    rw [he]

  -- Pascal's rule splits each shifted summand into two terms.
  have hPascal : ∀ i ∈ Finset.range (p + 1), G i = A i + B i := by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [G, A, B]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

  -- Summing the pointwise Pascal identity gives two component sums.
  have hGsum :
      (∑ i ∈ Finset.range (p + 1), G i) =
        (∑ i ∈ Finset.range (p + 1), A i) +
          (∑ i ∈ Finset.range (p + 1), B i) := by
    calc
      (∑ i ∈ Finset.range (p + 1), G i) =
          ∑ i ∈ Finset.range (p + 1), (A i + B i) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hPascal i hi
      _ = _ := Finset.sum_add_distrib

  -- The zeroth right-hand term equals the zeroth K term.
  have hQzero : Q 0 = K 0 := by
    simp [Q, K, pow_succ]
    ring

  -- The second Pascal sum matches the shifted K terms, with the endpoint zero.
  have hBshift :
      (∑ i ∈ Finset.range (p + 1), B i) =
        ∑ i ∈ Finset.range (p + 1), K (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ p := by
      simp only [Finset.mem_range] at hi
      omega
    by_cases hip : i < p
    · have he : p - i = p - (i + 1) + 1 := by omega
      simp only [B, K]
      rw [he, pow_succ]
      ring
    · have hieq : i = p := by omega
      subst i
      simp [B, K, Nat.choose_eq_zero_of_lt (show p < p + 1 by omega)]

  -- The final K term vanishes because its binomial coefficient is zero.
  have hKlast : K (p + 1) = 0 := by
    simp [K, Nat.choose_eq_zero_of_lt (show p < p + 1 by omega)]

  -- Appending the vanishing last term gives the complete K sum.
  have hKtotal :
      (∑ i ∈ Finset.range (p + 2), K i) =
        ∑ i ∈ Finset.range (p + 1), K i := by
    rw [show p + 2 = (p + 1) + 1 by omega, Finset.sum_range_succ, hKlast, add_zero]

  -- Splitting the K sum expresses it as its zeroth term and shifted terms.
  have hKsplit :
      (∑ i ∈ Finset.range (p + 2), K i) =
        K 0 + ∑ i ∈ Finset.range (p + 1), K (i + 1) := by
    rw [show p + 2 = (p + 1) + 1 by omega, Finset.sum_range_succ']
    ring

  -- The right-hand sum equals the sum of A and K.
  have hQfinal :
      (∑ i ∈ Finset.range (p + 2), Q i) =
        (∑ i ∈ Finset.range (p + 1), A i) +
          (∑ i ∈ Finset.range (p + 1), K i) := by
    calc
      (∑ i ∈ Finset.range (p + 2), Q i) =
          Q 0 + ∑ i ∈ Finset.range (p + 1), Q (i + 1) := hQsplit
      _ = K 0 +
          ((∑ i ∈ Finset.range (p + 1), A i) +
            ∑ i ∈ Finset.range (p + 1), K (i + 1)) := by
              rw [hQzero, hQshift, hGsum, hBshift]
      _ = (∑ i ∈ Finset.range (p + 1), A i) +
          (∑ i ∈ Finset.range (p + 2), K i) := by
              rw [hKsplit]
              ring
      _ = _ := by rw [hKtotal]

  -- Each A term is the h component of the original summand.
  have hAeq : ∀ i, A i = H i := by
    intro i
    simp only [A, H, pow_succ]
    ring

  -- Each original summand is the sum of its H and K components.
  have hOrig :
      (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
            (h * E (i + 1) (p - i) + k * E i (p - i + 1))) =
        (∑ i ∈ Finset.range (p + 1), H i) +
          (∑ i ∈ Finset.range (p + 1), K i) := by
    calc
      _ = ∑ i ∈ Finset.range (p + 1), (H i + K i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [H, K]
        ring
      _ = _ := Finset.sum_add_distrib

  -- Replacing A by H identifies the right-hand sum with the original one.
  calc
    (∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
          (h * E (i + 1) (p - i) + k * E i (p - i + 1))) =
        (∑ i ∈ Finset.range (p + 1), H i) +
          (∑ i ∈ Finset.range (p + 1), K i) := hOrig
    _ = (∑ i ∈ Finset.range (p + 1), A i) +
          (∑ i ∈ Finset.range (p + 1), K i) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        exact (hAeq i).symm
    _ = ∑ i ∈ Finset.range (p + 2), Q i := hQfinal.symm
    _ = ∑ i ∈ Finset.range (p + 2),
          ((p + 1).choose i : ℝ) * h ^ i * k ^ (p + 1 - i) *
            E i (p + 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rfl
end P_tII_6_21b
alias tII_6_21b := P_tII_6_21b.tII_6_21b

/- II.6.21c: One more derivative along a straight line -/
namespace P_tII_6_21c
-- Convert the course's `HasDer Set.univ` (slope limit) into Mathlib's `HasDerivAt`.
lemma tII_hasDer_univ_iff (f : ℝ → ℝ) (x₀ d : ℝ) :
    HasDer Set.univ f x₀ d ↔ HasDerivAt f d x₀ := by
  -- Rewrite HasDerivAt as convergence of difference quotients along 𝓝[≠] x₀.
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  constructor
  · -- From the course definition, get the ε-δ bound on the slopes.
    intro H
    unfold HasDer FunLim at H
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := H ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy hyne => ?_⟩
    have hyne' : y ≠ x₀ := Set.mem_compl_singleton_iff.mp hyne
    rw [Real.dist_eq] at hy
    have hfin := hH y (Set.mem_univ _) hyne' hy
    rw [slope_def_field, Real.dist_eq]
    exact hfin
  · -- Conversely, the slope limit gives the course's bound.
    intro H
    unfold HasDer FunLim
    intro ε hε
    have hev := H ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hK⟩ := hev
    refine ⟨δ, hδ, fun x _ hxne hxd => ?_⟩
    have hxd' : dist x x₀ < δ := by
      rw [Real.dist_eq]
      exact hxd
    have hfin := hK hxd' (Set.mem_compl_singleton_iff.mpr hxne)
    rw [slope_def_field, Real.dist_eq] at hfin
    exact hfin

-- A finite sum of functions with derivatives has the summed derivative (induction on the finset).
lemma tII_aux_hasDerivAt_sum (s : Finset ℕ) (A : ℕ → ℝ → ℝ) (A' : ℕ → ℝ) (x : ℝ) :
    (∀ i ∈ s, HasDerivAt (A i) (A' i) x) →
      HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  refine Finset.induction_on s ?_ ?_
  · -- Empty sum: the constant zero function.
    intro _
    simp only [Finset.sum_empty]
    exact hasDerivAt_const x (0:ℝ)
  · -- Insert step: add the derivative of the new term to the sum's derivative.
    intro a s ha ih hall
    simp only [Finset.sum_insert ha]
    have h1 : HasDerivAt (A a) (A' a) x := hall a (Finset.mem_insert_self a s)
    have h2 : HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x :=
      ih (fun i hi => hall i (Finset.mem_insert_of_mem hi))
    exact h1.add h2

theorem tII_6_21c (D : ℕ → ℕ → ℝ → ℝ → ℝ) (p : ℕ) (x y r : ℝ) (hr : 0 < r) (hD : ∀ i j, i + j = p → ∀ u v, |u - x| < r → |v - y| < r → HasDer Set.univ (fun s => D i j s v) u (D (i + 1) j u v) ∧ HasDer Set.univ (fun t => D i j u t) v (D i (j + 1) u v)) (hc : ∀ i j, i + j = p + 1 → Cts2 (D i j) x y) (a b h k t : ℝ) (ha : a + t * h = x) (hb : b + t * k = y) : HasDer Set.univ (fun s => ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) (a + s * h) (b + s * k)) t (∑ i ∈ Finset.range (p + 2), ((p + 1).choose i : ℝ) * h ^ i * k ^ (p + 1 - i) * D i (p + 1 - i) x y) := by
  -- Step 1: the sum of the summands has derivative given termwise by the chain rule along the line.
  have hsumAt : HasDerivAt
      (fun s => ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) (a + s * h) (b + s * k))
      (∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
          (h * D (i + 1) (p - i) x y + k * D i (p - i + 1) x y)) t := by
    refine tII_aux_hasDerivAt_sum (Finset.range (p + 1))
      (fun i s => (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) (a + s * h) (b + s * k))
      (fun i => (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
          (h * D (i + 1) (p - i) x y + k * D i (p - i + 1) x y)) t ?_
    intro i hi
    -- The index lies in the range, so i < p + 1.
    have hi' : i < p + 1 := Finset.mem_range.mp hi
    -- The two partial indices add up to p.
    have hij : i + (p - i) = p := by omega
    -- The partial derivatives exist near (x, y).
    have hpartial : ∀ u v, |u - x| < r → |v - y| < r →
        HasDer Set.univ (fun s => D i (p - i) s v) u (D (i + 1) (p - i) u v) ∧
        HasDer Set.univ (fun t => D i (p - i) u t) v (D i (p - i + 1) u v) :=
      fun u v hu hv => hD i (p - i) hij u v hu hv
    -- The partial derivatives are continuous at (x, y).
    have hcx : Cts2 (D (i + 1) (p - i)) x y := hc (i + 1) (p - i) (by omega)
    have hcy : Cts2 (D i (p - i + 1)) x y := hc i (p - i + 1) (by omega)
    -- The chain rule along the line gives the derivative of the bare summand.
    have hline : HasDer Set.univ (fun s => D i (p - i) (a + s * h) (b + s * k)) t
        (h * D (i + 1) (p - i) x y + k * D i (p - i + 1) x y) :=
      tII_6_21a (fun u v => D i (p - i) u v) (fun u v => D (i + 1) (p - i) u v)
        (fun u v => D i (p - i + 1) u v) x y r hr hpartial hcx hcy a b h k t ha hb
    -- Convert the course derivative to HasDerivAt and multiply by the constant coefficient.
    have hlineAt : HasDerivAt (fun s => D i (p - i) (a + s * h) (b + s * k))
        (h * D (i + 1) (p - i) x y + k * D i (p - i + 1) x y) t :=
      (tII_hasDer_univ_iff _ _ _).mp hline
    exact HasDerivAt.const_mul ((p.choose i : ℝ) * h ^ i * k ^ (p - i)) hlineAt
  -- The binomial identity turns the sum of derivatives into the required expression.
  have key :
      (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * h ^ i * k ^ (p - i) *
            (h * D (i + 1) (p - i) x y + k * D i (p - i + 1) x y))
        = ∑ i ∈ Finset.range (p + 2),
          ((p + 1).choose i : ℝ) * h ^ i * k ^ (p + 1 - i) * D i (p + 1 - i) x y :=
    tII_6_21b h k (fun i j => D i j x y) p
  -- Rewrite the derivative with the binomial identity and convert back to HasDer.
  have hfin := hsumAt
  rw [key] at hfin
  exact (tII_hasDer_univ_iff _ _ _).mpr hfin
end P_tII_6_21c
alias tII_6_21c := P_tII_6_21c.tII_6_21c

/- II.6.21: Taylor's formula of any order in two variables -/
namespace P_tII_6_21
theorem tII_mono_aux (I J : Set ℝ) (f : ℝ → ℝ) (x d : ℝ) (hIJ : I ⊆ J)
    (h : HasDer J f x d) : HasDer I f x d := by
  unfold HasDer FunLim at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  exact ⟨δ, hδ, fun z hz hne hd => hb z (hIJ hz) hne hd⟩

theorem tII_6_21 (m : ℕ) (U : Set (ℝ × ℝ)) (hU : ∀ x y, (x, y) ∈ U → ∃ r > 0, ∀ u v, |u - x| < r → |v - y| < r → (u, v) ∈ U) (D : ℕ → ℕ → ℝ → ℝ → ℝ) (hD : ∀ i j, i + j ≤ m → ∀ x y, (x, y) ∈ U → HasDer Set.univ (fun s => D i j s y) x (D (i + 1) j x y) ∧ HasDer Set.univ (fun t => D i j x t) y (D i (j + 1) x y)) (hc : ∀ i j, i + j ≤ m + 1 → ∀ x y, (x, y) ∈ U → Cts2 (D i j) x y) (a b h k : ℝ) (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t * h, b + t * k) ∈ U) : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, D 0 0 (a + h) (b + k) = ∑ p ∈ Finset.range (m + 1), (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) a b) / (p.factorial : ℝ) + (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * h ^ i * k ^ (m + 1 - i) * D i (m + 1 - i) (a + ξ * h) (b + ξ * k)) / ((m + 1).factorial : ℝ) := by
  -- Let F p s be the p-th order partial sum evaluated along the segment at parameter s.
  let F : ℕ → ℝ → ℝ := fun p s =>
    ∑ i ∈ Finset.range (p + 1),
      (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) (a + s * h) (b + s * k)
  -- For each segment point, F p has derivative F (p + 1) on the whole line (two-variable chain rule).
  have hFder : ∀ p ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDer Set.univ (F p) x (F (p + 1) x) := by
    intro p hp x hx
    have hpoint : (a + x * h, b + x * k) ∈ U := hs x hx
    rcases hU (a + x * h) (b + x * k) hpoint with ⟨r, hr, hball⟩
    -- Near the point, the partial derivatives of order p exist.
    have hlocal : ∀ i j, i + j = p → ∀ u v,
        |u - (a + x * h)| < r → |v - (b + x * k)| < r →
        HasDer Set.univ (fun s => D i j s v) u (D (i + 1) j u v) ∧
        HasDer Set.univ (fun t => D i j u t) v (D i (j + 1) u v) := by
      intro i j hij u v hu hv
      have huv : (u, v) ∈ U := hball u v hu hv
      exact hD i j (by omega) u v huv
    -- The partial derivatives of order p + 1 are continuous at the point.
    have hcont : ∀ i j, i + j = p + 1 → Cts2 (D i j) (a + x * h) (b + x * k) := by
      intro i j hij
      exact hc i j (by omega) (a + x * h) (b + x * k) hpoint
    exact tII_6_21c D p (a + x * h) (b + x * k) r hr hlocal hcont
      a b h k x rfl rfl
  -- The closed unit interval is an interval.
  have hI : IsInterval (Set.Icc (0 : ℝ) 1) := by
    unfold IsInterval
    intro x hx y hy z hxz hzy
    exact Set.mem_Icc.mpr ⟨le_trans (Set.mem_Icc.mp hx).1 hxz, le_trans hzy (Set.mem_Icc.mp hy).2⟩
  -- Restrict the derivatives from the whole line to the segment.
  have hF : ∀ q ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDer (Set.Icc (0 : ℝ) 1) (F q) x (F (q + 1) x) := by
    intro q hq x hx
    exact tII_mono_aux (Set.Icc (0 : ℝ) 1) Set.univ (F q) x (F (q + 1) x)
      (Set.subset_univ _) (hFder q hq x hx)
  -- F 0 1 is the left-hand side D 0 0 (a + h) (b + k).
  have hF0 : F 0 1 = D 0 0 (a + h) (b + k) := by
    simp [F]
  -- At s = 0 the lower-order terms match the target sum.
  have hsum : ∑ j ∈ Finset.range (m + 1), F j 0 / (j.factorial : ℝ) * (1 - 0) ^ j
      = ∑ p ∈ Finset.range (m + 1), (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) a b) / (p.factorial : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [F]
  -- Taylor's formula in one variable on [0, 1] with base point 0 and endpoint 1.
  have ha0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩
  obtain ⟨ξ, hξ, heq⟩ :=
    t4_7_4 m (Set.Icc (0 : ℝ) 1) hI F hF 0 1 ha0 hx1 one_ne_zero
  -- The remainder term at ξ matches the target remainder term.
  have hlast : F (m + 1) ξ / ((m + 1).factorial : ℝ) * (1 - 0) ^ (m + 1)
      = (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * h ^ i * k ^ (m + 1 - i) * D i (m + 1 - i) (a + ξ * h) (b + ξ * k)) / ((m + 1).factorial : ℝ) := by
    simp only [F, sub_zero, one_pow, mul_one] <;> rfl
  -- Identify the endpoints of the interval containing ξ.
  have hmin : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  have hmax : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  obtain ⟨hξ1, hξ2⟩ := hξ
  rw [hmin] at hξ1
  rw [hmax] at hξ2
  refine ⟨ξ, ⟨hξ1, hξ2⟩, ?_⟩
  -- Combine the Taylor expansion with the identifications above.
  linarith [heq, hsum, hlast, hF0]
end P_tII_6_21
alias tII_6_21 := P_tII_6_21.tII_6_21

/- II.6.22a: Equal functions have equal derivatives -/
namespace P_tII_6_22a
theorem tII_6_22a (f g : ℝ → ℝ) (x d e r : ℝ) (hr : 0 < r) (h : ∀ s, |s - x| < r → f s = g s) (hf : HasDer Set.univ f x d) (hg : HasDer Set.univ g x e) : d = e := by
  unfold HasDer at hf hg
  -- The two derivative limits force the derivatives to be arbitrarily close.
  have hbound : ∀ ε > 0, |d - e| < 2 * ε := by
    intro ε hε
    -- Choose neighborhoods supplied by the two derivative limits.
    obtain ⟨δf, hδf, hlimf⟩ := hf ε hε
    obtain ⟨δg, hδg, hlimg⟩ := hg ε hε
    -- Choose a positive radius that fits both neighborhoods and the interval of equality.
    obtain ⟨δ, hδ, hδf', hδg', hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δf ∧ δ ≤ δg ∧ δ ≤ r :=
      ⟨min δf (min δg r), lt_min hδf (lt_min hδg hr),
        min_le_left _ _,
        le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    -- Take a point a positive distance from x, but inside the chosen radius.
    obtain ⟨s, hdist⟩ : ∃ s : ℝ, |s - x| = δ / 2 :=
      ⟨x + δ / 2, by rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (by linarith)]⟩
    have hclosef : |s - x| < δf := by
      rw [hdist]; linarith
    have hcloseg : |s - x| < δg := by
      rw [hdist]; linarith
    have hcloser : |s - x| < r := by
      rw [hdist]; linarith
    -- This point is distinct from x, so both difference quotients are defined.
    have hneq : s ≠ x := by
      intro heq
      have hz : |s - x| = 0 := by simp [heq]
      rw [hdist] at hz
      linarith
    -- The functions agree at s and at x.
    have hfs : f s = g s := h s hcloser
    have hfx : f x = g x := h x (by simpa using hr)
    -- Name the two difference quotients at s.
    obtain ⟨qf, hqf⟩ : ∃ q : ℝ, q = (f s - f x) / (s - x) := ⟨_, rfl⟩
    obtain ⟨qg, hqg⟩ : ∃ q : ℝ, q = (g s - g x) / (s - x) := ⟨_, rfl⟩
    -- Their quotients agree because the functions agree at both points.
    have hq : qf = qg := by
      rw [hqf, hqg, hfs, hfx]
    -- Each quotient is within ε of its corresponding derivative.
    have hfv : |qf - d| < ε := by
      rw [hqf]
      exact hlimf s (Set.mem_univ s) hneq hclosef
    have hgv : |qg - e| < ε := by
      rw [hqg]
      exact hlimg s (Set.mem_univ s) hneq hcloseg
    -- Reverse the first absolute difference to combine the two estimates.
    have hfd : |d - qf| < ε := by
      rw [show d - qf = -(qf - d) by ring, abs_neg]
      exact hfv
    -- Apply the triangle inequality and combine the bounds.
    calc
      |d - e| = |(d - qf) + (qg - e)| := by
        congr 1
        linarith
      _ ≤ |d - qf| + |qg - e| := abs_add_le _ _
      _ < ε + ε := add_lt_add hfd hgv
      _ = 2 * ε := by ring
  -- If the derivatives differed, choose ε to contradict the bound.
  by_contra hne
  have hne' : d - e ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < |d - e| := abs_pos.mpr hne'
  have hsmall := hbound (|d - e| / 2) (by linarith)
  linarith
end P_tII_6_22a
alias tII_6_22a := P_tII_6_22a.tII_6_22a

/- II.6.22b: Exchanging the two last differentiations -/
namespace P_tII_6_22b
theorem tII_6_22b (n : ℕ) (U : Set (ℝ × ℝ)) (hU : ∀ x y, (x, y) ∈ U → ∃ r > 0, ∀ u v, |u - x| < r → |v - y| < r → (u, v) ∈ U) (P : List Bool → ℝ → ℝ → ℝ) (hP : ∀ w, w.length < n → ∀ x y, (x, y) ∈ U → HasDer Set.univ (fun s => P w s y) x (P (true :: w) x y) ∧ HasDer Set.univ (fun t => P w x t) y (P (false :: w) x y)) (hc : ∀ w, w.length ≤ n → ∀ x y, (x, y) ∈ U → Cts2 (P w) x y) (w : List Bool) (hw : w.length + 2 ≤ n) (x y : ℝ) (h : (x, y) ∈ U) : P (false :: true :: w) x y = P (true :: false :: w) x y := by
  -- The original list is short enough for its derivatives.
  have hw_lt : w.length < n := by omega
  -- The list with a leading true is short enough for its derivatives.
  have htrue_lt : (true :: w).length < n := by
    simp only [List.length_cons]
    omega
  -- The list with a leading false is short enough for its derivatives.
  have hfalse_lt : (false :: w).length < n := by
    simp only [List.length_cons]
    omega
  -- Both twice-extended lists have length at most n.
  have hfalse_true_le : (false :: true :: w).length ≤ n := by
    simp only [List.length_cons]
    omega
  have htrue_false_le : (true :: false :: w).length ≤ n := by
    simp only [List.length_cons]
    omega
  -- Choose a neighborhood of the point contained in U.
  rcases hU x y h with ⟨r, hr, hrU⟩
  -- All four derivative hypotheses hold throughout this neighborhood.
  have hder : ∀ u v, |u - x| < r → |v - y| < r →
      HasDer Set.univ (fun s => P w s v) u (P (true :: w) u v) ∧
      HasDer Set.univ (fun t => P w u t) v (P (false :: w) u v) ∧
      HasDer Set.univ (fun t => P (true :: w) u t) v (P (false :: true :: w) u v) ∧
      HasDer Set.univ (fun s => P (false :: w) s v) u (P (true :: false :: w) u v) := by
    intro u v hu hv
    have huv : (u, v) ∈ U := hrU u v hu hv
    have hbase := hP w hw_lt u v huv
    have htrue := hP (true :: w) htrue_lt u v huv
    have hfalse := hP (false :: w) hfalse_lt u v huv
    exact ⟨hbase.1, hbase.2, htrue.2, hfalse.1⟩
  -- The two resulting mixed derivatives are continuous at the point.
  have hcts1 : Cts2 (P (false :: true :: w)) x y :=
    hc (false :: true :: w) hfalse_true_le x y h
  have hcts2 : Cts2 (P (true :: false :: w)) x y :=
    hc (true :: false :: w) htrue_false_le x y h
  -- Exchange the two differentiations.
  exact tII_6_11 (P w) (P (true :: w)) (P (false :: w))
    (P (false :: true :: w)) (P (true :: false :: w))
    x y r hr hder hcts1 hcts2
end P_tII_6_22b
alias tII_6_22b := P_tII_6_22b.tII_6_22b

/- II.6.22: The order of differentiation does not matter -/
namespace P_tII_6_22
theorem tII_6_22 (n : ℕ) (U : Set (ℝ × ℝ)) (hU : ∀ x y, (x, y) ∈ U → ∃ r > 0, ∀ u v, |u - x| < r → |v - y| < r → (u, v) ∈ U) (P : List Bool → ℝ → ℝ → ℝ) (hP : ∀ w, w.length < n → ∀ x y, (x, y) ∈ U → HasDer Set.univ (fun s => P w s y) x (P (true :: w) x y) ∧ HasDer Set.univ (fun t => P w x t) y (P (false :: w) x y)) (hc : ∀ w, w.length ≤ n → ∀ x y, (x, y) ∈ U → Cts2 (P w) x y) (w w' : List Bool) (hp : w.Perm w') (hw : w.length ≤ n) : ∀ x y, (x, y) ∈ U → P w x y = P w' x y := by
  revert hw
  induction hp with
  | nil =>
      -- The empty list is equal to itself.
      intro hw x y hxy
      rfl
  | @cons a l l' hp ih =>
      intro hw x y hxy
      -- The tail l has length one less than a :: l.
      have hw' : l.length + 1 ≤ n := by
        simp only [List.length_cons] at hw
        exact hw
      have hlen : l.length ≤ n := by omega
      have hlt : l.length < n := by omega
      have hlenEq : l.length = l'.length := List.Perm.length_eq hp
      have hlt' : l'.length < n := by omega
      -- A neighbourhood of (x, y) stays inside U.
      obtain ⟨r, hr, hrU⟩ := hU x y hxy
      -- The radius condition for the point itself.
      have hxx : |x - x| < r := by
        rw [sub_self, abs_zero]
        exact hr
      have hyy : |y - y| < r := by
        rw [sub_self, abs_zero]
        exact hr
      -- With y fixed, the tails agree near x (by induction).
      have hEqX : ∀ s, |s - x| < r → P l s y = P l' s y := by
        intro s hs
        exact ih hlen s y (hrU s y hs hyy)
      -- With x fixed, the tails agree near y (by induction).
      have hEqY : ∀ t, |t - y| < r → P l x t = P l' x t := by
        intro t ht
        exact ih hlen x t (hrU x t hxx ht)
      -- Derivatives in the first variable agree, so the values at (x, y) agree.
      have hderX : P (true :: l) x y = P (true :: l') x y :=
        tII_6_22a (fun s => P l s y) (fun s => P l' s y) x
          (P (true :: l) x y) (P (true :: l') x y) r hr hEqX
          (hP l hlt x y hxy).1 (hP l' hlt' x y hxy).1
      -- Derivatives in the second variable agree, so the values at (x, y) agree.
      have hderY : P (false :: l) x y = P (false :: l') x y :=
        tII_6_22a (fun t => P l x t) (fun t => P l' x t) y
          (P (false :: l) x y) (P (false :: l') x y) r hr hEqY
          (hP l hlt x y hxy).2 (hP l' hlt' x y hxy).2
      -- Split on the first letter a.
      cases a
      · exact hderY
      · exact hderX
  | @swap a b l =>
      intro hw x y hxy
      -- The two extra differentiations fit within the length bound.
      have hlen : l.length + 2 ≤ n := by
        simp only [List.length_cons] at hw
        omega
      -- Mixed derivatives agree in either order.
      have hcross : P (false :: true :: l) x y = P (true :: false :: l) x y :=
        tII_6_22b n U hU P hP hc l hlen x y hxy
      cases a <;> cases b <;> first | rfl | exact hcross | exact hcross.symm
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
      intro hw x y hxy
      -- The intermediate list has the same length as l₁, so it is within the bound.
      have hlen : l₂.length ≤ n := by
        have heq : l₁.length = l₂.length := List.Perm.length_eq hp₁
        omega
      -- Chain the two equalities.
      calc
        P l₁ x y = P l₂ x y := ih₁ hw x y hxy
        _ = P l₃ x y := ih₂ hlen x y hxy
end P_tII_6_22
alias tII_6_22 := P_tII_6_22.tII_6_22

/- II.6.23a: Bound for a form of degree m -/
namespace P_tII_6_23a
theorem tII_6_23a (m : ℕ) (h k ε : ℝ) (e : ℕ → ℝ) (he : ∀ i ≤ m, |e i| ≤ ε) : |∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * h ^ i * k ^ (m - i) * e i| ≤ 2 ^ m * ε * Real.sqrt (h ^ 2 + k ^ 2) ^ m := by
  -- Name the square root so that it is an opaque nonnegative quantity.
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (h ^ 2 + k ^ 2) := ⟨_, rfl⟩
  rw [← hρ]
  -- The error bound ε is nonnegative, since it bounds the absolute value of e 0.
  have hε : 0 ≤ ε := le_trans (abs_nonneg (e 0)) (he 0 (Nat.zero_le m))
  -- ρ is nonnegative and its square is h^2 + k^2.
  have hρ_nonneg : 0 ≤ ρ := by
    rw [hρ]
    exact Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = h ^ 2 + k ^ 2 := by
    rw [hρ]
    exact Real.sq_sqrt (by positivity)
  -- |h| ≤ ρ, since |h|^2 ≤ h^2 + k^2 = ρ^2 and ρ ≥ 0.
  have hh : |h| ≤ ρ := by
    nlinarith [sq_abs h, hρ_sq, hρ_nonneg, sq_nonneg k, abs_nonneg h]
  -- |k| ≤ ρ, by the same argument.
  have hk : |k| ≤ ρ := by
    nlinarith [sq_abs k, hρ_sq, hρ_nonneg, sq_nonneg h, abs_nonneg k]
  -- The product |h|^i * |k|^(m-i) is at most ρ^m.
  have hpows (i : ℕ) (hi : i ≤ m) :
      |h| ^ i * |k| ^ (m - i) ≤ ρ ^ m := by
    calc
      |h| ^ i * |k| ^ (m - i) ≤ ρ ^ i * ρ ^ (m - i) := by
        gcongr
      _ = ρ ^ m := by
        rw [← pow_add]
        congr 1
        omega
  -- Each summand is at most (binomial coefficient) * ρ^m * ε.
  have hterm (i : ℕ) (hi : i ≤ m) :
      |(m.choose i : ℝ) * h ^ i * k ^ (m - i) * e i| ≤
        (m.choose i : ℝ) * ρ ^ m * ε := by
    have habs :
        |(m.choose i : ℝ) * h ^ i * k ^ (m - i) * e i| =
          (m.choose i : ℝ) * (|h| ^ i * |k| ^ (m - i)) * |e i| := by
      simp only [abs_mul, abs_pow, Nat.abs_cast]
      ring
    rw [habs]
    have hc0 : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hpows i hi) hc0) (he i hi)
      (abs_nonneg _) (mul_nonneg hc0 (pow_nonneg hρ_nonneg _))
  -- The binomial coefficients add up to 2^m.
  have hchoose :
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  -- Triangle inequality for sums, then bound each term and sum the coefficients.
  calc
    |∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * h ^ i * k ^ (m - i) * e i| ≤
        ∑ i ∈ Finset.range (m + 1),
          |(m.choose i : ℝ) * h ^ i * k ^ (m - i) * e i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ρ ^ m * ε := by
      apply Finset.sum_le_sum
      intro i hi
      apply hterm i
      have := Finset.mem_range.mp hi
      omega
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * ρ ^ m * ε := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ m * ε * ρ ^ m := by
      rw [hchoose]
      ring
end P_tII_6_23a
alias tII_6_23a := P_tII_6_23a.tII_6_23a

/- II.6.23b: One radius for finitely many continuous functions -/
namespace P_tII_6_23b
theorem tII_6_23b (m : ℕ) (g : ℕ → ℝ → ℝ → ℝ) (a b : ℝ) (hg : ∀ i ≤ m, Cts2 (g i) a b) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ i ≤ m, ∀ x y, |x - a| < δ → |y - b| < δ → |g i x y - g i a b| < ε := by
  -- Build one radius for every finite initial segment of indices.
  have aux : ∀ n : ℕ, (∀ i ≤ n, Cts2 (g i) a b) →
      ∃ δ > 0, ∀ i ≤ n, ∀ x y, |x - a| < δ → |y - b| < δ →
        |g i x y - g i a b| < ε := by
    intro n
    induction n with
    | zero =>
        intro hn
        obtain ⟨δ, hδ, hprop⟩ := hn 0 (by omega) ε hε
        refine ⟨δ, hδ, ?_⟩
        intro i hi x y hx hy
        have hi0 : i = 0 := by omega
        subst i
        exact hprop x y hx hy
    | succ n ih =>
        intro hn
        -- Restrict the hypotheses to the previous initial segment.
        have hold : ∀ i ≤ n, Cts2 (g i) a b := by
          intro i hi
          exact hn i (by omega)
        obtain ⟨δ₁, hδ₁, hprop₁⟩ := ih hold
        -- Choose a radius for the newly added index.
        obtain ⟨δ₂, hδ₂, hprop₂⟩ := hn (n + 1) (by omega) ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
        intro i hi x y hx hy
        by_cases hle : i ≤ n
        · exact hprop₁ i hle x y
            (lt_of_lt_of_le hx (min_le_left _ _))
            (lt_of_lt_of_le hy (min_le_left _ _))
        · -- The only remaining index is the newly added one.
          have hieq : i = n + 1 := by omega
          subst i
          exact hprop₂ x y
            (lt_of_lt_of_le hx (min_le_right _ _))
            (lt_of_lt_of_le hy (min_le_right _ _))
  exact aux m hg
end P_tII_6_23b
alias tII_6_23b := P_tII_6_23b.tII_6_23b

/- II.6.23: Taylor's theorem in two variables -/
namespace P_tII_6_23
theorem tII_6_23 (m : ℕ) (hm : 1 ≤ m) (U : Set (ℝ × ℝ)) (hU : ∀ x y, (x, y) ∈ U → ∃ r > 0, ∀ u v, |u - x| < r → |v - y| < r → (u, v) ∈ U) (D : ℕ → ℕ → ℝ → ℝ → ℝ) (hD : ∀ i j, i + j + 1 ≤ m → ∀ x y, (x, y) ∈ U → HasDer Set.univ (fun s => D i j s y) x (D (i + 1) j x y) ∧ HasDer Set.univ (fun t => D i j x t) y (D i (j + 1) x y)) (hc : ∀ i j, i + j ≤ m → ∀ x y, (x, y) ∈ U → Cts2 (D i j) x y) (a b : ℝ) (hab : (a, b) ∈ U) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h k, |h| < δ → |k| < δ → |D 0 0 (a + h) (b + k) - ∑ p ∈ Finset.range (m + 1), (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) a b) / (p.factorial : ℝ)| ≤ ε * Real.sqrt (h ^ 2 + k ^ 2) ^ m := by
  -- Write the positive order as one more than a natural number.
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + 1 := ⟨m - 1, by omega⟩
  -- Choose a radius that keeps nearby points in the domain.
  obtain ⟨r, hr, hball⟩ := hU a b hab
  -- Choose a radius controlling the continuity of the derivatives of order q + 1.
  let η : ℝ := ε / (2 : ℝ) ^ (q + 1)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨d, hd, hclose⟩ :=
    tII_6_23b (q + 1) (fun i x y => D i (q + 1 - i) x y) a b
      (by
        intro i hi
        apply hc i (q + 1 - i)
        · omega
        · exact hab)
      η hη
  -- Use the smaller of the two radii.
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro h k hh hk
  -- The segment between the two points stays in the domain.
  have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t * h, b + t * k) ∈ U := by
    intro t ht
    apply hball (a + t * h) (b + t * k)
    · rw [show a + t * h - a = t * h by ring]
      calc
        |t * h| = |t| * |h| := abs_mul _ _
        _ ≤ 1 * |h| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg h)
          rw [abs_of_nonneg ht.1]
          exact ht.2
        _ = |h| := one_mul _
        _ < r := lt_of_lt_of_le hh (min_le_left _ _)
    · rw [show b + t * k - b = t * k by ring]
      calc
        |t * k| = |t| * |k| := abs_mul _ _
        _ ≤ 1 * |k| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg k)
          rw [abs_of_nonneg ht.1]
          exact ht.2
        _ = |k| := one_mul _
        _ < r := lt_of_lt_of_le hk (min_le_left _ _)
  -- Apply the two-variable Taylor formula through order q.
  obtain ⟨ξ, hξ, htaylor⟩ :=
    tII_6_21 q U hU D
      (by
        intro i j hij x y hxy
        apply hD i j
        · omega
        · exact hxy)
      (by
        intro i j hij x y hxy
        exact hc i j (by omega) x y hxy)
      a b h k hpath
  -- The intermediate point is within the continuity radius.
  have hξabs : |ξ| ≤ 1 := by
    rw [abs_of_pos hξ.1]
    exact hξ.2.le
  have hξh : |ξ * h| < d := by
    calc
      |ξ * h| = |ξ| * |h| := abs_mul _ _
      _ ≤ |h| := by
        calc
          |ξ| * |h| ≤ 1 * |h| :=
            mul_le_mul_of_nonneg_right hξabs (abs_nonneg h)
          _ = |h| := one_mul _
      _ < d := lt_of_lt_of_le hh (min_le_right _ _)
  have hξk : |ξ * k| < d := by
    calc
      |ξ * k| = |ξ| * |k| := abs_mul _ _
      _ ≤ |k| := by
        calc
          |ξ| * |k| ≤ 1 * |k| :=
            mul_le_mul_of_nonneg_right hξabs (abs_nonneg k)
          _ = |k| := one_mul _
      _ < d := lt_of_lt_of_le hk (min_le_right _ _)
  -- Bound the changes in all derivatives of order q + 1.
  have hclose' : ∀ i ≤ q + 1,
      |D i (q + 1 - i) (a + ξ * h) (b + ξ * k) -
        D i (q + 1 - i) a b| < η := by
    intro i hi
    have hx : |a + ξ * h - a| < d := by
      rw [show a + ξ * h - a = ξ * h by ring]
      exact hξh
    have hy : |b + ξ * k - b| < d := by
      rw [show b + ξ * k - b = ξ * k by ring]
      exact hξk
    have hcval := hclose i hi (a + ξ * h) (b + ξ * k) hx hy
    simpa using hcval
  -- Name the polynomial sums and the order-(q + 1) sums.
  let T : ℝ :=
    ∑ p ∈ Finset.range (q + 1),
      (∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) a b) /
        (p.factorial : ℝ)
  let P : ℝ :=
    ∑ p ∈ Finset.range (q + 2),
      (∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * h ^ i * k ^ (p - i) * D i (p - i) a b) /
        (p.factorial : ℝ)
  let B : ℝ :=
    ∑ i ∈ Finset.range (q + 2),
      ((q + 1).choose i : ℝ) * h ^ i * k ^ (q + 1 - i) *
        D i (q + 1 - i) (a + ξ * h) (b + ξ * k)
  let C : ℝ :=
    ∑ i ∈ Finset.range (q + 2),
      ((q + 1).choose i : ℝ) * h ^ i * k ^ (q + 1 - i) *
        D i (q + 1 - i) a b
  let S : ℝ :=
    ∑ i ∈ Finset.range (q + 2),
      ((q + 1).choose i : ℝ) * h ^ i * k ^ (q + 1 - i) *
        (D i (q + 1 - i) (a + ξ * h) (b + ξ * k) -
          D i (q + 1 - i) a b)
  let F : ℝ := ((q + 1).factorial : ℝ)
  -- Split off the last polynomial term.
  have hP : P = T + C / F := by
    dsimp [P, T, C, F]
    rw [show q + 2 = (q + 1) + 1 by omega, Finset.sum_range_succ]
  -- Separate the intermediate derivative sum into its value and its change.
  have hBC : B = C + S := by
    dsimp [B, C, S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  -- The Taylor formula gives the function value as T plus the intermediate sum.
  have hTaylor : D 0 0 (a + h) (b + k) = T + B / F := by
    simpa [T, B, F] using htaylor
  -- Combine the Taylor formula with the polynomial split.
  have hdecomp : D 0 0 (a + h) (b + k) = P + S / F := by
    calc
      D 0 0 (a + h) (b + k) = T + B / F := hTaylor
      _ = T + (C + S) / F := by rw [hBC]
      _ = P + S / F := by rw [hP]; ring
  -- Express the desired remainder as the change sum divided by the factorial.
  have hdiff : D 0 0 (a + h) (b + k) - P = S / F := by
    rw [hdecomp]
    ring
  -- Bound the change sum using continuity of the derivatives.
  have hsum :=
    tII_6_23a (q + 1) h k η
      (fun i => D i (q + 1 - i) (a + ξ * h) (b + ξ * k) -
        D i (q + 1 - i) a b)
      (by
        intro i hi
        exact le_of_lt (hclose' i hi))
  have hS : |S| ≤ 2 ^ (q + 1) * η *
      Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1) := by
    simpa [S] using hsum
  -- The chosen continuity tolerance cancels the binomial factor.
  have hcoeff : (2 : ℝ) ^ (q + 1) * η = ε := by
    dsimp [η]
    field_simp
  rw [hcoeff] at hS
  -- The factorial is at least one.
  have hF : (1 : ℝ) ≤ F := by
    dsimp [F]
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos (q + 1)))
  have hFpos : 0 < F := lt_of_lt_of_le (by norm_num) hF
  -- Dividing by the factorial preserves the required bound.
  have htarget : 0 ≤ ε * Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1) := by
    positivity
  have hdiv : |S| / F ≤ ε * Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1) := by
    apply (div_le_iff₀ hFpos).2
    calc
      |S| ≤ ε * Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1) := hS
      _ ≤ (ε * Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1)) * F := by
        nlinarith [
          mul_nonneg htarget (show 0 ≤ F - 1 by linarith)]
  -- Conclude the stated remainder estimate.
  have hfinal :
      |D 0 0 (a + h) (b + k) - P| ≤
        ε * Real.sqrt (h ^ 2 + k ^ 2) ^ (q + 1) := by
    rw [hdiff, abs_div, abs_of_pos hFpos]
    exact hdiv
  simpa [P] using hfinal
end P_tII_6_23
alias tII_6_23 := P_tII_6_23.tII_6_23

/- II.6.24a: Definite quadratic forms in two variables -/
namespace P_tII_6_24a
theorem tII_6_24a (A B C : ℝ) : ((∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ↔ 0 < A ∧ 0 < A * C - B ^ 2) ∧ ((∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → A * x ^ 2 + 2 * B * x * y + C * y ^ 2 < 0) ↔ A < 0 ∧ 0 < A * C - B ^ 2) := by
  constructor
  · constructor
    · intro h
      -- The value at (1, 0) is A, and it is positive.
      have h10 : 0 < A * (1 : ℝ) ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 :=
        h 1 0 (Or.inl (by norm_num))
      have e1 : A * (1 : ℝ) ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
      have hA : 0 < A := by linarith
      -- The value at (-B, A) is A times the determinant, and it is positive.
      have hvec : 0 < A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 :=
        h (-B) A (Or.inr hA.ne')
      have e2 : A * (A * C - B ^ 2) = A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 := by ring
      have hprod : 0 < A * (A * C - B ^ 2) := by linarith
      -- Since A > 0, the determinant must be positive too.
      have hD : 0 < A * C - B ^ 2 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg hA.le (neg_nonneg.mpr hc)]
      exact ⟨hA, hD⟩
    · rintro ⟨hA, hD⟩
      exact (tII_6_15 A B C).1 ⟨hA, hD⟩
  · constructor
    · intro h
      -- The value at (1, 0) is A, and it is negative.
      have h10 : A * (1 : ℝ) ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 < 0 :=
        h 1 0 (Or.inl (by norm_num))
      have e1 : A * (1 : ℝ) ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
      have hA : A < 0 := by linarith
      -- The value at (-B, A) is A times the determinant, and it is negative.
      have hvec : A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 < 0 :=
        h (-B) A (Or.inr hA.ne)
      have e2 : A * (A * C - B ^ 2) = A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 := by ring
      have hquad : A * (A * C - B ^ 2) < 0 := by linarith
      -- Since A < 0, the determinant must be positive.
      have hD : 0 < A * C - B ^ 2 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg (neg_nonneg.mpr hA.le) (neg_nonneg.mpr hc)]
      exact ⟨hA, hD⟩
    · rintro ⟨hA, hD⟩
      exact (tII_6_15 A B C).2.1 ⟨hA, hD⟩
end P_tII_6_24a
alias tII_6_24a := P_tII_6_24a.tII_6_24a

/- II.6.24b: A positive definite form is at least m times the square of the norm -/
namespace P_tII_6_24b
theorem tII_6_24b (A B C : ℝ) : (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ↔ ∃ m > 0, ∀ x y : ℝ, m * (x ^ 2 + y ^ 2) ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  constructor
  · intro h
    -- The criterion gives positive leading coefficient and determinant.
    have hcrit : 0 < A ∧ 0 < A * C - B ^ 2 :=
      (tII_6_24a A B C).1.mp h
    -- The determinant implies that the other diagonal coefficient is positive.
    have hAC : 0 < A * C := by
      nlinarith [hcrit.2, sq_nonneg B]
    have hC : 0 < C := by
      by_contra hc
      have hc' : C ≤ 0 := le_of_not_gt hc
      have hnonpos : A * C ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcrit.1.le hc'
      linarith
    -- The sum of the diagonal coefficients is positive.
    have hden : 0 < A + C := by
      linarith
    -- Set the positive determinant to be the constant in the bound.
    let d : ℝ := A * C - B ^ 2
    have hd : 0 < d := by
      dsimp [d]
      exact hcrit.2
    -- Completing squares gives the key algebraic identity.
    have hiden (x y : ℝ) :
        (A + C) * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) -
            d * (x ^ 2 + y ^ 2) =
          (A * x + B * y) ^ 2 + (B * x + C * y) ^ 2 := by
      dsimp [d]
      ring
    -- The identity shows the quadratic form dominates the determinant term.
    have hbasic (x y : ℝ) :
        d * (x ^ 2 + y ^ 2) ≤
          (A + C) * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
      have hs1 := sq_nonneg (A * x + B * y)
      have hs2 := sq_nonneg (B * x + C * y)
      nlinarith [hiden x y]
    -- Divide by the positive sum of the diagonal coefficients.
    refine ⟨d / (A + C), div_pos hd hden, ?_⟩
    intro x y
    have hmul :
        d * (x ^ 2 + y ^ 2) ≤
          (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) * (A + C) := by
      nlinarith [hbasic x y]
    have hdiv :
        d * (x ^ 2 + y ^ 2) / (A + C) ≤
          A * x ^ 2 + 2 * B * x * y + C * y ^ 2 :=
      (div_le_iff₀ hden).2 hmul
    rw [div_mul_eq_mul_div]
    exact hdiv
  · rintro ⟨m, hm, hbound⟩ x y hne
    -- A nonzero coordinate makes the sum of squares strictly positive.
    have hsum : 0 < x ^ 2 + y ^ 2 := by
      rcases hne with hx | hy
      · have hx2 : 0 < x ^ 2 := by
          positivity
        nlinarith [sq_nonneg y]
      · have hy2 : 0 < y ^ 2 := by
          positivity
        nlinarith [sq_nonneg x]
    -- The positive lower bound forces the quadratic form to be positive.
    have hprod : 0 < m * (x ^ 2 + y ^ 2) :=
      mul_pos hm hsum
    linarith [hbound x y]
end P_tII_6_24b
alias tII_6_24b := P_tII_6_24b.tII_6_24b

/- II.6.24c: Degenerate quadratic forms -/
namespace P_tII_6_24c
theorem tII_6_24c (A B C : ℝ) (hD : A * C - B ^ 2 = 0) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) : ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧ (∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = 0 ↔ p * x + q * y = 0) ∧ ((∀ x y : ℝ, 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ∨ ∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 ≤ 0) := by
  by_cases hA : A = 0
  · -- Case A = 0: the determinant condition forces B = 0, and then C ≠ 0.
    have hB2 : B ^ 2 = 0 := by
      linear_combination C * hA - hD
    have hB : B = 0 := by
      first
        | exact (pow_eq_zero_iff two_ne_zero).mp hB2
        | nlinarith [hB2, sq_nonneg B]
    have hC : C ≠ 0 := by
      rcases h with h1 | h2 | h3
      · exact absurd hA h1
      · exact absurd hB h2
      · exact h3
    refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩
    · -- The zero set of Q = C y^2 is exactly the line y = 0.
      intro x y
      have key : A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = C * y ^ 2 := by
        rw [hA, hB]; ring
      rw [key]
      constructor
      · intro h0
        -- C * y^2 = 0 with C ≠ 0 forces y = 0.
        rcases mul_eq_zero.mp h0 with h2 | h2
        · exact absurd h2 hC
        · have hy : y = 0 := by
            first
              | exact (pow_eq_zero_iff two_ne_zero).mp h2
              | nlinarith [h2, sq_nonneg y]
          linear_combination hy
      · intro h0
        -- The linear equation 0 * x + 1 * y = 0 gives y = 0, so C * y^2 = 0.
        have hy : y = 0 := by linear_combination h0
        rw [hy]; ring
    · -- The quadratic form is C y^2, which has a fixed sign.
      have key : ∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = C * y ^ 2 := by
        intro x y; rw [hA, hB]; ring
      by_cases hC0 : 0 ≤ C
      · left
        intro x y
        rw [key x y]
        nlinarith [mul_nonneg hC0 (sq_nonneg y)]
      · right
        intro x y
        rw [key x y]
        have hCneg : C < 0 := not_le.mp hC0
        nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hCneg)) (sq_nonneg y)]
  · -- Case A ≠ 0: the square identity A * Q = (A x + B y)^2 holds.
    have hident : ∀ x y : ℝ, A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) = (A * x + B * y) ^ 2 := by
      intro x y
      linear_combination y ^ 2 * hD
    refine ⟨A, B, Or.inl hA, ?_, ?_⟩
    · -- Q = 0 exactly when the linear form A x + B y vanishes.
      intro x y
      constructor
      · intro hQ
        have h1 : (A * x + B * y) ^ 2 = 0 := by
          linear_combination A * hQ - hident x y
        have h2 : A * x + B * y = 0 := by
          first
            | exact (pow_eq_zero_iff two_ne_zero).mp h1
            | nlinarith [h1, sq_nonneg (A * x + B * y)]
        exact h2
      · intro h0
        -- If the linear form vanishes, then A * Q = 0, and since A ≠ 0, Q = 0.
        have h1 : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) = 0 := by
          linear_combination hident x y + (A * x + B * y) * h0
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hA
        · exact h2
    · -- Since A * Q is a square, Q has the sign of A.
      by_cases hApos : 0 ≤ A
      · left
        intro x y
        have hpos : 0 < A := lt_of_le_of_ne hApos (Ne.symm hA)
        nlinarith [hident x y, sq_nonneg (A * x + B * y), hpos]
      · right
        intro x y
        have hneg : A < 0 := not_le.mp hApos
        nlinarith [hident x y, sq_nonneg (A * x + B * y), hneg]
end P_tII_6_24c
alias tII_6_24c := P_tII_6_24c.tII_6_24c

/- II.6.24d: Indefinite forms along two lines -/
namespace P_tII_6_24d
theorem tII_6_24d (A B C : ℝ) (hD : A * C - B ^ 2 < 0) : ∃ u₁ u₂ v₁ v₂ : ℝ, ∀ t : ℝ, t ≠ 0 → A * (t * u₁) ^ 2 + 2 * B * (t * u₁) * (t * u₂) + C * (t * u₂) ^ 2 < 0 ∧ 0 < A * (t * v₁) ^ 2 + 2 * B * (t * v₁) * (t * v₂) + C * (t * v₂) ^ 2 := by
  -- The form has a direction where it is positive and one where it is negative.
  have hdirs := (tII_6_15 A B C).2.2 hD
  rcases hdirs with ⟨⟨xp, yp, hpos⟩, ⟨xn, yn, hneg⟩⟩
  refine ⟨xn, yn, xp, yp, ?_⟩
  intro t ht
  constructor
  · -- The square of a nonzero scalar is positive.
    have ht2 : 0 < t ^ 2 := by
      simpa [pow_two] using (mul_self_pos.mpr ht)
    -- Scaling the negative direction multiplies its form by the square.
    have hscaleNeg :
        A * (t * xn) ^ 2 + 2 * B * (t * xn) * (t * yn) + C * (t * yn) ^ 2 =
          t ^ 2 * (A * xn ^ 2 + 2 * B * xn * yn + C * yn ^ 2) := by
      ring
    rw [hscaleNeg]
    exact mul_neg_of_pos_of_neg ht2 hneg
  · -- Scaling the positive direction also multiplies its form by the square.
    have ht2 : 0 < t ^ 2 := by
      simpa [pow_two] using (mul_self_pos.mpr ht)
    have hscalePos :
        A * (t * xp) ^ 2 + 2 * B * (t * xp) * (t * yp) + C * (t * yp) ^ 2 =
          t ^ 2 * (A * xp ^ 2 + 2 * B * xp * yp + C * yp ^ 2) := by
      ring
    rw [hscalePos]
    exact mul_pos ht2 hpos
end P_tII_6_24d
alias tII_6_24d := P_tII_6_24d.tII_6_24d

/- II.6.25d: Around each point of the square -/
namespace P_tII_6_25d
theorem tII_6_25d (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (x y : ℝ) (hx : |x - a| < r) (hy : |y - b| < r) : ∃ ρ > 0, (∀ u v, |u - x| < ρ → |v - y| < ρ → |u - a| < r ∧ |v - b| < r) ∧ Cts2 fx x y ∧ Cts2 fy x y ∧ fxy x y = fyx x y := by
  -- Both distances from the point to the square's edges are positive.
  have hxa : 0 < r - |x - a| := sub_pos.mpr hx
  have hya : 0 < r - |y - b| := sub_pos.mpr hy
  -- Choose a radius ρ that is positive and fits inside both edge distances.
  obtain ⟨ρ, hρpos, hρx, hρy⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r - |x - a| ∧ ρ ≤ r - |y - b| :=
    ⟨min (r - |x - a|) (r - |y - b|), lt_min hxa hya, min_le_left _ _, min_le_right _ _⟩
  -- The radius keeps every nearby point inside the original square.
  have hcontain : ∀ u v, |u - x| < ρ → |v - y| < ρ →
      |u - a| < r ∧ |v - b| < r := by
    intro u v hux hvy
    constructor
    · have h1 := abs_sub_le u x a
      linarith
    · have h2 := abs_sub_le v y b
      linarith
  -- The first partial derivatives fx have derivatives fxx and fxy near the point.
  have hdfx : ∀ u v, |u - x| < ρ → |v - y| < ρ →
      HasDer Set.univ (fun s => fx s v) u (fxx u v) ∧
      HasDer Set.univ (fun t => fx u t) v (fxy u v) := by
    intro u v hu hv
    obtain ⟨hua, hvb⟩ := hcontain u v hu hv
    rcases hd u v hua hvb with ⟨_, _, h3, h4, _, _⟩
    exact ⟨h3, h4⟩
  -- The first partial derivatives fy have derivatives fyx and fyy near the point.
  have hdfy : ∀ u v, |u - x| < ρ → |v - y| < ρ →
      HasDer Set.univ (fun s => fy s v) u (fyx u v) ∧
      HasDer Set.univ (fun t => fy u t) v (fyy u v) := by
    intro u v hu hv
    obtain ⟨hua, hvb⟩ := hcontain u v hu hv
    rcases hd u v hua hvb with ⟨_, _, _, _, h5, h6⟩
    exact ⟨h5, h6⟩
  -- The continuity hypotheses at the point are extracted.
  rcases hc x y hx hy with ⟨hxx, hxy, hyx, hyy⟩
  -- Continuity of fx at the point follows from the theorem on continuity of partials.
  have hctsfx : Cts2 fx x y :=
    tII_6_21e fx fxx fxy x y ρ hρpos hdfx hxx hxy
  -- Continuity of fy at the point follows the same way.
  have hctsfy : Cts2 fy x y :=
    tII_6_21e fy fyx fyy x y ρ hρpos hdfy hyx hyy
  -- All four derivative facts hold near the point, as needed for equality of mixed partials.
  have hdf : ∀ u v, |u - x| < ρ → |v - y| < ρ →
      HasDer Set.univ (fun s => f s v) u (fx u v) ∧
      HasDer Set.univ (fun t => f u t) v (fy u v) ∧
      HasDer Set.univ (fun t => fx u t) v (fxy u v) ∧
      HasDer Set.univ (fun s => fy s v) u (fyx u v) := by
    intro u v hu hv
    obtain ⟨hua, hvb⟩ := hcontain u v hu hv
    rcases hd u v hua hvb with ⟨h1, h2, _, h4, h5, _⟩
    exact ⟨h1, h2, h4, h5⟩
  -- The mixed partials fxy and fyx agree at the point, by the symmetry theorem.
  have heq : fxy x y = fyx x y :=
    tII_6_11 f fx fy fxy fyx x y ρ hρpos hdf hxy hyx
  exact ⟨ρ, hρpos, hcontain, hctsfx, hctsfy, heq⟩
end P_tII_6_25d
alias tII_6_25d := P_tII_6_25d.tII_6_25d

/- II.6.25e: The first two derivatives along a segment -/
namespace P_tII_6_25e
theorem tII_6_25e (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h k s : ℝ) (hs : |s * h| < r) (hs' : |s * k| < r) : HasDer Set.univ (fun t => f (a + t * h) (b + t * k)) s (h * fx (a + s * h) (b + s * k) + k * fy (a + s * h) (b + s * k)) ∧ HasDer Set.univ (fun t => h * fx (a + t * h) (b + t * k) + k * fy (a + t * h) (b + t * k)) s (h ^ 2 * fxx (a + s * h) (b + s * k) + 2 * h * k * fxy (a + s * h) (b + s * k) + k ^ 2 * fyy (a + s * h) (b + s * k)) := by
  -- The point (a + s*h, b + s*k) lies in the rectangle, since its offsets are s*h and s*k.
  have hx : |a + s * h - a| < r := by
    have e : a + s * h - a = s * h := by ring
    rw [e]
    exact hs
  -- Likewise for the second coordinate.
  have hy : |b + s * k - b| < r := by
    have e : b + s * k - b = s * k := by ring
    rw [e]
    exact hs'
  -- A neighbourhood ρ of the point where all the needed derivatives exist and fx, fy are continuous, and fxy = fyx there.
  obtain ⟨ρ, hρ, hnear, hcx, hcy, hsym⟩ :=
    tII_6_25d f fx fy fxx fxy fyx fyy a b r hr hd hc (a + s * h) (b + s * k) hx hy
  -- In that neighbourhood, the first derivatives of f exist.
  have hd0 : ∀ u v, |u - (a + s * h)| < ρ → |v - (b + s * k)| < ρ →
      HasDer Set.univ (fun z => f z v) u (fx u v) ∧
      HasDer Set.univ (fun z => f u z) v (fy u v) := by
    intro u v hu hv
    have huv := hnear u v hu hv
    have hduv := hd u v huv.1 huv.2
    exact ⟨hduv.1, hduv.2.1⟩
  -- In that neighbourhood, the first derivatives of fx exist.
  have hd1 : ∀ u v, |u - (a + s * h)| < ρ → |v - (b + s * k)| < ρ →
      HasDer Set.univ (fun z => fx z v) u (fxx u v) ∧
      HasDer Set.univ (fun z => fx u z) v (fxy u v) := by
    intro u v hu hv
    have huv := hnear u v hu hv
    have hduv := hd u v huv.1 huv.2
    exact ⟨hduv.2.2.1, hduv.2.2.2.1⟩
  -- In that neighbourhood, the first derivatives of fy exist.
  have hd2 : ∀ u v, |u - (a + s * h)| < ρ → |v - (b + s * k)| < ρ →
      HasDer Set.univ (fun z => fy z v) u (fyx u v) ∧
      HasDer Set.univ (fun z => fy u z) v (fyy u v) := by
    intro u v hu hv
    have huv := hnear u v hu hv
    have hduv := hd u v huv.1 huv.2
    exact ⟨hduv.2.2.2.2.1, hduv.2.2.2.2.2⟩
  -- The second partials of fx are continuous at the point.
  obtain ⟨hcxx, hcxy, hcyx, hcyy⟩ := hc (a + s * h) (b + s * k) hx hy
  -- The chain rule gives the derivative of f along the segment.
  have hfirst := tII_6_21a f fx fy (a + s * h) (b + s * k) ρ hρ hd0 hcx hcy a b h k s rfl rfl
  -- The chain rule gives the derivative of fx along the segment.
  have hfx := tII_6_21a fx fxx fxy (a + s * h) (b + s * k) ρ hρ hd1 hcxx hcxy a b h k s rfl rfl
  -- The chain rule gives the derivative of fy along the segment.
  have hfy := tII_6_21a fy fyx fyy (a + s * h) (b + s * k) ρ hρ hd2 hcyx hcyy a b h k s rfl rfl
  -- Convert the derivative of fx along the segment to HasDerivAt.
  have hfx' := (t4_1_0 _ _ _).mp hfx
  -- Convert the derivative of fy along the segment to HasDerivAt.
  have hfy' := (t4_1_0 _ _ _).mp hfy
  -- The combined expression h * fx + k * fy has derivative h * (h fxx + k fxy) + k * (h fyx + k fyy).
  -- The mixed partials fxy and fyx agree at the point, so the value simplifies to the stated formula.
  have key : h * (h * fxx (a + s * h) (b + s * k) + k * fxy (a + s * h) (b + s * k)) +
      k * (h * fyx (a + s * h) (b + s * k) + k * fyy (a + s * h) (b + s * k)) =
      h ^ 2 * fxx (a + s * h) (b + s * k) + 2 * h * k * fxy (a + s * h) (b + s * k) +
      k ^ 2 * fyy (a + s * h) (b + s * k) := by
    rw [← hsym]
    ring
  -- Split the goal into the two claimed derivatives.
  refine ⟨hfirst, ?_⟩
  -- The derivative of h * fx + k * fy along the segment, as a HasDerivAt statement.
  have H : HasDerivAt (fun t => h * fx (a + t * h) (b + t * k) + k * fy (a + t * h) (b + t * k))
      (h * (h * fxx (a + s * h) (b + s * k) + k * fxy (a + s * h) (b + s * k)) +
        k * (h * fyx (a + s * h) (b + s * k) + k * fyy (a + s * h) (b + s * k))) s :=
    (hfx'.const_mul h).add (hfy'.const_mul k)
  -- Rewrite the derivative value into the claimed form.
  rw [key] at H
  -- Convert back to HasDer.
  exact (t4_1_0 _ _ _).mpr H
end P_tII_6_25e
alias tII_6_25e := P_tII_6_25e.tII_6_25e

/- II.6.25a: Taylor's formula of order two in the plane -/
namespace P_tII_6_25a
theorem tII_6_25a (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h k : ℝ) (hh : |h| < r) (hk : |k| < r) : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, f (a + h) (b + k) = f a b + h * fx a b + k * fy a b + (h ^ 2 * fxx (a + ξ * h) (b + ξ * k) + 2 * h * k * fxy (a + ξ * h) (b + ξ * k) + k ^ 2 * fyy (a + ξ * h) (b + ξ * k)) / 2 := by
  -- Bound: if |c| < r and s ∈ [0,1], then |s * c| < r.
  have bnd : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ∀ c : ℝ, |c| < r → |s * c| < r := by
    intro s hs c hc'
    have h1 : |s| ≤ 1 := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    have h2 : |s * c| = |s| * |c| := abs_mul s c
    have h3 : |s| * |c| ≤ 1 * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
    linarith
  -- The interval [0,1] is an interval.
  have hI : IsInterval (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy z hxz hzy
    exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
  -- The auxiliary family F: order 0 is f along the segment, order 1 is the first directional derivative, order 2 is the second.
  let F : ℕ → ℝ → ℝ := fun p t =>
    if p = 0 then f (a + t * h) (b + t * k)
    else if p = 1 then h * fx (a + t * h) (b + t * k) + k * fy (a + t * h) (b + t * k)
    else h ^ 2 * fxx (a + t * h) (b + t * k) + 2 * h * k * fxy (a + t * h) (b + t * k) + k ^ 2 * fyy (a + t * h) (b + t * k)
  -- Each F j has derivative F (j+1) on [0,1].
  have hF : ∀ j ≤ 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDer (Set.Icc (0 : ℝ) 1) (F j) x (F (j + 1) x) := by
    intro j hj x hx
    have hs1 : |x * h| < r := bnd x hx h hh
    have hs2 : |x * k| < r := bnd x hx k hk
    -- The two derivatives on all of ℝ from the earlier theorem.
    have E := tII_6_25e f fx fy fxx fxy fyx fyy a b r hr hd hc h k x hs1 hs2
    -- Restrict the derivative of the first map to [0,1].
    have D0 : HasDer (Set.Icc (0 : ℝ) 1) (fun t => f (a + t * h) (b + t * k)) x
        (h * fx (a + x * h) (b + x * k) + k * fy (a + x * h) (b + x * k)) :=
      (t4_1_0w _ _ _ _).mpr (((t4_1_0 _ _ _).mp E.1).hasDerivWithinAt)
    -- Restrict the derivative of the second map to [0,1].
    have D1 : HasDer (Set.Icc (0 : ℝ) 1) (fun t => h * fx (a + t * h) (b + t * k) + k * fy (a + t * h) (b + t * k)) x
        (h ^ 2 * fxx (a + x * h) (b + x * k) + 2 * h * k * fxy (a + x * h) (b + x * k) + k ^ 2 * fyy (a + x * h) (b + x * k)) :=
      (t4_1_0w _ _ _ _).mpr (((t4_1_0 _ _ _).mp E.2).hasDerivWithinAt)
    -- Case split on j = 0 or j = 1.
    interval_cases j
    · show HasDer (Set.Icc (0 : ℝ) 1) (fun t => f (a + t * h) (b + t * k)) x
        (h * fx (a + x * h) (b + x * k) + k * fy (a + x * h) (b + x * k))
      exact D0
    · show HasDer (Set.Icc (0 : ℝ) 1) (fun t => h * fx (a + t * h) (b + t * k) + k * fy (a + t * h) (b + t * k)) x
        (h ^ 2 * fxx (a + x * h) (b + x * k) + 2 * h * k * fxy (a + x * h) (b + x * k) + k ^ 2 * fyy (a + x * h) (b + x * k))
      exact D1
  -- Taylor's formula with n = 1 on [0,1] from the earlier theorem gives a point ξ in (0,1).
  have ha : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  obtain ⟨ξ, hξ, heq⟩ := t4_7_4 1 (Set.Icc (0 : ℝ) 1) hI F hF 0 1 ha hx1 hne
  -- Simplify the interval endpoints min 0 1 and max 0 1.
  rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hξ
  refine ⟨ξ, hξ, ?_⟩
  -- Expand the sum and the factorials, then match with the goal.
  norm_num [F, Finset.sum_range_succ, Nat.factorial] at heq
  linear_combination heq
end P_tII_6_25a
alias tII_6_25a := P_tII_6_25a.tII_6_25a

/- II.6.25b: A quadratic form with small coefficients -/
namespace P_tII_6_25b
theorem tII_6_25b (h k e₁ e₂ e₃ ε : ℝ) (h₁ : |e₁| ≤ ε) (h₂ : |e₂| ≤ ε) (h₃ : |e₃| ≤ ε) : |h ^ 2 * e₁ + 2 * h * k * e₂ + k ^ 2 * e₃| ≤ 2 * ε * (h ^ 2 + k ^ 2) := by
  -- The coefficient bound implies that ε is nonnegative.
  have hε : 0 ≤ ε := le_trans (abs_nonneg e₁) h₁
  -- The mixed quadratic coefficient is bounded by the sum of the squares.
  have hmid : |2 * h * k| ≤ h ^ 2 + k ^ 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (h + k), sq_nonneg (h - k)]
    · nlinarith [sq_nonneg (h + k), sq_nonneg (h - k)]
  -- The first term is bounded by h² times ε.
  have hA : |h ^ 2 * e₁| ≤ ε * h ^ 2 := by
    have e1 : |h ^ 2 * e₁| = h ^ 2 * |e₁| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    have e2 : h ^ 2 * |e₁| ≤ h ^ 2 * ε :=
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg h)
    have e3 : h ^ 2 * ε = ε * h ^ 2 := by ring
    linarith
  -- The mixed term is bounded by (h² + k²) times ε.
  have hB : |2 * h * k * e₂| ≤ ε * (h ^ 2 + k ^ 2) := by
    have e1 : |2 * h * k * e₂| = |2 * h * k| * |e₂| := by
      rw [abs_mul]
    have hnn : 0 ≤ h ^ 2 + k ^ 2 := by positivity
    have e2 : |2 * h * k| * |e₂| ≤ (h ^ 2 + k ^ 2) * ε :=
      mul_le_mul hmid h₂ (abs_nonneg e₂) hnn
    have e3 : (h ^ 2 + k ^ 2) * ε = ε * (h ^ 2 + k ^ 2) := by ring
    linarith
  -- The last term is bounded by k² times ε.
  have hC : |k ^ 2 * e₃| ≤ ε * k ^ 2 := by
    have e1 : |k ^ 2 * e₃| = k ^ 2 * |e₃| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
    have e2 : k ^ 2 * |e₃| ≤ k ^ 2 * ε :=
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg k)
    have e3 : k ^ 2 * ε = ε * k ^ 2 := by ring
    linarith
  -- The triangle inequality splits the absolute value of the sum of three terms.
  have htri :
      |h ^ 2 * e₁ + 2 * h * k * e₂ + k ^ 2 * e₃| ≤
        |h ^ 2 * e₁| + |2 * h * k * e₂| + |k ^ 2 * e₃| := by
    have t1 := abs_add_le (h ^ 2 * e₁ + 2 * h * k * e₂) (k ^ 2 * e₃)
    have t2 := abs_add_le (h ^ 2 * e₁) (2 * h * k * e₂)
    linarith
  -- The three upper bounds add up to the claimed right-hand side.
  have hsum : ε * h ^ 2 + ε * (h ^ 2 + k ^ 2) + ε * k ^ 2 = 2 * ε * (h ^ 2 + k ^ 2) := by
    ring
  -- Combine the triangle inequality with the three term bounds.
  linarith [htri, hA, hB, hC, hsum]
end P_tII_6_25b
alias tII_6_25b := P_tII_6_25b.tII_6_25b

/- II.6.25c: The increment at a critical point -/
namespace P_tII_6_25c
theorem tII_6_25c (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h k, |h| < δ → |k| < δ → |f (a + h) (b + k) - f a b - (h ^ 2 * fxx a b + 2 * h * k * fxy a b + k ^ 2 * fyy a b) / 2| ≤ ε * (h ^ 2 + k ^ 2) := by
  -- The base point lies in the square where the continuity assumptions apply.
  have ha : |a - a| < r := by simpa using hr
  have hb : |b - b| < r := by simpa using hr
  -- Extract continuity at the base point for the three second derivatives.
  rcases hc a b ha hb with ⟨hxxC, hxyC, _, hyyC⟩
  -- Choose radii for the three continuity estimates.
  rcases hxxC ε hε with ⟨dxx, hdxx, hxx⟩
  rcases hxyC ε hε with ⟨dxy, hdxy, hxy⟩
  rcases hyyC ε hε with ⟨dyy, hdyy, hyy⟩
  -- Take a radius small enough for all continuity estimates and the Taylor formula.
  let δ : ℝ := min r (min dxx (min dxy dyy))
  refine ⟨δ, ?_, ?_⟩
  · dsimp [δ]
    positivity
  · intro h k hh hk
    -- The chosen radius is bounded by each required radius.
    have hδr : δ ≤ r := by
      dsimp [δ]
      exact min_le_left _ _
    have hδxx : δ ≤ dxx := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδxy : δ ≤ dxy := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδyy : δ ≤ dyy := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    -- The increments are within the neighborhood required by the Taylor formula.
    have hhR : |h| < r := lt_of_lt_of_le hh hδr
    have hkR : |k| < r := lt_of_lt_of_le hk hδr
    -- Apply the two-variable Taylor formula with its intermediate point.
    obtain ⟨ξ, hξ, hTaylor⟩ :=
      tII_6_25a f fx fy fxx fxy fyx fyy a b r hr hd hc h k hhR hkR
    -- The intermediate parameter has absolute value at most one.
    have hξabs : |ξ| ≤ 1 := by
      rw [abs_of_pos hξ.1]
      exact le_of_lt hξ.2
    -- Multiplication by the intermediate parameter does not increase either increment.
    have hξh : |ξ * h| ≤ |h| := by
      rw [abs_mul]
      nlinarith [mul_nonneg (show 0 ≤ 1 - |ξ| by linarith) (abs_nonneg h)]
    have hξk : |ξ * k| ≤ |k| := by
      rw [abs_mul]
      nlinarith [mul_nonneg (show 0 ≤ 1 - |ξ| by linarith) (abs_nonneg k)]
    -- The intermediate point is close enough for each continuity estimate.
    have hxx₁ : |(a + ξ * h) - a| < dxx := by
      calc
        |(a + ξ * h) - a| = |ξ * h| := by congr 1 <;> ring
        _ ≤ |h| := hξh
        _ < δ := hh
        _ ≤ dxx := hδxx
    have hxx₂ : |(b + ξ * k) - b| < dxx := by
      calc
        |(b + ξ * k) - b| = |ξ * k| := by congr 1 <;> ring
        _ ≤ |k| := hξk
        _ < δ := hk
        _ ≤ dxx := hδxx
    have hxy₁ : |(a + ξ * h) - a| < dxy := by
      calc
        |(a + ξ * h) - a| = |ξ * h| := by congr 1 <;> ring
        _ ≤ |h| := hξh
        _ < δ := hh
        _ ≤ dxy := hδxy
    have hxy₂ : |(b + ξ * k) - b| < dxy := by
      calc
        |(b + ξ * k) - b| = |ξ * k| := by congr 1 <;> ring
        _ ≤ |k| := hξk
        _ < δ := hk
        _ ≤ dxy := hδxy
    have hyy₁ : |(a + ξ * h) - a| < dyy := by
      calc
        |(a + ξ * h) - a| = |ξ * h| := by congr 1 <;> ring
        _ ≤ |h| := hξh
        _ < δ := hh
        _ ≤ dyy := hδyy
    have hyy₂ : |(b + ξ * k) - b| < dyy := by
      calc
        |(b + ξ * k) - b| = |ξ * k| := by congr 1 <;> ring
        _ ≤ |k| := hξk
        _ < δ := hk
        _ ≤ dyy := hδyy
    -- Name the three coefficient differences in the Taylor remainder.
    let e₁ : ℝ := fxx (a + ξ * h) (b + ξ * k) - fxx a b
    let e₂ : ℝ := fxy (a + ξ * h) (b + ξ * k) - fxy a b
    let e₃ : ℝ := fyy (a + ξ * h) (b + ξ * k) - fyy a b
    -- Continuity bounds the absolute value of each coefficient difference.
    have he₁ : |e₁| ≤ ε := by
      dsimp [e₁]
      exact le_of_lt (hxx (a + ξ * h) (b + ξ * k) hxx₁ hxx₂)
    have he₂ : |e₂| ≤ ε := by
      dsimp [e₂]
      exact le_of_lt (hxy (a + ξ * h) (b + ξ * k) hxy₁ hxy₂)
    have he₃ : |e₃| ≤ ε := by
      dsimp [e₃]
      exact le_of_lt (hyy (a + ξ * h) (b + ξ * k) hyy₁ hyy₂)
    -- At the critical point, the Taylor remainder is precisely this quadratic form.
    have hidentity :
        f (a + h) (b + k) - f a b -
            (h ^ 2 * fxx a b + 2 * h * k * fxy a b + k ^ 2 * fyy a b) / 2 =
          (h ^ 2 * e₁ + 2 * h * k * e₂ + k ^ 2 * e₃) / 2 := by
      rw [hTaylor, h₁, h₂]
      dsimp [e₁, e₂, e₃]
      ring
    -- Bound the quadratic form using the supplied estimate.
    have hform := tII_6_25b h k e₁ e₂ e₃ ε he₁ he₂ he₃
    -- Divide that estimate by two to obtain the desired remainder bound.
    calc
      |f (a + h) (b + k) - f a b -
          (h ^ 2 * fxx a b + 2 * h * k * fxy a b + k ^ 2 * fyy a b) / 2| =
          |h ^ 2 * e₁ + 2 * h * k * e₂ + k ^ 2 * e₃| / 2 := by
            rw [hidentity, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ε * (h ^ 2 + k ^ 2) := by
        nlinarith
end P_tII_6_25c
alias tII_6_25c := P_tII_6_25c.tII_6_25c

/- II.6.25f: Second derivative test, minimum -/
namespace P_tII_6_25f
theorem tII_6_25f (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) : 0 < fxx a b → 0 < fxx a b * fyy a b - fxy a b ^ 2 → ∃ δ > 0, ∀ x y, |x - a| < δ → |y - b| < δ → (x ≠ a ∨ y ≠ b) → f a b < f x y := by
  intro hA hdet
  let A : ℝ := fxx a b
  let B : ℝ := fxy a b
  let C : ℝ := fyy a b
  -- The Hessian quadratic form is positive away from the origin.
  have hposquad : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < A * u ^ 2 + 2 * B * u * v + C * v ^ 2 :=
    (tII_6_24a A B C).1.2 ⟨hA, hdet⟩
  -- A uniform positive lower bound holds for the quadratic form.
  obtain ⟨m, hmpos, hm⟩ :=
    (tII_6_24b A B C).mp hposquad
  -- The Taylor remainder is bounded using epsilon equal to one quarter of that bound.
  have hε : 0 < m / 4 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ :=
    tII_6_25c f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂ (m / 4) hε
  refine ⟨δ, hδpos, ?_⟩
  intro x y hxδ hyδ hne
  let h : ℝ := x - a
  let k : ℝ := y - b
  -- These increments recover the original coordinates.
  have hx : a + h = x := by
    dsimp [h]
    ring
  have hy : b + k = y := by
    dsimp [k]
    ring
  -- Both increments lie within the Taylor estimate's radius.
  have hh : |h| < δ := by
    simpa [h] using hxδ
  have hk : |k| < δ := by
    simpa [k] using hyδ
  -- The squared distance from the origin is strictly positive.
  have hsum : 0 < h ^ 2 + k ^ 2 := by
    rcases hne with hne | hne
    · have hhne : h ≠ 0 := by
        dsimp [h]
        exact sub_ne_zero.mpr hne
      have hhsq : 0 < h ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · have hkne : k ≠ 0 := by
        dsimp [k]
        exact sub_ne_zero.mpr hne
      have hksq : 0 < k ^ 2 := by positivity
      nlinarith [sq_nonneg h]
  -- The Hessian quadratic form dominates m times the squared distance.
  have hquad :
      m * (h ^ 2 + k ^ 2) ≤
        A * h ^ 2 + 2 * B * h * k + C * k ^ 2 := by
    exact hm h k
  -- The Taylor estimate applies at these increments.
  have hrem := hδ h k hh hk
  -- Rewrite its estimate in terms of x and y.
  have hrem' :
      |f x y - f a b -
          (h ^ 2 * A + 2 * h * k * B + k ^ 2 * C) / 2| ≤
        m / 4 * (h ^ 2 + k ^ 2) := by
    simpa [h, k, hx, hy, A, B, C] using hrem
  -- In particular, the Taylor remainder is bounded below.
  have hremlo :
      -(m / 4 * (h ^ 2 + k ^ 2)) ≤
        f x y - f a b -
          (h ^ 2 * A + 2 * h * k * B + k ^ 2 * C) / 2 := by
    exact (abs_le.mp hrem').1
  -- The quadratic term and remainder together imply a strict increase.
  have hprod : 0 < m * (h ^ 2 + k ^ 2) := mul_pos hmpos hsum
  nlinarith
end P_tII_6_25f
alias tII_6_25f := P_tII_6_25f.tII_6_25f

/- II.6.25g: Second derivative test, maximum -/
namespace P_tII_6_25g
theorem tII_6_25g (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) : fxx a b < 0 → 0 < fxx a b * fyy a b - fxy a b ^ 2 → ∃ δ > 0, ∀ x y, |x - a| < δ → |y - b| < δ → (x ≠ a ∨ y ≠ b) → f x y < f a b := by
  intro hxx hdet0
  -- The negated Hessian coefficients have the same positive determinant.
  have e : (-fxx a b) * (-fyy a b) - (-fxy a b) ^ 2 = fxx a b * fyy a b - fxy a b ^ 2 := by
    ring
  have hdet : 0 < (-fxx a b) * (-fyy a b) - (-fxy a b) ^ 2 := by
    rw [e]
    exact hdet0
  -- The negated quadratic form is positive away from zero (criterion 6.24a).
  have hpos : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < (-fxx a b) * x ^ 2 + 2 * (-fxy a b) * x * y + (-fyy a b) * y ^ 2 := by
    exact (tII_6_24a (-fxx a b) (-fxy a b) (-fyy a b)).1.mpr
      ⟨by linarith, hdet⟩
  -- Positive definiteness gives a uniform lower bound m * (x^2 + y^2) (criterion 6.24b).
  obtain ⟨m, hmpos, hmform⟩ :=
    (tII_6_24b (-fxx a b) (-fxy a b) (-fyy a b)).mp hpos
  -- The Taylor remainder estimate holds with tolerance m / 4.
  have he : 0 < m / 4 := by linarith
  obtain ⟨δ, hδ, hrem⟩ :=
    tII_6_25c f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂ (m / 4) he
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy hxy
  -- The squared increments have positive sum, since (x, y) ≠ (a, b).
  have hs : 0 < (x - a) ^ 2 + (y - b) ^ 2 := by
    rcases hxy with h | h
    · have hne : x - a ≠ 0 := sub_ne_zero.mpr h
      have hp : 0 < (x - a) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
      nlinarith [sq_nonneg (y - b)]
    · have hne : y - b ≠ 0 := sub_ne_zero.mpr h
      have hp : 0 < (y - b) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
      nlinarith [sq_nonneg (x - a)]
  -- The uniform quadratic bound applies to the increments x - a and y - b.
  have hnz : x - a ≠ 0 ∨ y - b ≠ 0 := by
    rcases hxy with h | h
    · left
      exact sub_ne_zero.mpr h
    · right
      exact sub_ne_zero.mpr h
  have hq := hmform (x - a) (y - b)
  -- The lower bound is strictly positive.
  have hms : 0 < m * ((x - a) ^ 2 + (y - b) ^ 2) := mul_pos hmpos hs
  -- Apply the second-order Taylor estimate at the increments.
  have ht := hrem (x - a) (y - b) hx hy
  have hax : a + (x - a) = x := by ring
  have hby : b + (y - b) = y := by ring
  rw [hax, hby] at ht
  -- Upper half of the Taylor estimate.
  have hlo := (abs_le.mp ht).2
  -- Combine: f x y - f a b ≤ Q/2 + (m/4) S and Q ≤ -m S, so the difference is negative.
  nlinarith [hlo, hq, hms]
end P_tII_6_25g
alias tII_6_25g := P_tII_6_25g.tII_6_25g

/- II.6.25h: A sign of the second derivative along a line -/
namespace P_tII_6_25h
theorem tII_6_25h (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) (u v c : ℝ) (hc' : 0 < c) : (c ≤ u ^ 2 * fxx a b + 2 * u * v * fxy a b + v ^ 2 * fyy a b → ∀ δ > 0, ∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f a b < f x y) ∧ (u ^ 2 * fxx a b + 2 * u * v * fxy a b + v ^ 2 * fyy a b ≤ -c → ∀ δ > 0, ∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f x y < f a b) := by
  -- Fix the error tolerance E = c / (4 * (u^2+v^2+1)), which is positive.
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = c / (4 * (u ^ 2 + v ^ 2 + 1)) := ⟨_, rfl⟩
  have hden : (4 * (u ^ 2 + v ^ 2 + 1)) ≠ 0 := by positivity
  have hE : 0 < E := by
    rw [hEdef]
    exact div_pos hc' (by positivity)
  -- E times (u^2+v^2+1) equals c/4.
  have hE1 : E * (u ^ 2 + v ^ 2 + 1) = c / 4 := by
    rw [hEdef, div_mul_eq_mul_div, div_eq_div_iff hden (by norm_num)]
    ring
  -- Hence E times (u^2+v^2) is at most c/4, since E > 0.
  have hE2 : E * (u ^ 2 + v ^ 2) ≤ c / 4 := by
    have h3 : E * (u ^ 2 + v ^ 2 + 1) = E * (u ^ 2 + v ^ 2) + E := by ring
    linarith
  -- The second-order estimate gives a radius δ₁ for this tolerance E.
  obtain ⟨δ₁, hδ₁, happrox⟩ :=
    tII_6_25c f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂ E hE
  -- On the line (a + t u, b + t v), the difference from f a b is t² Q / 2 up to c/4 · t².
  have line : ∀ t : ℝ, |t * u| < δ₁ → |t * v| < δ₁ →
      |f (a + t * u) (b + t * v) - f a b
        - t ^ 2 * (u ^ 2 * fxx a b + 2 * u * v * fxy a b + v ^ 2 * fyy a b) / 2|
        ≤ c / 4 * t ^ 2 := by
    intro t h1 h2
    have hb := happrox (t * u) (t * v) h1 h2
    -- The quadratic form at (t u, t v) equals t² times the form at (u, v).
    have hform : (t * u) ^ 2 * fxx a b + 2 * (t * u) * (t * v) * fxy a b
        + (t * v) ^ 2 * fyy a b
        = t ^ 2 * (u ^ 2 * fxx a b + 2 * u * v * fxy a b + v ^ 2 * fyy a b) := by
      ring
    rw [hform] at hb
    -- The error bound E · t² (u² + v²) is at most c/4 · t².
    have hbd : E * ((t * u) ^ 2 + (t * v) ^ 2) ≤ c / 4 * t ^ 2 := by
      have h4 : E * ((t * u) ^ 2 + (t * v) ^ 2) = (E * (u ^ 2 + v ^ 2)) * t ^ 2 := by
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right hE2 (sq_nonneg t)
    exact le_trans hb hbd
  -- For any δ > 0 there is a small line parameter t inside both neighbourhoods.
  have pick : ∀ δ > 0, ∃ t : ℝ, 0 < t ∧ |t * u| < δ ∧ |t * v| < δ ∧
      |t * u| < δ₁ ∧ |t * v| < δ₁ := by
    intro δ hδ
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min δ δ₁ / (2 * (|u| + |v| + 1)) := ⟨_, rfl⟩
    have hm : 0 < min δ δ₁ := lt_min hδ hδ₁
    have hM : (2 * (|u| + |v| + 1)) ≠ 0 := by positivity
    have htpos : 0 < t := by
      rw [ht]
      exact div_pos hm (by positivity)
    have htM : t * (2 * (|u| + |v| + 1)) = min δ δ₁ := by
      rw [ht]
      field_simp
    have hu' : |u| < 2 * (|u| + |v| + 1) := by
      linarith [abs_nonneg u, abs_nonneg v]
    have hv' : |v| < 2 * (|u| + |v| + 1) := by
      linarith [abs_nonneg u, abs_nonneg v]
    have hu2 : t * |u| < min δ δ₁ := by
      rw [← htM]
      exact mul_lt_mul_of_pos_left hu' htpos
    have hv2 : t * |v| < min δ δ₁ := by
      rw [← htM]
      exact mul_lt_mul_of_pos_left hv' htpos
    refine ⟨t, htpos, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos htpos]
      exact lt_of_lt_of_le hu2 (min_le_left _ _)
    · rw [abs_mul, abs_of_pos htpos]
      exact lt_of_lt_of_le hv2 (min_le_left _ _)
    · rw [abs_mul, abs_of_pos htpos]
      exact lt_of_lt_of_le hu2 (min_le_right _ _)
    · rw [abs_mul, abs_of_pos htpos]
      exact lt_of_lt_of_le hv2 (min_le_right _ _)
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · -- If the form is at least c, the function exceeds f a b nearby.
    intro δ hδ
    obtain ⟨t, htpos, h1, h2, h3, h4⟩ := pick δ hδ
    have hl := line t h3 h4
    have hct : 0 < c * t ^ 2 := mul_pos hc' (pow_pos htpos 2)
    have hqt := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
    have hlo := (abs_le.mp hl).1
    refine ⟨a + t * u, b + t * v, ?_, ?_, ?_⟩
    · rw [show a + t * u - a = t * u by ring]
      exact h1
    · rw [show b + t * v - b = t * v by ring]
      exact h2
    · linarith
  · -- If the form is at most -c, the function is below f a b nearby.
    intro δ hδ
    obtain ⟨t, htpos, h1, h2, h3, h4⟩ := pick δ hδ
    have hl := line t h3 h4
    have hct : 0 < c * t ^ 2 := mul_pos hc' (pow_pos htpos 2)
    have hqt := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
    have hhi := (abs_le.mp hl).2
    refine ⟨a + t * u, b + t * v, ?_, ?_, ?_⟩
    · rw [show a + t * u - a = t * u by ring]
      exact h1
    · rw [show b + t * v - b = t * v by ring]
      exact h2
    · linarith
end P_tII_6_25h
alias tII_6_25h := P_tII_6_25h.tII_6_25h

/- II.6.25i: Second derivative test, saddle -/
namespace P_tII_6_25i
theorem tII_6_25i (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) : fxx a b * fyy a b - fxy a b ^ 2 < 0 → ∀ δ > 0, (∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f a b < f x y) ∧ ∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f x y < f a b := by
  -- Assume the Hessian determinant is negative (saddle case).
  intro hD
  -- Obtain directions u and v where the quadratic form is negative and positive.
  obtain ⟨u₁, u₂, v₁, v₂, hform⟩ := tII_6_24d (fxx a b) (fxy a b) (fyy a b) hD
  -- The form is negative along the direction u (evaluate at t = 1).
  have hneg : fxx a b * u₁ ^ 2 + 2 * fxy a b * u₁ * u₂ + fyy a b * u₂ ^ 2 < 0 := by
    have h := (hform 1 one_ne_zero).1
    have e : fxx a b * (1 * u₁) ^ 2 + 2 * fxy a b * (1 * u₁) * (1 * u₂) + fyy a b * (1 * u₂) ^ 2
        = fxx a b * u₁ ^ 2 + 2 * fxy a b * u₁ * u₂ + fyy a b * u₂ ^ 2 := by ring
    linarith [h, e]
  -- The form is positive along the direction v (evaluate at t = 1).
  have hpos : 0 < fxx a b * v₁ ^ 2 + 2 * fxy a b * v₁ * v₂ + fyy a b * v₂ ^ 2 := by
    have h := (hform 1 one_ne_zero).2
    have e : fxx a b * (1 * v₁) ^ 2 + 2 * fxy a b * (1 * v₁) * (1 * v₂) + fyy a b * (1 * v₂) ^ 2
        = fxx a b * v₁ ^ 2 + 2 * fxy a b * v₁ * v₂ + fyy a b * v₂ ^ 2 := by ring
    linarith [h, e]
  -- Positive value along v gives points with f above f(a,b) arbitrarily close to (a,b).
  have hpositive := (tII_6_25h f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂
      v₁ v₂ (fxx a b * v₁ ^ 2 + 2 * fxy a b * v₁ * v₂ + fyy a b * v₂ ^ 2) hpos).1
      (le_of_eq (by ring))
  -- Negative value along u gives points with f below f(a,b) arbitrarily close to (a,b).
  have hnegative := (tII_6_25h f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂
      u₁ u₂ (-(fxx a b * u₁ ^ 2 + 2 * fxy a b * u₁ * u₂ + fyy a b * u₂ ^ 2))
      (by linarith)).2
      (le_of_eq (by ring))
  -- Combine both parts for any radius δ > 0.
  intro δ hδ
  exact ⟨hpositive δ hδ, hnegative δ hδ⟩
end P_tII_6_25i
alias tII_6_25i := P_tII_6_25i.tII_6_25i

/- II.6.25: Second derivative test in two variables -/
namespace P_tII_6_25
theorem tII_6_25 (f fx fy fxx fxy fyx fyy : ℝ → ℝ → ℝ) (a b r : ℝ) (hr : 0 < r) (hd : ∀ x y, |x - a| < r → |y - b| < r → HasDer Set.univ (fun s => f s y) x (fx x y) ∧ HasDer Set.univ (fun t => f x t) y (fy x y) ∧ HasDer Set.univ (fun s => fx s y) x (fxx x y) ∧ HasDer Set.univ (fun t => fx x t) y (fxy x y) ∧ HasDer Set.univ (fun s => fy s y) x (fyx x y) ∧ HasDer Set.univ (fun t => fy x t) y (fyy x y)) (hc : ∀ x y, |x - a| < r → |y - b| < r → Cts2 fxx x y ∧ Cts2 fxy x y ∧ Cts2 fyx x y ∧ Cts2 fyy x y) (h₁ : fx a b = 0) (h₂ : fy a b = 0) : (0 < fxx a b → 0 < fxx a b * fyy a b - fxy a b ^ 2 → ∃ δ > 0, ∀ x y, |x - a| < δ → |y - b| < δ → (x ≠ a ∨ y ≠ b) → f a b < f x y) ∧ (fxx a b < 0 → 0 < fxx a b * fyy a b - fxy a b ^ 2 → ∃ δ > 0, ∀ x y, |x - a| < δ → |y - b| < δ → (x ≠ a ∨ y ≠ b) → f x y < f a b) ∧ (fxx a b * fyy a b - fxy a b ^ 2 < 0 → ∀ δ > 0, (∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f a b < f x y) ∧ ∃ x y, |x - a| < δ ∧ |y - b| < δ ∧ f x y < f a b) := by
  constructor
  · exact tII_6_25f f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂
  constructor
  · exact tII_6_25g f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂
  · exact tII_6_25i f fx fy fxx fxy fyx fyy a b r hr hd hc h₁ h₂
end P_tII_6_25
alias tII_6_25 := P_tII_6_25.tII_6_25

