import AnalysisProofs.III.Definitions
import AnalysisProofs.I.Sequences
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.InverseFunctions
import AnalysisProofs.I.Integral
import AnalysisProofs.II.FunctionSeries
import AnalysisProofs.II.Differentiation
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

/-! # Double and triple integrals -/

open Course
set_option linter.all false

/- III.0.0a: Continuity on a rectangle in Mathlib's sense -/
namespace P_tIII_0_0a
theorem tIII_0_0a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : CtsRect a b c d f ↔ ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
  constructor
  · intro h
    unfold CtsRect at h
    -- Use the metric characterisation of continuity on the product set.
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    -- The two coordinates of p lie in their intervals.
    have hx : p.1 ∈ Set.Icc a b := (Set.mem_prod.mp hp).1
    have hy : p.2 ∈ Set.Icc c d := (Set.mem_prod.mp hp).2
    -- Rectangle continuity at the point p gives a coordinatewise radius δ.
    obtain ⟨δ, hδ, hrect⟩ := h p.1 hx p.2 hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hq hdist
    -- The other point also lies in the rectangle.
    have hq1 : q.1 ∈ Set.Icc a b := (Set.mem_prod.mp hq).1
    have hq2 : q.2 ∈ Set.Icc c d := (Set.mem_prod.mp hq).2
    -- The product distance being small bounds the maximum of the coordinate distances.
    have hd : max |q.1 - p.1| |q.2 - p.2| < δ := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hdist
    -- Each coordinate distance is below δ.
    have h1 : |q.1 - p.1| < δ := lt_of_le_of_lt (le_max_left _ _) hd
    have h2 : |q.2 - p.2| < δ := lt_of_le_of_lt (le_max_right _ _) hd
    -- Rectangle continuity then bounds the change in f.
    have hout := hrect q.1 hq1 q.2 hq2 h1 h2
    simpa only [Real.dist_eq] using hout
  · intro h
    unfold CtsRect
    -- Use the metric characterisation of continuity on the product set.
    rw [Metric.continuousOn_iff] at h
    intro x hx y hy ε hε
    -- The base point (x, y) lies in the product set.
    have hp : (x, y) ∈ Set.Icc a b ×ˢ Set.Icc c d := Set.mem_prod.mpr ⟨hx, hy⟩
    -- Continuity on the product set gives a radius δ for the product metric.
    obtain ⟨δ, hδ, hcont⟩ := h (x, y) hp ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv hux hvy
    -- The point (u, v) lies in the product set.
    have hq : (u, v) ∈ Set.Icc a b ×ˢ Set.Icc c d := Set.mem_prod.mpr ⟨hu, hv⟩
    -- Two small coordinate distances give a small product distance.
    have hdist : dist (u, v) (x, y) < δ := by
      rw [Prod.dist_eq]
      show max (dist u x) (dist v y) < δ
      rw [Real.dist_eq, Real.dist_eq]
      exact max_lt hux hvy
    -- Apply continuity on the product set to get the bound on f.
    have hout := hcont (u, v) hq hdist
    have h3 : dist (f u v) (f x y) < ε := hout
    rw [Real.dist_eq] at h3
    exact h3
end P_tIII_0_0a
alias tIII_0_0a := P_tIII_0_0a.tIII_0_0a

/- III.0.0b: Continuity on a box in Mathlib's sense -/
namespace P_tIII_0_0b
theorem tIII_0_0b (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f ↔ ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
  constructor
  · -- Forward: a box-continuous f is continuous on the product set, checked point by point.
    intro h
    rw [Metric.continuousOn_iff]
    rintro ⟨x, y, z⟩ hp ε hε
    -- Split the membership of the base point into its three coordinate memberships.
    simp only [Set.mem_prod] at hp
    obtain ⟨hx, hy, hz⟩ := hp
    -- Use the box continuity at (x, y, z) to get a radius δ.
    obtain ⟨δ, hδ, hbox⟩ := h x hx y hy z hz ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨u, v, w⟩ hq hd
    -- Split the membership of the nearby point.
    simp only [Set.mem_prod] at hq
    obtain ⟨hu, hv, hw⟩ := hq
    -- The product distance below δ gives each coordinate distance below δ.
    have hcoords : |u - x| < δ ∧ |v - y| < δ ∧ |w - z| < δ := by
      simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hd
    obtain ⟨hux, hvy, hwz⟩ := hcoords
    -- Box continuity then bounds the difference of the function values.
    have hout : |f u v w - f x y z| < ε := hbox u hu v hv w hw hux hvy hwz
    show dist (f u v w) (f x y z) < ε
    rw [Real.dist_eq]
    exact hout
  · -- Backward: continuity on the product set gives box continuity at each point.
    intro h
    intro x hx y hy z hz ε hε
    -- The base point lies in the product set.
    have hxbox : ((x, (y, z)) : ℝ × ℝ × ℝ) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃ := by
      simp only [Set.mem_prod]
      exact ⟨hx, hy, hz⟩
    -- Use the metric form of continuity at the base point.
    obtain ⟨δ, hδ, hcont⟩ := (Metric.continuousOn_iff.mp h) (x, (y, z)) hxbox ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv w hw hux hvy hwz
    -- The nearby point lies in the product set.
    have huvwbox : ((u, (v, w)) : ℝ × ℝ × ℝ) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃ := by
      simp only [Set.mem_prod]
      exact ⟨hu, hv, hw⟩
    -- The three coordinate bounds give the product distance below δ.
    have hdist : dist (u, (v, w)) (x, (y, z)) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨hux, hvy, hwz⟩
    -- Continuity at the base point bounds the distance of the values.
    have hout : dist (f u v w) (f x y z) < ε := hcont (u, (v, w)) huvwbox hdist
    rw [Real.dist_eq] at hout
    exact hout
end P_tIII_0_0b
alias tIII_0_0b := P_tIII_0_0b.tIII_0_0b

/- III.0.0c: Continuity at a point in Mathlib's sense -/
namespace P_tIII_0_0c
theorem tIII_0_0c : (∀ (g : ℝ → ℝ → ℝ) (a b : ℝ), Cts2 g a b ↔ ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (a, b)) ∧ ∀ (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ), Cts3 g a b c ↔ ContinuousAt (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (a, b, c) := by
  constructor
  · intro g a b
    constructor
    · intro hg
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hg ε hε
      refine ⟨δ, hδ, ?_⟩
      intro p hp
      -- The product distance bounds both coordinate distances.
      have hcoords : max |p.1 - a| |p.2 - b| < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hp
      -- The first coordinate is within the chosen radius.
      have hfirst : |p.1 - a| < δ := (max_lt_iff.mp hcoords).1
      -- The second coordinate is within the chosen radius.
      have hsecond : |p.2 - b| < δ := (max_lt_iff.mp hcoords).2
      -- Apply the assumed epsilon-delta condition.
      have hout := hbound p.1 p.2 hfirst hsecond
      simpa [Real.dist_eq] using hout
    · intro hg
      rw [Metric.continuousAt_iff] at hg
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hg ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x y hx hy
      -- The coordinate bounds imply a product-distance bound.
      have hcoords : max |x - a| |y - b| < δ :=
        max_lt_iff.mpr ⟨hx, hy⟩
      -- Convert the coordinate bound into a bound on the product distance.
      have hp : dist (x, y) (a, b) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hcoords
      -- The product-distance hypothesis is implicit in the point.
      have hout := hbound hp
      simpa [Real.dist_eq] using hout
  · intro g a b c
    constructor
    · intro hg
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hg ε hε
      refine ⟨δ, hδ, ?_⟩
      intro p hp
      -- The product distance bounds the first coordinate and the nested pair.
      have hcoords :
          max |p.1 - a| (max |p.2.1 - b| |p.2.2 - c|) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hp
      -- The first coordinate is within the chosen radius.
      have hfirst : |p.1 - a| < δ := (max_lt_iff.mp hcoords).1
      -- The nested pair is within the chosen radius.
      have hrest :
          max |p.2.1 - b| |p.2.2 - c| < δ := (max_lt_iff.mp hcoords).2
      -- Both coordinates of the nested pair are within the radius.
      have hpair := max_lt_iff.mp hrest
      have hsecond : |p.2.1 - b| < δ := hpair.1
      have hthird : |p.2.2 - c| < δ := hpair.2
      -- Apply the assumed epsilon-delta condition.
      have hout := hbound p.1 p.2.1 p.2.2 hfirst hsecond hthird
      simpa [Real.dist_eq] using hout
    · intro hg
      rw [Metric.continuousAt_iff] at hg
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hg ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x y z hx hy hz
      -- The last two coordinate bounds give a bound for their nested pair.
      have hrest : max |y - b| |z - c| < δ :=
        max_lt_iff.mpr ⟨hy, hz⟩
      -- All coordinate bounds give a bound for the product distance.
      have hcoords : max |x - a| (max |y - b| |z - c|) < δ :=
        max_lt_iff.mpr ⟨hx, hrest⟩
      -- Convert the coordinate bound into a bound on the product distance.
      have hp : dist (x, y, z) (a, b, c) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hcoords
      -- The product-distance hypothesis is implicit in the point.
      have hout := hbound hp
      simpa [Real.dist_eq] using hout
end P_tIII_0_0c
alias tIII_0_0c := P_tIII_0_0c.tIII_0_0c

/- III.0.0d: Continuity on a set of numbers in Mathlib's sense -/
namespace P_tIII_0_0d
theorem tIII_0_0d (X : Set ℝ) (f : ℝ → ℝ) : ContOn X f ↔ ContinuousOn f X := by
  simpa [ContOn, ContAt, Real.dist_eq] using
    (Metric.continuousOn_iff (f := f) (s := X)).symm
end P_tIII_0_0d
alias tIII_0_0d := P_tIII_0_0d.tIII_0_0d

/- III.0.1a: A common subsequence for two bounded sequences -/
namespace P_tIII_0_1a
theorem tIII_0_1a (a b c d : ℝ) (x y : ℕ → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (hy : ∀ k, y k ∈ Set.Icc c d) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x₀ ∈ Set.Icc a b, ∃ y₀ ∈ Set.Icc c d, Lim (fun k => x (φ k)) x₀ ∧ Lim (fun k => y (φ k)) y₀ := by
  -- The values of the first sequence have a uniform absolute bound.
  have hxb : BddSeq x := by
    refine ⟨|a| + |b|, ?_⟩
    intro n
    have hna : a ≤ x n := (Set.mem_Icc.mp (hx n)).1
    have hnb : x n ≤ b := (Set.mem_Icc.mp (hx n)).2
    have haK : |a| ≤ |a| + |b| := by
      have hb0 : 0 ≤ |b| := abs_nonneg b
      linarith
    have hbK : |b| ≤ |a| + |b| := by
      have ha0 : 0 ≤ |a| := abs_nonneg a
      linarith
    apply abs_le.mpr
    constructor
    · have hna' : -|a| ≤ a := neg_abs_le a
      linarith
    · have hnb' : b ≤ |b| := le_abs_self b
      linarith
  -- A convergent subsequence of the first sequence exists.
  obtain ⟨k₁, hk₁, l₁, hl₁⟩ := t2_11_6 x hxb
  -- The second sequence remains bounded along this subsequence.
  have hyb : BddSeq (fun n => y (k₁ n)) := by
    refine ⟨|c| + |d|, ?_⟩
    intro n
    have hnc : c ≤ y (k₁ n) := (Set.mem_Icc.mp (hy (k₁ n))).1
    have hnd : y (k₁ n) ≤ d := (Set.mem_Icc.mp (hy (k₁ n))).2
    have hcK : |c| ≤ |c| + |d| := by
      have hd0 : 0 ≤ |d| := abs_nonneg d
      linarith
    have hdK : |d| ≤ |c| + |d| := by
      have hc0 : 0 ≤ |c| := abs_nonneg c
      linarith
    apply abs_le.mpr
    constructor
    · have hnc' : -|c| ≤ c := neg_abs_le c
      linarith
    · have hnd' : d ≤ |d| := le_abs_self d
      linarith
  -- A further subsequence makes the second sequence converge.
  obtain ⟨k₂, hk₂, l₂, hl₂⟩ := t2_11_6 (fun n => y (k₁ n)) hyb
  -- Package the composed subsequence φ = k₁ ∘ k₂ with its two limits.
  -- The first sequence converges along k₂ applied to the k₁-subsequence,
  -- and the second sequence's limit hl₂ is already along k₁ ∘ k₂.
  obtain ⟨φ, hφmono, hφx, hφy⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Lim (fun k => x (φ k)) l₁ ∧ Lim (fun k => y (φ k)) l₂ :=
    ⟨fun n => k₁ (k₂ n), StrictMono.comp hk₁ hk₂,
      t2_11_2 (fun n => x (k₁ n)) l₁ k₂ hk₂ hl₁, hl₂⟩
  -- The first limit is no smaller than the lower endpoint.
  have hl₁a : a ≤ l₁ := by
    by_contra hnot
    have hlt : l₁ < a := lt_of_not_ge hnot
    have heps : 0 < a - l₁ := by linarith
    obtain ⟨N, hN⟩ := hφx (a - l₁) heps
    have hdist := hN N (le_refl N)
    have hxN : a ≤ x (φ N) := (Set.mem_Icc.mp (hx (φ N))).1
    have hupper : x (φ N) - l₁ < a - l₁ := (abs_lt.mp hdist).2
    linarith
  -- The first limit is no greater than the upper endpoint.
  have hl₁b : l₁ ≤ b := by
    by_contra hnot
    have hlt : b < l₁ := lt_of_not_ge hnot
    have heps : 0 < l₁ - b := by linarith
    obtain ⟨N, hN⟩ := hφx (l₁ - b) heps
    have hdist := hN N (le_refl N)
    have hxN : x (φ N) ≤ b := (Set.mem_Icc.mp (hx (φ N))).2
    have hlower : -(l₁ - b) < x (φ N) - l₁ := (abs_lt.mp hdist).1
    linarith
  -- The second limit is no smaller than the lower endpoint.
  have hl₂c : c ≤ l₂ := by
    by_contra hnot
    have hlt : l₂ < c := lt_of_not_ge hnot
    have heps : 0 < c - l₂ := by linarith
    obtain ⟨N, hN⟩ := hφy (c - l₂) heps
    have hdist := hN N (le_refl N)
    have hyN : c ≤ y (φ N) := (Set.mem_Icc.mp (hy (φ N))).1
    have hupper : y (φ N) - l₂ < c - l₂ := (abs_lt.mp hdist).2
    linarith
  -- The second limit is no greater than the upper endpoint.
  have hl₂d : l₂ ≤ d := by
    by_contra hnot
    have hlt : d < l₂ := lt_of_not_ge hnot
    have heps : 0 < l₂ - d := by linarith
    obtain ⟨N, hN⟩ := hφy (l₂ - d) heps
    have hdist := hN N (le_refl N)
    have hyN : y (φ N) ≤ d := (Set.mem_Icc.mp (hy (φ N))).2
    have hlower : -(l₂ - d) < y (φ N) - l₂ := (abs_lt.mp hdist).1
    linarith
  -- These limits and the composed map satisfy the claim.
  exact ⟨φ, hφmono, l₁, Set.mem_Icc.mpr ⟨hl₁a, hl₁b⟩,
    l₂, Set.mem_Icc.mpr ⟨hl₂c, hl₂d⟩, hφx, hφy⟩
end P_tIII_0_1a
alias tIII_0_1a := P_tIII_0_1a.tIII_0_1a

/- III.0.1b: A common subsequence for three bounded sequences -/
namespace P_tIII_0_1b
theorem tIII_0_1b (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (x y z : ℕ → ℝ) (hx : ∀ k, x k ∈ Set.Icc a₁ b₁) (hy : ∀ k, y k ∈ Set.Icc a₂ b₂) (hz : ∀ k, z k ∈ Set.Icc a₃ b₃) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x₀ ∈ Set.Icc a₁ b₁, ∃ y₀ ∈ Set.Icc a₂ b₂, ∃ z₀ ∈ Set.Icc a₃ b₃, Lim (fun k => x (φ k)) x₀ ∧ Lim (fun k => y (φ k)) y₀ ∧ Lim (fun k => z (φ k)) z₀ := by
  -- Find a subsequence along which the first two sequences converge.
  obtain ⟨φ₁, hφ₁, x₀, hx₀, y₀, hy₀, hxlim, hylim⟩ :=
    tIII_0_1a a₁ b₁ a₂ b₂ x y hx hy
  -- The third sequence stays in its interval along that subsequence.
  have hz' : ∀ k, z (φ₁ k) ∈ Set.Icc a₃ b₃ := by
    intro k
    exact hz (φ₁ k)
  -- Find a further subsequence along which the third sequence converges.
  obtain ⟨φ₂, hφ₂, z₀, hz₀, _, _, hzlim, _⟩ :=
    tIII_0_1a a₃ b₃ a₃ b₃ (fun k => z (φ₁ k)) (fun k => z (φ₁ k)) hz' hz'
  -- The first sequence still converges on the further subsequence.
  have hxlim' : Lim (fun n => x (φ₁ (φ₂ n))) x₀ := by
    exact t2_11_2 (fun n => x (φ₁ n)) x₀ φ₂ hφ₂ hxlim
  -- The second sequence still converges on the further subsequence.
  have hylim' : Lim (fun n => y (φ₁ (φ₂ n))) y₀ := by
    exact t2_11_2 (fun n => y (φ₁ n)) y₀ φ₂ hφ₂ hylim
  -- The composition of the subsequence maps is strictly increasing.
  have hφ : StrictMono (fun n => φ₁ (φ₂ n)) := by
    intro i j hij
    exact hφ₁ (hφ₂ hij)
  -- This common subsequence makes all three sequences converge.
  exact ⟨fun n => φ₁ (φ₂ n), hφ, x₀, hx₀, y₀, hy₀, z₀, hz₀, hxlim', hylim', hzlim⟩
end P_tIII_0_1b
alias tIII_0_1b := P_tIII_0_1b.tIII_0_1b

/- III.0.1: Continuous functions on a rectangle are uniformly continuous -/
namespace P_tIII_0_1
theorem tIII_0_1 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, |u - x| < δ → |v - y| < δ → |f u v - f x y| < ε := by
  unfold CtsRect at hf
  intro ε hε
  by_contra hmain
  -- For every k there is a bad pair of points at distance below 1/(k+1).
  have hbad : ∀ k : ℕ,
      ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d,
        ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc c d,
          |u - x| < 1 / ((k : ℝ) + 1) ∧
          |v - y| < 1 / ((k : ℝ) + 1) ∧
          ε ≤ |f u v - f x y| := by
    intro k
    by_contra hnot
    apply hmain
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    intro x hx y hy u hu v hv hxu hyv
    by_contra hlt
    push_neg at hlt
    exact hnot ⟨x, hx, y, hy, u, hu, v, hv, hxu, hyv, hlt⟩
  -- Choose the witnessing sequences.
  choose x hx y hy u hu v hv hxu hyv hlarge using hbad
  -- Extract a convergent subsequence of the base points.
  obtain ⟨φ, hφ, x₀, hx₀, y₀, hy₀, hxlim, hylim⟩ :=
    tIII_0_1a a b c d x y hx hy
  -- Continuity at the limit point gives a radius δ.
  obtain ⟨δ, hδ, hcont⟩ := hf x₀ hx₀ y₀ hy₀ (ε / 2) (half_pos hε)
  unfold Lim at hxlim hylim
  -- The subsequences are eventually within δ/2 of the limits.
  obtain ⟨Nx, hNx⟩ := hxlim (δ / 2) (half_pos hδ)
  obtain ⟨Ny, hNy⟩ := hylim (δ / 2) (half_pos hδ)
  -- Choose a large natural number so that 1/(K+1) is small.
  obtain ⟨Nr, hNr⟩ := exists_nat_gt (2 / δ)
  -- Pick one index K beyond all three thresholds.
  obtain ⟨K, hKx, hKy, hKr⟩ : ∃ K : ℕ, Nx ≤ K ∧ Ny ≤ K ∧ Nr ≤ K :=
    ⟨Nx + Ny + Nr, by omega, by omega, by omega⟩
  -- A strictly increasing map ℕ → ℕ satisfies n ≤ φ n.
  have hφle : ∀ n : ℕ, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self m)))
  -- K is large enough that 2 < K * δ.
  have hKbig : 2 / δ < (K : ℝ) := lt_of_lt_of_le hNr (by exact_mod_cast hKr)
  have hKδ : 2 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hKbig
  -- Hence 1/(K+1) < δ/2.
  have hsmall : 1 / ((K : ℝ) + 1) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have e : δ / 2 * ((K : ℝ) + 1) = ((K : ℝ) * δ) / 2 + δ / 2 := by ring
    rw [e]
    linarith
  -- Since K ≤ φ K, the reciprocal at φ K is at most that at K.
  have hdenphi : ((K : ℝ) + 1) ≤ ((φ K : ℝ) + 1) := by
    have : (K : ℝ) ≤ (φ K : ℝ) := by exact_mod_cast hφle K
    linarith
  have hrecphi : 1 / ((φ K : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hdenphi
  -- The subsequence estimates at index K.
  have hcloseX : |x (φ K) - x₀| < δ / 2 := hNx K hKx
  have hcloseY : |y (φ K) - y₀| < δ / 2 := hNy K hKy
  have hcloseX' : |x (φ K) - x₀| < δ := by linarith
  have hcloseY' : |y (φ K) - y₀| < δ := by linarith
  -- The perturbed points u and v are also close to x₀ and y₀.
  have hdistU : |u (φ K) - x₀| < δ := by
    have h1 := hxu (φ K)
    have h2 := abs_sub_le (u (φ K)) (x (φ K)) x₀
    linarith
  have hdistV : |v (φ K) - y₀| < δ := by
    have h1 := hyv (φ K)
    have h2 := abs_sub_le (v (φ K)) (y (φ K)) y₀
    linarith
  -- Continuity at (x₀, y₀) controls f at the perturbed point.
  have hfirst := hcont (u (φ K)) (hu (φ K)) (v (φ K)) (hv (φ K)) hdistU hdistV
  -- Continuity at (x₀, y₀) controls f at the base point of the bad pair.
  have hbase := hcont (x (φ K)) (hx (φ K)) (y (φ K)) (hy (φ K)) hcloseX' hcloseY'
  have hb' : |f x₀ y₀ - f (x (φ K)) (y (φ K))| < ε / 2 := by
    rw [abs_sub_comm]
    exact hbase
  -- The triangle inequality gives a total bound below ε.
  have htri := abs_sub_le (f (u (φ K)) (v (φ K))) (f x₀ y₀) (f (x (φ K)) (y (φ K)))
  have hupper : |f (u (φ K)) (v (φ K)) - f (x (φ K)) (y (φ K))| < ε := by
    linarith
  -- This contradicts the choice of the bad pair.
  linarith [hlarge (φ K)]
end P_tIII_0_1
alias tIII_0_1 := P_tIII_0_1.tIII_0_1

/- III.0.2: Continuous functions on a rectangle are bounded -/
namespace P_tIII_0_2
theorem tIII_0_2 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : Bdd2 a b c d f := by
  -- Assume the function is not bounded on the rectangle.
  by_contra h
  -- Every real bound is exceeded somewhere on the rectangle.
  have hbad : ∀ K : ℝ, ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, K < |f x y| := by
    intro K
    by_contra hK
    push_neg at hK
    apply h
    refine ⟨K, ?_⟩
    intro x hx y hy
    exact hK x hx y hy
  -- Choose points whose function values exceed each natural number.
  choose x hx y hy hlarge using fun n : ℕ => hbad (n : ℝ)
  -- Extract a convergent subsequence of the points.
  obtain ⟨φ, hφ, x₀, hx₀, y₀, hy₀, hlimx, hlimy⟩ :=
    tIII_0_1a a b c d x y hx hy
  -- Continuity at the subsequential limit supplies a distance tolerance.
  obtain ⟨δ, hδ, hcont⟩ := hf x₀ hx₀ y₀ hy₀ 1 (by norm_num)
  -- The first subsequence coordinate is eventually within that tolerance.
  obtain ⟨Nx, hNx⟩ := hlimx δ hδ
  -- The second subsequence coordinate is eventually within that tolerance.
  obtain ⟨Ny, hNy⟩ := hlimy δ hδ
  -- Choose an index beyond both convergence thresholds and a large value bound.
  obtain ⟨m, hm⟩ := exists_nat_gt (|f x₀ y₀| + 1)
  let k : ℕ := max (max Nx Ny) m
  -- This index is past the first convergence threshold.
  have hkNx : Nx ≤ k := by
    dsimp [k]
    omega
  -- This index is past the second convergence threshold.
  have hkNy : Ny ≤ k := by
    dsimp [k]
    omega
  -- The chosen index is at least m.
  have hmk : m ≤ k := by
    dsimp [k]
    omega
  -- Its real value exceeds the bound on the limit value.
  have hkbound : |f x₀ y₀| + 1 < (k : ℝ) := by
    exact lt_of_lt_of_le hm (by exact_mod_cast hmk)
  -- A strictly increasing sequence of naturals satisfies k ≤ φ k.
  have hkφ : k ≤ φ k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hstep : φ n < φ (n + 1) := hφ (Nat.lt_succ_self n)
        omega
  -- The corresponding real values satisfy the same inequality.
  have hkφ' : (k : ℝ) ≤ (φ k : ℝ) := by
    exact_mod_cast hkφ
  -- Both subsequence coordinates are within the continuity tolerance.
  have hclosex : |x (φ k) - x₀| < δ := hNx k hkNx
  have hclosey : |y (φ k) - y₀| < δ := hNy k hkNy
  -- Continuity bounds the change in the function value by one.
  have hdiff : |f (x (φ k)) (y (φ k)) - f x₀ y₀| < 1 :=
    hcont (x (φ k)) (hx (φ k)) (y (φ k)) (hy (φ k)) hclosex hclosey
  -- The absolute value at the subsequence point is at most the limit value plus one.
  have habs :
      |f (x (φ k)) (y (φ k))| ≤
        |f (x (φ k)) (y (φ k)) - f x₀ y₀| + |f x₀ y₀| := by
    calc
      |f (x (φ k)) (y (φ k))| =
          |(f (x (φ k)) (y (φ k)) - f x₀ y₀) + f x₀ y₀| := by
            congr 1
            ring
      _ ≤ |f (x (φ k)) (y (φ k)) - f x₀ y₀| + |f x₀ y₀| :=
        abs_add_le _ _
  -- This value is strictly less than the chosen index.
  have hupper : |f (x (φ k)) (y (φ k))| < |f x₀ y₀| + 1 := by
    linarith
  -- The choice of points says this value exceeds φ k.
  have hlower := hlarge (φ k)
  -- These inequalities contradict the choice of k.
  linarith
end P_tIII_0_2
alias tIII_0_2 := P_tIII_0_2.tIII_0_2

/- III.0.3: Restrictions and simple combinations of continuous functions -/
namespace P_tIII_0_3
theorem tIII_0_3 (a b c d : ℝ) (f g : ℝ → ℝ → ℝ) (k : ℝ) (hf : CtsRect a b c d f) (hg : CtsRect a b c d g) : (∀ x ∈ Set.Icc a b, ContOn (Set.Icc c d) (f x)) ∧ (∀ y ∈ Set.Icc c d, ContOn (Set.Icc a b) (fun x => f x y)) ∧ CtsRect c d a b (fun y x => f x y) ∧ CtsRect a b c d (fun x y => f x y + g x y) ∧ CtsRect a b c d (fun x y => k * f x y) ∧ CtsRect a b c d (fun x y => f x y * g x y) := by
  -- The original functions are continuous on the product rectangle.
  have hF : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d f).1 hf
  have hG : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d g).1 hg
  -- Fixing the first coordinate gives a continuous section.
  have hVert : ∀ x ∈ Set.Icc a b, ContOn (Set.Icc c d) (f x) := by
    intro x hx
    apply (tIII_0_0d (Set.Icc c d) (f x)).2
    have h1 : ContinuousOn (fun y : ℝ => (x, y)) (Set.Icc c d) :=
      (by fun_prop : Continuous (fun y : ℝ => (x, y))).continuousOn
    have h2 : ∀ y ∈ Set.Icc c d, (x, y) ∈ Set.Icc a b ×ˢ Set.Icc c d :=
      fun y hy => Set.mk_mem_prod hx hy
    exact hF.comp h1 h2
  -- Fixing the second coordinate gives a continuous section.
  have hHoriz : ∀ y ∈ Set.Icc c d, ContOn (Set.Icc a b) (fun x => f x y) := by
    intro y hy
    apply (tIII_0_0d (Set.Icc a b) (fun x => f x y)).2
    have h1 : ContinuousOn (fun x : ℝ => (x, y)) (Set.Icc a b) :=
      (by fun_prop : Continuous (fun x : ℝ => (x, y))).continuousOn
    have h2 : ∀ x ∈ Set.Icc a b, (x, y) ∈ Set.Icc a b ×ˢ Set.Icc c d :=
      fun x hx => Set.mk_mem_prod hx hy
    exact hF.comp h1 h2
  -- Swapping the coordinates preserves continuity on the swapped rectangle.
  have hSwap : CtsRect c d a b (fun y x => f x y) := by
    apply (tIII_0_0a c d a b (fun y x => f x y)).2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1))
        (Set.Icc c d ×ˢ Set.Icc a b) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.2, p.1))).continuousOn
    have h2 : ∀ p ∈ Set.Icc c d ×ˢ Set.Icc a b,
        (p.2, p.1) ∈ Set.Icc a b ×ˢ Set.Icc c d := by
      intro p hp
      exact Set.mk_mem_prod (Set.mem_prod.mp hp).2 (Set.mem_prod.mp hp).1
    exact hF.comp h1 h2
  -- Addition preserves continuity on the rectangle.
  have hAdd : CtsRect a b c d (fun x y => f x y + g x y) := by
    apply (tIII_0_0a a b c d (fun x y => f x y + g x y)).2
    exact hF.add hG
  -- Multiplication by a constant preserves continuity on the rectangle.
  have hScale : CtsRect a b c d (fun x y => k * f x y) := by
    apply (tIII_0_0a a b c d (fun x y => k * f x y)).2
    have hk : ContinuousOn (fun _ : ℝ × ℝ => k)
        (Set.Icc a b ×ˢ Set.Icc c d) := continuousOn_const
    exact hk.mul hF
  -- Multiplication of the two continuous functions preserves continuity.
  have hMul : CtsRect a b c d (fun x y => f x y * g x y) := by
    apply (tIII_0_0a a b c d (fun x y => f x y * g x y)).2
    exact hF.mul hG
  exact ⟨hVert, hHoriz, hSwap, hAdd, hScale, hMul⟩
end P_tIII_0_3
alias tIII_0_3 := P_tIII_0_3.tIII_0_3

/- III.0.9: Linear approximation with continuous partial derivatives -/
namespace P_tIII_0_9
lemma interval_abs_le (a b z : ℝ) (h₁ : min a b ≤ z) (h₂ : z ≤ max a b) :
    |z - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · have ha : a ≤ z := by
      simpa [min_eq_left hab] using h₁
    have hb : z ≤ b := by
      simpa [max_eq_right hab] using h₂
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
    constructor <;> linarith
  · have hb : b ≤ z := by
      simpa [min_eq_right hba] using h₁
    have ha : z ≤ a := by
      simpa [max_eq_left hba] using h₂
    rw [abs_of_nonpos (sub_nonpos.mpr hba), abs_le]
    constructor <;> linarith

theorem tIII_0_9 (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Xu Xv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (u v : ℝ) (h : (u, v) ∈ V) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ s t, |s - u| < δ → |t - v| < δ → |X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v)| ≤ ε * (|s - u| + |t - v|) := by
  -- The open set supplies a neighborhood around the base point.
  obtain ⟨r, hr, hball⟩ := hV u v h
  -- The partial derivatives are continuous at the base point.
  have hbase := hX u v h
  have hXuC : Cts2 Xu u v := hbase.2.2.1
  have hXvC : Cts2 Xv u v := hbase.2.2.2
  -- Continuity bounds the two partial-derivative errors.
  obtain ⟨dx, hdx, hcx⟩ := hXuC ε hε
  obtain ⟨dy, hdy, hcy⟩ := hXvC ε hε
  -- Choose a radius small enough for the neighborhood and both continuity bounds.
  let δ : ℝ := min r (min dx dy)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hr (lt_min hdx hdy)
  have hδr : δ ≤ r := by
    dsimp [δ]
    exact min_le_left _ _
  have hδdx : δ ≤ dx := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδdy : δ ≤ dy := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro s t hsδ htδ
  -- Every intermediate first coordinate stays in the open neighborhood.
  have hfirst : ∀ z, min u s ≤ z → z ≤ max u s →
      HasDer Set.univ (fun q => X q t) z (Xu z t) := by
    intro z hz₁ hz₂
    have hzdist : |z - u| ≤ |s - u| := interval_abs_le u s z hz₁ hz₂
    have hzclose : |z - u| < r :=
      lt_of_le_of_lt hzdist (lt_of_lt_of_le hsδ hδr)
    have htclose : |t - v| < r := lt_of_lt_of_le htδ hδr
    have hzV : (z, t) ∈ V := hball z t hzclose htclose
    exact (hX z t hzV).1
  -- Every intermediate second coordinate stays in the open neighborhood.
  have hsecond : ∀ z, min v t ≤ z → z ≤ max v t →
      HasDer Set.univ (fun q => X u q) z (Xv u z) := by
    intro z hz₁ hz₂
    have hzdist : |z - v| ≤ |t - v| := interval_abs_le v t z hz₁ hz₂
    have hzclose : |z - v| < r :=
      lt_of_le_of_lt hzdist (lt_of_lt_of_le htδ hδr)
    have huclose : |u - u| < r := by simpa using hr
    have hzV : (u, z) ∈ V := hball u z huclose hzclose
    exact (hX u z hzV).2.1
  -- The one-variable mean value theorem gives an intermediate first coordinate.
  obtain ⟨ξ, hξ₁, hξ₂, hEq₁⟩ :=
    tII_6_0m (fun q => X q t) (fun q => Xu q t) u s hfirst
  -- It also gives an intermediate second coordinate.
  obtain ⟨ζ, hζ₁, hζ₂, hEq₂⟩ :=
    tII_6_0m (fun q => X u q) (fun q => Xv u q) v t hsecond
  -- The first intermediate point is close enough for continuity of Xu.
  have hξdist : |ξ - u| ≤ |s - u| := interval_abs_le u s ξ hξ₁ hξ₂
  have hξdx : |ξ - u| < dx :=
    lt_of_le_of_lt hξdist (lt_of_lt_of_le hsδ hδdx)
  have htdx : |t - v| < dx := lt_of_lt_of_le htδ hδdx
  have hXuerr : |Xu ξ t - Xu u v| < ε := hcx ξ t hξdx htdx
  -- The second intermediate point is close enough for continuity of Xv.
  have hζdist : |ζ - v| ≤ |t - v| := interval_abs_le v t ζ hζ₁ hζ₂
  have hζdy : |ζ - v| < dy :=
    lt_of_le_of_lt hζdist (lt_of_lt_of_le htδ hδdy)
  have hudy : |u - u| < dy := by simpa using hdy
  have hXverr : |Xv u ζ - Xv u v| < ε := hcy u ζ hudy hζdy
  -- Rewrite the total increment using the two mean value identities.
  have hident :
      X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v) =
        (Xu ξ t - Xu u v) * (s - u) +
          (Xv u ζ - Xv u v) * (t - v) := by
    calc
      _ = (X s t - X u t) + (X u t - X u v) -
          Xu u v * (s - u) - Xv u v * (t - v) := by ring
      _ = (Xu ξ t - Xu u v) * (s - u) +
          (Xv u ζ - Xv u v) * (t - v) := by
        rw [hEq₁, hEq₂]
        ring
  -- Bound the first product by its derivative error times the distance.
  have hterm₁ :
      |(Xu ξ t - Xu u v) * (s - u)| ≤ ε * |s - u| := by
    calc
      |(Xu ξ t - Xu u v) * (s - u)| =
          |Xu ξ t - Xu u v| * |s - u| := by rw [abs_mul]
      _ ≤ ε * |s - u| :=
        mul_le_mul_of_nonneg_right (le_of_lt hXuerr) (abs_nonneg _)
  -- Bound the second product in the same way.
  have hterm₂ :
      |(Xv u ζ - Xv u v) * (t - v)| ≤ ε * |t - v| := by
    calc
      |(Xv u ζ - Xv u v) * (t - v)| =
          |Xv u ζ - Xv u v| * |t - v| := by rw [abs_mul]
      _ ≤ ε * |t - v| :=
        mul_le_mul_of_nonneg_right (le_of_lt hXverr) (abs_nonneg _)
  -- Combine the product bounds and factor out epsilon.
  calc
    |X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v)| ≤
        |(Xu ξ t - Xu u v) * (s - u)| +
          |(Xv u ζ - Xv u v) * (t - v)| := by
            rw [hident]
            exact abs_add_le _ _
    _ ≤ ε * |s - u| + ε * |t - v| := add_le_add hterm₁ hterm₂
    _ = ε * (|s - u| + |t - v|) := by ring
end P_tIII_0_9
alias tIII_0_9 := P_tIII_0_9.tIII_0_9

/- III.0.10: Linear approximation in three variables -/
namespace P_tIII_0_10
lemma abs_sub_lt_of_between (a b c d : ℝ) (hab : |b - a| < d)
    (hac : min a b ≤ c) (hcb : c ≤ max a b) : |c - a| < d := by
  rcases le_total a b with hab' | hba
  · have hac' : a ≤ c := by simpa [min_eq_left hab'] using hac
    have hcb' : c ≤ b := by simpa [max_eq_right hab'] using hcb
    have hb := abs_lt.mp hab
    apply abs_lt.mpr
    constructor <;> linarith
  · have hac' : b ≤ c := by simpa [min_eq_right hba] using hac
    have hcb' : c ≤ a := by simpa [max_eq_left hba] using hcb
    have hb := abs_lt.mp hab
    apply abs_lt.mpr
    constructor <;> linarith

lemma tri3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem tIII_0_10 (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (X Xu Xv Xw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (u v w : ℝ) (h : (u, v, w) ∈ W) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ r s t, |r - u| < δ → |s - v| < δ → |t - w| < δ → |X r s t - X u v w - Xu u v w * (r - u) - Xv u v w * (s - v) - Xw u v w * (t - w)| ≤ ε * (|r - u| + |s - v| + |t - w|) := by
  -- The open neighborhood gives a radius R in which all nearby points stay in W.
  obtain ⟨R, hR, hRopen⟩ := hW u v w h
  -- Continuity gives radii for the three partial derivatives near (u, v, w).
  obtain ⟨δu, pu, hXuC⟩ := (hX u v w h).2.2.2.1 ε hε
  obtain ⟨δv, pv, hXvC⟩ := (hX u v w h).2.2.2.2.1 ε hε
  obtain ⟨δw, pw, hXwC⟩ := (hX u v w h).2.2.2.2.2 ε hε
  -- One radius δ works for everything.
  obtain ⟨δ, hδ, hδR, hδu', hδv', hδw'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ δu ∧ δ ≤ δv ∧ δ ≤ δw :=
    ⟨min R (min δu (min δv δw)), lt_min hR (lt_min pu (lt_min pv pw)), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  refine ⟨δ, hδ, ?_⟩
  intro r s t hr hs ht
  -- Mean value theorem in the first variable, with the points kept inside W.
  have hder1 : ∀ q, min u r ≤ q → q ≤ max u r →
      HasDer Set.univ (fun q => X q s t) q (Xu q s t) := by
    intro q hq1 hq2
    have hqu := abs_sub_lt_of_between u r q δ hr hq1 hq2
    have hmem : (q, s, t) ∈ W :=
      hRopen q s t (lt_of_lt_of_le hqu hδR) (lt_of_lt_of_le hs hδR) (lt_of_lt_of_le ht hδR)
    exact (hX q s t hmem).1
  obtain ⟨ξ, hξ1, hξ2, hξeq⟩ :=
    tII_6_0m (fun q => X q s t) (fun q => Xu q s t) u r hder1
  have hξeq' : X r s t - X u s t = Xu ξ s t * (r - u) := hξeq
  -- Mean value theorem in the second variable.
  have hder2 : ∀ q, min v s ≤ q → q ≤ max v s →
      HasDer Set.univ (fun q => X u q t) q (Xv u q t) := by
    intro q hq1 hq2
    have hqs := abs_sub_lt_of_between v s q δ hs hq1 hq2
    have hmem : (u, q, t) ∈ W :=
      hRopen u q t (by rw [sub_self, abs_zero]; exact hR)
        (lt_of_lt_of_le hqs hδR) (lt_of_lt_of_le ht hδR)
    exact (hX u q t hmem).2.1
  obtain ⟨η, hη1, hη2, hηeq⟩ :=
    tII_6_0m (fun q => X u q t) (fun q => Xv u q t) v s hder2
  have hηeq' : X u s t - X u v t = Xv u η t * (s - v) := hηeq
  -- Mean value theorem in the third variable.
  have hder3 : ∀ q, min w t ≤ q → q ≤ max w t →
      HasDer Set.univ (fun q => X u v q) q (Xw u v q) := by
    intro q hq1 hq2
    have hqt := abs_sub_lt_of_between w t q δ ht hq1 hq2
    have hmem : (u, v, q) ∈ W :=
      hRopen u v q (by rw [sub_self, abs_zero]; exact hR)
        (by rw [sub_self, abs_zero]; exact hR) (lt_of_lt_of_le hqt hδR)
    exact (hX u v q hmem).2.2.1
  obtain ⟨θ, hθ1, hθ2, hθeq⟩ :=
    tII_6_0m (fun q => X u v q) (fun q => Xw u v q) w t hder3
  have hθeq' : X u v t - X u v w = Xw u v θ * (t - w) := hθeq
  -- The mean value points are within δ of the base point.
  have hξδ := abs_sub_lt_of_between u r ξ δ hr hξ1 hξ2
  have hηδ := abs_sub_lt_of_between v s η δ hs hη1 hη2
  have hθδ := abs_sub_lt_of_between w t θ δ ht hθ1 hθ2
  -- Continuity gives each partial derivative within ε of its base value.
  have hXuNear : |Xu ξ s t - Xu u v w| < ε :=
    hXuC ξ s t (lt_of_lt_of_le hξδ hδu') (lt_of_lt_of_le hs hδu') (lt_of_lt_of_le ht hδu')
  have hXvNear : |Xv u η t - Xv u v w| < ε :=
    hXvC u η t (by rw [sub_self, abs_zero]; exact pv)
      (lt_of_lt_of_le hηδ hδv') (lt_of_lt_of_le ht hδv')
  have hXwNear : |Xw u v θ - Xw u v w| < ε :=
    hXwC u v θ (by rw [sub_self, abs_zero]; exact pw)
      (by rw [sub_self, abs_zero]; exact pw) (lt_of_lt_of_le hθδ hδw')
  -- First error term: X r s t - X u s t - Xu(r-u) = (Xu ξ s t - Xu u v w)(r-u).
  have eA : X r s t - X u s t - Xu u v w * (r - u) = (Xu ξ s t - Xu u v w) * (r - u) := by
    linear_combination hξeq'
  have hA : |X r s t - X u s t - Xu u v w * (r - u)| ≤ ε * |r - u| := by
    rw [eA, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hXuNear) (abs_nonneg _)
  -- Second error term.
  have eB : X u s t - X u v t - Xv u v w * (s - v) = (Xv u η t - Xv u v w) * (s - v) := by
    linear_combination hηeq'
  have hB : |X u s t - X u v t - Xv u v w * (s - v)| ≤ ε * |s - v| := by
    rw [eB, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hXvNear) (abs_nonneg _)
  -- Third error term.
  have eC : X u v t - X u v w - Xw u v w * (t - w) = (Xw u v θ - Xw u v w) * (t - w) := by
    linear_combination hθeq'
  have hC : |X u v t - X u v w - Xw u v w * (t - w)| ≤ ε * |t - w| := by
    rw [eC, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hXwNear) (abs_nonneg _)
  -- Split the total error into the three pieces and add the bounds.
  have e : X r s t - X u v w - Xu u v w * (r - u) - Xv u v w * (s - v) - Xw u v w * (t - w)
      = (X r s t - X u s t - Xu u v w * (r - u))
        + (X u s t - X u v t - Xv u v w * (s - v))
        + (X u v t - X u v w - Xw u v w * (t - w)) := by ring
  rw [e]
  have hsum := tri3 (X r s t - X u s t - Xu u v w * (r - u))
    (X u s t - X u v t - Xv u v w * (s - v))
    (X u v t - X u v w - Xw u v w * (t - w))
  have hd : ε * (|r - u| + |s - v| + |t - w|) = ε * |r - u| + ε * |s - v| + ε * |t - w| := by
    ring
  rw [hd]
  linarith [hA, hB, hC, hsum]
end P_tIII_0_10
alias tIII_0_10 := P_tIII_0_10.tIII_0_10

/- III.0.4a: Continuous partial derivatives make a function continuous -/
namespace P_tIII_0_4a
theorem tIII_0_4a (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (x y : ℝ) (h : (x, y) ∈ U) : Cts2 f x y := by
  intro ε hε
  -- The denominator used to choose the radius is positive.
  have hden : 0 < |fx x y| + |fy x y| + 2 := by positivity
  let q := ε / (|fx x y| + |fy x y| + 2)
  -- The quotient radius is positive.
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hε hden
  -- The first-order estimate holds on some neighborhood.
  obtain ⟨δ₀, hδ₀, hrem⟩ :=
    tIII_0_9 U hU f fx fy hf x y h 1 (by norm_num)
  -- Choose a radius satisfying both needed bounds.
  refine ⟨min δ₀ q, lt_min hδ₀ hq, ?_⟩
  intro s t hs ht
  -- The distances are below the estimate's radius.
  have hs₀ : |s - x| < δ₀ :=
    lt_of_lt_of_le hs (min_le_left _ _)
  have ht₀ : |t - y| < δ₀ :=
    lt_of_lt_of_le ht (min_le_left _ _)
  -- The distances are also below the quotient radius.
  have hsq : |s - x| < q :=
    lt_of_lt_of_le hs (min_le_right _ _)
  have htq : |t - y| < q :=
    lt_of_lt_of_le ht (min_le_right _ _)
  let r := f s t - f x y - fx x y * (s - x) - fy x y * (t - y)
  -- The remainder is bounded by the sum of the coordinate distances.
  have hr : |r| ≤ |s - x| + |t - y| := by
    simpa [r] using hrem s t hs₀ ht₀
  -- Express the function difference as remainder plus linear terms.
  have hid :
      f s t - f x y =
        (r + fx x y * (s - x)) + fy x y * (t - y) := by
    dsimp [r]
    ring
  -- Bound the function difference using the triangle inequality.
  have hbound :
      |f s t - f x y| ≤
        (|fx x y| + 1) * |s - x| + (|fy x y| + 1) * |t - y| := by
    rw [hid]
    have ht₁ :
        |(r + fx x y * (s - x)) + fy x y * (t - y)| ≤
          |r + fx x y * (s - x)| + |fy x y * (t - y)| :=
      abs_add_le _ _
    have ht₂ :
        |r + fx x y * (s - x)| ≤ |r| + |fx x y * (s - x)| :=
      abs_add_le _ _
    have hp₁ : |fx x y * (s - x)| = |fx x y| * |s - x| := by
      rw [abs_mul]
    have hp₂ : |fy x y * (t - y)| = |fy x y| * |t - y| := by
      rw [abs_mul]
    nlinarith [hr, ht₁, ht₂, hp₁, hp₂]
  let A := |fx x y| + 1
  let B := |fy x y| + 1
  -- Both coefficients are positive.
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hB : 0 < B := by
    dsimp [B]
    positivity
  -- Their sum is the denominator used in the quotient radius.
  have hsum : A + B = |fx x y| + |fy x y| + 2 := by
    dsimp [A, B]
    ring
  -- Multiplying the quotient radius by the coefficient sum gives epsilon.
  have hqmul : q * (A + B) = ε := by
    rw [hsum]
    dsimp [q]
    field_simp [ne_of_gt hden]
  -- The weighted sum of the distances is strictly below epsilon.
  have hweighted : A * |s - x| + B * |t - y| < ε := by
    have hAx : A * |s - x| < A * q :=
      mul_lt_mul_of_pos_left hsq hA
    have hBy : B * |t - y| < B * q :=
      mul_lt_mul_of_pos_left htq hB
    nlinarith [hAx, hBy, hqmul]
  -- Combine the function-difference bound with the weighted distance bound.
  exact lt_of_le_of_lt hbound (by simpa [A, B] using hweighted)
end P_tIII_0_4a
alias tIII_0_4a := P_tIII_0_4a.tIII_0_4a

/- III.0.5a: The same in three variables, at one point -/
namespace P_tIII_0_5a
theorem tIII_0_5a (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (x y z : ℝ) (h : (x, y, z) ∈ U) : Cts3 f x y z := by
  -- Fix the target accuracy ε > 0.
  intro ε hε
  -- First-order estimate near (x, y, z) with remainder coefficient one.
  obtain ⟨δ, hδ, hTaylor⟩ := tIII_0_10 U hU f fx fy fz hf x y z h 1 (by norm_num)
  -- D is the sum of the derivative magnitudes plus three, so D > 0.
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = |fx x y z| + |fy x y z| + |fz x y z| + 3 := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hD_def]; positivity
  have hD0 : D ≠ 0 := ne_of_gt hD
  have h2D : 2 * D ≠ 0 := ne_of_gt (by linarith)
  -- q = ε / (2D), so that q * (2D) = ε and q > 0.
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ε / (2 * D) := ⟨_, rfl⟩
  have hq : q * (2 * D) = ε := by
    rw [hq_def]; field_simp
  have hq2 : 2 * (D * q) = ε := by
    calc 2 * (D * q) = q * (2 * D) := by ring
      _ = ε := hq
  have hqpos : 0 < q := by
    rw [hq_def]; exact div_pos hε (by linarith)
  -- The radius min δ q is positive.
  have hρpos : 0 < min δ q := lt_min hδ hqpos
  refine ⟨min δ q, hρpos, ?_⟩
  intro r s t hr hs ht
  -- The coordinate distances are below δ, so the Taylor estimate applies.
  have hrδ : |r - x| < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have hsδ : |s - y| < δ := lt_of_lt_of_le hs (min_le_left _ _)
  have htδ : |t - z| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have key := hTaylor r s t hrδ hsδ htδ
  -- Each coordinate distance is at most q.
  have hr'' : |r - x| ≤ q := le_trans (le_of_lt hr) (min_le_right _ _)
  have hs'' : |s - y| ≤ q := le_trans (le_of_lt hs) (min_le_right _ _)
  have ht'' : |t - z| ≤ q := le_trans (le_of_lt ht) (min_le_right _ _)
  -- The weights |fx|+1, |fy|+1, |fz|+1 are nonnegative.
  have hA : (0:ℝ) ≤ |fx x y z| + 1 := by positivity
  have hB : (0:ℝ) ≤ |fy x y z| + 1 := by positivity
  have hC : (0:ℝ) ≤ |fz x y z| + 1 := by positivity
  -- The linear part is bounded by the derivative magnitudes times the distances.
  have hlin : |fx x y z * (r - x) + fy x y z * (s - y) + fz x y z * (t - z)| ≤
      |fx x y z| * |r - x| + |fy x y z| * |s - y| + |fz x y z| * |t - z| := by
    have h1 := abs_add_le (fx x y z * (r - x) + fy x y z * (s - y)) (fz x y z * (t - z))
    have h2 := abs_add_le (fx x y z * (r - x)) (fy x y z * (s - y))
    simp only [abs_mul] at h1 h2
    linarith
  -- The remainder is bounded by the sum of the coordinate distances.
  have hkey : |f r s t - f x y z - fx x y z * (r - x) - fy x y z * (s - y) - fz x y z * (t - z)| ≤
      |r - x| + |s - y| + |t - z| := by
    linarith
  -- Split f r s t - f x y z into remainder plus linear part and apply the triangle inequality.
  have htri : |f r s t - f x y z| ≤
      |f r s t - f x y z - fx x y z * (r - x) - fy x y z * (s - y) - fz x y z * (t - z)| +
        |fx x y z * (r - x) + fy x y z * (s - y) + fz x y z * (t - z)| := by
    have h0 := abs_add_le
      (f r s t - f x y z - fx x y z * (r - x) - fy x y z * (s - y) - fz x y z * (t - z))
      (fx x y z * (r - x) + fy x y z * (s - y) + fz x y z * (t - z))
    have hsplit :
        (f r s t - f x y z - fx x y z * (r - x) - fy x y z * (s - y) - fz x y z * (t - z)) +
          (fx x y z * (r - x) + fy x y z * (s - y) + fz x y z * (t - z)) = f r s t - f x y z := by
      ring
    rw [hsplit] at h0
    exact h0
  -- The function difference is bounded by the weighted coordinate distances.
  have hbound : |f r s t - f x y z| ≤
      (|fx x y z| + 1) * |r - x| + (|fy x y z| + 1) * |s - y| + (|fz x y z| + 1) * |t - z| := by
    have hexp : (|fx x y z| + 1) * |r - x| + (|fy x y z| + 1) * |s - y| + (|fz x y z| + 1) * |t - z|
        = (|fx x y z| * |r - x| + |fy x y z| * |s - y| + |fz x y z| * |t - z|) +
          (|r - x| + |s - y| + |t - z|) := by
      ring
    rw [hexp]
    linarith
  -- Each weighted distance is at most its weight times q.
  have hw : (|fx x y z| + 1) * |r - x| + (|fy x y z| + 1) * |s - y| + (|fz x y z| + 1) * |t - z| ≤
      (|fx x y z| + 1) * q + (|fy x y z| + 1) * q + (|fz x y z| + 1) * q := by
    have e1 := mul_le_mul_of_nonneg_left hr'' hA
    have e2 := mul_le_mul_of_nonneg_left hs'' hB
    have e3 := mul_le_mul_of_nonneg_left ht'' hC
    linarith
  -- The total weight equals D, so the bound is D * q.
  have hDq : (|fx x y z| + 1) * q + (|fy x y z| + 1) * q + (|fz x y z| + 1) * q = D * q := by
    rw [hD_def]; ring
  -- Hence the difference is at most D * q = ε / 2, which is strictly less than ε.
  have hfin : |f r s t - f x y z| ≤ D * q := by
    linarith
  linarith
end P_tIII_0_5a
alias tIII_0_5a := P_tIII_0_5a.tIII_0_5a

/- III.0.4: Functions with continuous partial derivatives are continuous -/
namespace P_tIII_0_4
lemma ctsRect_of_pointwise_Cts2 (a b c d : ℝ) (g : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, Cts2 g x y) :
    CtsRect a b c d g := by
  intro x hx y hy ε hε
  rcases h x hx y hy ε hε with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, ?_⟩
  intro u hu v hv hud hvd
  exact hδ u v hud hvd

theorem tIII_0_4 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (a b c d : ℝ) (hR : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, (x, y) ∈ U) : CtsRect a b c d f ∧ CtsRect a b c d fx ∧ CtsRect a b c d fy := by
  -- The function is continuous at every point of the rectangle.
  have hfRect : CtsRect a b c d f := by
    apply ctsRect_of_pointwise_Cts2
    intro x hx y hy
    exact tIII_0_4a U hU f fx fy hf x y (hR x hx y hy)
  -- The first partial derivative is continuous at every point of the rectangle.
  have hfxRect : CtsRect a b c d fx := by
    apply ctsRect_of_pointwise_Cts2
    intro x hx y hy
    exact (hf x y (hR x hx y hy)).2.2.1
  -- The second partial derivative is continuous at every point of the rectangle.
  have hfyRect : CtsRect a b c d fy := by
    apply ctsRect_of_pointwise_Cts2
    intro x hx y hy
    exact (hf x y (hR x hx y hy)).2.2.2
  exact ⟨hfRect, hfxRect, hfyRect⟩
end P_tIII_0_4
alias tIII_0_4 := P_tIII_0_4.tIII_0_4

/- III.0.5: The same in three variables -/
namespace P_tIII_0_5
lemma ctsBox_of_cts3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (hcts : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      ∀ z ∈ Set.Icc a₃ b₃, Cts3 g x y z) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g := by
  intro x hx y hy z hz ε hε
  -- Continuity at the chosen point supplies a common radius.
  have hlocal : Cts3 g x y z := hcts x hx y hy z hz
  obtain ⟨δ, hδ, hbound⟩ := hlocal ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv w hw hxu hyv hzw
  exact hbound u v w hxu hyv hzw

theorem tIII_0_5 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ U) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f ∧ CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fx ∧ CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fy ∧ CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fz := by
  -- Step 1: the function f is continuous at every point of the box, since the box lies in U.
  have hctsf : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, Cts3 f x y z := by
    intro x hx y hy z hz
    exact tIII_0_5a U hU f fx fy fz hf x y z (hR x hx y hy z hz)
  -- Step 2: the first partial derivative is continuous at every point of the box.
  have hctsfx : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, Cts3 fx x y z := by
    intro x hx y hy z hz
    have hpoint := hf x y z (hR x hx y hy z hz)
    exact hpoint.2.2.2.1
  -- Step 3: the second partial derivative is continuous at every point of the box.
  have hctsfy : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, Cts3 fy x y z := by
    intro x hx y hy z hz
    have hpoint := hf x y z (hR x hx y hy z hz)
    exact hpoint.2.2.2.2.1
  -- Step 4: the third partial derivative is continuous at every point of the box.
  have hctsfz : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, Cts3 fz x y z := by
    intro x hx y hy z hz
    have hpoint := hf x y z (hR x hx y hy z hz)
    exact hpoint.2.2.2.2.2
  -- Step 5: continuity at every point of the box gives uniform continuity on the box, for each function.
  exact ⟨ctsBox_of_cts3 a₁ b₁ a₂ b₂ a₃ b₃ f hctsf,
    ctsBox_of_cts3 a₁ b₁ a₂ b₂ a₃ b₃ fx hctsfx,
    ctsBox_of_cts3 a₁ b₁ a₂ b₂ a₃ b₃ fy hctsfy,
    ctsBox_of_cts3 a₁ b₁ a₂ b₂ a₃ b₃ fz hctsfz⟩
end P_tIII_0_5
alias tIII_0_5 := P_tIII_0_5.tIII_0_5

/- III.0.6: Composition with continuous functions on a rectangle -/
namespace P_tIII_0_6
theorem tIII_0_6 (a b c d : ℝ) (X Y Z : ℝ → ℝ → ℝ) (hX : CtsRect a b c d X) (hY : CtsRect a b c d Y) (hZ : CtsRect a b c d Z) : (∀ g : ℝ → ℝ → ℝ, (∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, Cts2 g (X u v) (Y u v)) → CtsRect a b c d (fun u v => g (X u v) (Y u v))) ∧ ∀ g : ℝ → ℝ → ℝ → ℝ, (∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, Cts3 g (X u v) (Y u v) (Z u v)) → CtsRect a b c d (fun u v => g (X u v) (Y u v) (Z u v)) := by
  constructor
  · intro g hg x hx y hy ε hε
    obtain ⟨δg, hδg, hgc⟩ := hg x hx y hy ε hε
    obtain ⟨δX, hδX, hXc⟩ := hX x hx y hy δg hδg
    obtain ⟨δY, hδY, hYc⟩ := hY x hx y hy δg hδg
    -- Choose one input radius that works for all three continuity bounds.
    refine ⟨min δg (min δX δY), ?_, ?_⟩
    · positivity
    · intro u hu v hv hux hvy
      have hδXle : min δg (min δX δY) ≤ δX :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hδYle : min δg (min δX δY) ≤ δY :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hXu : |X u v - X x y| < δg :=
        hXc u hu v hv (lt_of_lt_of_le hux hδXle) (lt_of_lt_of_le hvy hδXle)
      have hYu : |Y u v - Y x y| < δg :=
        hYc u hu v hv (lt_of_lt_of_le hux hδYle) (lt_of_lt_of_le hvy hδYle)
      exact hgc (X u v) (Y u v) hXu hYu
  · intro g hg x hx y hy ε hε
    obtain ⟨δg, hδg, hgc⟩ := hg x hx y hy ε hε
    obtain ⟨δX, hδX, hXc⟩ := hX x hx y hy δg hδg
    obtain ⟨δY, hδY, hYc⟩ := hY x hx y hy δg hδg
    obtain ⟨δZ, hδZ, hZc⟩ := hZ x hx y hy δg hδg
    -- Choose one input radius that works for all four continuity bounds.
    refine ⟨min δg (min δX (min δY δZ)), ?_, ?_⟩
    · positivity
    · intro u hu v hv hux hvy
      have hδXle : min δg (min δX (min δY δZ)) ≤ δX :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hδYle : min δg (min δX (min δY δZ)) ≤ δY :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδZle : min δg (min δX (min δY δZ)) ≤ δZ :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hXu : |X u v - X x y| < δg :=
        hXc u hu v hv (lt_of_lt_of_le hux hδXle) (lt_of_lt_of_le hvy hδXle)
      have hYu : |Y u v - Y x y| < δg :=
        hYc u hu v hv (lt_of_lt_of_le hux hδYle) (lt_of_lt_of_le hvy hδYle)
      have hZu : |Z u v - Z x y| < δg :=
        hZc u hu v hv (lt_of_lt_of_le hux hδZle) (lt_of_lt_of_le hvy hδZle)
      exact hgc (X u v) (Y u v) (Z u v) hXu hYu hZu
end P_tIII_0_6
alias tIII_0_6 := P_tIII_0_6.tIII_0_6

/- III.0.7: Composition with continuous functions on a box -/
namespace P_tIII_0_7
theorem tIII_0_7 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (X Y Z : ℝ → ℝ → ℝ → ℝ) (hX : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ X) (hY : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Y) (hZ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Z) (g : ℝ → ℝ → ℝ → ℝ) (hg : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, Cts3 g (X u v w) (Y u v w) (Z u v w)) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun u v w => g (X u v w) (Y u v w) (Z u v w)) := by
  intro x hx y hy z hz ε hε
  -- The outer function is continuous at the three values at the chosen point.
  have hpoint : Cts3 g (X x y z) (Y x y z) (Z x y z) :=
    hg x hx y hy z hz
  -- Choose a tolerance that makes the outer function's output vary by less than ε.
  rcases hpoint ε hε with ⟨η, hη, hG⟩
  -- Each inner function stays within η when its input stays sufficiently close.
  rcases hX x hx y hy z hz η hη with ⟨δX, hδXpos, hXcont⟩
  rcases hY x hx y hy z hz η hη with ⟨δY, hδYpos, hYcont⟩
  rcases hZ x hx y hy z hz η hη with ⟨δZ, hδZpos, hZcont⟩
  -- Use the smallest of the three input tolerances.
  let δ : ℝ := min δX (min δY δZ)
  -- This shared input tolerance is positive.
  have hδpos : δ > 0 := by
    dsimp [δ]
    positivity
  -- The shared tolerance is no larger than the tolerance for X.
  have hδX : δ ≤ δX := by
    dsimp [δ]
    exact min_le_left _ _
  -- The shared tolerance is no larger than the tolerance for Y.
  have hδY : δ ≤ δY := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  -- The shared tolerance is no larger than the tolerance for Z.
  have hδZ : δ ≤ δZ := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδpos, ?_⟩
  intro u hu v hv w hw hux hvy hwz
  -- Closeness in the input coordinates gives the required closeness for X.
  have huxX : |u - x| < δX := lt_of_lt_of_le hux hδX
  have hvyX : |v - y| < δX := lt_of_lt_of_le hvy hδX
  have hwzX : |w - z| < δX := lt_of_lt_of_le hwz hδX
  have hXu := hXcont u hu v hv w hw huxX hvyX hwzX
  -- The same input closeness gives the required closeness for Y.
  have huxY : |u - x| < δY := lt_of_lt_of_le hux hδY
  have hvyY : |v - y| < δY := lt_of_lt_of_le hvy hδY
  have hwzY : |w - z| < δY := lt_of_lt_of_le hwz hδY
  have hYu := hYcont u hu v hv w hw huxY hvyY hwzY
  -- The same input closeness gives the required closeness for Z.
  have huxZ : |u - x| < δZ := lt_of_lt_of_le hux hδZ
  have hvyZ : |v - y| < δZ := lt_of_lt_of_le hvy hδZ
  have hwzZ : |w - z| < δZ := lt_of_lt_of_le hwz hδZ
  have hZu := hZcont u hu v hv w hw huxZ hvyZ hwzZ
  -- Applying continuity of the outer function gives the desired output bound.
  exact hG (X u v w) (Y u v w) (Z u v w) hXu hYu hZu
end P_tIII_0_7
alias tIII_0_7 := P_tIII_0_7.tIII_0_7

/- III.0.8: Combinations and restrictions of continuous functions on a box -/
namespace P_tIII_0_8
theorem tIII_0_8 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z + g x y z) ∧ CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z * g x y z) ∧ (∀ x ∈ Set.Icc a₁ b₁, CtsRect a₂ b₂ a₃ b₃ (f x)) ∧ (∀ y ∈ Set.Icc a₂ b₂, CtsRect a₁ b₁ a₃ b₃ (fun x z => f x y z)) ∧ ∀ z ∈ Set.Icc a₃ b₃, CtsRect a₁ b₁ a₂ b₂ (fun x y => f x y z) := by
  -- Translate the box hypotheses into continuity on the product set.
  have hf' : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    (tIII_0_0b a₁ b₁ a₂ b₂ a₃ b₃ f).mp hf
  have hg' : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    (tIII_0_0b a₁ b₁ a₂ b₂ a₃ b₃ g).mp hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The sum is continuous on the box.
    apply (tIII_0_0b a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z + g x y z)).2
    exact hf'.add hg'
  · -- The product is continuous on the box.
    apply (tIII_0_0b a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z * g x y z)).2
    exact hf'.mul hg'
  · -- Fixing the first variable at x gives a continuous function of (y, z).
    intro x hx
    apply (tIII_0_0a a₂ b₂ a₃ b₃ (f x)).2
    -- The map (y, z) ↦ (x, y, z) is continuous.
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (x, p.1, p.2))
        (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
      fun_prop
    -- The map sends the rectangle into the box.
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (x, p.1, p.2))
        (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
      intro p hp
      obtain ⟨hy, hz⟩ := hp
      exact ⟨hx, hy, hz⟩
    -- Composing gives the restriction, which is definitionally the required function.
    exact hf'.comp hmap hmaps
  · -- Fixing the second variable at y gives a continuous function of (x, z).
    intro y hy
    apply (tIII_0_0a a₁ b₁ a₃ b₃ (fun x z => f x y z)).2
    -- The map (x, z) ↦ (x, y, z) is continuous.
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, y, p.2))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₃ b₃) := by
      fun_prop
    -- The map sends the rectangle into the box.
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1, y, p.2))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₃ b₃)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
      intro p hp
      obtain ⟨hx, hz⟩ := hp
      exact ⟨hx, hy, hz⟩
    -- Composing gives the restriction, which is definitionally the required function.
    exact hf'.comp hmap hmaps
  · -- Fixing the third variable at z gives a continuous function of (x, y).
    intro z hz
    apply (tIII_0_0a a₁ b₁ a₂ b₂ (fun x y => f x y z)).2
    -- The map (x, y) ↦ (x, y, z) is continuous.
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2, z))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := by
      fun_prop
    -- The map sends the rectangle into the box.
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1, p.2, z))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
      intro p hp
      obtain ⟨hx, hy⟩ := hp
      exact ⟨hx, hy, hz⟩
    -- Composing gives the restriction, which is definitionally the required function.
    exact hf'.comp hmap hmaps
end P_tIII_0_8
alias tIII_0_8 := P_tIII_0_8.tIII_0_8

/- III.0.11: Sums and products of functions with continuous partial derivatives -/
namespace P_tIII_0_11
theorem tIII_0_11 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy g gx gy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (hg : C1On U g gx gy) : C1On U (fun x y => f x y + g x y) (fun x y => fx x y + gx x y) (fun x y => fy x y + gy x y) ∧ C1On U (fun x y => f x y * g x y) (fun x y => fx x y * g x y + f x y * gx x y) (fun x y => fy x y * g x y + f x y * gy x y) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    rcases hf x y h with ⟨hfx, hfy, hfxc, hfyc⟩
    rcases hg x y h with ⟨hgx, hgy, hgxc, hgyc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact t4_1_4a Set.univ (fun s => f s y) (fun s => g s y) x (fx x y) (gx x y) hfx hgx
    · exact t4_1_4a Set.univ (fun s => f x s) (fun s => g x s) y (fy x y) (gy x y) hfy hgy
    · -- The first partial derivatives have continuous sum.
      apply ((tIII_0_0c).1 (fun a b => fx a b + gx a b) x y).mpr
      have h1 : ContinuousAt (fun p : ℝ × ℝ => fx p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 fx x y).mp hfxc
      have h2 : ContinuousAt (fun p : ℝ × ℝ => gx p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 gx x y).mp hgxc
      exact ContinuousAt.add h1 h2
    · -- The second partial derivatives have continuous sum.
      apply ((tIII_0_0c).1 (fun a b => fy a b + gy a b) x y).mpr
      have h1 : ContinuousAt (fun p : ℝ × ℝ => fy p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 fy x y).mp hfyc
      have h2 : ContinuousAt (fun p : ℝ × ℝ => gy p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 gy x y).mp hgyc
      exact ContinuousAt.add h1 h2
  · intro x y h
    rcases hf x y h with ⟨hfx, hfy, hfxc, hfyc⟩
    rcases hg x y h with ⟨hgx, hgy, hgxc, hgyc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact t4_1_4b Set.univ (fun s => f s y) (fun s => g s y) x (fx x y) (gx x y) hfx hgx
    · exact t4_1_4b Set.univ (fun s => f x s) (fun s => g x s) y (fy x y) (gy x y) hfy hgy
    · -- The first product-rule expression is continuous.
      apply ((tIII_0_0c).1 (fun a b => fx a b * g a b + f a b * gx a b) x y).mpr
      have hfxc' : ContinuousAt (fun p : ℝ × ℝ => fx p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 fx x y).mp hfxc
      have hgxc' : ContinuousAt (fun p : ℝ × ℝ => gx p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 gx x y).mp hgxc
      have hfc : Cts2 f x y := tIII_0_4a U hU f fx fy hf x y h
      have hgc : Cts2 g x y := tIII_0_4a U hU g gx gy hg x y h
      have hfc' : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 f x y).mp hfc
      have hgc' : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 g x y).mp hgc
      exact ContinuousAt.add (ContinuousAt.mul hfxc' hgc') (ContinuousAt.mul hfc' hgxc')
    · -- The second product-rule expression is continuous.
      apply ((tIII_0_0c).1 (fun a b => fy a b * g a b + f a b * gy a b) x y).mpr
      have hfyc' : ContinuousAt (fun p : ℝ × ℝ => fy p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 fy x y).mp hfyc
      have hgyc' : ContinuousAt (fun p : ℝ × ℝ => gy p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 gy x y).mp hgyc
      have hfc : Cts2 f x y := tIII_0_4a U hU f fx fy hf x y h
      have hgc : Cts2 g x y := tIII_0_4a U hU g gx gy hg x y h
      have hfc' : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 f x y).mp hfc
      have hgc' : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (x, y) :=
        ((tIII_0_0c).1 g x y).mp hgc
      exact ContinuousAt.add (ContinuousAt.mul hfyc' hgc') (ContinuousAt.mul hfc' hgyc')
end P_tIII_0_11
alias tIII_0_11 := P_tIII_0_11.tIII_0_11

/- III.0.12: The same in space -/
namespace P_tIII_0_12
theorem tIII_0_12 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f fx fy fz g gx gy gz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (hg : C1On3 U g gx gy gz) : C1On3 U (fun x y z => f x y z + g x y z) (fun x y z => fx x y z + gx x y z) (fun x y z => fy x y z + gy x y z) (fun x y z => fz x y z + gz x y z) ∧ C1On3 U (fun x y z => f x y z * g x y z) (fun x y z => fx x y z * g x y z + f x y z * gx x y z) (fun x y z => fy x y z * g x y z + f x y z * gy x y z) (fun x y z => fz x y z * g x y z + f x y z * gz x y z) := by
  -- Continuity of a sum of two functions at a point (via the epsilon-delta/ContinuousAt equivalence).
  have cts_add : ∀ (a b : ℝ → ℝ → ℝ → ℝ) (p q r : ℝ), Cts3 a p q r → Cts3 b p q r →
      Cts3 (fun x y z => a x y z + b x y z) p q r := by
    intro a b p q r ha hb
    have h1 := ((tIII_0_0c).2 a p q r).1 ha
    have h2 := ((tIII_0_0c).2 b p q r).1 hb
    exact ((tIII_0_0c).2 (fun x y z => a x y z + b x y z) p q r).2 (h1.add h2)
  -- Continuity of a product of two functions at a point.
  have cts_mul : ∀ (a b : ℝ → ℝ → ℝ → ℝ) (p q r : ℝ), Cts3 a p q r → Cts3 b p q r →
      Cts3 (fun x y z => a x y z * b x y z) p q r := by
    intro a b p q r ha hb
    have h1 := ((tIII_0_0c).2 a p q r).1 ha
    have h2 := ((tIII_0_0c).2 b p q r).1 hb
    exact ((tIII_0_0c).2 (fun x y z => a x y z * b x y z) p q r).2 (h1.mul h2)
  constructor
  · -- Sum: each partial derivative is the sum of partial derivatives, and each partial is continuous.
    intro x y z h
    rcases hf x y z h with ⟨hfxd, hfyd, hfzd, hfxc, hfyc, hfzc⟩
    rcases hg x y z h with ⟨hgxd, hgyd, hgzd, hgxc, hgyc, hgzc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- The x-partial of the sum is fx + gx.
    · exact t4_1_4a Set.univ (fun s => f s y z) (fun s => g s y z) x (fx x y z) (gx x y z) hfxd hgxd
    -- The y-partial of the sum is fy + gy.
    · exact t4_1_4a Set.univ (fun s => f x s z) (fun s => g x s z) y (fy x y z) (gy x y z) hfyd hgyd
    -- The z-partial of the sum is fz + gz.
    · exact t4_1_4a Set.univ (fun s => f x y s) (fun s => g x y s) z (fz x y z) (gz x y z) hfzd hgzd
    -- The x-partial fx + gx is continuous.
    · exact cts_add fx gx x y z hfxc hgxc
    -- The y-partial fy + gy is continuous.
    · exact cts_add fy gy x y z hfyc hgyc
    -- The z-partial fz + gz is continuous.
    · exact cts_add fz gz x y z hfzc hgzc
  · -- Product: each partial derivative follows the product rule, and each is continuous.
    intro x y z h
    rcases hf x y z h with ⟨hfxd, hfyd, hfzd, hfxc, hfyc, hfzc⟩
    rcases hg x y z h with ⟨hgxd, hgyd, hgzd, hgxc, hgyc, hgzc⟩
    -- f and g are continuous at (x, y, z).
    have hfct : Cts3 f x y z := tIII_0_5a U hU f fx fy fz hf x y z h
    have hgct : Cts3 g x y z := tIII_0_5a U hU g gx gy gz hg x y z h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- The x-partial of the product obeys the product rule.
    · exact t4_1_4b Set.univ (fun s => f s y z) (fun s => g s y z) x (fx x y z) (gx x y z) hfxd hgxd
    -- The y-partial of the product obeys the product rule.
    · exact t4_1_4b Set.univ (fun s => f x s z) (fun s => g x s z) y (fy x y z) (gy x y z) hfyd hgyd
    -- The z-partial of the product obeys the product rule.
    · exact t4_1_4b Set.univ (fun s => f x y s) (fun s => g x y s) z (fz x y z) (gz x y z) hfzd hgzd
    -- The x-partial fx*g + f*gx is continuous, as a sum of products of continuous functions.
    · exact cts_add (fun x y z => fx x y z * g x y z) (fun x y z => f x y z * gx x y z) x y z
        (cts_mul fx g x y z hfxc hgct) (cts_mul f gx x y z hfct hgxc)
    -- The y-partial fy*g + f*gy is continuous.
    · exact cts_add (fun x y z => fy x y z * g x y z) (fun x y z => f x y z * gy x y z) x y z
        (cts_mul fy g x y z hfyc hgct) (cts_mul f gy x y z hfct hgyc)
    -- The z-partial fz*g + f*gz is continuous.
    · exact cts_add (fun x y z => fz x y z * g x y z) (fun x y z => f x y z * gz x y z) x y z
        (cts_mul fz g x y z hfzc hgct) (cts_mul f gz x y z hfct hgzc)
end P_tIII_0_12
alias tIII_0_12 := P_tIII_0_12.tIII_0_12

/- III.1.1: Lower sums do not exceed upper sums -/
namespace P_tIII_1_1
theorem tIII_1_1 (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (P : Partition a b) (Q : Partition c d) : lowerSum2 f P Q ≤ upperSum2 f P Q := by
  rcases hf with ⟨K, hK⟩
  -- Each cell contains the value at its lower-left corner.
  have hcell :
      ∀ x ∈ P.points.erase b, ∀ y ∈ Q.points.erase d,
        sInf (vals2 f x (P.next x) y (Q.next y)) ≤
          sSup (vals2 f x (P.next x) y (Q.next y)) := by
    intro x hx y hy
    -- The points lie in their respective partitions.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    -- The next points lie above the current points and within the intervals.
    have hpx := t6_0_1 a b P x hx
    have hqy := t6_0_1 c d Q y hy
    -- The current points are in the original intervals.
    have hax : a ≤ x := (P.subset x hxmem).1
    have hcy : c ≤ y := (Q.subset y hymem).1
    -- The next points are also in the original intervals.
    have hxb : P.next x ≤ b := hpx.2.2.1
    have hyd : Q.next y ≤ d := hqy.2.2.1
    -- The lower-left corner is among the cell values.
    have hmem : f x y ∈ vals2 f x (P.next x) y (Q.next y) := by
      change ∃ u ∈ Set.Icc x (P.next x), ∃ v ∈ Set.Icc y (Q.next y), f x y = f u v
      exact ⟨x, ⟨le_rfl, le_of_lt hpx.2.1⟩, y, ⟨le_rfl, le_of_lt hqy.2.1⟩, rfl⟩
    -- The set of values in the cell is nonempty.
    have hnon : (vals2 f x (P.next x) y (Q.next y)).Nonempty :=
      ⟨f x y, hmem⟩
    -- Every value in the cell is bounded above.
    have hbdd : BddAbove (vals2 f x (P.next x) y (Q.next y)) := by
      refine ⟨K, ?_⟩
      intro z hz
      change ∃ u ∈ Set.Icc x (P.next x), ∃ v ∈ Set.Icc y (Q.next y), z = f u v at hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      -- These cell coordinates lie in the original rectangle.
      have huab : u ∈ Set.Icc a b :=
        ⟨le_trans hax hu.1, le_trans hu.2 hxb⟩
      have hvcd : v ∈ Set.Icc c d :=
        ⟨le_trans hcy hv.1, le_trans hv.2 hyd⟩
      -- The absolute-value bound implies an upper bound on the value.
      have hbound := hK u huab v hvcd
      exact le_trans (le_abs_self (f u v)) hbound
    -- Every value in the cell is bounded below.
    have hbelow : BddBelow (vals2 f x (P.next x) y (Q.next y)) := by
      refine ⟨-K, ?_⟩
      intro z hz
      change ∃ u ∈ Set.Icc x (P.next x), ∃ v ∈ Set.Icc y (Q.next y), z = f u v at hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      -- These cell coordinates lie in the original rectangle.
      have huab : u ∈ Set.Icc a b :=
        ⟨le_trans hax hu.1, le_trans hu.2 hxb⟩
      have hvcd : v ∈ Set.Icc c d :=
        ⟨le_trans hcy hv.1, le_trans hv.2 hyd⟩
      -- The absolute-value bound implies a lower bound on the value.
      have hbound := hK u huab v hvcd
      exact le_trans (le_trans (neg_le_neg hbound) (neg_abs_le (f u v))) (le_rfl)
    -- The infimum is below this cell value.
    have hinf : sInf (vals2 f x (P.next x) y (Q.next y)) ≤ f x y :=
      csInf_le hbelow hmem
    -- This cell value is below the supremum.
    have hsup : f x y ≤ sSup (vals2 f x (P.next x) y (Q.next y)) :=
      le_csSup hbdd hmem
    exact le_trans hinf hsup
  -- Each cell has nonnegative area.
  have hterm :
      ∀ x ∈ P.points.erase b, ∀ y ∈ Q.points.erase d,
        sInf (vals2 f x (P.next x) y (Q.next y)) *
            ((P.next x - x) * (Q.next y - y)) ≤
          sSup (vals2 f x (P.next x) y (Q.next y)) *
            ((P.next x - x) * (Q.next y - y)) := by
    intro x hx y hy
    -- The next points are strictly larger than the current points.
    have hpx := t6_0_1 a b P x hx
    have hqy := t6_0_1 c d Q y hy
    -- The product of the side lengths is nonnegative.
    have harea : 0 ≤ (P.next x - x) * (Q.next y - y) :=
      mul_nonneg (sub_nonneg.mpr hpx.2.1.le) (sub_nonneg.mpr hqy.2.1.le)
    exact mul_le_mul_of_nonneg_right (hcell x hx y hy) harea
  -- Summing the cell inequalities gives the inequality of the sums.
  unfold lowerSum2 upperSum2
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  exact hterm x hx y hy
end P_tIII_1_1
alias tIII_1_1 := P_tIII_1_1.tIII_1_1

/- III.1.0a: The integral depends only on the values on the interval -/
namespace P_tIII_1_0a
lemma lowerSum_congr_interval (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) (P : Partition a b) :
    lowerSum f P = lowerSum g P := by
  unfold lowerSum
  apply Finset.sum_congr rfl
  intro x hx
  -- The summation point lies in the partition.
  have hxP : x ∈ P.points := (Finset.mem_erase.mp hx).2
  -- The next point lies in the interval.
  have hnext := t6_0_1 a b P x hx
  -- Both endpoints of the subinterval lie in [a, b].
  have hxbounds : a ≤ x ∧ x ≤ b := P.subset x hxP
  have hnextbounds : a ≤ P.next x ∧ P.next x ≤ b :=
    P.subset (P.next x) hnext.1
  -- The two functions have the same image on this subinterval.
  have himage :
      f '' Set.Icc x (P.next x) = g '' Set.Icc x (P.next x) := by
    apply Set.image_congr
    intro y hy
    apply h y
    exact ⟨le_trans hxbounds.1 hy.1, le_trans hy.2 hnextbounds.2⟩
  rw [himage]

lemma upperSum_congr_interval (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) (P : Partition a b) :
    upperSum f P = upperSum g P := by
  unfold upperSum
  apply Finset.sum_congr rfl
  intro x hx
  -- The summation point lies in the partition.
  have hxP : x ∈ P.points := (Finset.mem_erase.mp hx).2
  -- The next point lies in the interval.
  have hnext := t6_0_1 a b P x hx
  -- Both endpoints of the subinterval lie in [a, b].
  have hxbounds : a ≤ x ∧ x ≤ b := P.subset x hxP
  have hnextbounds : a ≤ P.next x ∧ P.next x ≤ b :=
    P.subset (P.next x) hnext.1
  -- The two functions have the same image on this subinterval.
  have himage :
      f '' Set.Icc x (P.next x) = g '' Set.Icc x (P.next x) := by
    apply Set.image_congr
    intro y hy
    apply h y
    exact ⟨le_trans hxbounds.1 hy.1, le_trans hy.2 hnextbounds.2⟩
  rw [himage]

lemma lowerInt_congr_interval (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) :
    lowerInt a b f = lowerInt a b g := by
  unfold lowerInt
  apply iSup_congr
  intro P
  exact lowerSum_congr_interval a b f g h P

lemma upperInt_congr_interval (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) :
    upperInt a b f = upperInt a b g := by
  unfold upperInt
  apply iInf_congr
  intro P
  exact upperSum_congr_interval a b f g h P

theorem tIII_1_0a (a b : ℝ) (f g : ℝ → ℝ) (h : ∀ x ∈ Set.Icc a b, f x = g x) : (Integrable a b f ↔ Integrable a b g) ∧ integral a b f = integral a b g := by
  -- Step 1: the lower Darboux integrals of f and g agree.
  have hL : lowerInt a b f = lowerInt a b g := lowerInt_congr_interval a b f g h
  -- Step 2: the upper Darboux integrals of f and g agree.
  have hU : upperInt a b f = upperInt a b g := upperInt_congr_interval a b f g h
  -- Step 3: boundedness of f on [a, b] transfers to g, since they agree there.
  have hBf : BddOn a b f → BddOn a b g := by
    intro hb
    unfold BddOn at hb ⊢
    rcases hb with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro x hx
    rw [← h x hx]
    exact hK x hx
  -- Step 4: boundedness of g on [a, b] transfers to f.
  have hBg : BddOn a b g → BddOn a b f := by
    intro hb
    unfold BddOn at hb ⊢
    rcases hb with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro x hx
    rw [h x hx]
    exact hK x hx
  -- Step 5: integrability of f and g are equivalent, using Steps 1 to 4.
  have hiff : Integrable a b f ↔ Integrable a b g := by
    unfold Integrable
    constructor
    · intro hf
      rcases hf with ⟨hbf, hIf⟩
      refine ⟨hBf hbf, ?_⟩
      rw [← hL, ← hU]
      exact hIf
    · intro hg
      rcases hg with ⟨hbg, hIg⟩
      refine ⟨hBg hbg, ?_⟩
      rw [hL, hU]
      exact hIg
  -- Step 6: the integrals are both the lower Darboux integral, which agree by Step 1.
  refine ⟨hiff, ?_⟩
  unfold integral
  exact hL
end P_tIII_1_0a
alias tIII_1_0a := P_tIII_1_0a.tIII_1_0a

/- III.1.0b: The integral of a difference -/
namespace P_tIII_1_0b
theorem tIII_1_0b (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) : Integrable a b (fun x => f x - g x) ∧ integral a b (fun x => f x - g x) = integral a b f - integral a b g := by
  -- The scalar multiple of g by -1 is integrable, and its integral is -1 times the integral of g.
  have hneg : Integrable a b (fun x => (-1) * g x) ∧
      integral a b (fun x => (-1) * g x) = (-1) * integral a b g :=
    t6_4_1b a b (-1) hab g hg
  -- Adding this scalar multiple to f gives an integrable sum whose integral splits into two parts.
  have hsum : Integrable a b (fun x => f x + (-1) * g x) ∧
      integral a b (fun x => f x + (-1) * g x) =
        integral a b f + integral a b (fun x => (-1) * g x) :=
    t6_4_1a a b hab f (fun x => (-1) * g x) hf hneg.1
  -- f x - g x equals f x + (-1) * g x for every x, so the two functions are equal.
  have hfun : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by
    funext x
    ring
  -- Rewrite the goal using this equality of functions.
  rw [hfun]
  -- Integrability of the difference follows from the sum.
  refine ⟨hsum.1, ?_⟩
  -- Expand the integral of the sum, then substitute the integral of (-1) * g.
  rw [hsum.2, hneg.2]
  -- The remaining identity is pure arithmetic.
  ring
end P_tIII_1_0b
alias tIII_1_0b := P_tIII_1_0b.tIII_1_0b

/- III.1.0: The double integral depends only on the values on the rectangle -/
namespace P_tIII_1_0
lemma vals2_eq_of_eq_on_rect (a b c d : ℝ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y = g x y)
    (P : Partition a b) (Q : Partition c d)
    (x : ℝ) (hx : x ∈ P.points.erase b)
    (y : ℝ) (hy : y ∈ Q.points.erase d) :
    vals2 f x (P.next x) y (Q.next y) =
      vals2 g x (P.next x) y (Q.next y) := by
  -- The left endpoints belong to their partitions.
  have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
  have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
  -- The next points lie within the respective intervals.
  have hxnext := t6_0_1 a b P x hx
  have hynext := t6_0_1 c d Q y hy
  -- Points in the first cell lie in the full first interval.
  have hab : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a b := by
    intro u hu
    exact ⟨le_trans (P.subset x hxmem).1 hu.1, le_trans hu.2 hxnext.2.2.1⟩
  -- Points in the second cell lie in the full second interval.
  have hcd : ∀ v ∈ Set.Icc y (Q.next y), v ∈ Set.Icc c d := by
    intro v hv
    exact ⟨le_trans (Q.subset y hymem).1 hv.1, le_trans hv.2 hynext.2.2.1⟩
  -- Each value of either function on the cell is a value of the other.
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, h u (hab u hu) v (hcd v hv)⟩
  · rintro ⟨u, hu, v, hv, hz⟩
    exact ⟨u, hu, v, hv, hz.trans (h u (hab u hu) v (hcd v hv)).symm⟩

lemma lowerSum2_eq_of_eq_on_rect (a b c d : ℝ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y = g x y)
    (P : Partition a b) (Q : Partition c d) :
    lowerSum2 f P Q = lowerSum2 g P Q := by
  -- The value sets agree on every cell.
  unfold lowerSum2
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [vals2_eq_of_eq_on_rect a b c d f g h P Q x hx y hy]

lemma upperSum2_eq_of_eq_on_rect (a b c d : ℝ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y = g x y)
    (P : Partition a b) (Q : Partition c d) :
    upperSum2 f P Q = upperSum2 g P Q := by
  -- The value sets agree on every cell.
  unfold upperSum2
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [vals2_eq_of_eq_on_rect a b c d f g h P Q x hx y hy]

theorem tIII_1_0 (a b c d : ℝ) (f g : ℝ → ℝ → ℝ) (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y = g x y) : (Integrable2 a b c d f ↔ Integrable2 a b c d g) ∧ integral2 a b c d f = integral2 a b c d g := by
  -- Boundedness transfers because the functions agree on the rectangle.
  have hbdd : Bdd2 a b c d f ↔ Bdd2 a b c d g := by
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨K, ?_⟩
      intro x hx y hy
      rw [← h x hx y hy]
      exact hK x hx y hy
    · rintro ⟨K, hK⟩
      refine ⟨K, ?_⟩
      intro x hx y hy
      rw [h x hx y hy]
      exact hK x hx y hy
  -- The lower double integrals agree because all lower sums agree.
  have hlower : lowerInt2 a b c d f = lowerInt2 a b c d g := by
    unfold lowerInt2
    apply iSup_congr
    intro p
    exact lowerSum2_eq_of_eq_on_rect a b c d f g h p.1 p.2
  -- The upper double integrals agree because all upper sums agree.
  have hupper : upperInt2 a b c d f = upperInt2 a b c d g := by
    unfold upperInt2
    apply iInf_congr
    intro p
    exact upperSum2_eq_of_eq_on_rect a b c d f g h p.1 p.2
  constructor
  · -- Integrability transfers by boundedness and equality of the integrals.
    change (Bdd2 a b c d f ∧ lowerInt2 a b c d f = upperInt2 a b c d f) ↔
      (Bdd2 a b c d g ∧ lowerInt2 a b c d g = upperInt2 a b c d g)
    constructor
    · rintro ⟨hf, hfeq⟩
      refine ⟨hbdd.mp hf, ?_⟩
      calc
        lowerInt2 a b c d g = lowerInt2 a b c d f := hlower.symm
        _ = upperInt2 a b c d f := hfeq
        _ = upperInt2 a b c d g := hupper
    · rintro ⟨hg, hgeq⟩
      refine ⟨hbdd.mpr hg, ?_⟩
      calc
        lowerInt2 a b c d f = lowerInt2 a b c d g := hlower
        _ = upperInt2 a b c d g := hgeq
        _ = upperInt2 a b c d f := hupper.symm
  · -- The double integrals are the corresponding lower double integrals.
    change lowerInt2 a b c d f = lowerInt2 a b c d g
    exact hlower
end P_tIII_1_0
alias tIII_1_0 := P_tIII_1_0.tIII_1_0

/- III.1.2a: One column of a double sum and the inner integral -/
namespace P_tIII_1_2a
theorem tIII_1_2a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (x x' : ℝ) (hx : a ≤ x) (hx' : x' ≤ b) (u : ℝ) (hu : u ∈ Set.Icc x x') (hs : Integrable c d (f u)) (Q : Partition c d) : ∑ y ∈ Q.points.erase d, sInf (vals2 f x x' y (Q.next y)) * (Q.next y - y) ≤ integral c d (f u) ∧ integral c d (f u) ≤ ∑ y ∈ Q.points.erase d, sSup (vals2 f x x' y (Q.next y)) * (Q.next y - y) := by
  rcases hf with ⟨K, hK⟩
  -- Compare the lower summands of the rectangle with the lower sum of f u.
  have hlower : (∑ y ∈ Q.points.erase d, sInf (vals2 f x x' y (Q.next y)) * (Q.next y - y)) ≤ lowerSum (f u) Q := by
    apply Finset.sum_le_sum
    intro y hy
    have hyPts : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    rcases t6_0_1 c d Q y hy with ⟨_, hnext, hnextd, _⟩
    -- The rectangle values form a nonempty set.
    have hvals_ne : (vals2 f x x' y (Q.next y)).Nonempty := by
      refine ⟨f x y, ?_⟩
      exact ⟨x, ⟨le_rfl, hu.1.trans hu.2⟩, y, ⟨le_rfl, hnext.le⟩, rfl⟩
    -- The inner image is nonempty.
    have himage_ne : (f u '' Set.Icc y (Q.next y)).Nonempty := by
      refine ⟨f u y, ?_⟩
      exact ⟨y, ⟨le_rfl, hnext.le⟩, rfl⟩
    -- Every rectangle value has absolute value at most K.
    have hvals_abs : ∀ z ∈ vals2 f x x' y (Q.next y), |z| ≤ K := by
      intro z hz
      rcases hz with ⟨w, hw, v, hv, rfl⟩
      have hwab : w ∈ Set.Icc a b := ⟨hx.trans hw.1, hw.2.trans hx'⟩
      have hvcd : v ∈ Set.Icc c d :=
        ⟨(Q.subset y hyPts).1.trans hv.1, hv.2.trans hnextd⟩
      exact hK w hwab v hvcd
    -- The rectangle values are bounded below.
    have hbdd_below : BddBelow (vals2 f x x' y (Q.next y)) :=
      ⟨-K, fun z hz => (abs_le.mp (hvals_abs z hz)).1⟩
    -- The infimum over the rectangle is at most the infimum over the inner image.
    have hinf : sInf (vals2 f x x' y (Q.next y)) ≤ sInf (f u '' Set.Icc y (Q.next y)) := by
      apply le_csInf himage_ne
      intro z hz
      rcases hz with ⟨v, hv, rfl⟩
      exact csInf_le hbdd_below ⟨u, hu, v, hv, rfl⟩
    exact mul_le_mul_of_nonneg_right hinf (sub_nonneg.mpr hnext.le)
  -- Compare the upper summands of the rectangle with the upper sum of f u.
  have hupper : upperSum (f u) Q ≤ (∑ y ∈ Q.points.erase d, sSup (vals2 f x x' y (Q.next y)) * (Q.next y - y)) := by
    apply Finset.sum_le_sum
    intro y hy
    have hyPts : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    rcases t6_0_1 c d Q y hy with ⟨_, hnext, hnextd, _⟩
    -- The rectangle values form a nonempty set.
    have hvals_ne : (vals2 f x x' y (Q.next y)).Nonempty := by
      refine ⟨f x y, ?_⟩
      exact ⟨x, ⟨le_rfl, hu.1.trans hu.2⟩, y, ⟨le_rfl, hnext.le⟩, rfl⟩
    -- The inner image is nonempty.
    have himage_ne : (f u '' Set.Icc y (Q.next y)).Nonempty := by
      refine ⟨f u y, ?_⟩
      exact ⟨y, ⟨le_rfl, hnext.le⟩, rfl⟩
    -- Every rectangle value has absolute value at most K.
    have hvals_abs : ∀ z ∈ vals2 f x x' y (Q.next y), |z| ≤ K := by
      intro z hz
      rcases hz with ⟨w, hw, v, hv, rfl⟩
      have hwab : w ∈ Set.Icc a b := ⟨hx.trans hw.1, hw.2.trans hx'⟩
      have hvcd : v ∈ Set.Icc c d :=
        ⟨(Q.subset y hyPts).1.trans hv.1, hv.2.trans hnextd⟩
      exact hK w hwab v hvcd
    -- The rectangle values are bounded above.
    have hbdd_above : BddAbove (vals2 f x x' y (Q.next y)) :=
      ⟨K, fun z hz => (abs_le.mp (hvals_abs z hz)).2⟩
    -- The supremum over the inner image is at most the supremum over the rectangle.
    have hsup : sSup (f u '' Set.Icc y (Q.next y)) ≤ sSup (vals2 f x x' y (Q.next y)) := by
      apply csSup_le himage_ne
      intro z hz
      rcases hz with ⟨v, hv, rfl⟩
      exact le_csSup hbdd_above ⟨u, hu, v, hv, rfl⟩
    exact mul_le_mul_of_nonneg_right hsup (sub_nonneg.mpr hnext.le)
  -- The lower sum of f u is bounded above by the family of lower sums, so by the lower integral.
  have hbddL : BddAbove (Set.range fun P : Partition c d => lowerSum (f u) P) :=
    ⟨upperSum (f u) Q, fun z hz => by
      obtain ⟨P, rfl⟩ := hz
      exact t6_1_3 c d (f u) hs.1 P Q⟩
  have hlowerInt : lowerSum (f u) Q ≤ lowerInt c d (f u) := le_ciSup hbddL Q
  -- The upper integral is bounded above by the upper sum of Q, using the lower sum of Q as a lower bound.
  have hbddU : BddBelow (Set.range fun P : Partition c d => upperSum (f u) P) :=
    ⟨lowerSum (f u) Q, fun z hz => by
      obtain ⟨P, rfl⟩ := hz
      exact t6_1_3 c d (f u) hs.1 Q P⟩
  have hupperInt : upperInt c d (f u) ≤ upperSum (f u) Q := ciInf_le hbddU Q
  constructor
  · calc
      (∑ y ∈ Q.points.erase d, sInf (vals2 f x x' y (Q.next y)) * (Q.next y - y)) ≤ lowerSum (f u) Q := hlower
      _ ≤ integral c d (f u) := hlowerInt
  · calc
      integral c d (f u) = upperInt c d (f u) := hs.2
      _ ≤ upperSum (f u) Q := hupperInt
      _ ≤ (∑ y ∈ Q.points.erase d, sSup (vals2 f x x' y (Q.next y)) * (Q.next y - y)) := hupper
end P_tIII_1_2a
alias tIII_1_2a := P_tIII_1_2a.tIII_1_2a

/- III.1.2: Double sums and the sums of the inner integral -/
namespace P_tIII_1_2
-- The lower Darboux sum of the double sum is at most the lower sum of the inner integrals, term by term over the outer partition intervals.

theorem tIII_1_2 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hs : ∀ x ∈ Set.Icc a b, Integrable c d (f x)) (P : Partition a b) (Q : Partition c d) : lowerSum2 f P Q ≤ lowerSum (fun x => integral c d (f x)) P ∧ upperSum (fun x => integral c d (f x)) P ≤ upperSum2 f P Q := by
  constructor
  · -- Compare the lower double sum with the lower sum of inner integrals, one outer interval at a time.
    unfold lowerSum2 lowerSum
    apply Finset.sum_le_sum
    intro x hx
    -- Facts about the next partition point after x.
    have hparts := t6_0_1 a b P x hx
    have hlt : x < P.next x := hparts.2.1
    have hnextle : P.next x ≤ b := hparts.2.2.1
    -- The left endpoint x lies in [a, b].
    have hxab : a ≤ x := (P.subset x (Finset.mem_of_mem_erase hx)).1
    -- The interval width is nonnegative.
    have hwidth : 0 ≤ P.next x - x := by linarith
    -- Pull the width out of the inner sum of the lower double sum.
    have hL : (∑ y ∈ Q.points.erase d, sInf (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)))
        = (∑ y ∈ Q.points.erase d, sInf (vals2 f x (P.next x) y (Q.next y)) * (Q.next y - y)) * (P.next x - x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hL]
    -- Reduce to comparing the inner lower sum with the infimum of the inner integrals.
    refine mul_le_mul_of_nonneg_right ?_ hwidth
    refine le_csInf ?_ ?_
    · -- The image of the interval [x, P.next x] is nonempty.
      exact ⟨_, Set.mem_image_of_mem (fun u : ℝ => integral c d (f u))
        (show x ∈ Set.Icc x (P.next x) from ⟨le_refl x, hlt.le⟩)⟩
    · -- Every inner integral dominates the inner lower sum.
      rintro z ⟨u, hu, rfl⟩
      exact (tIII_1_2a a b c d f hf x (P.next x) hxab hnextle u hu
        (hs u ⟨le_trans hxab hu.1, le_trans hu.2 hnextle⟩) Q).1
  · -- Compare the upper sum of inner integrals with the upper double sum, one outer interval at a time.
    unfold upperSum upperSum2
    apply Finset.sum_le_sum
    intro x hx
    -- Facts about the next partition point after x.
    have hparts := t6_0_1 a b P x hx
    have hlt : x < P.next x := hparts.2.1
    have hnextle : P.next x ≤ b := hparts.2.2.1
    -- The left endpoint x lies in [a, b].
    have hxab : a ≤ x := (P.subset x (Finset.mem_of_mem_erase hx)).1
    -- The interval width is nonnegative.
    have hwidth : 0 ≤ P.next x - x := by linarith
    -- Pull the width out of the inner sum of the upper double sum.
    have hU : (∑ y ∈ Q.points.erase d, sSup (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)))
        = (∑ y ∈ Q.points.erase d, sSup (vals2 f x (P.next x) y (Q.next y)) * (Q.next y - y)) * (P.next x - x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hU]
    -- Reduce to comparing the supremum of the inner integrals with the inner upper sum.
    refine mul_le_mul_of_nonneg_right ?_ hwidth
    refine csSup_le ?_ ?_
    · -- The image of the interval [x, P.next x] is nonempty.
      exact ⟨_, Set.mem_image_of_mem (fun u : ℝ => integral c d (f u))
        (show x ∈ Set.Icc x (P.next x) from ⟨le_refl x, hlt.le⟩)⟩
    · -- Every inner integral is at most the inner upper sum.
      rintro z ⟨u, hu, rfl⟩
      exact (tIII_1_2a a b c d f hf x (P.next x) hxab hnextle u hu
        (hs u ⟨le_trans hxab hu.1, le_trans hu.2 hnextle⟩) Q).2
end P_tIII_1_2
alias tIII_1_2 := P_tIII_1_2.tIII_1_2

/- III.1.5b: The areas of a grid add up -/
namespace P_tIII_1_5b
theorem tIII_1_5b (a b c d : ℝ) (P : Partition a b) (Q : Partition c d) : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d, (P.next x - x) * (Q.next y - y) = (b - a) * (d - c) := by
  -- The increments of P sum to the length of its interval.
  have hP : ∑ x ∈ P.points.erase b, (P.next x - x) = b - a := by
    simpa using t6_0_2 a b P (fun t : ℝ => t)
  -- The increments of Q sum to the length of its interval.
  have hQ : ∑ y ∈ Q.points.erase d, (Q.next y - y) = d - c := by
    simpa using t6_0_2 c d Q (fun t : ℝ => t)
  -- The double sum of products equals the product of the two sums.
  have key : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d, (P.next x - x) * (Q.next y - y)
      = (∑ x ∈ P.points.erase b, (P.next x - x)) * (∑ y ∈ Q.points.erase d, (Q.next y - y)) := by
    -- Split the product of sums: a sum times a fixed number is a sum of products.
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    -- Pull the fixed factor (P.next x - x) inside the inner sum.
    rw [Finset.mul_sum]
  -- Substitute the two length identities to finish.
  rw [key, hP, hQ]
end P_tIII_1_5b
alias tIII_1_5b := P_tIII_1_5b.tIII_1_5b

/- III.1.4a: The double integral lies between all lower and upper sums -/
namespace P_tIII_1_4a
theorem tIII_1_4a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (P : Partition a b) (Q : Partition c d) : lowerSum2 f P Q ≤ integral2 a b c d f ∧ integral2 a b c d f ≤ upperSum2 f P Q := by
  -- Unpack the boundedness bound K and the equality of lower and upper double integrals.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K := hf.1
  have heq : lowerInt2 a b c d f = upperInt2 a b c d f := hf.2
  -- The intervals are nonempty, since a and b (resp. c and d) are points of partitions.
  have hab : a ≤ b := (P.subset b P.right_mem).1
  have hcd : c ≤ d := (Q.subset d Q.right_mem).1
  -- K is nonnegative, because it bounds |f a c|.
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK a ⟨le_rfl, hab⟩ c ⟨le_rfl, hcd⟩)
  -- Each lower Darboux value on a cell is at most K.
  have hcell_low : ∀ (P' : Partition a b) (Q' : Partition c d), ∀ x ∈ P'.points.erase b, ∀ y ∈ Q'.points.erase d,
      sInf (vals2 f x (P'.next x) y (Q'.next y)) ≤ K := by
    intro P' Q' x hx y hy
    have hxm : x ∈ P'.points := (Finset.mem_erase.mp hx).2
    have hym : y ∈ Q'.points := (Finset.mem_erase.mp hy).2
    obtain ⟨_, hltx, hxn, _⟩ := t6_0_1 a b P' x hx
    obtain ⟨_, hlty, hyn, _⟩ := t6_0_1 c d Q' y hy
    have hxI : x ∈ Set.Icc a b := P'.subset x hxm
    have hyI : y ∈ Set.Icc c d := Q'.subset y hym
    have hmem : f x y ∈ vals2 f x (P'.next x) y (Q'.next y) :=
      ⟨x, ⟨le_rfl, hltx.le⟩, y, ⟨le_rfl, hlty.le⟩, rfl⟩
    have hbdd : BddBelow (vals2 f x (P'.next x) y (Q'.next y)) := by
      refine ⟨-K, ?_⟩
      rintro z ⟨u, hu, v, hv, rfl⟩
      have huI : u ∈ Set.Icc a b := ⟨le_trans hxI.1 hu.1, le_trans hu.2 hxn⟩
      have hvI : v ∈ Set.Icc c d := ⟨le_trans hyI.1 hv.1, le_trans hv.2 hyn⟩
      exact (abs_le.mp (hK u huI v hvI)).1
    exact le_trans (csInf_le hbdd hmem) (le_trans (le_abs_self _) (hK x hxI y hyI))
  -- Each upper Darboux value on a cell is at least -K.
  have hcell_up : ∀ (P' : Partition a b) (Q' : Partition c d), ∀ x ∈ P'.points.erase b, ∀ y ∈ Q'.points.erase d,
      -K ≤ sSup (vals2 f x (P'.next x) y (Q'.next y)) := by
    intro P' Q' x hx y hy
    have hxm : x ∈ P'.points := (Finset.mem_erase.mp hx).2
    have hym : y ∈ Q'.points := (Finset.mem_erase.mp hy).2
    obtain ⟨_, hltx, hxn, _⟩ := t6_0_1 a b P' x hx
    obtain ⟨_, hlty, hyn, _⟩ := t6_0_1 c d Q' y hy
    have hxI : x ∈ Set.Icc a b := P'.subset x hxm
    have hyI : y ∈ Set.Icc c d := Q'.subset y hym
    have hmem : f x y ∈ vals2 f x (P'.next x) y (Q'.next y) :=
      ⟨x, ⟨le_rfl, hltx.le⟩, y, ⟨le_rfl, hlty.le⟩, rfl⟩
    have hbdd : BddAbove (vals2 f x (P'.next x) y (Q'.next y)) := by
      refine ⟨K, ?_⟩
      rintro z ⟨u, hu, v, hv, rfl⟩
      have huI : u ∈ Set.Icc a b := ⟨le_trans hxI.1 hu.1, le_trans hu.2 hxn⟩
      have hvI : v ∈ Set.Icc c d := ⟨le_trans hyI.1 hv.1, le_trans hv.2 hyn⟩
      exact (abs_le.mp (hK u huI v hvI)).2
    exact le_trans (abs_le.mp (hK x hxI y hyI)).1 (le_csSup hbdd hmem)
  -- Every lower Darboux sum is at most K times the total area.
  have hlow : ∀ (P' : Partition a b) (Q' : Partition c d),
      lowerSum2 f P' Q' ≤ K * ((b - a) * (d - c)) := by
    intro P' Q'
    -- Compare termwise with K times the cell area.
    have h1 : lowerSum2 f P' Q' ≤ ∑ x ∈ P'.points.erase b, ∑ y ∈ Q'.points.erase d,
        K * ((P'.next x - x) * (Q'.next y - y)) := by
      unfold lowerSum2
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨_, hltx, _, _⟩ := t6_0_1 a b P' x hx
      obtain ⟨_, hlty, _, _⟩ := t6_0_1 c d Q' y hy
      have hnn : 0 ≤ (P'.next x - x) * (Q'.next y - y) :=
        mul_nonneg (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right (hcell_low P' Q' x hx y hy) hnn
    -- Pull K out of the double sum and use the area identity.
    have h2 : ∑ x ∈ P'.points.erase b, ∑ y ∈ Q'.points.erase d,
        K * ((P'.next x - x) * (Q'.next y - y)) = K * ((b - a) * (d - c)) := by
      rw [← tIII_1_5b a b c d P' Q', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
    exact h1.trans h2.le
  -- Every upper Darboux sum is at least -K times the total area.
  have hup : ∀ (P' : Partition a b) (Q' : Partition c d),
      (-K) * ((b - a) * (d - c)) ≤ upperSum2 f P' Q' := by
    intro P' Q'
    -- Compare termwise with -K times the cell area.
    have h1 : (∑ x ∈ P'.points.erase b, ∑ y ∈ Q'.points.erase d,
        (-K) * ((P'.next x - x) * (Q'.next y - y))) ≤ upperSum2 f P' Q' := by
      unfold upperSum2
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨_, hltx, _, _⟩ := t6_0_1 a b P' x hx
      obtain ⟨_, hlty, _, _⟩ := t6_0_1 c d Q' y hy
      have hnn : 0 ≤ (P'.next x - x) * (Q'.next y - y) :=
        mul_nonneg (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right (hcell_up P' Q' x hx y hy) hnn
    -- Pull -K out of the double sum and use the area identity.
    have h2 : (∑ x ∈ P'.points.erase b, ∑ y ∈ Q'.points.erase d,
        (-K) * ((P'.next x - x) * (Q'.next y - y))) = (-K) * ((b - a) * (d - c)) := by
      rw [← tIII_1_5b a b c d P' Q', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
    exact h2 ▸ h1
  -- The family of lower sums is bounded above.
  have hbddL : BddAbove (Set.range fun p : Partition a b × Partition c d => lowerSum2 f p.1 p.2) :=
    ⟨K * ((b - a) * (d - c)), by
      rintro z ⟨p, rfl⟩
      exact hlow p.1 p.2⟩
  -- The family of upper sums is bounded below.
  have hbddU : BddBelow (Set.range fun p : Partition a b × Partition c d => upperSum2 f p.1 p.2) :=
    ⟨(-K) * ((b - a) * (d - c)), by
      rintro z ⟨p, rfl⟩
      exact hup p.1 p.2⟩
  -- The lower double integral is at most the lower sum of any grid? No: it is at least it.
  have hL1 : lowerSum2 f P Q ≤ lowerInt2 a b c d f := by
    unfold lowerInt2
    exact le_ciSup hbddL (P, Q)
  -- The upper double integral is at most the upper sum of any grid.
  have hU1 : upperInt2 a b c d f ≤ upperSum2 f P Q := by
    unfold upperInt2
    exact ciInf_le hbddU (P, Q)
  -- Combine the bounds, using equality of the lower and upper integrals.
  constructor
  · unfold integral2
    exact hL1
  · unfold integral2
    rw [heq]
    exact hU1
end P_tIII_1_4a
alias tIII_1_4a := P_tIII_1_4a.tIII_1_4a

/- III.1.4: Riemann's criterion, sufficient part -/
namespace P_tIII_1_4
theorem tIII_1_4 (a b c d I : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hI : ∀ (P : Partition a b) (Q : Partition c d), lowerSum2 f P Q ≤ I ∧ I ≤ upperSum2 f P Q) (h : ∀ ε > 0, ∃ (P : Partition a b) (Q : Partition c d), upperSum2 f P Q - lowerSum2 f P Q < ε) : Integrable2 a b c d f ∧ integral2 a b c d f = I := by
  -- Obtain partitions to ensure the index type is nonempty.
  obtain ⟨P₀, Q₀, hgap₀⟩ := h 1 one_pos
  haveI : Nonempty (Partition a b × Partition c d) := ⟨(P₀, Q₀)⟩
  -- Every lower sum is at most I, so the lower integral is at most I.
  have hlow : lowerInt2 a b c d f ≤ I := by
    unfold lowerInt2
    exact ciSup_le fun p => (hI p.1 p.2).1
  -- I is at most every upper sum, so I is at most the upper integral.
  have hupp : I ≤ upperInt2 a b c d f := by
    unfold upperInt2
    exact le_ciInf fun p => (hI p.1 p.2).2
  -- The lower sums are bounded above (by I).
  have hbdd : BddAbove (Set.range (fun p : Partition a b × Partition c d => lowerSum2 f p.1 p.2)) := by
    refine ⟨I, ?_⟩
    rintro x ⟨p, rfl⟩
    exact (hI p.1 p.2).1
  -- The upper sums are bounded below (by I).
  have hbdd' : BddBelow (Set.range (fun p : Partition a b × Partition c d => upperSum2 f p.1 p.2)) := by
    refine ⟨I, ?_⟩
    rintro x ⟨p, rfl⟩
    exact (hI p.1 p.2).2
  -- Each lower sum is at most the lower integral (a supremum).
  have hle (P : Partition a b) (Q : Partition c d) :
      lowerSum2 f P Q ≤ lowerInt2 a b c d f := by
    unfold lowerInt2
    exact le_ciSup hbdd (P, Q)
  -- The upper integral (an infimum) is at most each upper sum.
  have hge (P : Partition a b) (Q : Partition c d) :
      upperInt2 a b c d f ≤ upperSum2 f P Q := by
    unfold upperInt2
    exact ciInf_le hbdd' (P, Q)
  -- The upper integral is at most the lower integral: the gap between
  -- upper and lower sums can be made smaller than any ε.
  have hBA : upperInt2 a b c d f ≤ lowerInt2 a b c d f := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := h ε hε
    have hlowPQ := hle P Q
    have huppPQ := hge P Q
    linarith
  -- Hence the lower and upper integrals coincide.
  have heq : lowerInt2 a b c d f = upperInt2 a b c d f :=
    le_antisymm (le_trans hlow hupp) hBA
  -- I is at most the lower integral, since I ≤ upper integral = lower integral.
  have hIle : I ≤ lowerInt2 a b c d f :=
    hupp.trans (le_of_eq heq.symm)
  -- Conclude integrability, and identify the integral with I.
  refine ⟨⟨hf, heq⟩, ?_⟩
  unfold integral2
  exact le_antisymm hlow hIle
end P_tIII_1_4
alias tIII_1_4 := P_tIII_1_4.tIII_1_4

/- III.1.5a: Small oscillation on small rectangles -/
namespace P_tIII_1_5a
theorem tIII_1_5a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ x x' y y', a ≤ x → x ≤ x' → x' ≤ b → c ≤ y → y ≤ y' → y' ≤ d → x' - x ≤ δ → y' - y ≤ δ → sSup (vals2 f x x' y y') - sInf (vals2 f x x' y y') ≤ η := by
  -- Take a uniform-continuity distance δ₁ for the tolerance η, and use δ₁ / 2 as the width bound.
  obtain ⟨δ₁, hδ₁, hunif⟩ := tIII_0_1 a b c d f hf η hη
  refine ⟨δ₁ / 2, half_pos hδ₁, ?_⟩
  intro x x' y y' hax hxx' hxb hcy hyy' hyyd hxwidth hywidth
  -- The rectangle is nonempty, since it contains the value at its lower-left corner.
  have hnon : (vals2 f x x' y y').Nonempty := by
    refine ⟨f x y, ?_⟩
    exact ⟨x, ⟨le_rfl, hxx'⟩, y, ⟨le_rfl, hyy'⟩, rfl⟩
  -- Any two values in the rectangle differ by less than η, so each value is at most any other plus η.
  have hpair : ∀ z ∈ vals2 f x x' y y', ∀ w ∈ vals2 f x x' y y', z ≤ w + η := by
    intro z hz w hw
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    rcases hw with ⟨p, hp, q, hq, rfl⟩
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    -- The first coordinates u and p lie in [a, b].
    have hu_global : u ∈ Set.Icc a b := ⟨le_trans hax hu1, le_trans hu2 hxb⟩
    have hp_global : p ∈ Set.Icc a b := ⟨le_trans hax hp1, le_trans hp2 hxb⟩
    -- The second coordinates v and q lie in [c, d].
    have hv_global : v ∈ Set.Icc c d := ⟨le_trans hcy hv1, le_trans hv2 hyyd⟩
    have hq_global : q ∈ Set.Icc c d := ⟨le_trans hcy hq1, le_trans hq2 hyyd⟩
    -- The first coordinates differ by at most the rectangle width x' - x.
    have hdist1 : |u - p| ≤ x' - x := by
      apply abs_le.mpr
      constructor <;> linarith
    -- The second coordinates differ by at most the rectangle height y' - y.
    have hdist2 : |v - q| ≤ y' - y := by
      apply abs_le.mpr
      constructor <;> linarith
    -- Both distances are below δ₁, since they are at most δ₁ / 2.
    have hclose1 : |u - p| < δ₁ := by
      linarith
    have hclose2 : |v - q| < δ₁ := by
      linarith
    -- Uniform continuity gives |f u v - f p q| < η.
    have hdiff := hunif p hp_global q hq_global u hu_global v hv_global hclose1 hclose2
    obtain ⟨h1, h2⟩ := abs_lt.mp hdiff
    linarith
  -- Every value lies at most η above the infimum.
  have hbound : ∀ z ∈ vals2 f x x' y y', z ≤ sInf (vals2 f x x' y y') + η := by
    intro z hz
    -- Show z - η is a lower bound for the set, hence at most its infimum.
    have hlow : z - η ≤ sInf (vals2 f x x' y y') := by
      apply le_csInf hnon
      intro w hw
      have hle := hpair z hz w hw
      linarith
    linarith
  -- The supremum is at most η above the infimum.
  have hsup : sSup (vals2 f x x' y y') ≤ sInf (vals2 f x x' y y') + η := by
    exact csSup_le hnon hbound
  linarith
end P_tIII_1_5a
alias tIII_1_5a := P_tIII_1_5a.tIII_1_5a

/- III.1.5c: All fine grids give close double sums -/
namespace P_tIII_1_5c
theorem tIII_1_5c (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (P : Partition a b) (Q : Partition c d), P.MeshLe δ → Q.MeshLe δ → upperSum2 f P Q - lowerSum2 f P Q < ε := by
  -- The width of the first interval is nonnegative.
  have hwidth₁ : 0 ≤ b - a := by linarith
  -- The width of the second interval is nonnegative.
  have hwidth₂ : 0 ≤ d - c := by linarith
  -- The area of the rectangle is nonnegative.
  have harea₀ : 0 ≤ (b - a) * (d - c) := mul_nonneg hwidth₁ hwidth₂
  -- The denominator used for the oscillation tolerance is positive.
  have hden : 0 < (b - a) * (d - c) + 1 := by linarith
  -- Introduce the oscillation tolerance η = ε / (area + 1).
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / ((b - a) * (d - c) + 1) := ⟨_, rfl⟩
  -- The oscillation tolerance is positive.
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε hden
  -- The product of η and the area is strictly less than ε.
  have hfinal : η * ((b - a) * (d - c)) < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [hε]
  -- Every sufficiently small rectangle has oscillation at most η.
  obtain ⟨δ, hδ, hosc⟩ := tIII_1_5a a b c d f hf η hη
  refine ⟨δ, hδ, ?_⟩
  intro P Q hP hQ
  -- Each cell has nonnegative area.
  have hcell : ∀ x ∈ P.points.erase b, ∀ y ∈ Q.points.erase d,
      0 ≤ (P.next x - x) * (Q.next y - y) := by
    intro x hx y hy
    have hxnext := t6_0_1 a b P x hx
    have hynext := t6_0_1 c d Q y hy
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hxnext.2.1)) (sub_nonneg.mpr (le_of_lt hynext.2.1))
  -- The difference of the upper and lower sums is the sum of cell oscillations times cell areas.
  have hdiff :
      upperSum2 f P Q - lowerSum2 f P Q =
        ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
          (sSup (vals2 f x (P.next x) y (Q.next y)) -
            sInf (vals2 f x (P.next x) y (Q.next y))) *
            ((P.next x - x) * (Q.next y - y)) := by
    unfold upperSum2 lowerSum2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← sub_mul]
  -- On every cell, the oscillation is bounded by η.
  have hbound :
      ∀ x ∈ P.points.erase b, ∀ y ∈ Q.points.erase d,
        sSup (vals2 f x (P.next x) y (Q.next y)) -
          sInf (vals2 f x (P.next x) y (Q.next y)) ≤ η := by
    intro x hx y hy
    have hxmem := (Finset.mem_erase.mp hx).2
    have hymem := (Finset.mem_erase.mp hy).2
    have hxpart := P.subset x hxmem
    have hypart := Q.subset y hymem
    have hxnext := t6_0_1 a b P x hx
    have hynext := t6_0_1 c d Q y hy
    exact hosc x (P.next x) y (Q.next y)
      hxpart.1 hxnext.2.1.le hxnext.2.2.1
      hypart.1 hynext.2.1.le hynext.2.2.1
      (hP x hx) (hQ y hy)
  -- Summing the cellwise oscillation bounds gives a bound on the difference of the sums.
  have hsumle :
      ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
            (sSup (vals2 f x (P.next x) y (Q.next y)) -
              sInf (vals2 f x (P.next x) y (Q.next y))) *
              ((P.next x - x) * (Q.next y - y))
        ≤ ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
            η * ((P.next x - x) * (Q.next y - y)) := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    exact mul_le_mul_of_nonneg_right (hbound x hx y hy) (hcell x hx y hy)
  -- Pulling η out of the double sum and using the total area identity.
  have hsum : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
            η * ((P.next x - x) * (Q.next y - y))
        = η * ((b - a) * (d - c)) := by
    rw [← tIII_1_5b a b c d P Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
  -- Combine the steps.
  calc
    upperSum2 f P Q - lowerSum2 f P Q
        = ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
            (sSup (vals2 f x (P.next x) y (Q.next y)) -
              sInf (vals2 f x (P.next x) y (Q.next y))) *
              ((P.next x - x) * (Q.next y - y)) := hdiff
    _ ≤ ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
            η * ((P.next x - x) * (Q.next y - y)) := hsumle
    _ = η * ((b - a) * (d - c)) := hsum
    _ < ε := hfinal
end P_tIII_1_5c
alias tIII_1_5c := P_tIII_1_5c.tIII_1_5c

/- III.1.5: Continuous functions have close double sums -/
namespace P_tIII_1_5
theorem tIII_1_5 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (ε : ℝ) (hε : 0 < ε) : ∃ (P : Partition a b) (Q : Partition c d), upperSum2 f P Q - lowerSum2 f P Q < ε := by
  -- Continuity gives a mesh bound that makes the sums close.
  have hdelta : ∃ δ > 0, ∀ (P : Partition a b) (Q : Partition c d), P.MeshLe δ → Q.MeshLe δ → upperSum2 f P Q - lowerSum2 f P Q < ε :=
    tIII_1_5c a b c d hab hcd f hf ε hε
  rcases hdelta with ⟨δ, hδ, hclose⟩
  -- There is a partition of the first interval with this mesh bound.
  have hP : ∃ P : Partition a b, P.MeshLe δ := t6_0_4 a b hab δ hδ
  rcases hP with ⟨P, hPm⟩
  -- There is a partition of the second interval with this mesh bound.
  have hQ : ∃ Q : Partition c d, Q.MeshLe δ := t6_0_4 c d hcd δ hδ
  rcases hQ with ⟨Q, hQm⟩
  -- These partitions have upper and lower sums differing by less than ε.
  exact ⟨P, Q, hclose P Q hPm hQm⟩
end P_tIII_1_5
alias tIII_1_5 := P_tIII_1_5.tIII_1_5

/- III.1.6a: Integrals with a parameter are continuous -/
namespace P_tIII_1_6a
theorem tIII_1_6a (a b c d : ℝ) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : ContOn (Set.Icc a b) (fun x => integral c d (f x)) := by
  intro x₀ hx₀
  change ContAt (Set.Icc a b) (fun x => integral c d (f x)) x₀
  intro ε hε
  -- The denominator d - c + 1 is positive.
  have hden : 0 < d - c + 1 := by linarith
  have hne : d - c + 1 ≠ 0 := ne_of_gt hden
  -- Introduce η = ε / (d - c + 1) as an opaque positive number.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (d - c + 1) := ⟨_, rfl⟩
  -- η is positive.
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε hden
  -- η times (d - c + 1) equals ε.
  have hmul : η * (d - c + 1) = ε := by
    rw [hηdef]
    field_simp
  -- Uniform continuity gives a common distance bound δ for all y.
  obtain ⟨δ, hδ, hδprop⟩ := tIII_0_1 a b c d f hf η hη
  refine ⟨δ, hδ, ?_⟩
  intro u hu huDist
  -- The section at u is integrable on [c, d].
  have huInt : Integrable c d (fun y => f u y) :=
    t6_1_9 c d hcd (fun y => f u y) ((tIII_0_3 a b c d f f 1 hf hf).1 u hu)
  -- The section at x₀ is integrable on [c, d].
  have hxInt : Integrable c d (fun y => f x₀ y) :=
    t6_1_9 c d hcd (fun y => f x₀ y) ((tIII_0_3 a b c d f f 1 hf hf).1 x₀ hx₀)
  -- The scalar multiple -1 times the section at x₀ is integrable.
  have hnegInt : Integrable c d (fun y => -1 * f x₀ y) :=
    (t6_4_1b c d (-1) hcd (fun y => f x₀ y) hxInt).1
  -- The difference of the two sections is integrable.
  have hqInt : Integrable c d (fun y => f u y + -1 * f x₀ y) :=
    (t6_4_1a c d hcd (fun y => f u y) (fun y => -1 * f x₀ y) huInt hnegInt).1
  -- Pointwise, the difference of the sections is bounded by η.
  have hqBound : ∀ y ∈ Set.Icc c d,
      -η ≤ f u y + -1 * f x₀ y ∧ f u y + -1 * f x₀ y ≤ η := by
    intro y hy
    have hpoint : |f u y - f x₀ y| < η :=
      hδprop x₀ hx₀ y hy u hu y hy huDist (by rw [sub_self, abs_zero]; exact hδ)
    have habs := abs_lt.mp hpoint
    constructor
    · linarith [habs.1]
    · linarith [habs.2]
  -- The integral of the difference lies between -η(d - c) and η(d - c).
  have hbounds : -η * (d - c) ≤ integral c d (fun y => f u y + -1 * f x₀ y) ∧
      integral c d (fun y => f u y + -1 * f x₀ y) ≤ η * (d - c) :=
    t6_4_6b c d (-η) η hcd (fun y => f u y + -1 * f x₀ y) hqInt hqBound
  -- Linearity splits the integral of the difference.
  have hlin : integral c d (fun y => f u y + -1 * f x₀ y) =
      integral c d (fun y => f u y) + integral c d (fun y => -1 * f x₀ y) :=
    (t6_4_1a c d hcd (fun y => f u y) (fun y => -1 * f x₀ y) huInt hnegInt).2
  -- Scalar multiplication pulls -1 out of the integral.
  have hscale : integral c d (fun y => -1 * f x₀ y) = -1 * integral c d (fun y => f x₀ y) :=
    (t6_4_1b c d (-1) hcd (fun y => f x₀ y) hxInt).2
  -- The difference of the integrals equals the integral of the difference.
  have hdiff : integral c d (fun y => f u y) - integral c d (fun y => f x₀ y) =
      integral c d (fun y => f u y + -1 * f x₀ y) := by
    linarith [hlin, hscale]
  -- So the absolute value of the integral difference is at most η(d - c).
  have hqAbs : |integral c d (fun y => f u y + -1 * f x₀ y)| ≤ η * (d - c) := by
    apply abs_le.mpr
    constructor
    · linarith [hbounds.1]
    · linarith [hbounds.2]
  have hfinal : |integral c d (fun y => f u y) - integral c d (fun y => f x₀ y)| ≤ η * (d - c) := by
    rw [hdiff]
    exact hqAbs
  -- η(d - c) equals ε - η, which is strictly less than ε.
  have hprodEq : η * (d - c) = ε - η := by
    linear_combination hmul
  have hprod : η * (d - c) < ε := by
    rw [hprodEq]
    linarith
  -- Conclude the required strict bound.
  exact lt_of_le_of_lt hfinal hprod
end P_tIII_1_6a
alias tIII_1_6a := P_tIII_1_6a.tIII_1_6a

/- III.1.6b: The iterated integral lies between all double sums -/
namespace P_tIII_1_6b
theorem tIII_1_6b (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (P : Partition a b) (Q : Partition c d) : lowerSum2 f P Q ≤ integral a b (fun x => integral c d (f x)) ∧ integral a b (fun x => integral c d (f x)) ≤ upperSum2 f P Q := by
  let F : ℝ → ℝ := fun x => integral c d (f x)
  -- The inner integral varies continuously with the outer variable.
  have hFcont : ContOn (Set.Icc a b) F := by
    exact tIII_1_6a a b c d hcd f hf
  -- Hence the outer integral function is integrable on [a, b].
  have hFint : Integrable a b F := by
    exact t6_1_9 a b hab F hFcont
  -- Every vertical section f x (with x in [a, b]) is integrable on [c, d].
  have hsections : ∀ x ∈ Set.Icc a b, Integrable c d (f x) := by
    intro x hx
    exact t6_1_9 c d hcd (f x) ((tIII_0_3 a b c d f f 1 hf hf).1 x hx)
  -- The double Darboux sums bracket the one-dimensional sums for F.
  have hdouble := tIII_1_2 a b c d hab hcd f (tIII_0_2 a b c d f hf) hsections P Q
  -- The lower sums of F are bounded above by the upper sum of F for P.
  have hbdd : BddAbove (Set.range fun R : Partition a b => lowerSum F R) := by
    refine ⟨upperSum F P, ?_⟩
    rintro z ⟨R, rfl⟩
    exact t6_1_3 a b F hFint.1 R P
  -- Each lower sum of F is at most the lower integral of F (the supremum).
  have hlow : lowerSum F P ≤ lowerInt a b F := by
    show lowerSum F P ≤ ⨆ R : Partition a b, lowerSum F R
    exact le_ciSup hbdd P
  -- The partition type is nonempty, since P is given.
  haveI : Nonempty (Partition a b) := ⟨P⟩
  -- The lower integral is at most the upper sum of F for P.
  have hhigh : lowerInt a b F ≤ upperSum F P := by
    show (⨆ R : Partition a b, lowerSum F R) ≤ upperSum F P
    exact ciSup_le fun R => t6_1_3 a b F hFint.1 R P
  -- Combine: the lower double sum is below the lower integral, and the upper double sum is above it.
  constructor
  · exact le_trans hdouble.1 hlow
  · exact le_trans hhigh hdouble.2
end P_tIII_1_6b
alias tIII_1_6b := P_tIII_1_6b.tIII_1_6b

/- III.1.6: Fubini's theorem for continuous functions -/
namespace P_tIII_1_6
theorem tIII_1_6 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : Integrable2 a b c d f ∧ integral2 a b c d f = integral a b (fun x => integral c d (f x)) := by
  -- The function is bounded on the rectangle.
  have hbounded : Bdd2 a b c d f := tIII_0_2 a b c d f hf
  -- Every pair of partitions bounds the iterated integral by its Darboux sums.
  have hbounds : ∀ (P : Partition a b) (Q : Partition c d),
      lowerSum2 f P Q ≤ integral a b (fun x => integral c d (f x)) ∧
      integral a b (fun x => integral c d (f x)) ≤ upperSum2 f P Q := by
    intro P Q
    exact tIII_1_6b a b c d hab hcd f hf P Q
  -- There are partitions whose upper and lower sums are arbitrarily close.
  have hclose : ∀ ε > 0, ∃ (P : Partition a b) (Q : Partition c d),
      upperSum2 f P Q - lowerSum2 f P Q < ε := by
    intro ε hε
    exact tIII_1_5 a b c d hab hcd f hf ε hε
  -- Apply the Darboux integrability criterion with the iterated integral as its value.
  exact tIII_1_4 a b c d (integral a b (fun x => integral c d (f x)))
    hab hcd f hbounded hbounds hclose
end P_tIII_1_6
alias tIII_1_6 := P_tIII_1_6.tIII_1_6

/- III.1.7a: Exchanging the variables in double sums -/
namespace P_tIII_1_7a
lemma vals2_swap (f : ℝ → ℝ → ℝ) (x x' y y' : ℝ) :
    vals2 (fun y x => f x y) y y' x x' = vals2 f x x' y y' := by
  ext z
  simp only [vals2, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, v, hv, hz⟩
    exact ⟨v, hv, u, hu, hz⟩
  · rintro ⟨u, hu, v, hv, hz⟩
    exact ⟨v, hv, u, hu, hz⟩

theorem tIII_1_7a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (P : Partition a b) (Q : Partition c d) : lowerSum2 (fun y x => f x y) Q P = lowerSum2 f P Q ∧ upperSum2 (fun y x => f x y) Q P = upperSum2 f P Q := by
  constructor
  · unfold lowerSum2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [vals2_swap]
    rw [mul_comm (Q.next y - y) (P.next x - x)]
  · unfold upperSum2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [vals2_swap]
    rw [mul_comm (Q.next y - y) (P.next x - x)]
end P_tIII_1_7a
alias tIII_1_7a := P_tIII_1_7a.tIII_1_7a

/- III.1.7: The order of integration does not matter -/
namespace P_tIII_1_7
theorem tIII_1_7 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : integral a b (fun x => integral c d (f x)) = integral c d (fun y => integral a b (fun x => f x y)) := by
  -- Define the transposed function.
  let g : ℝ → ℝ → ℝ := fun y x => f x y
  -- The transposed function is continuous on the swapped rectangle.
  have hg : CtsRect c d a b g := by
    simpa [g] using (tIII_0_3 a b c d f f 1 hf hf).2.2.1
  -- Assume the two iterated integrals differ.
  by_contra h
  -- Their absolute difference is positive.
  have hε : 0 < |integral a b (fun x => integral c d (f x)) -
      integral c d (fun y => integral a b (fun x => f x y))| :=
    abs_pos.mpr (sub_ne_zero.mpr h)
  -- Choose partitions whose upper and lower sums differ by less than that amount.
  obtain ⟨P, Q, hgap⟩ :=
    tIII_1_5 a b c d hab hcd f hf
      |integral a b (fun x => integral c d (f x)) -
        integral c d (fun y => integral a b (fun x => f x y))| hε
  -- The first iterated integral lies between the sums for these partitions.
  have hfirst := tIII_1_6b a b c d hab hcd f hf P Q
  -- The transposed sums give bounds for the other iterated integral.
  have hsecond :
      lowerSum2 g Q P ≤ integral c d (fun y => integral a b (fun x => f x y)) ∧
      integral c d (fun y => integral a b (fun x => f x y)) ≤ upperSum2 g Q P := by
    simpa [g] using tIII_1_6b c d a b hcd hab g hg Q P
  -- The transposed sums equal the original sums.
  have hswap := tIII_1_7a a b c d f P Q
  -- The lower sum also bounds the second iterated integral from below.
  have hlow :
      lowerSum2 f P Q ≤ integral c d (fun y => integral a b (fun x => f x y)) := by
    rw [← hswap.1]
    exact hsecond.1
  -- The upper sum also bounds the second iterated integral from above.
  have hupp :
      integral c d (fun y => integral a b (fun x => f x y)) ≤ upperSum2 f P Q := by
    rw [← hswap.2]
    exact hsecond.2
  -- The absolute difference is at most the gap between the sums.
  have habs :
      |integral a b (fun x => integral c d (f x)) -
        integral c d (fun y => integral a b (fun x => f x y))| ≤
        upperSum2 f P Q - lowerSum2 f P Q := by
    apply abs_le.mpr
    constructor <;> linarith [hfirst.1, hfirst.2, hlow, hupp]
  -- This contradicts the choice of partitions.
  linarith
end P_tIII_1_7
alias tIII_1_7 := P_tIII_1_7.tIII_1_7

/- III.1.8a: The inner integral and the lower and upper double integrals -/
namespace P_tIII_1_8a
theorem tIII_1_8a (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hs : ∀ x ∈ Set.Icc a b, Integrable c d (f x)) : BddOn a b (fun x => integral c d (f x)) ∧ lowerInt2 a b c d f ≤ lowerInt a b (fun x => integral c d (f x)) ∧ upperInt a b (fun x => integral c d (f x)) ≤ upperInt2 a b c d f := by
  -- Extract the rectangle bound K without consuming the hypothesis hf.
  obtain ⟨K, hKrect⟩ := id hf
  -- The bound K is nonnegative, since the rectangle contains the point (a, c).
  have hK : 0 ≤ K := by
    have h := hKrect a ⟨le_rfl, hab⟩ c ⟨le_rfl, hcd⟩
    exact le_trans (abs_nonneg (f a c)) h
  -- Name the function given by the inner integrals.
  let F : ℝ → ℝ := fun x => integral c d (f x)
  -- Each inner integral is bounded by K * (d - c), so F is bounded on [a, b].
  have hFbound : BddOn a b F := by
    refine ⟨K * (d - c), ?_⟩
    intro x hx
    -- For each fixed x, the values f x y lie in [-K, K] for y in [c, d].
    have hpoint : ∀ y ∈ Set.Icc c d, -K ≤ f x y ∧ f x y ≤ K := by
      intro y hy
      exact abs_le.mp (hKrect x hx y hy)
    -- Integral bounds from the pointwise bounds.
    have hInt := t6_4_6b c d (-K) K hcd (f x) (hs x hx) hpoint
    show |integral c d (f x)| ≤ K * (d - c)
    apply abs_le.mpr
    constructor <;> nlinarith [hInt.1, hInt.2]
  -- Choose a partition of the outer interval [a, b].
  obtain ⟨P₀, hP₀⟩ := t6_0_4 a b hab 1 (by norm_num)
  -- Choose a partition of the inner interval [c, d].
  obtain ⟨Q₀, hQ₀⟩ := t6_0_4 c d hcd 1 (by norm_num)
  -- Make the index types nonempty.
  letI : Nonempty (Partition a b) := ⟨P₀⟩
  letI : Nonempty (Partition c d) := ⟨Q₀⟩
  letI : Nonempty (Partition a b × Partition c d) := ⟨(P₀, Q₀)⟩
  -- Every lower sum of F is bounded above by the fixed upper sum for P₀.
  have hsumLowerBound : ∀ P : Partition a b, lowerSum F P ≤ upperSum F P₀ := by
    intro P
    exact t6_1_3 a b F hFbound P P₀
  -- Hence the family of lower sums of F is bounded above.
  have hLowerBdd : BddAbove (Set.range (fun P : Partition a b => lowerSum F P)) := by
    refine ⟨upperSum F P₀, ?_⟩
    rintro z ⟨P, rfl⟩
    exact hsumLowerBound P
  -- Every upper sum of F is bounded below by the fixed lower sum for P₀.
  have hsumUpperBound : ∀ P : Partition a b, lowerSum F P₀ ≤ upperSum F P := by
    intro P
    exact t6_1_3 a b F hFbound P₀ P
  -- Hence the family of upper sums of F is bounded below.
  have hUpperBdd : BddBelow (Set.range (fun P : Partition a b => upperSum F P)) := by
    refine ⟨lowerSum F P₀, ?_⟩
    rintro z ⟨P, rfl⟩
    exact hsumUpperBound P
  -- Each lower double sum is bounded above by the fixed upper sum of F.
  have hDoubleLowerBdd :
      BddAbove (Set.range (fun p : Partition a b × Partition c d =>
        lowerSum2 f p.1 p.2)) := by
    refine ⟨upperSum F P₀, ?_⟩
    rintro z ⟨p, rfl⟩
    calc
      lowerSum2 f p.1 p.2 ≤ lowerSum F p.1 :=
        (tIII_1_2 a b c d hab hcd f hf hs p.1 p.2).1
      _ ≤ upperSum F P₀ := hsumLowerBound p.1
  -- Each upper double sum is bounded below by the fixed lower sum of F.
  have hDoubleUpperBdd :
      BddBelow (Set.range (fun p : Partition a b × Partition c d =>
        upperSum2 f p.1 p.2)) := by
    refine ⟨lowerSum F P₀, ?_⟩
    rintro z ⟨p, rfl⟩
    calc
      lowerSum F P₀ ≤ upperSum F p.1 := hsumUpperBound p.1
      _ ≤ upperSum2 f p.1 p.2 :=
        (tIII_1_2 a b c d hab hcd f hf hs p.1 p.2).2
  -- The lower double integral is at most the lower integral of F, since each
  -- lower double sum is at most a lower sum of F.
  have hLower : lowerInt2 a b c d f ≤ lowerInt a b F := by
    unfold lowerInt2 lowerInt
    apply ciSup_le
    intro p
    calc
      lowerSum2 f p.1 p.2 ≤ lowerSum F p.1 :=
        (tIII_1_2 a b c d hab hcd f hf hs p.1 p.2).1
      _ ≤ ⨆ P : Partition a b, lowerSum F P :=
        le_ciSup (f := fun P : Partition a b => lowerSum F P) hLowerBdd p.1
  -- The upper integral of F is at most each upper double sum, so it is at most
  -- the upper double integral.
  have hUpper : upperInt a b F ≤ upperInt2 a b c d f := by
    unfold upperInt2 upperInt
    apply le_ciInf
    intro p
    calc
      ⨅ P : Partition a b, upperSum F P ≤ upperSum F p.1 :=
        ciInf_le (f := fun P : Partition a b => upperSum F P) hUpperBdd p.1
      _ ≤ upperSum2 f p.1 p.2 :=
        (tIII_1_2 a b c d hab hcd f hf hs p.1 p.2).2
  -- Combine the boundedness of F with the two comparisons.
  exact ⟨hFbound, hLower, hUpper⟩
end P_tIII_1_8a
alias tIII_1_8a := P_tIII_1_8a.tIII_1_8a

/- III.1.8: Fubini's theorem for integrable functions -/
namespace P_tIII_1_8
-- Obtain a partition of [a, b] with small steps, so the index type of the Darboux suprema and infima is nonempty.

theorem tIII_1_8 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hs : ∀ x ∈ Set.Icc a b, Integrable c d (f x)) : Integrable a b (fun x => integral c d (f x)) ∧ integral a b (fun x => integral c d (f x)) = integral2 a b c d f := by
  -- The one-dimensional function is bounded, and its integral bounds the double integrals.
  have hbounds := tIII_1_8a a b c d hab hcd f hf.1 hs
  rcases hbounds with ⟨hFbdd, hlow, hupp⟩
  -- There is at least one partition of [a, b], so the index type is nonempty.
  obtain ⟨P0, _⟩ := t6_0_4 a b hab 1 one_pos
  haveI : Nonempty (Partition a b) := ⟨P0⟩
  -- Every lower sum for F is at most every upper sum for F, so the lower integral is at most the upper integral.
  have hmiddle : lowerInt a b (fun x => integral c d (f x)) ≤ upperInt a b (fun x => integral c d (f x)) := by
    unfold lowerInt upperInt
    exact ciSup_le fun P => le_ciInf fun Q =>
      t6_1_3 a b (fun x => integral c d (f x)) hFbdd P Q
  -- The lower double integral equals the lower integral of F, because both are squeezed between the same values.
  have hlowEq : lowerInt a b (fun x => integral c d (f x)) = lowerInt2 a b c d f := by
    apply le_antisymm
    · exact hmiddle.trans (hupp.trans_eq hf.2.symm)
    · exact hlow
  -- The upper integral of F also equals the lower double integral.
  have hupEq : upperInt a b (fun x => integral c d (f x)) = lowerInt2 a b c d f := by
    apply le_antisymm
    · exact hupp.trans_eq hf.2.symm
    · exact (hlow.trans hmiddle)
  -- Hence the lower and upper integrals of F agree.
  have hFeq : lowerInt a b (fun x => integral c d (f x)) = upperInt a b (fun x => integral c d (f x)) :=
    hlowEq.trans hupEq.symm
  refine ⟨⟨hFbdd, hFeq⟩, ?_⟩
  -- By definition, both integrals are the lower Darboux integrals, which are equal.
  show lowerInt a b (fun x => integral c d (f x)) = lowerInt2 a b c d f
  exact hlowEq
end P_tIII_1_8
alias tIII_1_8 := P_tIII_1_8.tIII_1_8

/- III.1.9: Linearity and monotonicity of the double integral -/
namespace P_tIII_1_9
theorem tIII_1_9 (a b c d k : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f g : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (hg : CtsRect a b c d g) : integral2 a b c d (fun x y => f x y + k * g x y) = integral2 a b c d f + k * integral2 a b c d g ∧ ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y ≤ g x y) → integral2 a b c d f ≤ integral2 a b c d g) := by
  -- The scaled function k * g is continuous on the rectangle.
  have hkg : CtsRect a b c d (fun x y => k * g x y) :=
    (tIII_0_3 a b c d g g k hg hg).2.2.2.2.1
  -- The sum f + k * g is continuous on the rectangle.
  have hsum : CtsRect a b c d (fun x y => f x y + k * g x y) :=
    (tIII_0_3 a b c d f (fun x y => k * g x y) 1 hf hkg).2.2.2.1
  -- The double integral of f + k * g equals its iterated integral.
  have hI : integral2 a b c d (fun x y => f x y + k * g x y) =
      integral a b (fun x => integral c d (fun y => f x y + k * g x y)) :=
    (tIII_1_6 a b c d hab hcd (fun x y => f x y + k * g x y) hsum).2
  -- The double integral of f equals its iterated integral.
  have hF2 : integral2 a b c d f = integral a b (fun x => integral c d (f x)) :=
    (tIII_1_6 a b c d hab hcd f hf).2
  -- The double integral of g equals its iterated integral.
  have hG2 : integral2 a b c d g = integral a b (fun x => integral c d (g x)) :=
    (tIII_1_6 a b c d hab hcd g hg).2
  -- The outer functions of f and g are integrable on [a, b].
  have hFint : Integrable a b (fun x => integral c d (f x)) :=
    t6_1_9 a b hab (fun x => integral c d (f x)) (tIII_1_6a a b c d hcd f hf)
  have hGint : Integrable a b (fun x => integral c d (g x)) :=
    t6_1_9 a b hab (fun x => integral c d (g x)) (tIII_1_6a a b c d hcd g hg)
  -- For each x in [a, b], the inner integral is linear in the integrand.
  have hpoint : ∀ x ∈ Set.Icc a b,
      integral c d (fun y => f x y + k * g x y) =
        integral c d (f x) + k * integral c d (g x) := by
    intro x hx
    -- f x and g x are integrable on [c, d] since they are continuous there.
    have hfI : Integrable c d (f x) :=
      t6_1_9 c d hcd (f x) ((tIII_0_3 a b c d f f 1 hf hf).1 x hx)
    have hgI : Integrable c d (g x) :=
      t6_1_9 c d hcd (g x) ((tIII_0_3 a b c d g g 1 hg hg).1 x hx)
    -- The scaled function k * g x is integrable and its integral scales.
    have hkgI : Integrable c d (fun y => k * g x y) := (t6_4_1b c d k hcd (g x) hgI).1
    have hscI : integral c d (fun y => k * g x y) = k * integral c d (g x) :=
      (t6_4_1b c d k hcd (g x) hgI).2
    -- The integral of a sum is the sum of the integrals.
    have hadd : integral c d (fun y => f x y + k * g x y) =
        integral c d (f x) + integral c d (fun y => k * g x y) :=
      (t6_4_1a c d hcd (f x) (fun y => k * g x y) hfI hkgI).2
    rw [hadd, hscI]
  -- Replace the inner integrals on [a, b] by the simpler expression pointwise.
  have hcongr : integral a b (fun x => integral c d (fun y => f x y + k * g x y)) =
      integral a b (fun x => integral c d (f x) + k * integral c d (g x)) :=
    (tIII_1_0a a b (fun x => integral c d (fun y => f x y + k * g x y))
      (fun x => integral c d (f x) + k * integral c d (g x)) hpoint).2
  -- The k * G function is integrable on [a, b].
  have hKG : Integrable a b (fun x => k * integral c d (g x)) :=
    (t6_4_1b a b k hab (fun x => integral c d (g x)) hGint).1
  -- Split the outer integral of the sum and pull out the constant k.
  have hsplit : integral a b (fun x => integral c d (f x) + k * integral c d (g x)) =
      integral a b (fun x => integral c d (f x)) + k * integral a b (fun x => integral c d (g x)) := by
    have h1 : integral a b (fun x => integral c d (f x) + k * integral c d (g x)) =
        integral a b (fun x => integral c d (f x)) + integral a b (fun x => k * integral c d (g x)) :=
      (t6_4_1a a b hab (fun x => integral c d (f x)) (fun x => k * integral c d (g x)) hFint hKG).2
    have h2 : integral a b (fun x => k * integral c d (g x)) =
        k * integral a b (fun x => integral c d (g x)) :=
      (t6_4_1b a b k hab (fun x => integral c d (g x)) hGint).2
    rw [h1, h2]
  -- Linearity of the double integral.
  constructor
  · rw [hI, hcongr, hsplit, hF2, hG2]
  · intro h
    -- Monotonicity: the inner integrals are ordered pointwise on [a, b].
    have hFG : ∀ x ∈ Set.Icc a b, integral c d (f x) ≤ integral c d (g x) := by
      intro x hx
      have hfI : Integrable c d (f x) :=
        t6_1_9 c d hcd (f x) ((tIII_0_3 a b c d f f 1 hf hf).1 x hx)
      have hgI : Integrable c d (g x) :=
        t6_1_9 c d hcd (g x) ((tIII_0_3 a b c d g g 1 hg hg).1 x hx)
      exact t6_4_6 c d hcd (g x) (f x) hgI hfI (fun y hy => h x hx y hy)
    -- Order the outer integrals, then rewrite the double integrals.
    rw [hF2, hG2]
    exact t6_4_6 a b hab (fun x => integral c d (g x)) (fun x => integral c d (f x)) hGint hFint
      (fun x hx => hFG x hx)
end P_tIII_1_9
alias tIII_1_9 := P_tIII_1_9.tIII_1_9

/- III.1.10a: A function as the integral of its partial derivative -/
namespace P_tIII_1_10a
theorem tIII_1_10a (a b c d : ℝ) (hab : a < b) (f fx : ℝ → ℝ → ℝ) (hfx : CtsRect a b c d fx) (hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => f s y) x (fx x y)) (s : ℝ) (hs : s ∈ Set.Icc a b) (y : ℝ) (hy : y ∈ Set.Icc c d) : f s y = f a y + integral a s (fun u => fx u y) := by
  by_cases hsa : s = a
  · -- The integral over a degenerate interval [a, a] is zero, so the claim is immediate.
    have hzero : integral a a (fun u => fx u y) = 0 :=
      (t6_4_5e a (fun u => fx u y)).2
    rw [hsa, hzero, add_zero]
  · -- Since s ≠ a and s ≥ a, we have a < s.
    have has : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
    -- The interval [a, s] lies inside [a, b].
    have hsub : Set.Icc a s ⊆ Set.Icc a b := by
      intro u hu
      exact ⟨hu.1, le_trans hu.2 hs.2⟩
    -- The partial derivative in the first variable is continuous on [a, b].
    have hcont : ContOn (Set.Icc a b) (fun u => fx u y) :=
      (tIII_0_3 a b c d fx fx 1 hfx hfx).2.1 y hy
    -- The function u ↦ f u y is continuous on [a, b], since it has a derivative at every point there.
    have hFB : ContOn (Set.Icc a b) (fun u => f u y) := by
      intro x hx
      exact t4_1_2 (Set.Icc a b) (fun u => f u y) x (fx x y) (hd x hx y hy)
    -- Restrict continuity of u ↦ f u y to [a, s].
    have hF : ContOn (Set.Icc a s) (fun u => f u y) := by
      intro x hx
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a s) hsub (fun u => f u y) x 0).1
        (hFB x (hsub hx))
    -- Restrict continuity of u ↦ fx u y to [a, s].
    have hcontS : ContOn (Set.Icc a s) (fun u => fx u y) := by
      intro x hx
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a s) hsub (fun u => fx u y) x 0).1
        (hcont x (hsub hx))
    -- The partial derivative is integrable on [a, s].
    have hinteg : Integrable a s (fun u => fx u y) :=
      t6_1_9 a s (le_of_lt has) (fun u => fx u y) hcontS
    -- The derivative of u ↦ f u y on [a, s] holds at interior points.
    have hder : ∀ u ∈ Set.Ioo a s,
        HasDer (Set.Icc a s) (fun v => f v y) u (fx u y) := by
      intro u hu
      have huab : u ∈ Set.Icc a b := hsub ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a s) hsub
        (fun v => f v y) u (fx u y)).2 (hd u huab y hy)
    -- The fundamental theorem of calculus gives the value of the integral.
    have hformula : integral a s (fun u => fx u y) = f s y - f a y :=
      t6_5_1 a s has (fun u => fx u y) (fun u => f u y) hinteg hF hder
    linarith
end P_tIII_1_10a
alias tIII_1_10a := P_tIII_1_10a.tIII_1_10a

/- III.1.10b: The integral with a parameter as an integral over the parameter -/
namespace P_tIII_1_10b
theorem tIII_1_10b (a b c d : ℝ) (hab : a < b) (hcd : c ≤ d) (f fx : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (hfx : CtsRect a b c d fx) (hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => f s y) x (fx x y)) (s : ℝ) (hs : s ∈ Set.Icc a b) : integral c d (f s) = integral c d (f a) + integral a s (fun u => integral c d (fx u)) := by
  -- The parameter lies between the endpoints.
  have hsa : a ≤ s := hs.1
  have hsb : s ≤ b := hs.2
  -- The function obtained by exchanging the rectangle coordinates is continuous.
  have hswap : CtsRect c d a b (fun y x => fx x y) :=
    (tIII_0_3 a b c d fx fx 0 hfx hfx).2.2.1
  -- Restrict the exchanged function to the smaller rectangle [c, d] × [a, s].
  have hswapSmall : CtsRect c d a s (fun y x => fx x y) := by
    intro y hy x hx ε hε
    obtain ⟨hcy, hyd⟩ := hy
    obtain ⟨hax, hxs⟩ := hx
    obtain ⟨δ, hδ, hbound⟩ :=
      hswap y ⟨hcy, hyd⟩ x ⟨hax, le_trans hxs hsb⟩ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv huy hvx
    obtain ⟨hcu, hud⟩ := hu
    obtain ⟨hav, hvs⟩ := hv
    exact hbound u ⟨hcu, hud⟩ v ⟨hav, le_trans hvs hsb⟩ huy hvx
  -- Integration over [a, s] is continuous in the parameter y.
  have hcontG : ContOn (Set.Icc c d)
      (fun y => integral a s (fun u => fx u y)) :=
    tIII_1_6a c d a s hsa (fun y x => fx x y) hswapSmall
  -- The fixed endpoint function is continuous on [c, d].
  have hcontA : ContOn (Set.Icc c d) (f a) :=
    (tIII_0_3 a b c d f f 0 hf hf).1 a ⟨le_rfl, hab.le⟩
  -- Both summands are integrable on [c, d].
  have hintA : Integrable c d (f a) :=
    t6_1_9 c d hcd (f a) hcontA
  have hintG : Integrable c d (fun y => integral a s (fun u => fx u y)) :=
    t6_1_9 c d hcd _ hcontG
  -- The integral of a sum is the sum of the integrals.
  have hadd := t6_4_1a c d hcd (f a)
    (fun y => integral a s (fun u => fx u y)) hintA hintG
  -- The fundamental theorem gives the pointwise identity in y.
  have hpoint : ∀ y ∈ Set.Icc c d,
      f s y = f a y + integral a s (fun u => fx u y) := by
    intro y hy
    exact tIII_1_10a a b c d hab f fx hfx hd s hs y hy
  -- Transfer the pointwise identity to the integrals over [c, d].
  have htrans := tIII_1_0a c d (f s)
    (fun y => f a y + integral a s (fun u => fx u y)) hpoint
  -- Restrict continuity of fx to the smaller rectangle [a, s] × [c, d].
  have hfxSmall : CtsRect a s c d fx := by
    intro x hx y hy ε hε
    obtain ⟨hax, hxs⟩ := hx
    obtain ⟨hcy, hyd⟩ := hy
    obtain ⟨δ, hδ, hbound⟩ :=
      hfx x ⟨hax, le_trans hxs hsb⟩ y ⟨hcy, hyd⟩ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv hxu hyv
    obtain ⟨hau, hus⟩ := hu
    obtain ⟨hcv, hvd⟩ := hv
    exact hbound u ⟨hau, le_trans hus hsb⟩ v ⟨hcv, hvd⟩ hxu hyv
  -- Exchange the order of integration on [a, s] × [c, d].
  have hexchange := tIII_1_7 a s c d hsa hcd fx hfxSmall
  -- Combine the three equalities.
  calc
    integral c d (f s) =
        integral c d (fun y => f a y + integral a s (fun u => fx u y)) :=
      htrans.2
    _ = integral c d (f a) +
        integral c d (fun y => integral a s (fun u => fx u y)) := hadd.2
    _ = integral c d (f a) +
        integral a s (fun u => integral c d (fx u)) := by
      congr 1
      exact hexchange.symm
end P_tIII_1_10b
alias tIII_1_10b := P_tIII_1_10b.tIII_1_10b

/- III.1.10: Differentiating under the integral sign -/
namespace P_tIII_1_10
theorem tIII_1_10 (a b c d : ℝ) (hab : a < b) (hcd : c ≤ d) (f fx : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (hfx : CtsRect a b c d fx) (hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => f s y) x (fx x y)) (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDer (Set.Icc a b) (fun s => integral c d (f s)) x (integral c d (fx x)) := by
  -- Name the integral of the partial derivative.
  let F : ℝ → ℝ := fun u => integral c d (fx u)
  -- This integral is continuous on the interval.
  have hFcts : ContOn (Set.Icc a b) F := by
    exact tIII_1_6a a b c d hcd fx hfx
  -- Continuity gives integrability of the auxiliary function.
  have hFint : Integrable a b F :=
    t6_1_9 a b hab.le F hFcts
  -- The auxiliary integral has derivative F x at x; continuity at x is hFcts x hx.
  have hq : HasDer (Set.Icc a b) (fun s => integral a s F) x (F x) :=
    t6_5_6b a b hab F hFint x hx (hFcts x hx)
  -- Name the constant term in the integral identity.
  let C : ℝ := integral c d (f a)
  -- The integral identity holds at every point of the interval.
  have hgs (s : ℝ) (hs : s ∈ Set.Icc a b) :
      integral c d (f s) = C + integral a s F := by
    exact tIII_1_10b a b c d hab hcd f fx hf hfx hd s hs
  -- Unfold the derivative limit for the auxiliary integral.
  change FunLim (Set.Icc a b)
    (fun s => (integral a s F - integral a x F) / (s - x)) x (F x) at hq
  -- Unfold the desired derivative limit.
  change FunLim (Set.Icc a b)
    (fun s => (integral c d (f s) - integral c d (f x)) / (s - x)) x
    (integral c d (fx x))
  -- Transfer the limit using the integral identity at s and x.
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hq ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hsne hsclose
  -- The integral identity applies at both points.
  have hgs' := hgs s hs
  have hgx' := hgs x hx
  -- The two difference quotients agree after the constant cancels.
  have hquot :
      (integral c d (f s) - integral c d (f x)) / (s - x) -
          integral c d (fx x) =
        (integral a s F - integral a x F) / (s - x) - F x := by
    rw [hgs', hgx']
    dsimp only [C, F]
    ring
  -- Apply the auxiliary derivative bound.
  rw [hquot]
  exact hbound s hs hsne hsclose
end P_tIII_1_10
alias tIII_1_10 := P_tIII_1_10.tIII_1_10

/- III.1.10c: Differentiating under the integral sign at an interior point -/
namespace P_tIII_1_10c
theorem tIII_1_10c (x r c d : ℝ) (hr : 0 < r) (hcd : c ≤ d) (f fx : ℝ → ℝ → ℝ) (hf : CtsRect (x - r) (x + r) c d f) (hfx : CtsRect (x - r) (x + r) c d fx) (hd : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ y ∈ Set.Icc c d, HasDer Set.univ (fun u => f u y) s (fx s y)) : HasDer Set.univ (fun s => integral c d (f s)) x (integral c d (fx x)) := by
  -- Restrict the derivative hypotheses to the interval.
  have hd' : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ y ∈ Set.Icc c d,
      HasDer (Set.Icc (x - r) (x + r)) (fun u => f u y) s (fx s y) := by
    intro s hs y hy
    exact (t4_1_0m Set.univ (Set.Icc (x - r) (x + r)) (Set.subset_univ _)
      (fun u => f u y) s (fx s y)).2 (hd s hs y hy)
  -- Apply differentiating under the integral sign on the interval.
  have hI : HasDer (Set.Icc (x - r) (x + r))
      (fun s => integral c d (f s)) x (integral c d (fx x)) :=
    tIII_1_10 (x - r) (x + r) c d (by linarith) hcd f fx hf hfx hd' x
      (⟨by linarith, by linarith⟩)
  -- Express the interval derivative as a derivative within that set.
  have hwithin : HasDerivWithinAt (fun s => integral c d (f s))
      (integral c d (fx x)) (Set.Icc (x - r) (x + r)) x :=
    (t4_1_0w (Set.Icc (x - r) (x + r))
      (fun s => integral c d (f s)) x (integral c d (fx x))).mp hI
  -- The interval contains a neighborhood of the interior point.
  have hnhds : Set.Icc (x - r) (x + r) ∈ nhds x :=
    Icc_mem_nhds (by linarith) (by linarith)
  -- Upgrade to an unrestricted derivative, then restrict to the universal set.
  have hderiv : HasDerivAt (fun s => integral c d (f s))
      (integral c d (fx x)) x :=
    hwithin.hasDerivAt hnhds
  have hfinal : HasDerivWithinAt (fun s => integral c d (f s))
      (integral c d (fx x)) Set.univ x :=
    hderiv.hasDerivWithinAt
  -- Convert the derivative within the universal set to the stated derivative.
  exact (t4_1_0w Set.univ (fun s => integral c d (f s)) x
    (integral c d (fx x))).mpr hfinal
end P_tIII_1_10c
alias tIII_1_10c := P_tIII_1_10c.tIII_1_10c

/- III.1.11s: A function between two integrable functions with close integrals -/
namespace P_tIII_1_11s
lemma lowerSum_mono_of_pointwise {a b : ℝ} {g f : ℝ → ℝ}
    (P : Partition a b) (hg : BddOn a b g) (hf : BddOn a b f)
    (hgf : ∀ x ∈ Set.Icc a b, g x ≤ f x) :
    lowerSum g P ≤ lowerSum f P := by
  rcases hg with ⟨Kg, hKg⟩
  rcases hf with ⟨Kf, hKf⟩
  unfold lowerSum
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hxb, hxP⟩ := Finset.mem_erase.mp hx
  obtain ⟨hnextP, hxnext, hnextb, hnext_le⟩ := t6_0_1 a b P x hx
  have hstep : 0 ≤ P.next x - x := by linarith
  have htarget : (f '' Set.Icc x (P.next x)).Nonempty := by
    refine ⟨f x, ?_⟩
    exact ⟨x, ⟨le_rfl, le_of_lt hxnext⟩, rfl⟩
  have hsource_bdd : BddBelow (g '' Set.Icc x (P.next x)) := by
    refine ⟨-Kg, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b :=
      ⟨le_trans (P.subset x hxP).1 hy.1, le_trans hy.2 hnextb⟩
    have hb := hKg y hyab
    exact (abs_le.mp hb).1
  have hinf : sInf (g '' Set.Icc x (P.next x)) ≤
      sInf (f '' Set.Icc x (P.next x)) := by
    apply le_csInf htarget
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b :=
      ⟨le_trans (P.subset x hxP).1 hy.1, le_trans hy.2 hnextb⟩
    have hlow : sInf (g '' Set.Icc x (P.next x)) ≤ g y :=
      csInf_le hsource_bdd ⟨y, hy, rfl⟩
    exact hlow.trans (hgf y hyab)
  exact mul_le_mul_of_nonneg_right hinf hstep

lemma upperSum_mono_of_pointwise {a b : ℝ} {f k : ℝ → ℝ}
    (P : Partition a b) (hf : BddOn a b f) (hk : BddOn a b k)
    (hfk : ∀ x ∈ Set.Icc a b, f x ≤ k x) :
    upperSum f P ≤ upperSum k P := by
  rcases hf with ⟨Kf, hKf⟩
  rcases hk with ⟨Kk, hKk⟩
  unfold upperSum
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hxb, hxP⟩ := Finset.mem_erase.mp hx
  obtain ⟨hnextP, hxnext, hnextb, hnext_le⟩ := t6_0_1 a b P x hx
  have hstep : 0 ≤ P.next x - x := by linarith
  have hsource : (f '' Set.Icc x (P.next x)).Nonempty := by
    refine ⟨f x, ?_⟩
    exact ⟨x, ⟨le_rfl, le_of_lt hxnext⟩, rfl⟩
  have htarget_bdd : BddAbove (k '' Set.Icc x (P.next x)) := by
    refine ⟨Kk, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b :=
      ⟨le_trans (P.subset x hxP).1 hy.1, le_trans hy.2 hnextb⟩
    have hb := hKk y hyab
    exact (abs_le.mp hb).2
  have hsup : sSup (f '' Set.Icc x (P.next x)) ≤
      sSup (k '' Set.Icc x (P.next x)) := by
    apply csSup_le hsource
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b :=
      ⟨le_trans (P.subset x hxP).1 hy.1, le_trans hy.2 hnextb⟩
    have hhigh : k y ≤ sSup (k '' Set.Icc x (P.next x)) :=
      le_csSup htarget_bdd ⟨y, hy, rfl⟩
    exact (hfk y hyab).trans hhigh
  exact mul_le_mul_of_nonneg_right hsup hstep

lemma tIII_aux_lower_bdd {a b : ℝ} (f : ℝ → ℝ) (hf : BddOn a b f) (Q0 : Partition a b) :
    BddAbove (Set.range fun P : Partition a b => lowerSum f P) := by
  refine ⟨upperSum f Q0, ?_⟩
  rintro _ ⟨P, rfl⟩
  exact t6_1_3 a b f hf P Q0

lemma tIII_aux_upper_bdd {a b : ℝ} (f : ℝ → ℝ) (hf : BddOn a b f) (P0 : Partition a b) :
    BddBelow (Set.range fun Q : Partition a b => upperSum f Q) := by
  refine ⟨lowerSum f P0, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact t6_1_3 a b f hf P0 Q

theorem tIII_1_11s (a b : ℝ) (hab : a ≤ b) (F : ℝ → ℝ) (h : ∀ ε > 0, ∃ g k : ℝ → ℝ, Integrable a b g ∧ Integrable a b k ∧ (∀ x ∈ Set.Icc a b, g x ≤ F x ∧ F x ≤ k x) ∧ integral a b k - integral a b g < ε) : Integrable a b F := by
  -- Step 0: a partition of [a, b] exists, so the Darboux sups and infs range over a nonempty type
  have hP0 : ∃ P : Partition a b, P.MeshLe 1 := t6_0_4 a b hab 1 (by norm_num)
  obtain ⟨P0, -⟩ := hP0
  have hPne : Nonempty (Partition a b) := ⟨P0⟩
  -- Step 1: F is bounded, since it is squeezed between the bounded functions g₀ and k₀
  obtain ⟨g₀, k₀, hg₀, hk₀, hbound₀, -⟩ := h 1 (by norm_num)
  have hFb : BddOn a b F := by
    rcases hg₀.1 with ⟨Kg, hKg⟩
    rcases hk₀.1 with ⟨Kk, hKk⟩
    refine ⟨Kg + Kk, fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := hbound₀ x hx
    have h1 := abs_le.mp (hKg x hx)
    have h2 := abs_le.mp (hKk x hx)
    exact abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
      by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  -- Step 2: the lower Darboux integral of F is at most its upper Darboux integral
  have hLU : lowerInt a b F ≤ upperInt a b F := by
    unfold lowerInt upperInt
    apply ciSup_le
    intro P
    apply le_ciInf
    intro Q
    exact t6_1_3 a b F hFb P Q
  -- Step 3: for every ε > 0, the gap upper F - lower F is below ε
  have hcomp : ∀ ε > 0, upperInt a b F - lowerInt a b F < ε := by
    intro ε hε
    obtain ⟨g, k, hg, hk, hbd, hgk⟩ := h ε hε
    -- lower integral of g is at most lower integral of F (pointwise monotonicity of lower sums)
    have hgF : lowerInt a b g ≤ lowerInt a b F := by
      unfold lowerInt
      apply ciSup_le
      intro P
      exact (lowerSum_mono_of_pointwise P hg.1 hFb (fun x hx => (hbd x hx).1)).trans
        (le_ciSup (tIII_aux_lower_bdd F hFb P0) P)
    -- upper integral of F is at most upper integral of k (pointwise monotonicity of upper sums)
    have hkF : upperInt a b F ≤ upperInt a b k := by
      unfold upperInt
      apply le_ciInf
      intro Q
      exact (ciInf_le (tIII_aux_upper_bdd F hFb P0) Q).trans
        (upperSum_mono_of_pointwise Q hFb hk.1 (fun x hx => (hbd x hx).2))
    -- k is integrable, so its lower and upper integrals agree
    have hkeq : lowerInt a b k = upperInt a b k := hk.2
    unfold integral at hgk
    linarith [hkF, hgF, hkeq, hgk]
  -- Step 4: lower and upper integrals of F coincide, since their gap is below every ε > 0
  have heq : lowerInt a b F = upperInt a b F := by
    by_contra hne
    have hlt : lowerInt a b F < upperInt a b F := lt_of_le_of_ne hLU hne
    have hgap := hcomp (upperInt a b F - lowerInt a b F) (sub_pos.mpr hlt)
    linarith
  -- Conclusion: F is bounded and its lower and upper integrals agree
  exact ⟨hFb, heq⟩
end P_tIII_1_11s
alias tIII_1_11s := P_tIII_1_11s.tIII_1_11s

/- III.1.11e: A bump with small integral -/
namespace P_tIII_1_11e
theorem tIII_1_11e (c d p N : ℝ) (hcd : c ≤ d) (hN : 0 < N) : Integrable c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) ∧ integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) ≤ 2 * Real.pi / N := by
  -- The integrand is continuous, since its denominator is always positive.
  have hden : Continuous (fun y : ℝ => 1 + (N * (y - p)) ^ 2) := by
    fun_prop
  have hfc : Continuous (fun y : ℝ => 2 / (1 + (N * (y - p)) ^ 2)) := by
    apply Continuous.div continuous_const hden
    intro y
    show (1 + (N * (y - p)) ^ 2 : ℝ) ≠ 0
    positivity
  -- A continuous function on [c, d] is continuous on the interval, hence integrable.
  have hcont : ContOn (Set.Icc c d) (fun y : ℝ => 2 / (1 + (N * (y - p)) ^ 2)) :=
    (tIII_0_0d _ _).2 hfc.continuousOn
  have hf : Integrable c d (fun y : ℝ => 2 / (1 + (N * (y - p)) ^ 2)) :=
    t6_1_9 c d hcd _ hcont
  refine ⟨hf, ?_⟩
  rcases eq_or_lt_of_le hcd with hEq | hlt
  · -- Degenerate interval: the integral is zero, and the bound 2π/N is nonnegative.
    subst hEq
    have hzero := (t6_4_5e c (fun y : ℝ => 2 / (1 + (N * (y - p)) ^ 2))).2
    rw [hzero]
    exact div_nonneg (by positivity) hN.le
  · -- Genuine interval: use the antiderivative F y = (2/N) * arctan (N (y - p)).
    obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = fun y => 2 / N * Real.arctan (N * (y - p)) :=
      ⟨_, rfl⟩
    -- The linear inner function is continuous.
    have hlin : Continuous (fun y : ℝ => N * (y - p)) := by
      fun_prop
    -- The arctangent composed with it is continuous.
    have harc : Continuous (fun y : ℝ => Real.arctan (N * (y - p))) :=
      Continuous.comp (g := Real.arctan) (f := fun y : ℝ => N * (y - p)) Real.continuous_arctan hlin
    -- The antiderivative is continuous, hence continuous on [c, d].
    have hFcont' : Continuous F := by
      rw [hFdef]
      exact continuous_const.mul harc
    have hFc : ContOn (Set.Icc c d) F :=
      (tIII_0_0d _ _).2 hFcont'.continuousOn
    -- The inner linear function has derivative N.
    have hg : ∀ x : ℝ, HasDerivAt (fun y : ℝ => N * (y - p)) N x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y - p) 1 x :=
        (hasDerivAt_id x).sub_const p
      convert h1.const_mul N using 1
      ring
    -- The antiderivative has the integrand as derivative in the interior.
    have hd : ∀ x ∈ Set.Ioo c d, HasDer (Set.Icc c d) F x (2 / (1 + (N * (x - p)) ^ 2)) := by
      intro x _
      -- Derivative of arctan at N (x - p).
      have ha : HasDerivAt Real.arctan (1 / ((N * (x - p)) ^ 2 + 1)) (N * (x - p)) :=
        (t4_1_0 Real.arctan (N * (x - p)) (1 / ((N * (x - p)) ^ 2 + 1))).1
          (t5_1_1 (N * (x - p)))
      -- Chain rule for the composed arctangent.
      have hc : HasDerivAt (fun y : ℝ => Real.arctan (N * (y - p)))
          (1 / ((N * (x - p)) ^ 2 + 1) * N) x :=
        HasDerivAt.comp (h₂ := Real.arctan) (h := fun y : ℝ => N * (y - p)) x ha (hg x)
      -- Derivative of the antiderivative F.
      have hF : HasDerivAt F (2 / (1 + (N * (x - p)) ^ 2)) x := by
        rw [hFdef]
        have hm := hc.const_mul (2 / N)
        have hn1 : (1 + (N * (x - p)) ^ 2 : ℝ) ≠ 0 := by positivity
        have hn2 : ((N * (x - p)) ^ 2 + 1 : ℝ) ≠ 0 := by positivity
        have hN' : N ≠ 0 := ne_of_gt hN
        convert hm using 1
        field_simp
        <;> ring
      -- Convert the derivative on R to the one-sided version on [c, d].
      have huniv : HasDer Set.univ F x (2 / (1 + (N * (x - p)) ^ 2)) :=
        (t4_1_0 F x _).2 hF
      change FunLim (Set.Icc c d)
        (fun y => (F y - F x) / (y - x)) x (2 / (1 + (N * (x - p)) ^ 2))
      change FunLim Set.univ
        (fun y => (F y - F x) / (y - x)) x (2 / (1 + (N * (x - p)) ^ 2)) at huniv
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := huniv ε hε
      refine ⟨δ, hδ, ?_⟩
      intro y hy hne' hdist
      exact hlim y (Set.mem_univ y) hne' hdist
    -- Fundamental theorem of calculus.
    have hFTC := t6_5_1 c d hlt (fun y : ℝ => 2 / (1 + (N * (y - p)) ^ 2)) F hf hFc hd
    -- Bound the difference of the arctangents by π.
    have hdiff :
        Real.arctan (N * (d - p)) - Real.arctan (N * (c - p)) ≤ Real.pi := by
      linarith
        [Real.arctan_lt_pi_div_two (N * (d - p)),
          Real.neg_pi_div_two_lt_arctan (N * (c - p))]
    -- Express F d - F c in terms of arctangents.
    have key : F d - F c = 2 / N * (Real.arctan (N * (d - p)) - Real.arctan (N * (c - p))) := by
      simp only [hFdef]
      ring
    -- Multiply the bound by the positive factor 2/N.
    have h2 : 2 / N * (Real.arctan (N * (d - p)) - Real.arctan (N * (c - p)))
        ≤ 2 / N * Real.pi :=
      mul_le_mul_of_nonneg_left hdiff (div_nonneg (by norm_num) hN.le)
    have h3 : 2 / N * Real.pi = 2 * Real.pi / N := by
      ring
    rw [hFTC, key]
    calc 2 / N * (Real.arctan (N * (d - p)) - Real.arctan (N * (c - p)))
        ≤ 2 / N * Real.pi := h2
      _ = 2 * Real.pi / N := h3
end P_tIII_1_11e
alias tIII_1_11e := P_tIII_1_11e.tIII_1_11e

/- III.1.11p: Adding a multiple of a bump changes the integral a little -/
namespace P_tIII_1_11p
theorem tIII_1_11p (c d p N k : ℝ) (hcd : c ≤ d) (hN : 0 < N) (f : ℝ → ℝ) (hf : Integrable c d f) : Integrable c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) ∧ |integral c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) - integral c d f| ≤ |k| * (2 * Real.pi / N) := by
  -- The bump is integrable and its integral is at most 2π/N.
  obtain ⟨hwI, hwInt⟩ := tIII_1_11e c d p N hcd hN
  -- The bump is nonnegative at every point.
  have hwpos : ∀ y : ℝ, 0 ≤ 2 / (1 + (N * (y - p)) ^ 2) := by
    intro y
    positivity
  -- Scaling the bump by k keeps it integrable, with integral k times the bump's integral.
  have hkw : Integrable c d (fun y => k * (2 / (1 + (N * (y - p)) ^ 2))) ∧
      integral c d (fun y => k * (2 / (1 + (N * (y - p)) ^ 2))) =
        k * integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) :=
    t6_4_1b c d k hcd (fun y => 2 / (1 + (N * (y - p)) ^ 2)) hwI
  -- Adding the scaled bump to f keeps integrability and splits the integral.
  have hadd : Integrable c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) ∧
      integral c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) =
        integral c d f + integral c d (fun y => k * (2 / (1 + (N * (y - p)) ^ 2))) :=
    t6_4_1a c d hcd f (fun y => k * (2 / (1 + (N * (y - p)) ^ 2))) hf hkw.1
  -- Zero times the bump is integrable with integral zero.
  have hzero : Integrable c d (fun y => 0 * (2 / (1 + (N * (y - p)) ^ 2))) ∧
      integral c d (fun y => 0 * (2 / (1 + (N * (y - p)) ^ 2))) =
        0 * integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) :=
    t6_4_1b c d 0 hcd (fun y => 2 / (1 + (N * (y - p)) ^ 2)) hwI
  -- Zero times the bump is pointwise below the bump.
  have horder : ∀ y ∈ Set.Icc c d, (0 : ℝ) * (2 / (1 + (N * (y - p)) ^ 2)) ≤ 2 / (1 + (N * (y - p)) ^ 2) := by
    intro y _
    simp only [zero_mul]
    exact hwpos y
  -- Monotonicity gives that the integral of zero times the bump is at most the bump's integral.
  have hmono : integral c d (fun y => 0 * (2 / (1 + (N * (y - p)) ^ 2))) ≤
      integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) :=
    t6_4_6 c d hcd (fun y => 2 / (1 + (N * (y - p)) ^ 2))
      (fun y => 0 * (2 / (1 + (N * (y - p)) ^ 2))) hwI hzero.1 horder
  -- The integral of zero times the bump is zero.
  have hzeroInt : integral c d (fun y => 0 * (2 / (1 + (N * (y - p)) ^ 2))) = 0 := by
    rw [hzero.2]
    ring
  -- Hence the bump's integral is nonnegative.
  have hIntNonneg : 0 ≤ integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) := by
    linarith [hmono, hzeroInt]
  -- The difference of the two integrals is k times the bump's integral.
  have hdiff : integral c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) - integral c d f =
      k * integral c d (fun y => 2 / (1 + (N * (y - p)) ^ 2)) := by
    rw [hadd.2, hkw.2]
    ring
  -- The absolute difference is at most |k| times 2π/N.
  have hbound : |integral c d (fun y => f y + k * (2 / (1 + (N * (y - p)) ^ 2))) - integral c d f| ≤
      |k| * (2 * Real.pi / N) := by
    rw [hdiff, abs_mul, abs_of_nonneg hIntNonneg]
    exact mul_le_mul_of_nonneg_left hwInt (abs_nonneg k)
  exact ⟨hadd.1, hbound⟩
end P_tIII_1_11p
alias tIII_1_11p := P_tIII_1_11p.tIII_1_11p

/- III.1.11q: A function changed at one point lies between two bumps -/
namespace P_tIII_1_11q
theorem tIII_1_11q (f g : ℝ → ℝ) (p V N y : ℝ) (h : y ≠ p → g y = f y) (hV : V = |g p - f p|) : f y + -V * (2 / (1 + (N * (y - p)) ^ 2)) ≤ g y ∧ g y ≤ f y + V * (2 / (1 + (N * (y - p)) ^ 2)) := by
  -- The change at p is bounded by V in absolute value.
  have hlow : -V ≤ g p - f p := by
    rw [hV]
    exact neg_abs_le _
  have hhigh : g p - f p ≤ V := by
    rw [hV]
    exact le_abs_self _
  -- V is nonnegative, being an absolute value.
  have hvnonneg : 0 ≤ V := by
    rw [hV]
    positivity
  by_cases hy : y = p
  · -- At the exceptional point the bump equals two and g y = g p, f y = f p.
    have hbump : 2 / (1 + (N * (y - p)) ^ 2) = 2 := by
      rw [hy]
      simp
    have hfy : f y = f p := by
      rw [hy]
    have hgy : g y = g p := by
      rw [hy]
    rw [hbump, hfy, hgy]
    constructor <;> linarith [hlow, hhigh, hvnonneg]
  · -- Away from p, g y = f y and the bump term is nonnegative.
    have hbump : 0 ≤ 2 / (1 + (N * (y - p)) ^ 2) := by
      positivity
    have hprod : 0 ≤ V * (2 / (1 + (N * (y - p)) ^ 2)) :=
      mul_nonneg hvnonneg hbump
    have hgy : g y = f y := h hy
    rw [hgy]
    constructor <;> nlinarith [hprod]
end P_tIII_1_11q
alias tIII_1_11q := P_tIII_1_11q.tIII_1_11q

/- III.1.11c: Changing a function at one point -/
namespace P_tIII_1_11c
theorem tIII_1_11c (c d p : ℝ) (hcd : c ≤ d) (f g : ℝ → ℝ) (h : ∀ y ∈ Set.Icc c d, y ≠ p → g y = f y) (hf : Integrable c d f) : Integrable c d g ∧ integral c d g = integral c d f := by
  -- V is the size of the change at p; it is nonnegative.
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = |g p - f p| := ⟨_, rfl⟩
  have hV : 0 ≤ V := by
    rw [hVdef]
    exact abs_nonneg _

  -- The pointwise bounds: the perturbed lower and upper functions squeeze g on [c, d].
  have hbounds : ∀ N : ℝ, ∀ y ∈ Set.Icc c d,
      f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2)) ≤ g y ∧
      g y ≤ f y + V * (2 / (1 + (N * (y - p)) ^ 2)) := by
    intro N y hy
    exact tIII_1_11q f g p V N y (fun hyp => h y hy hyp) hVdef

  -- For every tolerance there is a positive N making the perturbation error small.
  have hclose : ∀ δ : ℝ, 0 < δ → ∃ N : ℝ, 0 < N ∧ V * (2 * Real.pi / N) < δ := by
    intro δ hδ
    have hδne : δ ≠ 0 := hδ.ne'
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = 2 * V * Real.pi / δ + 1 := ⟨_, rfl⟩
    have hnum : 0 ≤ 2 * V * Real.pi :=
      mul_nonneg (mul_nonneg (by norm_num) hV) Real.pi_pos.le
    have hpos : 0 ≤ 2 * V * Real.pi / δ := div_nonneg hnum hδ.le
    have hN : 0 < N := by
      rw [hNdef]
      linarith
    have hq : δ * (2 * V * Real.pi / δ) = 2 * V * Real.pi := by
      field_simp
    refine ⟨N, hN, ?_⟩
    rw [show V * (2 * Real.pi / N) = 2 * V * Real.pi / N by ring, div_lt_iff₀ hN, hNdef]
    nlinarith [hq, hδ]

  -- The two perturbed functions are integrable, and their integrals are within V * (2π / N) of ∫f.
  have hpert : ∀ N : ℝ, 0 < N →
      Integrable c d (fun y => f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2))) ∧
      Integrable c d (fun y => f y + V * (2 / (1 + (N * (y - p)) ^ 2))) ∧
      |integral c d (fun y => f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2))) - integral c d f|
        ≤ V * (2 * Real.pi / N) ∧
      |integral c d (fun y => f y + V * (2 / (1 + (N * (y - p)) ^ 2))) - integral c d f|
        ≤ V * (2 * Real.pi / N) := by
    intro N hN
    obtain ⟨hGi, hGe⟩ := tIII_1_11p c d p N (-V) hcd hN f hf
    obtain ⟨hKi, hKe⟩ := tIII_1_11p c d p N V hcd hN f hf
    rw [abs_neg, abs_of_nonneg hV] at hGe
    rw [abs_of_nonneg hV] at hKe
    exact ⟨hGi, hKi, hGe, hKe⟩

  -- g is integrable: it is squeezed between integrable functions with gap below any ε.
  have hint : Integrable c d g := by
    apply tIII_1_11s c d hcd g
    intro ε hε
    obtain ⟨N, hN, hA⟩ := hclose (ε / 2) (by linarith)
    obtain ⟨hGi, hKi, hGe, hKe⟩ := hpert N hN
    refine ⟨fun y => f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2)),
      fun y => f y + V * (2 / (1 + (N * (y - p)) ^ 2)), hGi, hKi,
      fun x hx => hbounds N x hx, ?_⟩
    have hup := (abs_le.mp hKe).2
    have hlow := (abs_le.mp hGe).1
    linarith

  -- The difference of the integrals of g and f is smaller than every positive tolerance.
  have hall : ∀ δ : ℝ, 0 < δ → |integral c d g - integral c d f| < δ := by
    intro δ hδ
    obtain ⟨N, hN, hA⟩ := hclose δ hδ
    obtain ⟨hGi, hKi, hGe, hKe⟩ := hpert N hN
    -- Monotonicity: the integral of the lower function is at most ∫g, and ∫g is at most the upper one.
    have hlo : integral c d (fun y => f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2))) ≤
        integral c d g :=
      t6_4_6 c d hcd g (fun y => f y + (-V) * (2 / (1 + (N * (y - p)) ^ 2))) hint hGi
        (fun y hy => (hbounds N y hy).1)
    have hhi : integral c d g ≤
        integral c d (fun y => f y + V * (2 / (1 + (N * (y - p)) ^ 2))) :=
      t6_4_6 c d hcd (fun y => f y + V * (2 / (1 + (N * (y - p)) ^ 2))) g hKi hint
        (fun y hy => (hbounds N y hy).2)
    have hup := (abs_le.mp hKe).2
    have hlow := (abs_le.mp hGe).1
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hA

  -- A nonnegative quantity below every positive tolerance is zero.
  have hzero : |integral c d g - integral c d f| = 0 := by
    by_contra hne
    have hpos : 0 < |integral c d g - integral c d f| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hall _ hpos)

  exact ⟨hint, sub_eq_zero.mp (abs_eq_zero.mp hzero)⟩
end P_tIII_1_11c
alias tIII_1_11c := P_tIII_1_11c.tIII_1_11c

/- III.1.11a: The inner integral over a region between two graphs -/
namespace P_tIII_1_11a
theorem tIII_1_11a (c d p q : ℝ) (hcp : c ≤ p) (hpq : p ≤ q) (hqd : q ≤ d) (g : ℝ → ℝ) (hg : ContOn (Set.Icc c d) g) : Integrable c d (fun y => open Classical in if p ≤ y ∧ y ≤ q then g y else 0) ∧ integral c d (fun y => open Classical in if p ≤ y ∧ y ≤ q then g y else 0) = integral p q g := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = (fun y => open Classical in if p ≤ y ∧ y ≤ q then g y else 0) :=
    ⟨_, rfl⟩
  rw [← hF]
  have F0 : ∀ y, ¬(p ≤ y ∧ y ≤ q) → F y = 0 := fun y hy => by
    rw [hF]
    exact if_neg hy
  have F1 : ∀ y ∈ Set.Icc p q, F y = g y := fun y hy => by
    rw [hF]
    exact if_pos hy
  -- Integrals over neighbouring intervals add up, also when an interval is a point.
  have add : ∀ u v w : ℝ, u ≤ v → v ≤ w → Integrable u v F → Integrable v w F →
      Integrable u w F ∧ integral u w F = integral u v F + integral v w F := by
    intro u v w huv hvw h1 h2
    rcases huv.eq_or_lt with rfl | huv
    · exact ⟨h2, by rw [(t6_4_5e u F).2, zero_add]⟩
    rcases hvw.eq_or_lt with rfl | hvw
    · exact ⟨h1, by rw [(t6_4_5e v F).2, add_zero]⟩
    have h3 := t6_4_5 u w v huv hvw F
    exact ⟨h3.1.mpr ⟨h1, h2⟩, h3.2 (h3.1.mpr ⟨h1, h2⟩)⟩
  -- Where F is zero except at one point, its integral is zero.
  have zero : ∀ u v e : ℝ, u ≤ v → (∀ y ∈ Set.Icc u v, y ≠ e → F y = 0) →
      Integrable u v F ∧ integral u v F = 0 := by
    intro u v e huv h0
    have h1 := tIII_1_11c u v e huv (fun _ => 0) F h0 (tII_2_0 u v 0 huv).1
    exact ⟨h1.1, by rw [h1.2, (tII_2_0 u v 0 huv).2, zero_mul]⟩
  have l := zero c p p hcp (fun y hy hne => F0 y (fun h => hne (le_antisymm hy.2 h.1)))
  have r := zero q d q hqd (fun y hy hne => F0 y (fun h => hne (le_antisymm h.2 hy.1)))
  -- Between p and q the function is g.
  have hgi : Integrable p q g := t6_1_9 p q hpq g ((tIII_0_0d _ _).mpr
    (((tIII_0_0d _ _).mp hg).mono (Set.Icc_subset_Icc hcp hqd)))
  have m := tIII_1_0a p q F g F1
  have s1 := add c p q hcp hpq l.1 (m.1.mpr hgi)
  have s2 := add c q d (hcp.trans hpq) hqd s1.1 r.1
  exact ⟨s2.1, by rw [s2.2, s1.2, l.2, r.2, m.2]; ring⟩
end P_tIII_1_11a
alias tIII_1_11a := P_tIII_1_11a.tIII_1_11a

/- III.1.11d: The error of a continuous cut-off -/
namespace P_tIII_1_11d
lemma aux_bump_tIII_1_11d (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) :
    1 - s ≤ 2 / (1 + s ^ 2) := by
  -- Since 0 ≤ s < 1, the square s^2 is at most 1.
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  -- The denominator is positive.
  have hden : 0 < 1 + s ^ 2 := by positivity
  -- So the bump 2 / (1 + s^2) is at least 1.
  have hbump : 1 ≤ 2 / (1 + s ^ 2) := by
    rw [le_div_iff₀ hden]
    linarith
  -- Hence 1 - s ≤ 1 ≤ bump, because s ≥ 0.
  linarith

theorem tIII_1_11d (p q y N : ℝ) (hN : 0 < N) : 0 ≤ (open Classical in if p ≤ y ∧ y ≤ q then (1 : ℝ) else 0) - max 0 (min 1 (N * min (y - p) (q - y))) ∧ (open Classical in if p ≤ y ∧ y ≤ q then (1 : ℝ) else 0) - max 0 (min 1 (N * min (y - p) (q - y))) ≤ 2 / (1 + (N * (y - p)) ^ 2) + 2 / (1 + (N * (y - q)) ^ 2) := by
  classical
  by_cases h : p ≤ y ∧ y ≤ q
  · -- Inside the interval the indicator equals one.
    rw [if_pos h]
    -- The distances to both endpoints are nonnegative.
    have hp : 0 ≤ y - p := by linarith [h.1]
    have hq : 0 ≤ q - y := by linarith [h.2]
    -- The minimum distance is nonnegative, so s = N * min is nonnegative.
    have hm0 : 0 ≤ min (y - p) (q - y) := le_min hp hq
    have hs0 : 0 ≤ N * min (y - p) (q - y) := mul_nonneg hN.le hm0
    -- The cutoff lies between 0 and 1.
    have hc1 : max 0 (min 1 (N * min (y - p) (q - y))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have hc0 : 0 ≤ max 0 (min 1 (N * min (y - p) (q - y))) := le_max_left _ _
    -- Both bumps are nonnegative.
    have hright : 0 ≤ 2 / (1 + (N * (y - p)) ^ 2) + 2 / (1 + (N * (y - q)) ^ 2) := by
      positivity
    -- The indicator minus the cutoff is nonnegative, since the cutoff is at most one.
    refine ⟨by linarith, ?_⟩
    by_cases hA : 1 ≤ N * min (y - p) (q - y)
    · -- If s ≥ 1, the cutoff equals one and the difference is zero.
      have hc : max 0 (min 1 (N * min (y - p) (q - y))) = 1 := by
        rw [min_eq_left hA, max_eq_right zero_le_one]
      rw [hc]
      linarith
    · -- If s < 1, the cutoff equals s, and the nearer bump is at least 1 - s.
      push_neg at hA
      have hc : max 0 (min 1 (N * min (y - p) (q - y))) = N * min (y - p) (q - y) := by
        rw [min_eq_right hA.le, max_eq_right hs0]
      rw [hc]
      have hb := aux_bump_tIII_1_11d (N * min (y - p) (q - y)) hs0 hA
      by_cases hnear : y - p ≤ q - y
      · -- The minimum is y - p, so the first bump is the nearer one.
        have e2 : (N * (y - p)) ^ 2 = (N * min (y - p) (q - y)) ^ 2 := by
          rw [min_eq_left hnear]
        rw [← e2] at hb
        have hother : 0 ≤ 2 / (1 + (N * (y - q)) ^ 2) := by positivity
        linarith
      · -- The minimum is q - y, so the second bump is the nearer one.
        push_neg at hnear
        have e2 : (N * (y - q)) ^ 2 = (N * min (y - p) (q - y)) ^ 2 := by
          rw [min_eq_right hnear.le]
          ring
        rw [← e2] at hb
        have hother : 0 ≤ 2 / (1 + (N * (y - p)) ^ 2) := by positivity
        linarith
  · -- Outside the interval the indicator is zero.
    rw [if_neg h]
    -- One of the two distances is negative, so the minimum is negative.
    have hm : min (y - p) (q - y) < 0 := by
      rcases not_and_or.mp h with h1 | h2
      · have hyp : y < p := not_le.mp h1
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · have hyq : q < y := not_le.mp h2
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    -- So N * min is negative and the cutoff is zero.
    have hNm : N * min (y - p) (q - y) < 0 := mul_neg_of_pos_of_neg hN hm
    have hcle : min 1 (N * min (y - p) (q - y)) ≤ 0 :=
      le_trans (min_le_right _ _) hNm.le
    have hc : max 0 (min 1 (N * min (y - p) (q - y))) = 0 := max_eq_left hcle
    rw [hc]
    -- The right-hand side is nonnegative, so the claim holds.
    have hright : 0 ≤ 2 / (1 + (N * (y - p)) ^ 2) + 2 / (1 + (N * (y - q)) ^ 2) := by
      positivity
    refine ⟨by norm_num, by linarith⟩
end P_tIII_1_11d
alias tIII_1_11d := P_tIII_1_11d.tIII_1_11d

/- III.1.11f: A function between two continuous functions with close double integrals -/
namespace P_tIII_1_11f
lemma vals2_sup_le_of_pointwise
    (f g : ℝ → ℝ → ℝ) (x x' y y' K : ℝ)
    (hxx : x ≤ x') (hyy : y ≤ y')
    (hfg : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', f u v ≤ g u v)
    (hbound : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', g u v ≤ K) :
    sSup (vals2 f x x' y y') ≤ sSup (vals2 g x x' y y') := by
  have hneF : (vals2 f x x' y y').Nonempty := by
    refine ⟨f x y, x, ⟨le_rfl, hxx⟩, y, ⟨le_rfl, hyy⟩, rfl⟩
  have hbg : BddAbove (vals2 g x x' y y') := by
    refine ⟨K, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact hbound u hu v hv
  apply csSup_le hneF
  intro z hz
  rcases hz with ⟨u, hu, v, hv, rfl⟩
  calc
    f u v ≤ g u v := hfg u hu v hv
    _ ≤ sSup (vals2 g x x' y y') :=
      le_csSup hbg ⟨u, hu, v, hv, rfl⟩

lemma vals2_inf_le_of_pointwise
    (f g : ℝ → ℝ → ℝ) (x x' y y' K : ℝ)
    (hxx : x ≤ x') (hyy : y ≤ y')
    (hfg : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', f u v ≤ g u v)
    (hbound : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', K ≤ f u v) :
    sInf (vals2 f x x' y y') ≤ sInf (vals2 g x x' y y') := by
  have hneG : (vals2 g x x' y y').Nonempty := by
    refine ⟨g x y, x, ⟨le_rfl, hxx⟩, y, ⟨le_rfl, hyy⟩, rfl⟩
  have hbf : BddBelow (vals2 f x x' y y') := by
    refine ⟨K, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact hbound u hu v hv
  apply le_csInf hneG
  intro z hz
  rcases hz with ⟨u, hu, v, hv, rfl⟩
  calc
    sInf (vals2 f x x' y y') ≤ f u v :=
      csInf_le hbf ⟨u, hu, v, hv, rfl⟩
    _ ≤ g u v := hfg u hu v hv

lemma pf_cell_facts {a b : ℝ} (P : Partition a b) (x : ℝ) (hx : x ∈ P.points.erase b) :
    a ≤ x ∧ x < P.next x ∧ P.next x ≤ b := by
  have hxP : x ∈ P.points := Finset.mem_of_mem_erase hx
  obtain ⟨_, h2, h3, _⟩ := t6_0_1 a b P x hx
  exact ⟨(P.subset x hxP).1, h2, h3⟩

lemma pf_upper_cell (a b c d : ℝ) (F k : ℝ → ℝ → ℝ) (K x x' y y' : ℝ)
    (hx : a ≤ x) (hx' : x' ≤ b) (hy : c ≤ y) (hy' : y' ≤ d) (hxx : x ≤ x') (hyy : y ≤ y')
    (hFk : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, F p q ≤ k p q)
    (hK : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, |k p q| ≤ K) :
    sSup (vals2 F x x' y y') ≤ sSup (vals2 k x x' y y') := by
  apply vals2_sup_le_of_pointwise F k x x' y y' K hxx hyy
  · intro u hu v hv
    exact hFk u ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩ v ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩
  · intro u hu v hv
    exact le_trans (le_abs_self _)
      (hK u ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩ v ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩)

lemma pf_lower_cell (a b c d : ℝ) (G F : ℝ → ℝ → ℝ) (K x x' y y' : ℝ)
    (hx : a ≤ x) (hx' : x' ≤ b) (hy : c ≤ y) (hy' : y' ≤ d) (hxx : x ≤ x') (hyy : y ≤ y')
    (hGF : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, G p q ≤ F p q)
    (hK : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, |G p q| ≤ K) :
    sInf (vals2 G x x' y y') ≤ sInf (vals2 F x x' y y') := by
  apply vals2_inf_le_of_pointwise G F x x' y y' (-K) hxx hyy
  · intro u hu v hv
    exact hGF u ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩ v ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩
  · intro u hu v hv
    exact (abs_le.mp (hK u ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩ v ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩)).1

theorem tIII_1_11f (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (F : ℝ → ℝ → ℝ) (h : ∀ ε > 0, ∃ g k : ℝ → ℝ → ℝ, CtsRect a b c d g ∧ CtsRect a b c d k ∧ (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, g x y ≤ F x y ∧ F x y ≤ k x y) ∧ integral2 a b c d k - integral2 a b c d g < ε) (ε : ℝ) (hε : 0 < ε) : ∃ (P : Partition a b) (Q : Partition c d), upperSum2 F P Q - lowerSum2 F P Q < ε := by
  -- Choose continuous bounds g ≤ F ≤ k whose integrals are within ε / 3.
  have he3 : 0 < ε / 3 := by linarith
  obtain ⟨g, k, hcg, hck, horder, hclose⟩ := h (ε / 3) he3
  -- Mesh tolerances for g and k, each giving upper minus lower sum below ε / 3.
  obtain ⟨δg, hδg, hmeshg⟩ := tIII_1_5c a b c d hab hcd g hcg (ε / 3) he3
  obtain ⟨δk, hδk, hmeshk⟩ := tIII_1_5c a b c d hab hcd k hck (ε / 3) he3
  have hδ : 0 < min δg δk := lt_min hδg hδk
  -- Partitions whose mesh is at most the smaller of the two tolerances.
  obtain ⟨P, hP⟩ := t6_0_4 a b hab (min δg δk) hδ
  obtain ⟨Q, hQ⟩ := t6_0_4 c d hcd (min δg δk) hδ
  have hPg : P.MeshLe δg := by
    intro x hx
    exact le_trans (hP x hx) (min_le_left _ _)
  have hQg : Q.MeshLe δg := by
    intro y hy
    exact le_trans (hQ y hy) (min_le_left _ _)
  have hPk : P.MeshLe δk := by
    intro x hx
    exact le_trans (hP x hx) (min_le_right _ _)
  have hQk : Q.MeshLe δk := by
    intro y hy
    exact le_trans (hQ y hy) (min_le_right _ _)
  -- Bounds for g and k on the rectangle, from continuity.
  obtain ⟨Kg, hKg⟩ := tIII_0_2 a b c d g hcg
  obtain ⟨Kk, hKk⟩ := tIII_0_2 a b c d k hck
  -- Pointwise comparisons from the sandwich g ≤ F ≤ k.
  have hF_k : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, F p q ≤ k p q :=
    fun p hp q hq => (horder p hp q hq).2
  have hg_F : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc c d, g p q ≤ F p q :=
    fun p hp q hq => (horder p hp q hq).1
  -- Upper sum of F is at most the upper sum of k, cell by cell.
  have hupper : upperSum2 F P Q ≤ upperSum2 k P Q := by
    unfold upperSum2
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨hax, hxn, hnb⟩ := pf_cell_facts P x hx
    obtain ⟨hcy, hyn, hnd⟩ := pf_cell_facts Q y hy
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · exact pf_upper_cell a b c d F k Kk x (P.next x) y (Q.next y) hax hnb hcy hnd hxn.le hyn.le hF_k hKk
    · exact mul_nonneg (by linarith) (by linarith)
  -- Lower sum of g is at most the lower sum of F, cell by cell.
  have hlower : lowerSum2 g P Q ≤ lowerSum2 F P Q := by
    unfold lowerSum2
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨hax, hxn, hnb⟩ := pf_cell_facts P x hx
    obtain ⟨hcy, hyn, hnd⟩ := pf_cell_facts Q y hy
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · exact pf_lower_cell a b c d g F Kg x (P.next x) y (Q.next y) hax hnb hcy hnd hxn.le hyn.le hg_F hKg
    · exact mul_nonneg (by linarith) (by linarith)
  -- Lower sum of k is at most its integral, and the integral of g is at most its upper sum.
  have hIk : lowerSum2 k P Q ≤ integral2 a b c d k :=
    (tIII_1_4a a b c d k (tIII_1_6 a b c d hab hcd k hck).1 P Q).1
  have hIg : integral2 a b c d g ≤ upperSum2 g P Q :=
    (tIII_1_4a a b c d g (tIII_1_6 a b c d hab hcd g hcg).1 P Q).2
  -- Mesh estimates for g and k on the chosen partitions.
  have hC : upperSum2 k P Q - lowerSum2 k P Q < ε / 3 := hmeshk P Q hPk hQk
  have hD : upperSum2 g P Q - lowerSum2 g P Q < ε / 3 := hmeshg P Q hPg hQg
  refine ⟨P, Q, ?_⟩
  -- Chain the estimates: the gap between upper and lower sums of F is below ε.
  linarith
end P_tIII_1_11f
alias tIII_1_11f := P_tIII_1_11f.tIII_1_11f

/- III.1.11g: The double integral of a bump along a graph -/
namespace P_tIII_1_11g
theorem tIII_1_11g (a b c d N : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hN : 0 < N) (φ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) : CtsRect a b c d (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2)) ∧ integral2 a b c d (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2)) ≤ 2 * Real.pi / N * (b - a) := by
  let f : ℝ → ℝ → ℝ := fun x y => 2 / (1 + (N * (y - φ x)) ^ 2)
  let K : ℝ := 2 * Real.pi / N

  -- Convert the assumed continuity of φ to the ContinuousOn form.
  have hφcont : ContinuousOn φ (Set.Icc a b) :=
    (tIII_0_0d (Set.Icc a b) φ).mp hφ

  -- Compose φ with the first coordinate on the rectangle.
  have hφfst : ContinuousOn (fun p : ℝ × ℝ => φ p.1)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    hφcont.comp continuous_fst.continuousOn (by
      intro p hp
      exact hp.1)

  -- The difference between the second coordinate and φ is continuous.
  have hsub : ContinuousOn (fun p : ℝ × ℝ => p.2 - φ p.1)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    continuous_snd.continuousOn.sub hφfst

  -- Scaling that difference by N preserves continuity.
  have hscaled : ContinuousOn (fun p : ℝ × ℝ => N * (p.2 - φ p.1))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    continuousOn_const.mul hsub

  -- The denominator is continuous on the rectangle.
  have hden : ContinuousOn
      (fun p : ℝ × ℝ => 1 + (N * (p.2 - φ p.1)) ^ 2)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    continuousOn_const.add (hscaled.pow 2)

  -- The denominator is positive, hence nonzero, throughout the rectangle.
  have hdenNe : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d,
      1 + (N * (p.2 - φ p.1)) ^ 2 ≠ 0 := by
    intro p hp
    have hpos : 0 < 1 + (N * (p.2 - φ p.1)) ^ 2 := by positivity
    exact ne_of_gt hpos

  -- The bump function is continuous on the rectangle.
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => 2 / (1 + (N * (p.2 - φ p.1)) ^ 2))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    continuousOn_const.div hden hdenNe

  -- This yields continuity in the stated rectangular sense.
  have hrect : CtsRect a b c d f := by
    apply (tIII_0_0a a b c d f).mpr
    simpa [f] using hcont

  -- The double integral equals the corresponding iterated integral.
  have hdouble :
      integral2 a b c d f =
        integral a b (fun x => integral c d (f x)) :=
    (tIII_1_6 a b c d hab hcd f hrect).2

  -- Each inner integral is bounded above by 2π/N.
  have hpoint : ∀ x ∈ Set.Icc a b,
      integral c d (f x) ≤ K := by
    intro x hx
    have hbound :=
      (tIII_1_11e c d (φ x) N hcd hN).2
    simpa [f, K] using hbound

  -- The iterated integrand is continuous on [a,b].
  have hiterCont : ContOn (Set.Icc a b)
      (fun x => integral c d (f x)) :=
    tIII_1_6a a b c d hcd f hrect

  -- Thus the iterated integrand is integrable.
  have hiterInt : Integrable a b (fun x => integral c d (f x)) :=
    t6_1_9 a b hab (fun x => integral c d (f x)) hiterCont

  -- The constant upper bound is integrable, with the stated integral.
  have hconst : Integrable a b (fun _ : ℝ => K) ∧
      integral a b (fun _ : ℝ => K) = K * (b - a) :=
    tII_2_0 a b K hab

  -- Compare the iterated integrand with that constant.
  have hcompare :
      integral a b (fun x => integral c d (f x)) ≤
        integral a b (fun _ : ℝ => K) :=
    t6_4_6 a b hab (fun _ : ℝ => K)
      (fun x => integral c d (f x)) hconst.1 hiterInt hpoint

  -- Use the iterated-integral identity and the constant integral formula.
  constructor
  · exact hrect
  · calc
      integral2 a b c d f =
          integral a b (fun x => integral c d (f x)) := hdouble
      _ ≤ integral a b (fun _ : ℝ => K) := hcompare
      _ = K * (b - a) := hconst.2
      _ = 2 * Real.pi / N * (b - a) := by rfl
end P_tIII_1_11g
alias tIII_1_11g := P_tIII_1_11g.tIII_1_11g

/- III.1.11h: The continuous cut-off along two graphs -/
namespace P_tIII_1_11h
lemma tIII_aux_min (s : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => min (f p) (g p)) s := by
  -- The coordinate projections are continuous.
  have hfst : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
  have hsnd : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  -- The pointwise minimum of two real numbers is continuous.
  have hmn : Continuous (fun q : ℝ × ℝ => min q.1 q.2) := hfst.min hsnd
  -- Composing with the pair (f, g) gives continuity of the pointwise minimum on s.
  exact hmn.comp_continuousOn (hf.prodMk hg)

lemma tIII_aux_max (s : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => max (f p) (g p)) s := by
  -- The coordinate projections are continuous.
  have hfst : Continuous (fun q : ℝ × ℝ => q.1) := continuous_fst
  have hsnd : Continuous (fun q : ℝ × ℝ => q.2) := continuous_snd
  -- The pointwise maximum of two real numbers is continuous.
  have hmx : Continuous (fun q : ℝ × ℝ => max q.1 q.2) := hfst.max hsnd
  -- Composing with the pair (f, g) gives continuity of the pointwise maximum on s.
  exact hmx.comp_continuousOn (hf.prodMk hg)

theorem tIII_1_11h (a b c d N : ℝ) (φ ψ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) (hψ : ContOn (Set.Icc a b) ψ) : CtsRect a b c d (fun x y => max 0 (min 1 (N * min (y - φ x) (ψ x - y)))) := by
  -- Convert continuity of φ on the interval to continuity on the set.
  have hφC : ContinuousOn φ (Set.Icc a b) :=
    (tIII_0_0d (Set.Icc a b) φ).mp hφ
  -- Convert continuity of ψ on the interval to continuity on the set.
  have hψC : ContinuousOn ψ (Set.Icc a b) :=
    (tIII_0_0d (Set.Icc a b) ψ).mp hψ
  -- Reduce continuity on the rectangle to continuity on the product set.
  apply (tIII_0_0a a b c d _).mpr
  -- The first graph, composed with the first projection, is continuous on the rectangle.
  have hφP : ContinuousOn (fun p : ℝ × ℝ => φ p.1)
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    apply ContinuousOn.comp hφC continuousOn_fst
    intro p hp
    exact hp.1
  -- The second graph, composed with the first projection, is continuous on the rectangle.
  have hψP : ContinuousOn (fun p : ℝ × ℝ => ψ p.1)
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    apply ContinuousOn.comp hψC continuousOn_fst
    intro p hp
    exact hp.1
  -- The second coordinate is continuous on the rectangle.
  have hy : ContinuousOn (fun p : ℝ × ℝ => p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) := continuousOn_snd
  -- The difference y - φ(x) is continuous.
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 - φ p.1)
      (Set.Icc a b ×ˢ Set.Icc c d) := ContinuousOn.sub hy hφP
  -- The difference ψ(x) - y is continuous.
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ψ p.1 - p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) := ContinuousOn.sub hψP hy
  -- The minimum of the two differences is continuous.
  have hmin : ContinuousOn (fun p : ℝ × ℝ => min (p.2 - φ p.1) (ψ p.1 - p.2))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    tIII_aux_min _ (fun p : ℝ × ℝ => p.2 - φ p.1) (fun p : ℝ × ℝ => ψ p.1 - p.2) h1 h2
  -- Multiplying that minimum by the constant N keeps continuity.
  have hmul : ContinuousOn (fun p : ℝ × ℝ =>
      N * min (p.2 - φ p.1) (ψ p.1 - p.2))
      (Set.Icc a b ×ˢ Set.Icc c d) := ContinuousOn.mul continuousOn_const hmin
  -- Taking the minimum with the constant 1 keeps continuity.
  have hmin1 : ContinuousOn (fun p : ℝ × ℝ =>
      min 1 (N * min (p.2 - φ p.1) (ψ p.1 - p.2)))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    tIII_aux_min _ (fun _ : ℝ × ℝ => (1 : ℝ))
      (fun p : ℝ × ℝ => N * min (p.2 - φ p.1) (ψ p.1 - p.2)) continuousOn_const hmul
  -- Taking the maximum with the constant 0 keeps continuity.
  have hmax : ContinuousOn (fun p : ℝ × ℝ =>
      max 0 (min 1 (N * min (p.2 - φ p.1) (ψ p.1 - p.2))))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    tIII_aux_max _ (fun _ : ℝ × ℝ => (0 : ℝ))
      (fun p : ℝ × ℝ => min 1 (N * min (p.2 - φ p.1) (ψ p.1 - p.2))) continuousOn_const hmin1
  -- The goal is exactly this continuity statement on the product set.
  exact hmax
end P_tIII_1_11h
alias tIII_1_11h := P_tIII_1_11h.tIII_1_11h

/- III.1.11m: Bounds with a cut-off -/
namespace P_tIII_1_11m
theorem tIII_1_11m (χ u w t K : ℝ) (h₁ : 0 ≤ χ - u) (h₂ : χ - u ≤ w) (ht : |t| ≤ K) : u * t + -K * w ≤ χ * t ∧ χ * t ≤ u * t + K * w := by
  -- The cutoff is nonnegative.
  have hK : 0 ≤ K := le_trans (abs_nonneg t) ht
  -- The absolute-value bound gives a lower bound on t.
  have htlo : -K ≤ t := (abs_le.mp ht).1
  -- The absolute-value bound gives an upper bound on t.
  have hthi : t ≤ K := (abs_le.mp ht).2
  -- The difference of the two terms is the product of the difference and t.
  have hmul : χ * t - u * t = (χ - u) * t := by ring
  -- The product with K - t is nonnegative.
  have hp1 : 0 ≤ (χ - u) * (K - t) :=
    mul_nonneg h₁ (by linarith)
  -- The product with t + K is nonnegative.
  have hp2 : 0 ≤ (χ - u) * (t + K) :=
    mul_nonneg h₁ (by linarith)
  -- The gap between w and χ - u is nonnegative.
  have hgap : 0 ≤ w - (χ - u) := by linarith
  -- The gap multiplied by K is nonnegative.
  have hp3 : 0 ≤ (w - (χ - u)) * K := mul_nonneg hgap hK
  constructor <;> nlinarith [hmul, hp1, hp2, hp3]
end P_tIII_1_11m
alias tIII_1_11m := P_tIII_1_11m.tIII_1_11m

/- III.1.11n: The double integral of two bumps along graphs -/
namespace P_tIII_1_11n
theorem tIII_1_11n (a b c d N : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hN : 0 < N) (φ ψ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) (hψ : ContOn (Set.Icc a b) ψ) : CtsRect a b c d (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2) + 2 / (1 + (N * (y - ψ x)) ^ 2)) ∧ integral2 a b c d (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2) + 2 / (1 + (N * (y - ψ x)) ^ 2)) ≤ 2 * (2 * Real.pi / N * (b - a)) := by
  -- Each bump is continuous and has the required integral bound.
  have hA := tIII_1_11g a b c d N hab hcd hN φ hφ
  have hB := tIII_1_11g a b c d N hab hcd hN ψ hψ
  -- The sum of the two bumps is continuous on the rectangle.
  have hcont :
      CtsRect a b c d
        (fun x y =>
          2 / (1 + (N * (y - φ x)) ^ 2) +
          2 / (1 + (N * (y - ψ x)) ^ 2)) := by
    exact (tIII_0_3 a b c d
      (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2))
      (fun x y => 2 / (1 + (N * (y - ψ x)) ^ 2))
      0 hA.1 hB.1).2.2.2.1
  -- Linearity expresses the integral of the sum as the sum of the integrals.
  have hEq :=
    (tIII_1_9 a b c d 1 hab hcd
      (fun x y => 2 / (1 + (N * (y - φ x)) ^ 2))
      (fun x y => 2 / (1 + (N * (y - ψ x)) ^ 2))
      hA.1 hB.1).1
  simp only [one_mul] at hEq
  constructor
  · exact hcont
  · rw [hEq]
    linarith [hA.2, hB.2]
end P_tIII_1_11n
alias tIII_1_11n := P_tIII_1_11n.tIII_1_11n

/- III.1.11o: Continuous bounds for a function on a region between two graphs -/
namespace P_tIII_1_11o
theorem tIII_1_11o (a b c d N K : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hN : 0 < N) (φ ψ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) (hψ : ContOn (Set.Icc a b) ψ) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K) (hK₀ : 0 ≤ K) : ∃ g k : ℝ → ℝ → ℝ, CtsRect a b c d g ∧ CtsRect a b c d k ∧ (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, g x y ≤ onRegion φ ψ f x y ∧ onRegion φ ψ f x y ≤ k x y) ∧ integral2 a b c d k - integral2 a b c d g ≤ 2 * K * (2 * (2 * Real.pi / N * (b - a))) := by
  -- The cutoff function B(x,y) = max 0 (min 1 (N * min (y - φ x) (ψ x - y))).
  let B : ℝ → ℝ → ℝ := fun x y => max 0 (min 1 (N * min (y - φ x) (ψ x - y)))
  -- The error bump W(x,y) is the sum of the two bumps.
  let W : ℝ → ℝ → ℝ := fun x y =>
    2 / (1 + (N * (y - φ x)) ^ 2) + 2 / (1 + (N * (y - ψ x)) ^ 2)
  -- U(x,y) = B(x,y) * f(x,y), the cut-off version of f.
  let U : ℝ → ℝ → ℝ := fun x y => B x y * f x y
  let g : ℝ → ℝ → ℝ := fun x y => U x y + (-K) * W x y
  let k : ℝ → ℝ → ℝ := fun x y => U x y + K * W x y

  -- Step 1: the cutoff B is continuous on the rectangle.
  have hB : CtsRect a b c d B := by
    exact tIII_1_11h a b c d N φ ψ hφ hψ

  -- Step 2: W is continuous and its integral is bounded.
  have hWdata := tIII_1_11n a b c d N hab hcd hN φ ψ hφ hψ
  have hW : CtsRect a b c d W := by
    exact hWdata.1
  have hWint : integral2 a b c d W ≤ 2 * (2 * Real.pi / N * (b - a)) := by
    exact hWdata.2

  -- Step 3: U = B * f is continuous (product part of tIII_0_3).
  have hU : CtsRect a b c d U := by
    exact (tIII_0_3 a b c d B f 0 hB hf).2.2.2.2.2

  -- Step 4: the scaled bumps (-K) * W and K * W are continuous (scalar part).
  have hNegW : CtsRect a b c d (fun x y => (-K) * W x y) := by
    exact (tIII_0_3 a b c d W U (-K) hW hU).2.2.2.2.1
  have hPosW : CtsRect a b c d (fun x y => K * W x y) := by
    exact (tIII_0_3 a b c d W U K hW hU).2.2.2.2.1

  -- Step 5: g and k are continuous as sums (sum part of tIII_0_3).
  have hG : CtsRect a b c d g := by
    exact (tIII_0_3 a b c d U (fun x y => (-K) * W x y) 0 hU hNegW).2.2.2.1
  have hKfun : CtsRect a b c d k := by
    exact (tIII_0_3 a b c d U (fun x y => K * W x y) 0 hU hPosW).2.2.2.1

  -- Step 6: linearity of the integral gives the two integral formulas.
  have hgInt : integral2 a b c d g =
      integral2 a b c d U + (-K) * integral2 a b c d W := by
    exact (tIII_1_9 a b c d (-K) hab hcd U W hU hW).1
  have hkInt : integral2 a b c d k =
      integral2 a b c d U + K * integral2 a b c d W := by
    exact (tIII_1_9 a b c d K hab hcd U W hU hW).1

  -- Step 7: pointwise sandwich g ≤ onRegion f ≤ k on the rectangle.
  have hbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      g x y ≤ onRegion φ ψ f x y ∧ onRegion φ ψ f x y ≤ k x y := by
    intro x hx y hy
    have hfb : |f x y| ≤ K := hK x hx y hy
    have hd := tIII_1_11d (φ x) (ψ x) y N hN
    show B x y * f x y + (-K) * W x y ≤ onRegion φ ψ f x y ∧
      onRegion φ ψ f x y ≤ B x y * f x y + K * W x y
    by_cases h : φ x ≤ y ∧ y ≤ ψ x
    · -- Inside the region: onRegion equals f, and the cutoff indicator is 1.
      have hon : onRegion φ ψ f x y = f x y := by
        unfold onRegion
        rw [if_pos h]
      have hd' : 0 ≤ 1 - B x y ∧ 1 - B x y ≤ W x y := by
        rw [if_pos h] at hd
        exact ⟨hd.1, hd.2⟩
      have key := tIII_1_11m 1 (B x y) (W x y) (f x y) K hd'.1 hd'.2 hfb
      rw [hon]
      constructor
      · linarith [key.1]
      · linarith [key.2]
    · -- Outside the region: onRegion equals 0, and the cutoff indicator is 0.
      have hon : onRegion φ ψ f x y = 0 := by
        unfold onRegion
        rw [if_neg h]
      have hd' : 0 ≤ 0 - B x y ∧ 0 - B x y ≤ W x y := by
        rw [if_neg h] at hd
        exact ⟨hd.1, hd.2⟩
      have key := tIII_1_11m 0 (B x y) (W x y) (f x y) K hd'.1 hd'.2 hfb
      rw [hon]
      constructor
      · linarith [key.1]
      · linarith [key.2]

  -- Step 8: the gap between the integrals of k and g is 2K times the integral of W, which is bounded.
  have hgap : integral2 a b c d k - integral2 a b c d g =
      2 * K * integral2 a b c d W := by
    rw [hkInt, hgInt]
    ring
  have hKW : K * integral2 a b c d W ≤ K * (2 * (2 * Real.pi / N * (b - a))) :=
    mul_le_mul_of_nonneg_left hWint hK₀
  refine ⟨g, k, hG, hKfun, hbound, ?_⟩
  rw [hgap]
  nlinarith [hKW]
end P_tIII_1_11o
alias tIII_1_11o := P_tIII_1_11o.tIII_1_11o

/- III.1.11b: Functions cut off along continuous graphs are integrable -/
namespace P_tIII_1_11b
theorem tIII_1_11b (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (φ ψ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) (hψ : ContOn (Set.Icc a b) ψ) (h : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : ∀ ε > 0, ∃ (P : Partition a b) (Q : Partition c d), upperSum2 (onRegion φ ψ f) P Q - lowerSum2 (onRegion φ ψ f) P Q < ε := by
  -- Step 1: f is bounded on the rectangle, with bound K₀.
  obtain ⟨K₀, hK₀⟩ := tIII_0_2 a b c d f hf
  -- Step 2: replace the bound by K = max K₀ 0, which is nonnegative.
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K₀ 0 := ⟨_, rfl⟩
  have hKnonneg : 0 ≤ K := by
    rw [hKdef]
    exact le_max_right _ _
  -- Step 3: |f x y| ≤ K on the whole rectangle.
  have hKbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K := by
    intro x hx y hy
    rw [hKdef]
    exact le_trans (hK₀ x hx y hy) (le_max_left _ _)
  -- Step 4: for every tolerance η > 0, build continuous sandwiches with small gap.
  have happ : ∀ η > 0,
      ∃ g k : ℝ → ℝ → ℝ,
        CtsRect a b c d g ∧ CtsRect a b c d k ∧
        (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
          g x y ≤ onRegion φ ψ f x y ∧ onRegion φ ψ f x y ≤ k x y) ∧
        integral2 a b c d k - integral2 a b c d g < η := by
    intro η hη
    have hη' : η ≠ 0 := ne_of_gt hη
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    -- The numerator T = 8 K π (b - a) is nonnegative.
    have hTnonneg : 0 ≤ 8 * K * Real.pi * (b - a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKnonneg) Real.pi_pos.le) hba
    -- Step 4a: choose N = T / η + 1 > 0.
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (8 * K * Real.pi * (b - a)) / η + 1 := ⟨_, rfl⟩
    have hN : 0 < N := by
      have hdiv : 0 ≤ (8 * K * Real.pi * (b - a)) / η :=
        div_nonneg hTnonneg (le_of_lt hη)
      rw [hNdef]
      linarith
    -- Step 4b: η * N = T + η.
    have hNid : η * N = 8 * K * Real.pi * (b - a) + η := by
      have h1 : η * ((8 * K * Real.pi * (b - a)) / η) = 8 * K * Real.pi * (b - a) := by
        field_simp
      rw [hNdef, mul_add, h1, mul_one]
    -- Step 4c: T < η * N.
    have hTlt : 8 * K * Real.pi * (b - a) < η * N := by
      rw [hNid]
      linarith
    -- Step 4d: the error 2 K (2 (2π/N (b - a))) equals T / N, which is less than η.
    have hsmall :
        2 * K * (2 * (2 * Real.pi / N * (b - a))) < η := by
      have heq :
          2 * K * (2 * (2 * Real.pi / N * (b - a))) =
            (8 * K * Real.pi * (b - a)) / N := by
        ring
      rw [heq]
      exact (div_lt_iff₀ hN).2 hTlt
    -- Step 4e: the approximation theorem gives the sandwich with this error.
    obtain ⟨g, k, hg, hk, horder, hgap⟩ :=
      tIII_1_11o a b c d N K hab hcd hN φ ψ hφ hψ f hf hKbound hKnonneg
    refine ⟨g, k, hg, hk, horder, ?_⟩
    exact lt_of_le_of_lt hgap hsmall
  -- Step 5: the Darboux criterion turns these sandwiches into the required partitions.
  intro ε hε
  exact tIII_1_11f a b c d hab hcd (onRegion φ ψ f) happ ε hε
end P_tIII_1_11b
alias tIII_1_11b := P_tIII_1_11b.tIII_1_11b

/- III.1.11: Double integrals over a region between two graphs -/
namespace P_tIII_1_11
theorem tIII_1_11 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (φ ψ : ℝ → ℝ) (hφ : ContOn (Set.Icc a b) φ) (hψ : ContOn (Set.Icc a b) ψ) (h : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : Integrable2 a b c d (onRegion φ ψ f) ∧ integral2 a b c d (onRegion φ ψ f) = integral a b (fun x => integral (φ x) (ψ x) (f x)) := by
  obtain ⟨K, hK⟩ := tIII_0_2 a b c d f hf
  -- The inner integral of the cut-off function runs over the vertical section of the region.
  have hin : ∀ x ∈ Set.Icc a b, Integrable c d (onRegion φ ψ f x) ∧
      integral c d (onRegion φ ψ f x) = integral (φ x) (ψ x) (f x) := fun x hx =>
    tIII_1_11a c d (φ x) (ψ x) (h x hx).1 (h x hx).2.1 (h x hx).2.2 (f x)
      ((tIII_0_3 a b c d f f 0 hf hf).1 x hx)
  -- The cut-off function is bounded.
  have hval : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |onRegion φ ψ f x y| ≤ K := by
    intro x hx y hy
    unfold onRegion
    split_ifs
    · exact hK x hx y hy
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hK x hx y hy)
  -- So is the function of its inner integrals.
  have hG : BddOn a b (fun x => integral c d (onRegion φ ψ f x)) := by
    refine ⟨K * (d - c), fun x hx => abs_le.mpr ?_⟩
    have h1 := t6_4_6b c d (-K) K hcd (onRegion φ ψ f x) (hin x hx).1
      (fun y hy => abs_le.mp (hval x hx y hy))
    exact ⟨by linarith [h1.1], h1.2⟩
  -- The lower integral of that function lies between all lower and all upper sums.
  have hI : ∀ (P : Partition a b) (Q : Partition c d),
      lowerSum2 (onRegion φ ψ f) P Q ≤ lowerInt a b (fun x => integral c d (onRegion φ ψ f x)) ∧
      lowerInt a b (fun x => integral c d (onRegion φ ψ f x)) ≤ upperSum2 (onRegion φ ψ f) P Q := by
    intro P Q
    haveI : Nonempty (Partition a b) := ⟨P⟩
    have h1 := tIII_1_2 a b c d hab hcd (onRegion φ ψ f) ⟨K, hval⟩ (fun x hx => (hin x hx).1) P Q
    have hb : BddAbove (Set.range fun P' : Partition a b =>
        lowerSum (fun x => integral c d (onRegion φ ψ f x)) P') := by
      refine ⟨upperSum (fun x => integral c d (onRegion φ ψ f x)) P, ?_⟩
      rintro _ ⟨P', rfl⟩
      exact t6_1_3 a b _ hG P' P
    constructor
    · exact h1.1.trans (le_ciSup hb P)
    · exact (ciSup_le fun P' => t6_1_3 a b _ hG P' P).trans h1.2
  have hint := (tIII_1_4 a b c d _ hab hcd (onRegion φ ψ f) ⟨K, hval⟩ hI
    (tIII_1_11b a b c d hab hcd φ ψ hφ hψ h f hf)).1
  refine ⟨hint, ?_⟩
  rw [← (tIII_1_8 a b c d hab hcd (onRegion φ ψ f) hint (fun x hx => (hin x hx).1)).2]
  exact (tIII_1_0a a b _ _ fun x hx => (hin x hx).2).2
end P_tIII_1_11
alias tIII_1_11 := P_tIII_1_11.tIII_1_11

/- III.1.12: The area under a graph (Analysis I, 6.8.1) -/
namespace P_tIII_1_12
theorem tIII_1_12 (a b M : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (h : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ M) (hM : 0 ≤ M) : Integrable2 a b 0 M (onRegion (fun _ => 0) f (fun _ _ => 1)) ∧ integral2 a b 0 M (onRegion (fun _ => 0) f (fun _ _ => 1)) = integral a b f := by
  -- The region lies between the graphs of 0 and f; the integrand is the constant 1.
  have h1 := tIII_1_11 a b 0 M hab hM (fun _ => 0) f
    (fun x _ ε hε => ⟨1, one_pos, fun _ _ _ => by simpa using hε⟩) hf
    (fun x hx => ⟨le_rfl, (h x hx).1, (h x hx).2⟩) (fun _ _ => 1)
    (fun x _ y _ ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩)
  refine ⟨h1.1, h1.2.trans ?_⟩
  -- The inner integral of 1 over [0, f x] is f x.
  refine (tIII_1_0a a b _ _ fun x hx => ?_).2
  have h2 := (tII_2_0 0 (f x) 1 (h x hx).1).2
  linarith
end P_tIII_1_12
alias tIII_1_12 := P_tIII_1_12.tIII_1_12

/- III.2.1a: One layer of a triple sum and the double integral -/
namespace P_tIII_2_1a
theorem tIII_2_1a (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hb : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |f x y z| ≤ K) (x x' : ℝ) (hx : a₁ ≤ x) (hx' : x' ≤ b₁) (u : ℝ) (hu : u ∈ Set.Icc x x') (hs : Integrable2 a₂ b₂ a₃ b₃ (f u)) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃, sInf (vals3 f x x' y (Q.next y) z (R.next z)) * ((Q.next y - y) * (R.next z - z)) ≤ integral2 a₂ b₂ a₃ b₃ (f u) ∧ integral2 a₂ b₂ a₃ b₃ (f u) ≤ ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃, sSup (vals3 f x x' y (Q.next y) z (R.next z)) * ((Q.next y - y) * (R.next z - z)) := by
  rcases hb with ⟨K, hK⟩
  -- Compare the extrema on each small box with those for the fixed slice.
  have cellBounds :
      ∀ y ∈ Q.points.erase b₂, ∀ z ∈ R.points.erase b₃,
        sInf (vals3 f x x' y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)) ≤
          sInf (vals2 (f u) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)) ∧
        sSup (vals2 (f u) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)) ≤
          sSup (vals3 f x x' y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)) := by
    intro y hy z hz
    -- The partition facts give the endpoints of the two small intervals.
    have hyPts : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    have hzPts : z ∈ R.points := (Finset.mem_erase.mp hz).2
    have hyInfo := t6_0_1 a₂ b₂ Q y hy
    have hzInfo := t6_0_1 a₃ b₃ R z hz
    -- The interval endpoints lie in the original rectangle.
    have hyLo : a₂ ≤ y := (Q.subset y hyPts).1
    have hyNextHi : Q.next y ≤ b₂ := (Q.subset (Q.next y) hyInfo.1).2
    have hzLo : a₃ ≤ z := (R.subset z hzPts).1
    have hzNextHi : R.next z ≤ b₃ := (R.subset (R.next z) hzInfo.1).2
    -- Name the sets of values on the box and on the fixed slice.
    let S := vals3 f x x' y (Q.next y) z (R.next z)
    let T := vals2 (f u) y (Q.next y) z (R.next z)
    -- Every value on the box is bounded by the global bound.
    have hSbound : ∀ w ∈ S, -K ≤ w ∧ w ≤ K := by
      intro w hw
      change w ∈ vals3 f x x' y (Q.next y) z (R.next z) at hw
      rcases hw with ⟨p, hp, q, hq, r, hr, rfl⟩
      have hpGlobal : p ∈ Set.Icc a₁ b₁ :=
        ⟨le_trans hx hp.1, le_trans hp.2 hx'⟩
      have hqGlobal : q ∈ Set.Icc a₂ b₂ :=
        ⟨le_trans hyLo hq.1, le_trans hq.2 hyNextHi⟩
      have hrGlobal : r ∈ Set.Icc a₃ b₃ :=
        ⟨le_trans hzLo hr.1, le_trans hr.2 hzNextHi⟩
      exact abs_le.mp (hK p hpGlobal q hqGlobal r hrGlobal)
    -- Thus the set of box values is bounded below and above.
    have hSbelow : BddBelow S := by
      refine ⟨-K, ?_⟩
      intro w hw
      exact (hSbound w hw).1
    have hSabove : BddAbove S := by
      refine ⟨K, ?_⟩
      intro w hw
      exact (hSbound w hw).2
    -- Both value sets are nonempty, using the left endpoints.
    have hyI : y ∈ Set.Icc y (Q.next y) :=
      ⟨le_rfl, le_of_lt hyInfo.2.1⟩
    have hzI : z ∈ Set.Icc z (R.next z) :=
      ⟨le_rfl, le_of_lt hzInfo.2.1⟩
    have hSne : S.Nonempty := by
      refine ⟨f u y z, ?_⟩
      exact ⟨u, hu, y, hyI, z, hzI, rfl⟩
    have hTne : T.Nonempty := by
      refine ⟨f u y z, ?_⟩
      exact ⟨y, hyI, z, hzI, rfl⟩
    -- Values on the fixed slice are also values on the full box.
    have hInf : sInf S ≤ sInf T := by
      apply le_csInf hTne
      intro v hv
      change v ∈ vals2 (f u) y (Q.next y) z (R.next z) at hv
      rcases hv with ⟨q, hq, r, hr, rfl⟩
      apply csInf_le hSbelow
      exact ⟨u, hu, q, hq, r, hr, rfl⟩
    have hSup : sSup T ≤ sSup S := by
      apply csSup_le hTne
      intro v hv
      change v ∈ vals2 (f u) y (Q.next y) z (R.next z) at hv
      rcases hv with ⟨q, hq, r, hr, rfl⟩
      apply le_csSup hSabove
      exact ⟨u, hu, q, hq, r, hr, rfl⟩
    -- The area of each cell is nonnegative.
    have hcoef : 0 ≤ (Q.next y - y) * (R.next z - z) :=
      mul_nonneg (le_of_lt (sub_pos.mpr hyInfo.2.1))
        (le_of_lt (sub_pos.mpr hzInfo.2.1))
    exact ⟨mul_le_mul_of_nonneg_right hInf hcoef,
      mul_le_mul_of_nonneg_right hSup hcoef⟩
  -- Summing the lower comparisons gives the lower-sum bound.
  have hlow :
      (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
        sInf (vals3 f x x' y (Q.next y) z (R.next z)) *
          ((Q.next y - y) * (R.next z - z))) ≤
        lowerSum2 (f u) Q R := by
    unfold lowerSum2
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cellBounds y hy z hz).1
  -- Summing the upper comparisons gives the upper-sum bound.
  have hhigh :
      upperSum2 (f u) Q R ≤
        ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          sSup (vals3 f x x' y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)) := by
    unfold upperSum2
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cellBounds y hy z hz).2
  -- The double-integral theorem bounds the lower and upper double sums.
  have hDouble := tIII_1_4a a₂ b₂ a₃ b₃ (f u) hs Q R
  exact ⟨le_trans hlow hDouble.1, le_trans hDouble.2 hhigh⟩
end P_tIII_2_1a
alias tIII_2_1a := P_tIII_2_1a.tIII_2_1a

/- III.2.1: Triple sums and iterated integrals -/
namespace P_tIII_2_1
theorem tIII_2_1 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hb : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |f x y z| ≤ K) (hs : ∀ x ∈ Set.Icc a₁ b₁, Integrable2 a₂ b₂ a₃ b₃ (f x)) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : lowerSum3 f P Q R ≤ lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P ∧ upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P ≤ upperSum3 f P Q R := by
  -- Rewrite the lower triple sum as a sum over x of inner double sums times the width of [x, next x].
  have hL : lowerSum3 f P Q R =
      ∑ x ∈ P.points.erase b₁,
        (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z))) * (P.next x - x) := by
    unfold lowerSum3
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  -- Rewrite the upper triple sum in the same way.
  have hU : upperSum3 f P Q R =
      ∑ x ∈ P.points.erase b₁,
        (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z))) * (P.next x - x) := by
    unfold upperSum3
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  constructor
  · rw [hL]
    unfold lowerSum
    apply Finset.sum_le_sum
    intro x hx
    -- The point x lies in the original interval.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    -- The successor of x is at most b₁ and strictly larger than x.
    have hnext := t6_0_1 a₁ b₁ P x hx
    have hpos : x < P.next x := hnext.2.1
    have hnb : P.next x ≤ b₁ := hnext.2.2.1
    -- The width of the subinterval is nonnegative.
    have hwidth : 0 ≤ P.next x - x := by linarith
    -- The left endpoint x lies in [x, next x].
    have hu : x ∈ Set.Icc x (P.next x) := ⟨le_rfl, le_of_lt hpos⟩
    -- Every point of [x, next x] lies in [a₁, b₁].
    have hmem : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a₁ b₁ := by
      intro u hu'
      exact ⟨le_trans (P.subset x hxmem).1 hu'.1, le_trans hu'.2 hnb⟩
    -- The inner lower double sum is a lower bound for every integral2 (f u), so it is below their infimum.
    have hlow :
        (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z)))
        ≤ sInf ((fun t => integral2 a₂ b₂ a₃ b₃ (f t)) '' Set.Icc x (P.next x)) := by
      refine le_csInf ⟨integral2 a₂ b₂ a₃ b₃ (f x), x, hu, rfl⟩ ?_
      rintro _ ⟨u, hu', rfl⟩
      exact (tIII_2_1a a₁ b₁ a₂ b₂ a₃ b₃ f hb x (P.next x) (P.subset x hxmem).1 hnb u hu'
        (hs u (hmem u hu')) Q R).1
    -- Multiply the comparison by the nonnegative width.
    exact mul_le_mul_of_nonneg_right hlow hwidth
  · rw [hU]
    unfold upperSum
    apply Finset.sum_le_sum
    intro x hx
    -- The point x lies in the original interval.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    -- The successor of x is at most b₁ and strictly larger than x.
    have hnext := t6_0_1 a₁ b₁ P x hx
    have hpos : x < P.next x := hnext.2.1
    have hnb : P.next x ≤ b₁ := hnext.2.2.1
    -- The width of the subinterval is nonnegative.
    have hwidth : 0 ≤ P.next x - x := by linarith
    -- The left endpoint x lies in [x, next x].
    have hu : x ∈ Set.Icc x (P.next x) := ⟨le_rfl, le_of_lt hpos⟩
    -- Every point of [x, next x] lies in [a₁, b₁].
    have hmem : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a₁ b₁ := by
      intro u hu'
      exact ⟨le_trans (P.subset x hxmem).1 hu'.1, le_trans hu'.2 hnb⟩
    -- The supremum of integral2 (f u) over [x, next x] is at most the inner upper double sum.
    have hup :
        sSup ((fun t => integral2 a₂ b₂ a₃ b₃ (f t)) '' Set.Icc x (P.next x))
        ≤ (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) *
            ((Q.next y - y) * (R.next z - z))) := by
      refine csSup_le ⟨integral2 a₂ b₂ a₃ b₃ (f x), x, hu, rfl⟩ ?_
      rintro _ ⟨u, hu', rfl⟩
      exact (tIII_2_1a a₁ b₁ a₂ b₂ a₃ b₃ f hb x (P.next x) (P.subset x hxmem).1 hnb u hu'
        (hs u (hmem u hu')) Q R).2
    -- Multiply the comparison by the nonnegative width.
    exact mul_le_mul_of_nonneg_right hup hwidth
end P_tIII_2_1
alias tIII_2_1 := P_tIII_2_1.tIII_2_1

/- III.2.2a: Continuous functions on a box are uniformly continuous -/
namespace P_tIII_2_2a
theorem tIII_2_2a (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, |u - x| < δ → |v - y| < δ → |w - z| < δ → |f u v w - f x y z| < ε := by
  -- Fix ε > 0 and assume, for contradiction, that no δ works.
  intro ε hε
  by_contra hcon
  push_neg at hcon
  -- For each k there are points at distance below 1/(k+1) whose values differ by at least ε.
  have h' : ∀ k : ℕ, ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂, ∃ z ∈ Set.Icc a₃ b₃,
      ∃ u ∈ Set.Icc a₁ b₁, ∃ v ∈ Set.Icc a₂ b₂, ∃ w ∈ Set.Icc a₃ b₃,
      |u - x| < 1 / ((k:ℝ) + 1) ∧ |v - y| < 1 / ((k:ℝ) + 1) ∧ |w - z| < 1 / ((k:ℝ) + 1) ∧
      ε ≤ |f u v w - f x y z| := by
    intro k
    exact hcon (1 / ((k:ℝ) + 1)) (by positivity)
  -- Choose the bad points as sequences.
  choose x hx y hy z hz u hu v hv w hw hd using h'
  have hd1 : ∀ k : ℕ, |u k - x k| < 1 / ((k:ℝ) + 1) := fun k => (hd k).1
  have hd2 : ∀ k : ℕ, |v k - y k| < 1 / ((k:ℝ) + 1) := fun k => (hd k).2.1
  have hd3 : ∀ k : ℕ, |w k - z k| < 1 / ((k:ℝ) + 1) := fun k => (hd k).2.2.1
  have hd4 : ∀ k : ℕ, ε ≤ |f (u k) (v k) (w k) - f (x k) (y k) (z k)| := fun k => (hd k).2.2.2
  -- Bolzano-Weierstrass on the box gives a convergent subsequence of the x, y, z points.
  obtain ⟨φ, hφ, x₀, hx₀, y₀, hy₀, z₀, hz₀, hlx, hly, hlz⟩ :=
    tIII_0_1b a₁ b₁ a₂ b₂ a₃ b₃ x y z hx hy hz
  -- Uniform continuity is not needed: continuity at the limit point with ε/2 is enough.
  unfold CtsBox at hf
  obtain ⟨δ, hδ, hcont⟩ := hf x₀ hx₀ y₀ hy₀ z₀ hz₀ (ε / 2) (by linarith)
  unfold Lim at hlx hly hlz
  -- Convergence of the subsequences: they are within δ/2 of the limit point eventually.
  obtain ⟨N1, hN1⟩ := hlx (δ / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hly (δ / 2) (by linarith)
  obtain ⟨N3, hN3⟩ := hlz (δ / 2) (by linarith)
  -- Archimedes: 1/(N4+1) is smaller than δ/2.
  obtain ⟨N4, hN4⟩ := exists_nat_one_div_lt (show (0:ℝ) < δ / 2 by linarith)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n : ℕ, N1 ≤ n ∧ N2 ≤ n ∧ N3 ≤ n ∧ N4 ≤ n :=
    ⟨N1 + N2 + N3 + N4, by omega, by omega, by omega, by omega⟩
  -- A strictly increasing φ satisfies k ≤ φ k.
  have hid : ∀ m : ℕ, m ≤ φ m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self m)))
  have hnφ : (n:ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hid n
  -- The index φ n is large enough that 1/(φ n + 1) is below δ/2.
  have hN4φ : (N4:ℝ) ≤ (φ n : ℝ) := by
    have : (N4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn4
    linarith
  have hsmall1 : 1 / ((φ n : ℝ) + 1) < δ / 2 := by
    have h1 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N4 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  -- At index φ n, the x, y, z points are within δ/2 of the limit point.
  have e1 : |x (φ n) - x₀| < δ / 2 := hN1 n hn1
  have e2 : |y (φ n) - y₀| < δ / 2 := hN2 n hn2
  have e3 : |z (φ n) - z₀| < δ / 2 := hN3 n hn3
  -- The u, v, w points are within δ of the limit point.
  have hu1 : |u (φ n) - x₀| < δ := by
    have t : |u (φ n) - x₀| ≤ |u (φ n) - x (φ n)| + |x (φ n) - x₀| := abs_sub_le _ _ _
    have := hd1 (φ n)
    linarith
  have hv1 : |v (φ n) - y₀| < δ := by
    have t : |v (φ n) - y₀| ≤ |v (φ n) - y (φ n)| + |y (φ n) - y₀| := abs_sub_le _ _ _
    have := hd2 (φ n)
    linarith
  have hw1 : |w (φ n) - z₀| < δ := by
    have t : |w (φ n) - z₀| ≤ |w (φ n) - z (φ n)| + |z (φ n) - z₀| := abs_sub_le _ _ _
    have := hd3 (φ n)
    linarith
  -- Continuity at the limit point bounds both f-values by ε/2.
  have c1 : |f (u (φ n)) (v (φ n)) (w (φ n)) - f x₀ y₀ z₀| < ε / 2 :=
    hcont _ (hu (φ n)) _ (hv (φ n)) _ (hw (φ n)) hu1 hv1 hw1
  have c2 : |f (x (φ n)) (y (φ n)) (z (φ n)) - f x₀ y₀ z₀| < ε / 2 :=
    hcont _ (hx (φ n)) _ (hy (φ n)) _ (hz (φ n)) (by linarith) (by linarith) (by linarith)
  -- Triangle inequality through f x₀ y₀ z₀ gives a gap below ε.
  have c4 : |f (u (φ n)) (v (φ n)) (w (φ n)) - f (x (φ n)) (y (φ n)) (z (φ n))| < ε := by
    have t := abs_sub_le (f (u (φ n)) (v (φ n)) (w (φ n))) (f x₀ y₀ z₀)
      (f (x (φ n)) (y (φ n)) (z (φ n)))
    rw [abs_sub_comm (f x₀ y₀ z₀)] at t
    linarith
  -- This contradicts the choice of the bad points at index φ n.
  have c3 := hd4 (φ n)
  linarith
end P_tIII_2_2a
alias tIII_2_2a := P_tIII_2_2a.tIII_2_2a

/- III.2.2d: Continuous functions on a box are bounded -/
namespace P_tIII_2_2d
theorem tIII_2_2d (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |f x y z| ≤ K := by
  classical
  -- Assume, for contradiction, that no constant bounds the function on the box.
  by_contra hNo
  -- For every natural number k, the box contains a point where |f| exceeds k.
  have hpoint : ∀ k : ℕ, ∃ x ∈ Set.Icc a₁ b₁, ∃ y ∈ Set.Icc a₂ b₂,
      ∃ z ∈ Set.Icc a₃ b₃, (k : ℝ) < |f x y z| := by
    intro k
    by_contra h
    -- If no value exceeds k, then k itself would be a bound, contradicting hNo.
    have hbound : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
        ∀ z ∈ Set.Icc a₃ b₃, |f x y z| ≤ (k : ℝ) := by
      intro x hx y hy z hz
      by_contra hgt
      exact h ⟨x, hx, y, hy, z, hz, not_le.mp hgt⟩
    exact hNo ⟨(k : ℝ), hbound⟩
  -- Choose a sequence of points of the box with |f| at the point exceeding k.
  choose x hx y hy z hz hbig using hpoint
  -- Extract a subsequence along which all three coordinates converge.
  obtain ⟨φ, hφ, x₀, hx₀, y₀, hy₀, z₀, hz₀, hxlim, hylim, hzlim⟩ :=
    tIII_0_1b a₁ b₁ a₂ b₂ a₃ b₃ x y z hx hy hz
  -- Continuity at the limit point, with error bound 1.
  obtain ⟨δ, hδ, hlocal⟩ := hf x₀ hx₀ y₀ hy₀ z₀ hz₀ 1 (by norm_num)
  -- Each coordinate of the subsequence is eventually within δ of its limit.
  obtain ⟨Nx, hxevent⟩ := hxlim δ hδ
  obtain ⟨Ny, hyevent⟩ := hylim δ hδ
  obtain ⟨Nz, hzevent⟩ := hzlim δ hδ
  -- Pick a natural index n beyond all thresholds and beyond |f x₀ y₀ z₀| + 1.
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((Nx : ℝ) + (Ny : ℝ) + (Nz : ℝ) + |f x₀ y₀ z₀| + 1)
  -- Show Nx ≤ n.
  have hnNx : Nx ≤ n := by
    have hNy0 : (0 : ℝ) ≤ (Ny : ℝ) := by positivity
    have hNz0 : (0 : ℝ) ≤ (Nz : ℝ) := by positivity
    have : (Nx : ℝ) ≤ (n : ℝ) := by
      linarith [abs_nonneg (f x₀ y₀ z₀)]
    exact_mod_cast this
  -- Show Ny ≤ n.
  have hnNy : Ny ≤ n := by
    have hNx0 : (0 : ℝ) ≤ (Nx : ℝ) := by positivity
    have hNz0 : (0 : ℝ) ≤ (Nz : ℝ) := by positivity
    have : (Ny : ℝ) ≤ (n : ℝ) := by
      linarith [abs_nonneg (f x₀ y₀ z₀)]
    exact_mod_cast this
  -- Show Nz ≤ n.
  have hnNz : Nz ≤ n := by
    have hNx0 : (0 : ℝ) ≤ (Nx : ℝ) := by positivity
    have hNy0 : (0 : ℝ) ≤ (Ny : ℝ) := by positivity
    have : (Nz : ℝ) ≤ (n : ℝ) := by
      linarith [abs_nonneg (f x₀ y₀ z₀)]
    exact_mod_cast this
  -- At index n the three coordinates of the subsequence are within δ of their limits.
  have hdx : |x (φ n) - x₀| < δ := hxevent n hnNx
  have hdy : |y (φ n) - y₀| < δ := hyevent n hnNy
  have hdz : |z (φ n) - z₀| < δ := hzevent n hnNz
  -- Continuity gives |f at the subsequence point - f at the limit| < 1.
  have hdiff := hlocal (x (φ n)) (hx (φ n)) (y (φ n)) (hy (φ n))
    (z (φ n)) (hz (φ n)) hdx hdy hdz
  -- Triangle inequality: |f at subsequence point| ≤ |f x₀ y₀ z₀| + 1.
  have habs : |f (x (φ n)) (y (φ n)) (z (φ n))| ≤ |f x₀ y₀ z₀| + 1 := by
    have h := abs_add_le (f (x (φ n)) (y (φ n)) (z (φ n)) - f x₀ y₀ z₀) (f x₀ y₀ z₀)
    have e : (f (x (φ n)) (y (φ n)) (z (φ n)) - f x₀ y₀ z₀) + f x₀ y₀ z₀
        = f (x (φ n)) (y (φ n)) (z (φ n)) := by ring
    rw [e] at h
    linarith
  -- A strictly monotone map ℕ → ℕ satisfies n ≤ φ n.
  have hnφ : n ≤ φ n := hφ.id_le n
  have hnφ' : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hnφ
  -- The chosen point at index φ n exceeds φ n.
  have hlarge := hbig (φ n)
  -- The bound |f x₀ y₀ z₀| + 1 is below n.
  have hnlimit : |f x₀ y₀ z₀| + 1 < (n : ℝ) := by
    have hNx0 : (0 : ℝ) ≤ (Nx : ℝ) := by positivity
    have hNy0 : (0 : ℝ) ≤ (Ny : ℝ) := by positivity
    have hNz0 : (0 : ℝ) ≤ (Nz : ℝ) := by positivity
    linarith
  -- Combine: φ n < |f at subsequence point| ≤ |f x₀ y₀ z₀| + 1 < n ≤ φ n, a contradiction.
  linarith
end P_tIII_2_2d
alias tIII_2_2d := P_tIII_2_2d.tIII_2_2d

/- III.2.2b: Small oscillation on small boxes -/
namespace P_tIII_2_2b
theorem tIII_2_2b (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ x x' y y' z z', a₁ ≤ x → x ≤ x' → x' ≤ b₁ → a₂ ≤ y → y ≤ y' → y' ≤ b₂ → a₃ ≤ z → z ≤ z' → z' ≤ b₃ → x' - x ≤ δ → y' - y ≤ δ → z' - z ≤ δ → sSup (vals3 f x x' y y' z z') - sInf (vals3 f x x' y y' z z') ≤ η := by
  -- Take the uniform continuity distance d for oscillation η, and use δ = d / 2.
  obtain ⟨d, hd, hUC⟩ := tIII_2_2a a₁ b₁ a₂ b₂ a₃ b₃ f hf η hη
  refine ⟨d / 2, by linarith, ?_⟩
  intro x x' y y' z z' hx hx' hxB hy hy' hyB hz hz' hzB wx wy wz
  -- The half-width is strictly less than d.
  have hsmall : d / 2 < d := by linarith
  -- Membership in the set of values, unfolded.
  have hmem : ∀ r : ℝ, r ∈ vals3 f x x' y y' z z' ↔
      ∃ u ∈ Set.Icc x x', ∃ v ∈ Set.Icc y y', ∃ w ∈ Set.Icc z z', r = f u v w :=
    fun r => Iff.rfl
  -- The set of values is nonempty: it contains the value at the lower corner.
  have hnon : (vals3 f x x' y y' z z').Nonempty :=
    ⟨f x y z, (hmem (f x y z)).2
      ⟨x, Set.mem_Icc.mpr ⟨le_rfl, hx'⟩, y, Set.mem_Icc.mpr ⟨le_rfl, hy'⟩,
        z, Set.mem_Icc.mpr ⟨le_rfl, hz'⟩, rfl⟩⟩
  -- Any two values differ by at most η.
  have hpair : ∀ r ∈ vals3 f x x' y y' z z', ∀ s ∈ vals3 f x x' y y' z z', r - η ≤ s := by
    intro r hr s hs
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := (hmem r).1 hr
    obtain ⟨u', hu', v', hv', w', hw', rfl⟩ := (hmem s).1 hs
    -- Each coordinate moves by at most the box width.
    have huabs : |u' - u| ≤ x' - x := by
      apply abs_le.mpr
      constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
    have hvabs : |v' - v| ≤ y' - y := by
      apply abs_le.mpr
      constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
    have hwabs : |w' - w| ≤ z' - z := by
      apply abs_le.mpr
      constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
    -- Each coordinate difference is below d.
    have hdu : |u' - u| < d := by linarith
    have hdv : |v' - v| < d := by linarith
    have hdw : |w' - w| < d := by linarith
    -- Uniform continuity gives the bound on the difference of values.
    have hcont := hUC u (Set.mem_Icc.mpr ⟨by linarith [hu.1, hx], by linarith [hu.2, hxB]⟩)
      v (Set.mem_Icc.mpr ⟨by linarith [hv.1, hy], by linarith [hv.2, hyB]⟩)
      w (Set.mem_Icc.mpr ⟨by linarith [hw.1, hz], by linarith [hw.2, hzB]⟩)
      u' (Set.mem_Icc.mpr ⟨by linarith [hu'.1, hx], by linarith [hu'.2, hxB]⟩)
      v' (Set.mem_Icc.mpr ⟨by linarith [hv'.1, hy], by linarith [hv'.2, hyB]⟩)
      w' (Set.mem_Icc.mpr ⟨by linarith [hw'.1, hz], by linarith [hw'.2, hzB]⟩)
      hdu hdv hdw
    rcases abs_lt.mp hcont with ⟨hlo, hhi⟩
    linarith
  -- Every value is at most sInf plus η.
  have hbound : ∀ r ∈ vals3 f x x' y y' z z', r ≤ sInf (vals3 f x x' y y' z z') + η := by
    intro r hr
    have hrinf : r - η ≤ sInf (vals3 f x x' y y' z z') :=
      le_csInf hnon (fun s hs => hpair r hr s hs)
    linarith
  -- Hence the supremum is at most the infimum plus η.
  have hsup : sSup (vals3 f x x' y y' z z') ≤ sInf (vals3 f x x' y y' z z') + η :=
    csSup_le hnon hbound
  linarith
end P_tIII_2_2b
alias tIII_2_2b := P_tIII_2_2b.tIII_2_2b

/- III.2.2c: The volumes of a grid add up -/
namespace P_tIII_2_2c
theorem tIII_2_2c (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃, (P.next x - x) * (Q.next y - y) * (R.next z - z) = (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by
  -- The two inner sums give the area of the corresponding rectangle.
  have hinner (x : ℝ) :
      ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (P.next x - x) * (Q.next y - y) * (R.next z - z) =
        (P.next x - x) * ((b₂ - a₂) * (b₃ - a₃)) := by
    calc
      _ = ∑ y ∈ Q.points.erase b₂,
          (P.next x - x) * ∑ z ∈ R.points.erase b₃,
            (Q.next y - y) * (R.next z - z) := by
        apply Finset.sum_congr rfl
        intro y hy
        calc
          ∑ z ∈ R.points.erase b₃,
              (P.next x - x) * (Q.next y - y) * (R.next z - z) =
            ∑ z ∈ R.points.erase b₃,
              (P.next x - x) * ((Q.next y - y) * (R.next z - z) ) := by
                apply Finset.sum_congr rfl
                intro z hz
                ring
          _ = (P.next x - x) * ∑ z ∈ R.points.erase b₃,
                (Q.next y - y) * (R.next z - z) := by
                rw [← Finset.mul_sum]
      _ = (P.next x - x) *
          (∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
            (Q.next y - y) * (R.next z - z)) := by
        rw [← Finset.mul_sum]
      _ = (P.next x - x) * ((b₂ - a₂) * (b₃ - a₃)) := by
        rw [tIII_1_5b a₂ b₂ a₃ b₃ Q R]
  -- Summing the interval widths of the first partition gives its length.
  have hsum :
      ∑ x ∈ P.points.erase b₁, (P.next x - x) = b₁ - a₁ := by
    simpa using t6_0_2 a₁ b₁ P (fun t : ℝ => t)
  calc
    _ = ∑ x ∈ P.points.erase b₁,
          (P.next x - x) * ((b₂ - a₂) * (b₃ - a₃)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hinner x
    _ = (∑ x ∈ P.points.erase b₁, (P.next x - x)) *
          ((b₂ - a₂) * (b₃ - a₃)) := by
      rw [Finset.sum_mul]
    _ = (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by
      rw [hsum]
      ring
end P_tIII_2_2c
alias tIII_2_2c := P_tIII_2_2c.tIII_2_2c

/- III.2.2: Continuous functions have close triple sums -/
namespace P_tIII_2_2
theorem tIII_2_2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (ε : ℝ) (hε : 0 < ε) : ∃ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃), upperSum3 f P Q R - lowerSum3 f P Q R < ε := by
  -- Name the total volume V of the box and show it is nonnegative.
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := ⟨_, rfl⟩
  have hVnn : 0 ≤ V := by
    rw [hVdef]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hden : 0 < V + 1 := by linarith
  -- Choose the oscillation bound η = ε / (V + 1).
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε / (V + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hη_def]
    exact div_pos hε hden
  -- Show η * V < ε, so the total error is below ε.
  have hfinal : η * V < ε := by
    rw [hη_def, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  -- Uniform continuity gives a δ such that oscillation on small cells is at most η.
  obtain ⟨δ, hδ, hosc⟩ := tIII_2_2b a₁ b₁ a₂ b₂ a₃ b₃ f hf η hη
  -- Choose partitions whose mesh is at most δ.
  obtain ⟨P, hP⟩ := t6_0_4 a₁ b₁ h₁ δ hδ
  obtain ⟨Q, hQ⟩ := t6_0_4 a₂ b₂ h₂ δ hδ
  obtain ⟨R, hR⟩ := t6_0_4 a₃ b₃ h₃ δ hδ
  refine ⟨P, Q, R, ?_⟩
  -- The difference of the two Darboux sums is a sum of oscillations times cell volumes.
  have hdiff :
      upperSum3 f P Q R - lowerSum3 f P Q R =
        ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
            sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
            ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    unfold upperSum3 lowerSum3
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun z _ => ?_)))
    ring
  -- Each cell contributes at most η times its volume.
  have hcell : ∀ x ∈ P.points.erase b₁, ∀ y ∈ Q.points.erase b₂, ∀ z ∈ R.points.erase b₃,
      (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
        sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ≤
        η * ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    intro x hx y hy z hz
    -- Cell endpoints lie in the original intervals.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    have hzmem : z ∈ R.points := (Finset.mem_erase.mp hz).2
    obtain ⟨hax, _⟩ := P.subset x hxmem
    obtain ⟨hay, _⟩ := Q.subset y hymem
    obtain ⟨haz, _⟩ := R.subset z hzmem
    obtain ⟨_, hxl, hxu, _⟩ := t6_0_1 a₁ b₁ P x hx
    obtain ⟨_, hyl, hyu, _⟩ := t6_0_1 a₂ b₂ Q y hy
    obtain ⟨_, hzl, hzu, _⟩ := t6_0_1 a₃ b₃ R z hz
    -- The oscillation on this cell is at most η.
    have hos := hosc x (P.next x) y (Q.next y) z (R.next z)
      hax hxl.le hxu hay hyl.le hyu haz hzl.le hzu (hP x hx) (hQ y hy) (hR z hz)
    -- The cell volume is nonnegative.
    have h1 : 0 ≤ P.next x - x := by linarith
    have h2 : 0 ≤ Q.next y - y := by linarith
    have h3 : 0 ≤ R.next z - z := by linarith
    have hvol : 0 ≤ (P.next x - x) * (Q.next y - y) * (R.next z - z) :=
      mul_nonneg (mul_nonneg h1 h2) h3
    exact mul_le_mul_of_nonneg_right hos hvol
  -- Sum the cell bounds over the whole grid.
  have hsum :
      (∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
            sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
              ((P.next x - x) * (Q.next y - y) * (R.next z - z))) ≤
        ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          η * ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact hcell x hx y hy z hz
  -- Pull the constant η out of the triple sum.
  have hpull :
      ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          η * ((P.next x - x) * (Q.next y - y) * (R.next z - z)) =
        η * ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (P.next x - x) * (Q.next y - y) * (R.next z - z) := by
    simp only [Finset.mul_sum]
  -- The total cell volume equals the volume of the box.
  have hvol :
      ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (P.next x - x) * (Q.next y - y) * (R.next z - z) = V := by
    rw [tIII_2_2c a₁ b₁ a₂ b₂ a₃ b₃ P Q R, hVdef]
  have h2 :
      η * (∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (P.next x - x) * (Q.next y - y) * (R.next z - z)) = η * V := by
    rw [hvol]
  -- Combine the bounds: the difference is at most η * V, which is less than ε.
  rw [hdiff]
  linarith [hsum, hpull, h2, hfinal]
end P_tIII_2_2
alias tIII_2_2 := P_tIII_2_2.tIII_2_2

/- III.2.4: Integrating out one variable of a continuous function on a box -/
namespace P_tIII_2_4
theorem tIII_2_4 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₃ : a₃ ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : CtsRect a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (f x y)) := by
  -- Fix a point in the first two coordinates and an error tolerance.
  intro x hx y hy ε hε
  let η := ε / (b₃ - a₃ + 1)
  -- The denominator used to choose the pointwise error is positive.
  have hden : 0 < b₃ - a₃ + 1 := by
    linarith
  -- The chosen pointwise error is positive.
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos hε hden
  -- Uniform continuity supplies one distance for all three coordinates.
  obtain ⟨δ, hδ, huniform⟩ :=
    tIII_2_2a a₁ b₁ a₂ b₂ a₃ b₃ f hf η hη
  -- The slices in the last two coordinates are continuous rectangles.
  rcases tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f f hf hf with
    ⟨_, _, hslice, _, _⟩
  -- Use the uniform distance to compare the two integrals.
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv hud vhd
  let g : ℝ → ℝ := fun z => f u v z + (-1 : ℝ) * f x y z
  -- The slice at u is continuous in its remaining coordinate.
  have hrectu : CtsRect a₂ b₂ a₃ b₃ (f u) := hslice u hu
  rcases tIII_0_3 a₂ b₂ a₃ b₃ (f u) (f u) 0 hrectu hrectu with
    ⟨hcontu, _, _, _, _, _⟩
  -- The slice at x is continuous in its remaining coordinate.
  have hrectx : CtsRect a₂ b₂ a₃ b₃ (f x) := hslice x hx
  rcases tIII_0_3 a₂ b₂ a₃ b₃ (f x) (f x) 0 hrectx hrectx with
    ⟨hcontx, _, _, _, _, _⟩
  -- Both one-variable slices are integrable.
  have hfuI : Integrable a₃ b₃ (fun z => f u v z) := by
    apply t6_1_9 a₃ b₃ h₃ (fun z => f u v z)
    simpa using hcontu v hv
  have hfxI : Integrable a₃ b₃ (fun z => f x y z) := by
    apply t6_1_9 a₃ b₃ h₃ (fun z => f x y z)
    simpa using hcontx y hy
  -- Scaling preserves integrability and gives the scaled integral.
  have hscale :=
    t6_4_1b a₃ b₃ (-1 : ℝ) h₃ (fun z => f x y z) hfxI
  -- The difference of the slices is integrable.
  have hsum :=
    t6_4_1a a₃ b₃ h₃ (fun z => f u v z)
      (fun z => (-1 : ℝ) * f x y z) hfuI hscale.1
  have hgI : Integrable a₃ b₃ g := by
    simpa [g] using hsum.1
  -- Uniform continuity bounds the pointwise difference on the interval.
  have hpoint : ∀ z ∈ Set.Icc a₃ b₃, |g z| < η := by
    intro z hz
    have hh := huniform x hx y hy z hz u hu v hv z hz hud vhd
      (by simpa using hδ)
    have heq : f u v z + (-1 : ℝ) * f x y z = f u v z - f x y z := by
      ring
    change |f u v z + (-1 : ℝ) * f x y z| < η
    rw [heq]
    exact hh
  -- The integrand lies between the constant bounds.
  have hpointBounds : ∀ z ∈ Set.Icc a₃ b₃, -η ≤ g z ∧ g z ≤ η := by
    intro z hz
    exact abs_le.mp (le_of_lt (hpoint z hz))
  -- Integrating those bounds bounds the integral of the difference.
  have hbounds :=
    t6_4_6b a₃ b₃ (-η) η h₃ g hgI hpointBounds
  -- Linearity identifies this integral with the difference of the two integrals.
  have hlin :
      integral a₃ b₃ g =
        integral a₃ b₃ (fun z => f u v z) -
          integral a₃ b₃ (fun z => f x y z) := by
    dsimp [g]
    calc
      integral a₃ b₃ (fun z => f u v z + (-1 : ℝ) * f x y z) =
          integral a₃ b₃ (fun z => f u v z) +
            integral a₃ b₃ (fun z => (-1 : ℝ) * f x y z) := hsum.2
      _ = integral a₃ b₃ (fun z => f u v z) -
            integral a₃ b₃ (fun z => f x y z) := by
          rw [hscale.2]
          ring
  -- The selected error times the interval length is smaller than ε.
  have hsmall : η * (b₃ - a₃) < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).2
    nlinarith [h₃, hε]
  -- The integral difference is strictly smaller than ε in absolute value.
  rw [← hlin]
  apply (abs_lt).2
  constructor
  · linarith [hbounds.1]
  · linarith [hbounds.2]
end P_tIII_2_4
alias tIII_2_4 := P_tIII_2_4.tIII_2_4

/- III.2.3: Fubini's theorem for triple integrals -/
namespace P_tIII_2_3
theorem tIII_2_3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ f (integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)))) := by
  -- Each slice x ↦ f x is continuous on the rectangle [a₂,b₂] × [a₃,b₃].
  have hCR : ∀ x ∈ Set.Icc a₁ b₁, CtsRect a₂ b₂ a₃ b₃ (f x) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f f hf hf).2.2.1
  -- Each slice is integrable on the rectangle (Darboux double integral).
  have hs : ∀ x ∈ Set.Icc a₁ b₁, Integrable2 a₂ b₂ a₃ b₃ (f x) :=
    fun x hx => (tIII_1_6 a₂ b₂ a₃ b₃ h₂ h₃ (f x) (hCR x hx)).1
  -- The inner double integral equals the iterated integral, for x in [a₁,b₁].
  have hFG : ∀ x ∈ Set.Icc a₁ b₁, integral2 a₂ b₂ a₃ b₃ (f x)
      = integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)) :=
    fun x hx => (tIII_1_6 a₂ b₂ a₃ b₃ h₂ h₃ (f x) (hCR x hx)).2
  -- The function G x = ∫∫ f x over the rectangle is continuous on [a₁,b₁].
  have hGc : ContOn (Set.Icc a₁ b₁) (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => integral a₃ b₃ (f x y)) (tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ f hf)
  -- Hence G is integrable on [a₁,b₁].
  have hGint : Integrable a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    t6_1_9 a₁ b₁ h₁ _ hGc
  -- F and G agree on [a₁,b₁], so they have the same integral and F is integrable.
  have hFint_eq := tIII_1_0a a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) hFG
  have hFint : Integrable a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) :=
    hFint_eq.1.mpr hGint
  -- The two iterated integrals coincide.
  have hI : integral a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
      = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    hFint_eq.2
  -- A fixed partition of [a₁,b₁] with points {a₁, b₁}.
  have hne : Nonempty (Partition a₁ b₁) :=
    ⟨⟨{a₁, b₁}, by simp, by simp, by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h <;> subst h <;> constructor <;> linarith⟩⟩
  obtain ⟨Q0⟩ := hne
  -- Every lower sum of F lies below every upper sum of F (Darboux inequality).
  have hLU : ∀ P Q : Partition a₁ b₁,
      lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P ≤ upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) Q :=
    fun P Q => t6_1_3 a₁ b₁ _ hFint.1 P Q
  -- So the lower sums are bounded above, and the upper sums are bounded below.
  have hbddA : BddAbove (Set.range fun P : Partition a₁ b₁ =>
      lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P) :=
    ⟨upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) Q0, by
      rintro _ ⟨P, rfl⟩
      exact hLU P Q0⟩
  have hbddB : BddBelow (Set.range fun Q : Partition a₁ b₁ =>
      upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) Q) :=
    ⟨lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) Q0, by
      rintro _ ⟨Q, rfl⟩
      exact hLU Q0 Q⟩
  -- F is integrable, so its lower and upper integrals agree.
  have hFeq : lowerInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
      = upperInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) := hFint.2
  -- The integral of F equals its upper integral, so both equal the triple integral I.
  have hintF : lowerInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
      = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    hI
  have hIup : upperInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
      = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) := by
    rw [← hFeq]
    exact hintF
  -- The boundedness hypothesis of tIII_2_1 comes from tIII_2_2d.
  have hb : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      |f x y z| ≤ K :=
    tIII_2_2d a₁ b₁ a₂ b₂ a₃ b₃ f hf
  -- Each lower sum of f lies below the lower integral of F, and each upper sum lies above the upper integral.
  have hlowF : ∀ P : Partition a₁ b₁,
      lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P
        ≤ lowerInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) :=
    fun P => le_ciSup hbddA P
  have hupF : ∀ Q : Partition a₁ b₁,
      upperInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x))
        ≤ upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) Q :=
    fun Q => ciInf_le hbddB Q
  -- Unfold HasInt3 and prove both parts.
  unfold HasInt3
  refine ⟨?_, ?_⟩
  · -- Every lower sum of f lies below I, and every upper sum of f lies above I.
    intro P Q R
    have k := tIII_2_1 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ f hb hs P Q R
    constructor
    · calc lowerSum3 f P Q R
          ≤ lowerSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P := k.1
        _ ≤ lowerInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) := hlowF P
        _ = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) := hintF
    · calc integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)))
          = upperInt a₁ b₁ (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) := hIup.symm
        _ ≤ upperSum (fun x => integral2 a₂ b₂ a₃ b₃ (f x)) P := hupF P
        _ ≤ upperSum3 f P Q R := k.2
  · -- The gap between upper and lower triple sums can be made smaller than any ε.
    intro ε hε
    exact tIII_2_2 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ f hf ε hε
end P_tIII_2_3
alias tIII_2_3 := P_tIII_2_3.tIII_2_3

/- III.2.5: Moving one integral past two others -/
namespace P_tIII_2_5
theorem tIII_2_5 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h : ℝ → ℝ → ℝ → ℝ) (hh : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ h) (hh' : CtsBox a₁ b₁ a₃ b₃ a₂ b₂ (fun x z y => h x y z)) : integral a₃ b₃ (fun z => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => h x y z))) = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z))) := by
  -- The inner integral over the second coordinate is continuous in the other two.
  have hF : CtsRect a₁ b₁ a₃ b₃ (fun x z => integral a₂ b₂ (fun y => h x y z)) := by
    exact tIII_2_4 a₁ b₁ a₃ b₃ a₂ b₂ h₂ (fun x z y => h x y z) hh'
  -- Exchange the outer integral over z with the integral over x.
  have hExchange :
      integral a₃ b₃ (fun z => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => h x y z))) =
        integral a₁ b₁ (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z))) := by
    exact (tIII_1_7 a₁ b₁ a₃ b₃ h₁ h₃
      (fun x z => integral a₂ b₂ (fun y => h x y z)) hF).symm
  -- For each fixed x, the function of y and z is continuous on its rectangle.
  have hSlices :
      ∀ x ∈ Set.Icc a₁ b₁, CtsRect a₂ b₂ a₃ b₃ (h x) := by
    intro x hx
    exact (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ h h hh hh).2.2.1 x hx
  -- Exchange the y and z integrals for each fixed x.
  have hPointwise :
      ∀ x ∈ Set.Icc a₁ b₁,
        integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z)) =
          integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z)) := by
    intro x hx
    exact (tIII_1_7 a₂ b₂ a₃ b₃ h₂ h₃ (fun y z => h x y z) (hSlices x hx)).symm
  -- Replace the inner expression using equality on the whole interval.
  have hReplace :
      integral a₁ b₁ (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z))) =
        integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z))) := by
    exact (tIII_1_0a a₁ b₁
      (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z)))
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z)))
      hPointwise).2
  calc
    integral a₃ b₃ (fun z => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => h x y z))) =
        integral a₁ b₁ (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z))) := hExchange
    _ = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z))) := hReplace
end P_tIII_2_5
alias tIII_2_5 := P_tIII_2_5.tIII_2_5

/- III.1.13a: Infimum and supremum over a rectangle in two steps -/
namespace P_tIII_1_13a
theorem tIII_1_13a (f : ℝ → ℝ → ℝ) (x x' y y' K : ℝ) (hx : x ≤ x') (hy : y ≤ y') (hK : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', |f u v| ≤ K) : sInf (vals2 f x x' y y') = sInf ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x') ∧ sSup (vals2 f x x' y y') = sSup ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x') := by
  -- The corner point (x, y) lies in the rectangle, so the set of values is nonempty.
  have hSnon : (vals2 f x x' y y').Nonempty := by
    refine ⟨f x y, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, rfl⟩
  
  -- The point y lies in the interval [y, y'], and x lies in [x, x'].
  have hy' : y ∈ Set.Icc y y' := ⟨le_rfl, hy⟩
  have hx' : x ∈ Set.Icc x x' := ⟨le_rfl, hx⟩
  
  -- The rectangle's values are bounded below by -K.
  have hSbelow : BddBelow (vals2 f x x' y y') := by
    refine ⟨-K, ?_⟩
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).1
  
  -- The rectangle's values are bounded above by K.
  have hSabove : BddAbove (vals2 f x x' y y') := by
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).2
  
  -- Each vertical slice f u '' [y, y'] is nonempty.
  have himgNon : ∀ u : ℝ, (f u '' Set.Icc y y').Nonempty := by
    intro u
    exact ⟨f u y, y, hy', rfl⟩
  
  -- Each vertical slice is bounded below by -K, for u in [x, x'].
  have himgBelow : ∀ u : ℝ, u ∈ Set.Icc x x' → BddBelow (f u '' Set.Icc y y') := by
    intro u hu
    refine ⟨-K, ?_⟩
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).1
  
  -- Each vertical slice is bounded above by K, for u in [x, x'].
  have himgAbove : ∀ u : ℝ, u ∈ Set.Icc x x' → BddAbove (f u '' Set.Icc y y') := by
    intro u hu
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).2
  
  -- Each vertical infimum is at least -K.
  have hinfBounds : ∀ u : ℝ, u ∈ Set.Icc x x' → -K ≤ sInf (f u '' Set.Icc y y') := by
    intro u hu
    apply le_csInf (himgNon u)
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).1
  
  -- Each vertical supremum is at most K.
  have hsupBounds : ∀ u : ℝ, u ∈ Set.Icc x x' → sSup (f u '' Set.Icc y y') ≤ K := by
    intro u hu
    apply csSup_le (himgNon u)
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hK u hu v hv)).2
  
  -- The set of vertical infima is nonempty (it contains the infimum at u = x).
  have hTinon : ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x').Nonempty := by
    refine ⟨sInf (f x '' Set.Icc y y'), ?_⟩
    exact ⟨x, hx', rfl⟩
  
  -- The set of vertical infima is bounded below by -K.
  have hTibelow : BddBelow ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x') := by
    refine ⟨-K, ?_⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hinfBounds u hu
  
  -- The set of vertical suprema is nonempty (it contains the supremum at u = x).
  have hTsnon : ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x').Nonempty := by
    refine ⟨sSup (f x '' Set.Icc y y'), ?_⟩
    exact ⟨x, hx', rfl⟩
  
  -- The set of vertical suprema is bounded above by K.
  have hTsabove : BddAbove ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x') := by
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hsupBounds u hu
  
  -- Step 1: the infimum over the rectangle is at most the infimum of the vertical infima.
  have hInfLe : sInf (vals2 f x x' y y') ≤ sInf ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x') := by
    apply le_csInf hTinon
    intro b hb
    obtain ⟨u, hu, rfl⟩ := hb
    show sInf (vals2 f x x' y y') ≤ sInf (f u '' Set.Icc y y')
    apply le_csInf (himgNon u)
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact csInf_le hSbelow ⟨u, hu, v, hv, rfl⟩
  
  -- Step 2: the infimum of the vertical infima is at most the infimum over the rectangle.
  have hInfGe : sInf ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x') ≤ sInf (vals2 f x x' y y') := by
    apply le_csInf hSnon
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    calc sInf ((fun u => sInf (f u '' Set.Icc y y')) '' Set.Icc x x')
        ≤ sInf (f u '' Set.Icc y y') := csInf_le hTibelow ⟨u, hu, rfl⟩
      _ ≤ f u v := csInf_le (himgBelow u hu) ⟨v, hv, rfl⟩
  
  -- Step 3: the supremum over the rectangle is at most the supremum of the vertical suprema.
  have hSupLe : sSup (vals2 f x x' y y') ≤ sSup ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x') := by
    apply csSup_le hSnon
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    calc f u v ≤ sSup (f u '' Set.Icc y y') := le_csSup (himgAbove u hu) ⟨v, hv, rfl⟩
      _ ≤ sSup ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x') :=
          le_csSup hTsabove ⟨u, hu, rfl⟩
  
  -- Step 4: the supremum of the vertical suprema is at most the supremum over the rectangle.
  have hSupGe : sSup ((fun u => sSup (f u '' Set.Icc y y')) '' Set.Icc x x') ≤ sSup (vals2 f x x' y y') := by
    apply csSup_le hTsnon
    intro b hb
    obtain ⟨u, hu, rfl⟩ := hb
    show sSup (f u '' Set.Icc y y') ≤ sSup (vals2 f x x' y y')
    apply csSup_le (himgNon u)
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact le_csSup hSabove ⟨u, hu, v, hv, rfl⟩
  
  -- Conclusion: the two inequalities for the infimum and for the supremum give equality.
  exact ⟨le_antisymm hInfLe hInfGe, le_antisymm hSupLe hSupGe⟩
end P_tIII_1_13a
alias tIII_1_13a := P_tIII_1_13a.tIII_1_13a

/- III.1.13b: Refining the first partition of a grid -/
namespace P_tIII_1_13b
lemma tIII_sub (c d y : ℝ) (Q : Partition c d) (hy : y ∈ Q.points.erase d) :
    Set.Icc y (Q.next y) ⊆ Set.Icc c d := by
  intro v hv
  have hyc := Q.subset y (Finset.mem_of_mem_erase hy)
  have hnd := Q.subset _ (t6_0_1 c d Q y hy).1
  exact ⟨le_trans hyc.1 hv.1, le_trans hv.2 hnd.2⟩

lemma tIII_bddLow (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (K : ℝ)
    (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K)
    (Q : Partition c d) (y : ℝ) (hy : y ∈ Q.points.erase d) :
    BddOn a b (fun u => sInf (f u '' Set.Icc y (Q.next y))) := by
  have hy' : y ≤ Q.next y := le_of_lt (t6_0_1 c d Q y hy).2.1
  have hsub := tIII_sub c d y Q hy
  refine ⟨K, ?_⟩
  intro u hu
  have hbd : ∀ v ∈ Set.Icc y (Q.next y), |f u v| ≤ K :=
    fun v hv => hK u hu v (hsub hv)
  have hmem : y ∈ Set.Icc y (Q.next y) := ⟨le_refl y, hy'⟩
  have hmemf : f u y ∈ f u '' Set.Icc y (Q.next y) := ⟨y, hmem, rfl⟩
  have hnon : (f u '' Set.Icc y (Q.next y)).Nonempty := ⟨f u y, hmemf⟩
  have hbelow : BddBelow (f u '' Set.Icc y (Q.next y)) := by
    refine ⟨-K, ?_⟩
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hbd v hv)).1
  have hlo : -K ≤ sInf (f u '' Set.Icc y (Q.next y)) := by
    apply le_csInf hnon
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hbd v hv)).1
  have hhi : sInf (f u '' Set.Icc y (Q.next y)) ≤ K :=
    le_trans (csInf_le hbelow hmemf) (abs_le.mp (hbd y hmem)).2
  exact abs_le.mpr ⟨hlo, hhi⟩

lemma tIII_bddUp (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (K : ℝ)
    (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K)
    (Q : Partition c d) (y : ℝ) (hy : y ∈ Q.points.erase d) :
    BddOn a b (fun u => sSup (f u '' Set.Icc y (Q.next y))) := by
  have hy' : y ≤ Q.next y := le_of_lt (t6_0_1 c d Q y hy).2.1
  have hsub := tIII_sub c d y Q hy
  refine ⟨K, ?_⟩
  intro u hu
  have hbd : ∀ v ∈ Set.Icc y (Q.next y), |f u v| ≤ K :=
    fun v hv => hK u hu v (hsub hv)
  have hmem : y ∈ Set.Icc y (Q.next y) := ⟨le_refl y, hy'⟩
  have hmemf : f u y ∈ f u '' Set.Icc y (Q.next y) := ⟨y, hmem, rfl⟩
  have hnon : (f u '' Set.Icc y (Q.next y)).Nonempty := ⟨f u y, hmemf⟩
  have habove : BddAbove (f u '' Set.Icc y (Q.next y)) := by
    refine ⟨K, ?_⟩
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hbd v hv)).2
  have hlo : -K ≤ sSup (f u '' Set.Icc y (Q.next y)) :=
    le_trans (abs_le.mp (hbd y hmem)).1 (le_csSup habove hmemf)
  have hhi : sSup (f u '' Set.Icc y (Q.next y)) ≤ K := by
    apply csSup_le hnon
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (abs_le.mp (hbd v hv)).2
  exact abs_le.mpr ⟨hlo, hhi⟩

lemma tIII_innerLow (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (K : ℝ)
    (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K)
    (S : Partition a b) (Q : Partition c d) (y : ℝ) (hy : y ∈ Q.points.erase d) :
    ∑ x ∈ S.points.erase b,
        sInf (vals2 f x (S.next x) y (Q.next y)) * ((S.next x - x) * (Q.next y - y))
      = lowerSum (fun u => sInf (f u '' Set.Icc y (Q.next y))) S * (Q.next y - y) := by
  unfold lowerSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x hx
  -- The rectangle [x, S.next x] × [y, Q.next y] lies inside [a, b] × [c, d].
  have hxa := (t6_0_1 a b S x hx).2.1
  have hyc := (t6_0_1 c d Q y hy).2.1
  have hsubP : Set.Icc x (S.next x) ⊆ Set.Icc a b := by
    intro v hv
    have hxc := S.subset x (Finset.mem_of_mem_erase hx)
    exact ⟨le_trans hxc.1 hv.1, le_trans hv.2 (t6_0_1 a b S x hx).2.2.1⟩
  have hrect : ∀ u ∈ Set.Icc x (S.next x), ∀ v ∈ Set.Icc y (Q.next y), |f u v| ≤ K :=
    fun u hu v hv => hK u (hsubP hu) v (tIII_sub c d y Q hy hv)
  -- The infimum over the rectangle equals the iterated infimum.
  have ht := (tIII_1_13a f x (S.next x) y (Q.next y) K
    (le_of_lt hxa) (le_of_lt hyc) hrect).1
  rw [ht]
  ring

lemma tIII_innerUp (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (K : ℝ)
    (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K)
    (S : Partition a b) (Q : Partition c d) (y : ℝ) (hy : y ∈ Q.points.erase d) :
    ∑ x ∈ S.points.erase b,
        sSup (vals2 f x (S.next x) y (Q.next y)) * ((S.next x - x) * (Q.next y - y))
      = upperSum (fun u => sSup (f u '' Set.Icc y (Q.next y))) S * (Q.next y - y) := by
  unfold upperSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x hx
  -- The rectangle [x, S.next x] × [y, Q.next y] lies inside [a, b] × [c, d].
  have hxa := (t6_0_1 a b S x hx).2.1
  have hyc := (t6_0_1 c d Q y hy).2.1
  have hsubP : Set.Icc x (S.next x) ⊆ Set.Icc a b := by
    intro v hv
    have hxc := S.subset x (Finset.mem_of_mem_erase hx)
    exact ⟨le_trans hxc.1 hv.1, le_trans hv.2 (t6_0_1 a b S x hx).2.2.1⟩
  have hrect : ∀ u ∈ Set.Icc x (S.next x), ∀ v ∈ Set.Icc y (Q.next y), |f u v| ≤ K :=
    fun u hu v hv => hK u (hsubP hu) v (tIII_sub c d y Q hy hv)
  -- The supremum over the rectangle equals the iterated supremum.
  have ht := (tIII_1_13a f x (S.next x) y (Q.next y) K
    (le_of_lt hxa) (le_of_lt hyc) hrect).2
  rw [ht]
  ring

theorem tIII_1_13b (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (P R : Partition a b) (h : P.points ⊆ R.points) (Q : Partition c d) : lowerSum2 f P Q ≤ lowerSum2 f R Q ∧ upperSum2 f R Q ≤ upperSum2 f P Q := by
  -- Extract the bound K of f on the rectangle.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |f x y| ≤ K := hf
  -- Regroup the lower sum for P by the steps of Q.
  have hLP : lowerSum2 f P Q = ∑ y ∈ Q.points.erase d,
      lowerSum (fun u => sInf (f u '' Set.Icc y (Q.next y))) P * (Q.next y - y) := by
    unfold lowerSum2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact tIII_innerLow a b c d f K hK P Q y hy
  -- Regroup the lower sum for R by the steps of Q.
  have hLR : lowerSum2 f R Q = ∑ y ∈ Q.points.erase d,
      lowerSum (fun u => sInf (f u '' Set.Icc y (Q.next y))) R * (Q.next y - y) := by
    unfold lowerSum2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact tIII_innerLow a b c d f K hK R Q y hy
  -- Regroup the upper sum for P by the steps of Q.
  have hUP : upperSum2 f P Q = ∑ y ∈ Q.points.erase d,
      upperSum (fun u => sSup (f u '' Set.Icc y (Q.next y))) P * (Q.next y - y) := by
    unfold upperSum2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact tIII_innerUp a b c d f K hK P Q y hy
  -- Regroup the upper sum for R by the steps of Q.
  have hUR : upperSum2 f R Q = ∑ y ∈ Q.points.erase d,
      upperSum (fun u => sSup (f u '' Set.Icc y (Q.next y))) R * (Q.next y - y) := by
    unfold upperSum2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact tIII_innerUp a b c d f K hK R Q y hy
  -- Each step length of Q is nonnegative.
  have hstep : ∀ y ∈ Q.points.erase d, 0 ≤ Q.next y - y :=
    fun y hy => sub_nonneg.mpr (le_of_lt (t6_0_1 c d Q y hy).2.1)
  constructor
  · -- Refining P does not decrease the lower sums, so the lower double sum does not decrease.
    rw [hLP, hLR]
    apply Finset.sum_le_sum
    intro y hy
    have hbd := tIII_bddLow a b c d f K hK Q y hy
    have hmono := (t6_1_1b a b (fun u => sInf (f u '' Set.Icc y (Q.next y))) hbd P R h).1
    exact mul_le_mul_of_nonneg_right hmono (hstep y hy)
  · -- Refining P does not increase the upper sums, so the upper double sum does not increase.
    rw [hUR, hUP]
    apply Finset.sum_le_sum
    intro y hy
    have hbd := tIII_bddUp a b c d f K hK Q y hy
    have hmono := (t6_1_1b a b (fun u => sSup (f u '' Set.Icc y (Q.next y))) hbd P R h).2.2
    exact mul_le_mul_of_nonneg_right hmono (hstep y hy)
end P_tIII_1_13b
alias tIII_1_13b := P_tIII_1_13b.tIII_1_13b

/- III.1.13c: Refining a grid -/
namespace P_tIII_1_13c
theorem tIII_1_13c (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (P P' : Partition a b) (Q Q' : Partition c d) (hP : P.points ⊆ P'.points) (hQ : Q.points ⊆ Q'.points) : lowerSum2 f P Q ≤ lowerSum2 f P' Q' ∧ upperSum2 f P' Q' ≤ upperSum2 f P Q := by
  -- The refinement in the first coordinate improves the sums while holding Q fixed.
  have hFirst := tIII_1_13b a b c d f hf P P' hP Q
  -- The bound transfers to the function with its coordinates swapped.
  have hfSwap : Bdd2 c d a b (fun y x => f x y) := by
    obtain ⟨K, hK⟩ := hf
    refine ⟨K, ?_⟩
    intro y hy x hx
    exact hK x hx y hy
  -- Refining the swapped first coordinate improves its lower sum and decreases its upper sum.
  have hSwap := tIII_1_13b c d a b (fun y x => f x y) hfSwap Q Q' hQ P'
  -- Swapping coordinates identifies these sums with the original sums.
  have hEqQ := tIII_1_7a a b c d f P' Q
  have hEqQ' := tIII_1_7a a b c d f P' Q'
  -- The refinement in the second coordinate improves the sums while holding P' fixed.
  have hSecondLower : lowerSum2 f P' Q ≤ lowerSum2 f P' Q' := by
    rw [← hEqQ.1, ← hEqQ'.1]
    exact hSwap.1
  have hSecondUpper : upperSum2 f P' Q' ≤ upperSum2 f P' Q := by
    rw [← hEqQ'.2, ← hEqQ.2]
    exact hSwap.2
  -- Combining the two lower-sum inequalities gives the desired lower bound.
  have hLower : lowerSum2 f P Q ≤ lowerSum2 f P' Q' :=
    le_trans hFirst.1 hSecondLower
  -- Combining the two upper-sum inequalities gives the desired upper bound.
  have hUpper : upperSum2 f P' Q' ≤ upperSum2 f P Q :=
    le_trans hSecondUpper hFirst.2
  exact ⟨hLower, hUpper⟩
end P_tIII_1_13c
alias tIII_1_13c := P_tIII_1_13c.tIII_1_13c

/- III.1.13d: Every lower sum is at most every upper sum -/
namespace P_tIII_1_13d
theorem tIII_1_13d (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (P P' : Partition a b) (Q Q' : Partition c d) : lowerSum2 f P Q ≤ upperSum2 f P' Q' := by
  -- The points of P lie in the common refinement P ∪ P'.
  have hP : P.points ⊆ (P.union P').points := by
    intro x hx
    simp [Partition.union, hx]
  -- The points of P' lie in the common refinement P ∪ P'.
  have hP' : P'.points ⊆ (P.union P').points := by
    intro x hx
    simp [Partition.union, hx]
  -- The points of Q lie in the common refinement Q ∪ Q'.
  have hQ : Q.points ⊆ (Q.union Q').points := by
    intro y hy
    simp [Partition.union, hy]
  -- The points of Q' lie in the common refinement Q ∪ Q'.
  have hQ' : Q'.points ⊆ (Q.union Q').points := by
    intro y hy
    simp [Partition.union, hy]
  -- Refining from (P, Q) to the common refinement does not decrease the lower sum.
  have hmono := tIII_1_13c a b c d f hf P (P.union P') Q (Q.union Q') hP hQ
  -- Refining from (P', Q') to the common refinement does not increase the upper sum.
  have hmono' := tIII_1_13c a b c d f hf P' (P.union P') Q' (Q.union Q') hP' hQ'
  -- In the common refinement, the lower sum is at most the upper sum.
  have hmid := tIII_1_1 a b c d f hf (P.union P') (Q.union Q')
  -- Chain: lower(P,Q) ≤ lower(common) ≤ upper(common) ≤ upper(P',Q').
  exact le_trans hmono.1 (le_trans hmid hmono'.2)
end P_tIII_1_13d
alias tIII_1_13d := P_tIII_1_13d.tIII_1_13d

/- III.1.13: Riemann's criterion for double integrals -/
namespace P_tIII_1_13
/-- The union of two partitions of `[a, b]`. -/
noncomputable def partUnion (a b : ℝ) (P P' : Partition a b) : Partition a b where
  points := P.points ∪ P'.points
  left_mem := Finset.mem_union.mpr (Or.inl P.left_mem)
  right_mem := Finset.mem_union.mpr (Or.inl P.right_mem)
  subset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact P.subset x hx
    · exact P'.subset x hx

lemma partUnion_points (a b : ℝ) (P P' : Partition a b) :
    (partUnion a b P P').points = P.points ∪ P'.points := rfl

lemma mem_partUnion (a b : ℝ) (P P' : Partition a b) (x : ℝ) :
    x ∈ (partUnion a b P P').points ↔ x ∈ P.points ∨ x ∈ P'.points := by
  rw [partUnion_points, Finset.mem_union]

theorem tIII_1_13 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) : Integrable2 a b c d f ↔ ∀ ε > 0, ∃ (P : Partition a b) (Q : Partition c d), upperSum2 f P Q - lowerSum2 f P Q < ε := by
  -- Fix one grid on each side; this also makes the index type of the sups nonempty.
  obtain ⟨P₀, hP₀⟩ := t6_0_4 a b hab 1 (by norm_num)
  obtain ⟨Q₀, hQ₀⟩ := t6_0_4 c d hcd 1 (by norm_num)
  haveI : Nonempty (Partition a b × Partition c d) := ⟨(P₀, Q₀)⟩
  constructor
  · intro hInt ε hε
    -- The lower and upper double integrals agree.
    have hEq : lowerInt2 a b c d f = upperInt2 a b c d f := hInt.2
    -- Some grid has lower sum above I - ε/2.
    have hlow : lowerInt2 a b c d f - ε / 2 < ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2 := by
      unfold lowerInt2
      linarith
    obtain ⟨p, hp0⟩ := exists_lt_of_lt_ciSup hlow
    have hp : lowerInt2 a b c d f - ε / 2 < lowerSum2 f p.1 p.2 := hp0
    -- Some grid has upper sum below I + ε/2.
    have hupp0 : upperInt2 a b c d f < lowerInt2 a b c d f + ε / 2 := by
      rw [← hEq]
      linarith
    have hupp : (⨅ p : Partition a b × Partition c d, upperSum2 f p.1 p.2) < lowerInt2 a b c d f + ε / 2 := hupp0
    obtain ⟨p', hp'0⟩ := exists_lt_of_ciInf_lt hupp
    have hp' : upperSum2 f p'.1 p'.2 < lowerInt2 a b c d f + ε / 2 := hp'0
    -- Common refinement: the x-partitions and the y-partitions of p and p' are merged.
    have hPR : p.1.points ⊆ (partUnion a b p.1 p'.1).points := by
      intro x hx
      rw [mem_partUnion]
      exact Or.inl hx
    have hQS : p.2.points ⊆ (partUnion c d p.2 p'.2).points := by
      intro y hy
      rw [mem_partUnion]
      exact Or.inl hy
    have hP'R : p'.1.points ⊆ (partUnion a b p.1 p'.1).points := by
      intro x hx
      rw [mem_partUnion]
      exact Or.inr hx
    have hQ'S : p'.2.points ⊆ (partUnion c d p.2 p'.2).points := by
      intro y hy
      rw [mem_partUnion]
      exact Or.inr hy
    -- Refinement: the refined lower sum is at least the lower sum of p.
    have hmono := tIII_1_13c a b c d f hf p.1 (partUnion a b p.1 p'.1) p.2 (partUnion c d p.2 p'.2) hPR hQS
    -- Refinement: the refined upper sum is at most the upper sum of p'.
    have hmono' := tIII_1_13c a b c d f hf p'.1 (partUnion a b p.1 p'.1) p'.2 (partUnion c d p.2 p'.2) hP'R hQ'S
    -- The gap of the common refinement is below the gap of p' and p, hence below ε.
    have hgap : upperSum2 f (partUnion a b p.1 p'.1) (partUnion c d p.2 p'.2)
        - lowerSum2 f (partUnion a b p.1 p'.1) (partUnion c d p.2 p'.2) < ε := by
      linarith [hp, hp', hmono.1, hmono'.2]
    exact ⟨partUnion a b p.1 p'.1, partUnion c d p.2 p'.2, hgap⟩
  · intro hcrit
    -- A fixed grid bounds all lower sums from above.
    have hbdd : BddAbove (Set.range (fun p : Partition a b × Partition c d => lowerSum2 f p.1 p.2)) := by
      refine ⟨upperSum2 f P₀ Q₀, ?_⟩
      rintro z ⟨p, rfl⟩
      exact tIII_1_13d a b c d f hf p.1 P₀ p.2 Q₀
    -- Every lower sum is at most the lower integral.
    have hlow (P : Partition a b) (Q : Partition c d) :
        lowerSum2 f P Q ≤ lowerInt2 a b c d f := by
      change lowerSum2 f P Q ≤ ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2
      exact le_ciSup hbdd (P, Q)
    -- The lower integral is at most every upper sum.
    have hupp (P : Partition a b) (Q : Partition c d) :
        lowerInt2 a b c d f ≤ upperSum2 f P Q := by
      change (⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2) ≤ upperSum2 f P Q
      apply ciSup_le
      intro p
      exact tIII_1_13d a b c d f hf p.1 P p.2 Q
    have hI : ∀ (P : Partition a b) (Q : Partition c d),
        lowerSum2 f P Q ≤ lowerInt2 a b c d f ∧ lowerInt2 a b c d f ≤ upperSum2 f P Q := by
      intro P Q
      exact ⟨hlow P Q, hupp P Q⟩
    -- Darboux's criterion gives integrability.
    exact (tIII_1_4 a b c d (lowerInt2 a b c d f) hab hcd f hf hI hcrit).1
end P_tIII_1_13
alias tIII_1_13 := P_tIII_1_13.tIII_1_13

/- III.1.13e: Integrals through a sequence of grids -/
namespace P_tIII_1_13e
theorem tIII_1_13e (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (P : ℕ → Partition a b) (Q : ℕ → Partition c d) (h : Lim (fun n => upperSum2 f (P n) (Q n) - lowerSum2 f (P n) (Q n)) 0) : Integrable2 a b c d f ∧ Lim (fun n => lowerSum2 f (P n) (Q n)) (integral2 a b c d f) ∧ Lim (fun n => upperSum2 f (P n) (Q n)) (integral2 a b c d f) := by
  -- The sequence condition supplies a grid whose upper-lower gap is below any tolerance.
  have hcrit : ∀ ε > 0, ∃ (R : Partition a b) (S : Partition c d), upperSum2 f R S - lowerSum2 f R S < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨P N, Q N, ?_⟩
    have hclose : |upperSum2 f (P N) (Q N) - lowerSum2 f (P N) (Q N) - 0| < ε := hN N le_rfl
    obtain ⟨hA, hB⟩ := abs_lt.mp hclose
    linarith
  -- The Darboux criterion gives integrability.
  have hint : Integrable2 a b c d f :=
    (tIII_1_13 a b c d hab hcd f hf).mpr hcrit
  refine ⟨hint, ?_, ?_⟩
  · -- The lower sums converge to the integral: both lie within the gap of each other.
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    show |lowerSum2 f (P n) (Q n) - integral2 a b c d f| < ε
    have hclose : |upperSum2 f (P n) (Q n) - lowerSum2 f (P n) (Q n) - 0| < ε := hN n hn
    obtain ⟨hA, hB⟩ := abs_lt.mp hclose
    -- The integral lies between the lower and upper sums.
    obtain ⟨hl, hu⟩ := tIII_1_4a a b c d f hint (P n) (Q n)
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  · -- The upper sums converge to the integral: both lie within the gap of each other.
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    show |upperSum2 f (P n) (Q n) - integral2 a b c d f| < ε
    have hclose : |upperSum2 f (P n) (Q n) - lowerSum2 f (P n) (Q n) - 0| < ε := hN n hn
    obtain ⟨hA, hB⟩ := abs_lt.mp hclose
    -- The integral lies between the lower and upper sums.
    obtain ⟨hl, hu⟩ := tIII_1_4a a b c d f hint (P n) (Q n)
    rw [abs_lt]
    constructor
    · linarith
    · linarith
end P_tIII_1_13e
alias tIII_1_13e := P_tIII_1_13e.tIII_1_13e

/- III.1.14a: One grid for two integrable functions -/
namespace P_tIII_1_14a
theorem tIII_1_14a (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f g : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hg : Integrable2 a b c d g) (ε : ℝ) (hε : 0 < ε) : ∃ (P : Partition a b) (Q : Partition c d), upperSum2 f P Q - lowerSum2 f P Q < ε ∧ upperSum2 g P Q - lowerSum2 g P Q < ε := by
  -- Choose partitions making the gaps for each function less than half the tolerance.
  have hFexists : ∃ (P : Partition a b) (Q : Partition c d), upperSum2 f P Q - lowerSum2 f P Q < ε / 2 :=
    (tIII_1_13 a b c d hab hcd f hf.1).mp hf (ε / 2) (by linarith)
  have hGexists : ∃ (P : Partition a b) (Q : Partition c d), upperSum2 g P Q - lowerSum2 g P Q < ε / 2 :=
    (tIII_1_13 a b c d hab hcd g hg.1).mp hg (ε / 2) (by linarith)
  rcases hFexists with ⟨P₁, Q₁, hFgap⟩
  rcases hGexists with ⟨P₂, Q₂, hGgap⟩
  -- Unite the two partitions in the first coordinate.
  let P : Partition a b :=
    { points := P₁.points ∪ P₂.points
      left_mem := by simp [P₁.left_mem]
      right_mem := by simp [P₁.right_mem]
      subset := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact P₁.subset x hx
        · exact P₂.subset x hx }
  -- Unite the two partitions in the second coordinate.
  let Q : Partition c d :=
    { points := Q₁.points ∪ Q₂.points
      left_mem := by simp [Q₁.left_mem]
      right_mem := by simp [Q₁.right_mem]
      subset := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Q₁.subset y hy
        · exact Q₂.subset y hy }
  -- Each original partition is contained in its corresponding union.
  have hP₁ : P₁.points ⊆ P.points := by
    intro x hx
    simp [P, hx]
  have hP₂ : P₂.points ⊆ P.points := by
    intro x hx
    simp [P, hx]
  have hQ₁ : Q₁.points ⊆ Q.points := by
    intro y hy
    simp [Q, hy]
  have hQ₂ : Q₂.points ⊆ Q.points := by
    intro y hy
    simp [Q, hy]
  -- Refinement cannot increase the gap for the first function.
  have hFmono := tIII_1_13c a b c d f hf.1 P₁ P Q₁ Q hP₁ hQ₁
  have hFrefined : upperSum2 f P Q - lowerSum2 f P Q ≤ upperSum2 f P₁ Q₁ - lowerSum2 f P₁ Q₁ := by
    linarith [hFmono.1, hFmono.2]
  -- Refinement cannot increase the gap for the second function.
  have hGmono := tIII_1_13c a b c d g hg.1 P₂ P Q₂ Q hP₂ hQ₂
  have hGrefined : upperSum2 g P Q - lowerSum2 g P Q ≤ upperSum2 g P₂ Q₂ - lowerSum2 g P₂ Q₂ := by
    linarith [hGmono.1, hGmono.2]
  -- Both refined gaps are less than the original tolerance.
  have hFfinal : upperSum2 f P Q - lowerSum2 f P Q < ε := by
    linarith
  have hGfinal : upperSum2 g P Q - lowerSum2 g P Q < ε := by
    linarith
  exact ⟨P, Q, hFfinal, hGfinal⟩
end P_tIII_1_14a
alias tIII_1_14a := P_tIII_1_14a.tIII_1_14a

/- III.1.14b: Oscillation of a set of numbers -/
namespace P_tIII_1_14b
theorem tIII_1_14b (S : Set ℝ) (hS : S.Nonempty) (hb : BddBelow S) (ha : BddAbove S) (c : ℝ) : sSup S - sInf S ≤ c ↔ ∀ s ∈ S, ∀ t ∈ S, s - t ≤ c := by
  constructor
  · intro h s hs t ht
    -- Every element is bounded above by the supremum.
    have hsup : s ≤ sSup S := le_csSup ha hs
    -- The infimum is bounded above by every element.
    have hinf : sInf S ≤ t := csInf_le hb ht
    linarith
  · intro h
    -- For each s in S, s - c is a lower bound of S, so s - c ≤ sInf S.
    have hlow : ∀ s ∈ S, s - c ≤ sInf S := by
      intro s hs
      apply le_csInf hS
      intro t ht
      have hst : s - t ≤ c := h s hs t ht
      linarith
    -- Hence every s in S satisfies s ≤ c + sInf S, so sSup S ≤ c + sInf S.
    have hkey : sSup S ≤ c + sInf S := by
      apply csSup_le hS
      intro s hs
      have := hlow s hs
      linarith
    -- Rearranging gives the oscillation bound.
    linarith
end P_tIII_1_14b
alias tIII_1_14b := P_tIII_1_14b.tIII_1_14b

/- III.1.14c: The difference of the sums of a combined function -/
namespace P_tIII_1_14c
lemma tIII_osc_abs (S : Set ℝ) (hb : BddBelow S) (ha : BddAbove S) (p q : ℝ)
    (hp : p ∈ S) (hq : q ∈ S) : |p - q| ≤ sSup S - sInf S := by
  -- Both values lie between the infimum and the supremum of S.
  have h1 : p ≤ sSup S := le_csSup ha hp
  have h2 : sInf S ≤ p := csInf_le hb hp
  have h3 : q ≤ sSup S := le_csSup ha hq
  have h4 : sInf S ≤ q := csInf_le hb hq
  rw [abs_le]
  constructor <;> linarith

lemma tIII_vals_bdd (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (x x' y y' : ℝ)
    (hx : a ≤ x) (hx' : x' ≤ b) (hy : c ≤ y) (hy' : y' ≤ d) :
    BddBelow (vals2 f x x' y y') ∧ BddAbove (vals2 f x x' y y') := by
  -- Every value on the subrectangle lies in the bounded rectangle [a, b] × [c, d].
  obtain ⟨K, hK⟩ := hf
  constructor
  · refine ⟨-K, ?_⟩
    rintro z ⟨u, hu, v, hv, rfl⟩
    have hu' : u ∈ Set.Icc a b := ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩
    have hv' : v ∈ Set.Icc c d := ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩
    exact (abs_le.mp (hK u hu' v hv')).1
  · refine ⟨K, ?_⟩
    rintro z ⟨u, hu, v, hv, rfl⟩
    have hu' : u ∈ Set.Icc a b := ⟨le_trans hx hu.1, le_trans hu.2 hx'⟩
    have hv' : v ∈ Set.Icc c d := ⟨le_trans hy hv.1, le_trans hv.2 hy'⟩
    exact (abs_le.mp (hK u hu' v hv')).2

lemma tIII_1_14c_cell (a b c d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g h : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hg : Bdd2 a b c d g)
    (hh : Bdd2 a b c d h)
    (hk : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      h x y - h u v ≤ A * |f x y - f u v| + B * |g x y - g u v|)
    (P : Partition a b) (Q : Partition c d)
    (x : ℝ) (hx : x ∈ P.points.erase b) (y : ℝ) (hy : y ∈ Q.points.erase d) :
    (sSup (vals2 h x (P.next x) y (Q.next y)) -
      sInf (vals2 h x (P.next x) y (Q.next y))) *
        ((P.next x - x) * (Q.next y - y)) ≤
      A * ((sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y))) *
          ((P.next x - x) * (Q.next y - y))) +
      B * ((sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y))) *
          ((P.next x - x) * (Q.next y - y))) := by
  -- The cell [x, P.next x] × [y, Q.next y] lies inside the rectangle [a, b] × [c, d].
  have hxt := t6_0_1 a b P x hx
  have hyt := t6_0_1 c d Q y hy
  have hxa : a ≤ x := (P.subset x (Finset.mem_erase.mp hx).2).1
  have hyc : c ≤ y := (Q.subset y (Finset.mem_erase.mp hy).2).1
  have hxu : x < P.next x := hxt.2.1
  have hxb : P.next x ≤ b := hxt.2.2.1
  have hyv : y < Q.next y := hyt.2.1
  have hyd : Q.next y ≤ d := hyt.2.2.1
  -- The value sets of f, g, h on the cell are bounded.
  obtain ⟨hFb, hFa⟩ := tIII_vals_bdd a b c d f hf x (P.next x) y (Q.next y) hxa hxb hyc hyd
  obtain ⟨hGb, hGa⟩ := tIII_vals_bdd a b c d g hg x (P.next x) y (Q.next y) hxa hxb hyc hyd
  obtain ⟨hHb, hHa⟩ := tIII_vals_bdd a b c d h hh x (P.next x) y (Q.next y) hxa hxb hyc hyd
  -- The value set of h on the cell is nonempty, witnessed by the lower-left corner.
  have hHne : (vals2 h x (P.next x) y (Q.next y)).Nonempty := by
    refine ⟨h x y, ?_⟩
    exact ⟨x, ⟨le_rfl, le_of_lt hxu⟩, y, ⟨le_rfl, le_of_lt hyv⟩, rfl⟩
  -- Any two h-values on the cell differ by at most A * osc f + B * osc g.
  have hpair : ∀ s ∈ vals2 h x (P.next x) y (Q.next y),
      ∀ t ∈ vals2 h x (P.next x) y (Q.next y),
      s - t ≤ A * (sSup (vals2 f x (P.next x) y (Q.next y)) -
          sInf (vals2 f x (P.next x) y (Q.next y)))
        + B * (sSup (vals2 g x (P.next x) y (Q.next y)) -
          sInf (vals2 g x (P.next x) y (Q.next y))) := by
    intro s hs t ht
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    obtain ⟨u', hu', v', hv', rfl⟩ := ht
    have huab : u ∈ Set.Icc a b := ⟨le_trans hxa hu.1, le_trans hu.2 hxb⟩
    have hvcd : v ∈ Set.Icc c d := ⟨le_trans hyc hv.1, le_trans hv.2 hyd⟩
    have hu'ab : u' ∈ Set.Icc a b := ⟨le_trans hxa hu'.1, le_trans hu'.2 hxb⟩
    have hv'cd : v' ∈ Set.Icc c d := ⟨le_trans hyc hv'.1, le_trans hv'.2 hyd⟩
    have hkk := hk u huab v hvcd u' hu'ab v' hv'cd
    -- Each absolute difference of f is at most the oscillation of f on the cell.
    have hfo : |f u v - f u' v'| ≤ sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y)) :=
      tIII_osc_abs _ hFb hFa (f u v) (f u' v')
        ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    -- Each absolute difference of g is at most the oscillation of g on the cell.
    have hgo : |g u v - g u' v'| ≤ sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y)) :=
      tIII_osc_abs _ hGb hGa (g u v) (g u' v')
        ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    have hA' : A * |f u v - f u' v'| ≤ A * (sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y))) :=
      mul_le_mul_of_nonneg_left hfo hA
    have hB' : B * |g u v - g u' v'| ≤ B * (sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y))) :=
      mul_le_mul_of_nonneg_left hgo hB
    linarith
  -- Taking the supremum and infimum over the cell gives the oscillation bound.
  have hH : sSup (vals2 h x (P.next x) y (Q.next y)) -
      sInf (vals2 h x (P.next x) y (Q.next y)) ≤
      A * (sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y)))
      + B * (sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y))) :=
    (tIII_1_14b _ hHne hHb hHa _).mpr hpair
  -- The cell area is nonnegative.
  have harea : 0 ≤ (P.next x - x) * (Q.next y - y) :=
    mul_nonneg (by linarith) (by linarith)
  -- Multiply the oscillation bound by the cell area.
  have key := mul_le_mul_of_nonneg_right hH harea
  calc (sSup (vals2 h x (P.next x) y (Q.next y)) -
      sInf (vals2 h x (P.next x) y (Q.next y))) *
        ((P.next x - x) * (Q.next y - y))
      ≤ (A * (sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y))) +
        B * (sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y)))) *
        ((P.next x - x) * (Q.next y - y)) := key
    _ = A * ((sSup (vals2 f x (P.next x) y (Q.next y)) -
        sInf (vals2 f x (P.next x) y (Q.next y))) *
          ((P.next x - x) * (Q.next y - y))) +
        B * ((sSup (vals2 g x (P.next x) y (Q.next y)) -
        sInf (vals2 g x (P.next x) y (Q.next y))) *
          ((P.next x - x) * (Q.next y - y))) := by ring

theorem tIII_1_14c (a b c d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (f g h : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hg : Bdd2 a b c d g) (hh : Bdd2 a b c d h) (hk : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, h x y - h u v ≤ A * |f x y - f u v| + B * |g x y - g u v|) (P : Partition a b) (Q : Partition c d) : upperSum2 h P Q - lowerSum2 h P Q ≤ A * (upperSum2 f P Q - lowerSum2 f P Q) + B * (upperSum2 g P Q - lowerSum2 g P Q) := by
  unfold upperSum2 lowerSum2
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  have hc := tIII_1_14c_cell a b c d A B hA hB f g h hf hg hh hk P Q x hx y hy
  ring_nf at hc ⊢
  linarith
end P_tIII_1_14c
alias tIII_1_14c := P_tIII_1_14c.tIII_1_14c

/- III.1.14: Products, absolute values and combinations of integrable functions -/
namespace P_tIII_1_14
theorem tIII_1_14 (a b c d k l : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f g : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hg : Integrable2 a b c d g) : Integrable2 a b c d (fun x y => k * f x y + l * g x y) ∧ Integrable2 a b c d (fun x y => f x y * g x y) ∧ Integrable2 a b c d (fun x y => |f x y|) := by
  -- A bounded function whose oscillation is controlled by integrable ones is integrable.
  have criterion :
      ∀ (f₀ g₀ h : ℝ → ℝ → ℝ) (A B : ℝ),
        Integrable2 a b c d f₀ →
        Integrable2 a b c d g₀ →
        Bdd2 a b c d h →
        0 ≤ A →
        0 ≤ B →
        (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
          ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
            h x y - h u v ≤ A * |f₀ x y - f₀ u v| + B * |g₀ x y - g₀ u v|) →
        Integrable2 a b c d h := by
    intro f₀ g₀ h A B hf₀ hg₀ hh hA hB hk
    -- Reduce to the epsilon criterion of tIII_1_13.
    apply (tIII_1_13 a b c d hab hcd h hh).2
    intro ε hε
    -- Introduce the scaled tolerance δ = ε / (A + B + 1).
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (A + B + 1) := ⟨_, rfl⟩
    have hden : 0 < A + B + 1 := by linarith
    have hne : A + B + 1 ≠ 0 := ne_of_gt hden
    have hδpos : 0 < δ := by
      rw [hδdef]
      exact div_pos hε hden
    -- δ times (A + B + 1) gives back ε.
    have hmul : δ * (A + B + 1) = ε := by
      rw [hδdef]
      field_simp
    -- The weighted tolerance (A + B) * δ is below ε.
    have hsum : (A + B) * δ < ε := by
      nlinarith [hmul, hδpos]
    -- Choose partitions that make both oscillations smaller than δ.
    obtain ⟨P, Q, hfp, hgp⟩ :=
      tIII_1_14a a b c d hab hcd f₀ g₀ hf₀ hg₀ δ hδpos
    -- Oscillation estimate for h on these partitions.
    have hgap :=
      tIII_1_14c a b c d A B hA hB f₀ g₀ h hf₀.1 hg₀.1 hh hk P Q
    -- Bound the weighted oscillations by A * δ and B * δ.
    have h1 : A * (upperSum2 f₀ P Q - lowerSum2 f₀ P Q) ≤ A * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hfp) hA
    have h2 : B * (upperSum2 g₀ P Q - lowerSum2 g₀ P Q) ≤ B * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hgp) hB
    -- Combine the estimates to get the required gap below ε.
    exact ⟨P, Q, by linarith [hgap, h1, h2, hsum]⟩

  -- Extract the bounds of f and g on the rectangle.
  obtain ⟨K, hK⟩ := hf.1
  obtain ⟨L, hL⟩ := hg.1
  -- The bounds K and L are nonnegative.
  have hKnonneg : 0 ≤ K :=
    le_trans (abs_nonneg (f a c))
      (hK a (Set.mem_Icc.mpr ⟨le_refl a, hab⟩) c (Set.mem_Icc.mpr ⟨le_refl c, hcd⟩))
  have hLnonneg : 0 ≤ L :=
    le_trans (abs_nonneg (g a c))
      (hL a (Set.mem_Icc.mpr ⟨le_refl a, hab⟩) c (Set.mem_Icc.mpr ⟨le_refl c, hcd⟩))

  -- The linear combination is bounded on the rectangle.
  have hlinBound : Bdd2 a b c d (fun x y => k * f x y + l * g x y) := by
    refine ⟨|k| * K + |l| * L, ?_⟩
    intro x hx y hy
    show |k * f x y + l * g x y| ≤ |k| * K + |l| * L
    calc |k * f x y + l * g x y| ≤ |k * f x y| + |l * g x y| := abs_add_le _ _
      _ = |k| * |f x y| + |l| * |g x y| := by rw [abs_mul, abs_mul]
      _ ≤ |k| * K + |l| * L :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hK x hx y hy) (abs_nonneg k))
          (mul_le_mul_of_nonneg_left (hL x hx y hy) (abs_nonneg l))

  -- The oscillation of the linear combination is controlled by those of f and g.
  have hlinOsc :
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
          k * f x y + l * g x y - (k * f u v + l * g u v) ≤
            |k| * |f x y - f u v| + |l| * |g x y - g u v| := by
    intro x hx y hy u hu v hv
    calc k * f x y + l * g x y - (k * f u v + l * g u v)
        = k * (f x y - f u v) + l * (g x y - g u v) := by ring
      _ ≤ |k * (f x y - f u v) + l * (g x y - g u v)| := le_abs_self _
      _ ≤ |k * (f x y - f u v)| + |l * (g x y - g u v)| := abs_add_le _ _
      _ = |k| * |f x y - f u v| + |l| * |g x y - g u v| := by
        rw [abs_mul, abs_mul]

  -- The product is bounded by K * L on the rectangle.
  have hprodBound : Bdd2 a b c d (fun x y => f x y * g x y) := by
    refine ⟨K * L, ?_⟩
    intro x hx y hy
    show |f x y * g x y| ≤ K * L
    rw [abs_mul]
    exact mul_le_mul (hK x hx y hy) (hL x hx y hy) (abs_nonneg _) hKnonneg

  -- The oscillation of the product is controlled by those of f and g.
  have hprodOsc :
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
          f x y * g x y - f u v * g u v ≤
            L * |f x y - f u v| + K * |g x y - g u v| := by
    intro x hx y hy u hu v hv
    have e : f x y * g x y - f u v * g u v =
        (f x y - f u v) * g x y + f u v * (g x y - g u v) := by ring
    rw [e]
    have h1 : (f x y - f u v) * g x y ≤ |f x y - f u v| * L := by
      calc (f x y - f u v) * g x y ≤ |(f x y - f u v) * g x y| := le_abs_self _
        _ = |f x y - f u v| * |g x y| := abs_mul _ _
        _ ≤ |f x y - f u v| * L :=
          mul_le_mul_of_nonneg_left (hL x hx y hy) (abs_nonneg _)
    have h2 : f u v * (g x y - g u v) ≤ K * |g x y - g u v| := by
      calc f u v * (g x y - g u v) ≤ |f u v * (g x y - g u v)| := le_abs_self _
        _ = |f u v| * |g x y - g u v| := abs_mul _ _
        _ ≤ K * |g x y - g u v| :=
          mul_le_mul_of_nonneg_right (hK u hu v hv) (abs_nonneg _)
    linarith

  -- The absolute value is bounded by K on the rectangle.
  have habsBound : Bdd2 a b c d (fun x y => |f x y|) := by
    refine ⟨K, ?_⟩
    intro x hx y hy
    show |(|f x y|)| ≤ K
    rw [abs_abs]
    exact hK x hx y hy

  -- The oscillation of the absolute value is at most the oscillation of f.
  have habsOsc :
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
        ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
          |f x y| - |f u v| ≤ 1 * |f x y - f u v| + 0 * |f x y - f u v| := by
    intro x hx y hy u hu v hv
    rw [one_mul, zero_mul, add_zero]
    exact abs_sub_abs_le_abs_sub _ _

  -- Conclude each of the three integrability claims from the criterion.
  refine ⟨?_, ?_, ?_⟩
  · exact criterion f g (fun x y => k * f x y + l * g x y) |k| |l| hf hg
      hlinBound (abs_nonneg k) (abs_nonneg l) hlinOsc
  · exact criterion f g (fun x y => f x y * g x y) L K hf hg
      hprodBound hLnonneg hKnonneg hprodOsc
  · exact criterion f f (fun x y => |f x y|) 1 0 hf hf
      habsBound zero_le_one le_rfl habsOsc
end P_tIII_1_14
alias tIII_1_14 := P_tIII_1_14.tIII_1_14

/- III.1.15c: Values of a sum on a small rectangle -/
namespace P_tIII_1_15c
theorem tIII_1_15c (f g : ℝ → ℝ → ℝ) (x x' y y' K L : ℝ) (hx : x ≤ x') (hy : y ≤ y') (hf : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', |f u v| ≤ K) (hg : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', |g u v| ≤ L) : sInf (vals2 f x x' y y') + sInf (vals2 g x x' y y') ≤ sInf (vals2 (fun u v => f u v + g u v) x x' y y') ∧ sSup (vals2 (fun u v => f u v + g u v) x x' y y') ≤ sSup (vals2 f x x' y y') + sSup (vals2 g x x' y y') := by
  -- The values of each function set include its value at the lower corner.
  have hAne : (vals2 f x x' y y').Nonempty := by
    refine ⟨f x y, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, rfl⟩
  -- The values of the second function set include its value at the lower corner.
  have hBne : (vals2 g x x' y y').Nonempty := by
    refine ⟨g x y, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, rfl⟩
  -- The values of the sum set include its value at the lower corner.
  have hCne : (vals2 (fun u v => f u v + g u v) x x' y y').Nonempty := by
    refine ⟨f x y + g x y, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, rfl⟩
  -- The first function's values are bounded below by -K.
  have hAbl : BddBelow (vals2 f x x' y y') := by
    refine ⟨-K, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact (abs_le.mp (hf u hu v hv)).1
  -- The second function's values are bounded below by -L.
  have hBbl : BddBelow (vals2 g x x' y y') := by
    refine ⟨-L, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact (abs_le.mp (hg u hu v hv)).1
  -- The first function's values are bounded above by K.
  have hAub : BddAbove (vals2 f x x' y y') := by
    refine ⟨K, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact (abs_le.mp (hf u hu v hv)).2
  -- The second function's values are bounded above by L.
  have hBub : BddAbove (vals2 g x x' y y') := by
    refine ⟨L, ?_⟩
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact (abs_le.mp (hg u hu v hv)).2
  constructor
  · -- Every value of the sum bounds the sum of the two infima from below.
    apply le_csInf hCne
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    have hfu : sInf (vals2 f x x' y y') ≤ f u v := by
      apply csInf_le hAbl
      exact ⟨u, hu, v, hv, rfl⟩
    have hgv : sInf (vals2 g x x' y y') ≤ g u v := by
      apply csInf_le hBbl
      exact ⟨u, hu, v, hv, rfl⟩
    exact add_le_add hfu hgv
  · -- Every value of the sum is bounded above by the sum of the two suprema.
    apply csSup_le hCne
    intro z hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    have hfu : f u v ≤ sSup (vals2 f x x' y y') := by
      apply le_csSup hAub
      exact ⟨u, hu, v, hv, rfl⟩
    have hgv : g u v ≤ sSup (vals2 g x x' y y') := by
      apply le_csSup hBub
      exact ⟨u, hu, v, hv, rfl⟩
    exact add_le_add hfu hgv
end P_tIII_1_15c
alias tIII_1_15c := P_tIII_1_15c.tIII_1_15c

/- III.1.15d: Darboux sums of a sum on a grid -/
namespace P_tIII_1_15d
theorem tIII_1_15d (a b c d : ℝ) (f g : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (hg : Bdd2 a b c d g) (P : Partition a b) (Q : Partition c d) : lowerSum2 f P Q + lowerSum2 g P Q ≤ lowerSum2 (fun x y => f x y + g x y) P Q ∧ upperSum2 (fun x y => f x y + g x y) P Q ≤ upperSum2 f P Q + upperSum2 g P Q := by
  rcases hf with ⟨K, hK⟩
  rcases hg with ⟨L, hL⟩
  -- Each grid cell [x, P.next x] × [y, Q.next y] is contained in the original rectangle,
  -- and the cell area is nonnegative. On each cell the bounds for the sum follow from
  -- the bounds for the summands (tIII_1_15c), and multiplying by the area keeps them.
  have hcell :
      ∀ x ∈ P.points.erase b, ∀ y ∈ Q.points.erase d,
        sInf (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)) +
            sInf (vals2 g x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)) ≤
          sInf (vals2 (fun u v => f u v + g u v) x (P.next x) y (Q.next y)) *
            ((P.next x - x) * (Q.next y - y)) ∧
        sSup (vals2 (fun u v => f u v + g u v) x (P.next x) y (Q.next y)) *
            ((P.next x - x) * (Q.next y - y)) ≤
          sSup (vals2 f x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)) +
            sSup (vals2 g x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)) := by
    intro x hx y hy
    -- The grid point x lies in P.points, and so does y in Q.points.
    have hxP : x ∈ P.points := Finset.mem_of_mem_erase hx
    have hyQ : y ∈ Q.points := Finset.mem_of_mem_erase hy
    -- The next point after x (or y) is at most b (or d) and strictly larger.
    rcases t6_0_1 a b P x hx with ⟨_, hxlt, hxnextb, _⟩
    rcases t6_0_1 c d Q y hy with ⟨_, hylt, hynextd, _⟩
    have hxle : x ≤ P.next x := le_of_lt hxlt
    have hyle : y ≤ Q.next y := le_of_lt hylt
    -- The cell area is nonnegative.
    have harea : 0 ≤ (P.next x - x) * (Q.next y - y) := by
      apply mul_nonneg
      · exact sub_nonneg.mpr hxle
      · exact sub_nonneg.mpr hyle
    -- The cell lies inside [a, b] × [c, d], so the bounds K and L apply on it.
    have hrect :
        (∀ u ∈ Set.Icc x (P.next x), ∀ v ∈ Set.Icc y (Q.next y),
          |f u v| ≤ K) ∧
        (∀ u ∈ Set.Icc x (P.next x), ∀ v ∈ Set.Icc y (Q.next y),
          |g u v| ≤ L) := by
      constructor
      · intro u hu v hv
        have huab : u ∈ Set.Icc a b := by
          constructor
          · exact le_trans (P.subset x hxP).1 hu.1
          · exact le_trans hu.2 hxnextb
        have hvcd : v ∈ Set.Icc c d := by
          constructor
          · exact le_trans (Q.subset y hyQ).1 hv.1
          · exact le_trans hv.2 hynextd
        exact hK u huab v hvcd
      · intro u hu v hv
        have huab : u ∈ Set.Icc a b := by
          constructor
          · exact le_trans (P.subset x hxP).1 hu.1
          · exact le_trans hu.2 hxnextb
        have hvcd : v ∈ Set.Icc c d := by
          constructor
          · exact le_trans (Q.subset y hyQ).1 hv.1
          · exact le_trans hv.2 hynextd
        exact hL u huab v hvcd
    -- Apply the bounds for a sum of two functions on the cell.
    have hsum := tIII_1_15c f g x (P.next x) y (Q.next y) K L
      hxle hyle hrect.1 hrect.2
    constructor
    · -- Lower bound: combine the two sides into (sum of infima) times the area.
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hsum.1 harea
    · -- Upper bound: the supremum of the sum times the area is at most the sum of the products.
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hsum.2 harea
  -- Unfold the Darboux sums and combine the two double sums term by term.
  simp only [lowerSum2, upperSum2]
  constructor
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y hy
    exact (hcell x hx y hy).1
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y hy
    exact (hcell x hx y hy).2
end P_tIII_1_15d
alias tIII_1_15d := P_tIII_1_15d.tIII_1_15d

/- III.1.15a: The double integral of a sum -/
namespace P_tIII_1_15a
theorem tIII_1_15a (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f g : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hg : Integrable2 a b c d g) : integral2 a b c d (fun x y => f x y + g x y) = integral2 a b c d f + integral2 a b c d g := by
  classical
  have hsum : Integrable2 a b c d (fun x y => f x y + g x y) := by
    have h := tIII_1_14 a b c d 1 1 hab hcd f g hf hg
    simpa using h.1
  apply le_antisymm
  · by_contra h
    have hlt : integral2 a b c d (fun x y => f x y + g x y) >
        integral2 a b c d f + integral2 a b c d g := lt_of_not_ge h
    obtain ⟨P, Q, hP, hQ⟩ :=
      tIII_1_14a a b c d hab hcd f g hf hg
        ((integral2 a b c d (fun x y => f x y + g x y) -
          (integral2 a b c d f + integral2 a b c d g)) / 2) (by linarith)
    have hsf := tIII_1_4a a b c d f hf P Q
    have hsg := tIII_1_4a a b c d g hg P Q
    have hss := tIII_1_4a a b c d (fun x y => f x y + g x y) hsum P Q
    have hlow :
        lowerSum2 f P Q + lowerSum2 g P Q ≤
          lowerSum2 (fun x y => f x y + g x y) P Q := by
      exact (tIII_1_15d a b c d f g hf.1 hg.1 P Q).1
    have hupp :
        upperSum2 (fun x y => f x y + g x y) P Q ≤
          upperSum2 f P Q + upperSum2 g P Q := by
      exact (tIII_1_15d a b c d f g hf.1 hg.1 P Q).2
    linarith
  · by_contra h
    have hlt : integral2 a b c d f + integral2 a b c d g >
        integral2 a b c d (fun x y => f x y + g x y) := lt_of_not_ge h
    obtain ⟨P, Q, hP, hQ⟩ :=
      tIII_1_14a a b c d hab hcd f g hf hg
        ((integral2 a b c d f + integral2 a b c d g -
          integral2 a b c d (fun x y => f x y + g x y)) / 2) (by linarith)
    have hsf := tIII_1_4a a b c d f hf P Q
    have hsg := tIII_1_4a a b c d g hg P Q
    have hss := tIII_1_4a a b c d (fun x y => f x y + g x y) hsum P Q
    have hlow :
        lowerSum2 f P Q + lowerSum2 g P Q ≤
          lowerSum2 (fun x y => f x y + g x y) P Q := by
      exact (tIII_1_15d a b c d f g hf.1 hg.1 P Q).1
    have hupp :
        upperSum2 (fun x y => f x y + g x y) P Q ≤
          upperSum2 f P Q + upperSum2 g P Q := by
      exact (tIII_1_15d a b c d f g hf.1 hg.1 P Q).2
    linarith
end P_tIII_1_15a
alias tIII_1_15a := P_tIII_1_15a.tIII_1_15a

/- III.1.15b: The double integral of a multiple -/
namespace P_tIII_1_15b
theorem vals2_smul_aux (f : ℝ → ℝ → ℝ) (k x x' y y' : ℝ) :
    vals2 (fun u v => k * f u v) x x' y y' = (fun w => k • w) '' vals2 f x x' y y' := by
  -- The image of the values of `f` under multiplication by `k` is the set of values of `k * f`.
  ext z
  simp only [vals2, Set.mem_setOf_eq, Set.mem_image, smul_eq_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨f u v, ⟨u, hu, v, hv, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩

theorem lowerSum2_smul_pos (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (P : Partition a b) (Q : Partition c d) :
    lowerSum2 (fun x y => k * f x y) P Q = k * lowerSum2 f P Q := by
  -- For k ≥ 0, the infimum on each grid cell is multiplied by k.
  unfold lowerSum2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [vals2_smul_aux f k, show ∀ s : Set ℝ, sInf ((fun w => k • w) '' s) = k • sInf s from fun s => Real.sInf_smul_of_nonneg hk s, smul_eq_mul]
  ring

theorem lowerSum2_smul_neg (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (k : ℝ) (hk : k < 0)
    (P : Partition a b) (Q : Partition c d) :
    lowerSum2 (fun x y => k * f x y) P Q = k * upperSum2 f P Q := by
  -- For k < 0, the infimum of k * f on each cell is k times the supremum of f on that cell.
  unfold lowerSum2 upperSum2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [vals2_smul_aux f k, show ∀ s : Set ℝ, sInf ((fun w => k • w) '' s) = k • sSup s from fun s => Real.sInf_smul_of_nonpos hk.le s, smul_eq_mul]
  ring

theorem tIII_1_15b (a b c d k : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) : integral2 a b c d (fun x y => k * f x y) = k * integral2 a b c d f := by
  rcases le_or_gt 0 k with hk | hk
  · -- For k ≥ 0, every lower Darboux sum of k * f equals k times the lower sum of f.
    have hfun : ∀ p : Partition a b × Partition c d,
        lowerSum2 (fun x y => k * f x y) p.1 p.2 = k * lowerSum2 f p.1 p.2 :=
      fun p => lowerSum2_smul_pos a b c d f k hk p.1 p.2
    -- Taking the supremum over all grids, the factor k comes out of the supremum.
    have hsup : ⨆ p : Partition a b × Partition c d, lowerSum2 (fun x y => k * f x y) p.1 p.2
        = k * ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2 := by
      simp only [hfun]
      rw [Real.mul_iSup_of_nonneg hk]
    exact hsup
  · -- For k < 0, the lower sums of k * f are k times the upper sums of f.
    have hfun : ∀ p : Partition a b × Partition c d,
        lowerSum2 (fun x y => k * f x y) p.1 p.2 = k * upperSum2 f p.1 p.2 :=
      fun p => lowerSum2_smul_neg a b c d f k hk p.1 p.2
    -- The lower integral of f equals its upper integral, since f is integrable.
    have hsup : ⨆ p : Partition a b × Partition c d, lowerSum2 (fun x y => k * f x y) p.1 p.2
        = k * ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2 := by
      simp only [hfun]
      have h2 : ⨆ p : Partition a b × Partition c d, lowerSum2 f p.1 p.2
          = ⨅ p : Partition a b × Partition c d, upperSum2 f p.1 p.2 := hf.2
      -- Multiplying the infimum by a negative k turns it into a supremum.
      rw [h2, Real.mul_iInf_of_nonpos hk.le]
    exact hsup
end P_tIII_1_15b
alias tIII_1_15b := P_tIII_1_15b.tIII_1_15b

/- III.1.15: Rules for the double integral of integrable functions -/
namespace P_tIII_1_15
theorem tIII115_scal (a b c d k : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ)
    (hf : Integrable2 a b c d f) :
    Integrable2 a b c d (fun x y => k * f x y) := by
  -- Use the linear rule with coefficient 0 on a second copy of f, then drop the zero term.
  have h := (tIII_1_14 a b c d k 0 hab hcd f f hf hf).1
  simp only [zero_mul, add_zero] at h
  exact h

theorem tIII115_nonneg (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f)
    (hfn : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 ≤ f x y) :
    0 ≤ integral2 a b c d f := by
  -- Choose partitions whose mesh is bounded by one.
  obtain ⟨P, hP⟩ := t6_0_4 a b hab 1 (by norm_num)
  obtain ⟨Q, hQ⟩ := t6_0_4 c d hcd 1 (by norm_num)
  -- Every rectangular cell contributes a nonnegative term.
  have hsum :
      0 ≤ ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
        sInf (vals2 f x (P.next x) y (Q.next y)) *
          ((P.next x - x) * (Q.next y - y)) := by
    apply Finset.sum_nonneg
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨_, hxP⟩
    have hnx := t6_0_1 a b P x hx
    have hxrange := P.subset x hxP
    have hnXrange := P.subset (P.next x) hnx.1
    apply Finset.sum_nonneg
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨_, hyQ⟩
    have hny := t6_0_1 c d Q y hy
    have hyrange := Q.subset y hyQ
    have hnYrange := Q.subset (Q.next y) hny.1
    -- The cell's set of values is nonempty.
    have hnonempty : (vals2 f x (P.next x) y (Q.next y)).Nonempty := by
      refine ⟨f x y, ?_⟩
      change ∃ u ∈ Set.Icc x (P.next x), ∃ v ∈ Set.Icc y (Q.next y), f x y = f u v
      exact ⟨x, ⟨le_rfl, le_of_lt hnx.2.1⟩, y,
        ⟨le_rfl, le_of_lt hny.2.1⟩, rfl⟩
    -- Every value on the cell is nonnegative, so the infimum is nonnegative.
    have hinf :
        0 ≤ sInf (vals2 f x (P.next x) y (Q.next y)) := by
      apply le_csInf hnonempty
      intro z hz
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      exact hfn u ⟨le_trans hxrange.1 hu.1, le_trans hu.2 hnXrange.2⟩
        v ⟨le_trans hyrange.1 hv.1, le_trans hv.2 hnYrange.2⟩
    -- Both side lengths, and therefore the cell area, are nonnegative.
    have harea : 0 ≤ (P.next x - x) * (Q.next y - y) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hnx.2.1))
        (sub_nonneg.mpr (le_of_lt hny.2.1))
    exact mul_nonneg hinf harea
  -- The lower sum is bounded above by the integral.
  have hle := (tIII_1_4a a b c d f hf P Q).1
  exact le_trans hsum hle

theorem tIII115_mono (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hg : Integrable2 a b c d g)
    (hfg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y ≤ g x y) :
    integral2 a b c d f ≤ integral2 a b c d g := by
  -- The scaled function -f is integrable.
  have hneg : Integrable2 a b c d (fun x y => (-1) * f x y) :=
    tIII115_scal a b c d (-1) hab hcd f hf
  -- The difference g - f is integrable.
  have hdiff : Integrable2 a b c d (fun x y => g x y + (-1) * f x y) := by
    have h := (tIII_1_14 a b c d 1 (-1) hab hcd g f hg hf).1
    simp only [one_mul] at h
    exact h
  -- The difference is nonnegative on the rectangle.
  have hnonneg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      0 ≤ g x y + (-1) * f x y := by
    intro x hx y hy
    have h := hfg x hx y hy
    linarith
  -- The integral of the nonnegative difference is nonnegative.
  have hdiffnonneg : 0 ≤ integral2 a b c d (fun x y => g x y + (-1) * f x y) :=
    tIII115_nonneg a b c d hab hcd (fun x y => g x y + (-1) * f x y) hdiff hnonneg
  -- Split the integral of the difference by linearity.
  have e1 : integral2 a b c d (fun x y => g x y + (-1) * f x y)
      = integral2 a b c d g + integral2 a b c d (fun x y => (-1) * f x y) :=
    tIII_1_15a a b c d hab hcd g (fun x y => (-1) * f x y) hg hneg
  have e2 : integral2 a b c d (fun x y => (-1) * f x y) = (-1) * integral2 a b c d f :=
    tIII_1_15b a b c d (-1) hab hcd f hf
  linarith

theorem tIII_1_15 (a b c d k l : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f g : ℝ → ℝ → ℝ) (hf : Integrable2 a b c d f) (hg : Integrable2 a b c d g) : integral2 a b c d (fun x y => k * f x y + l * g x y) = k * integral2 a b c d f + l * integral2 a b c d g ∧ ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y ≤ g x y) → integral2 a b c d f ≤ integral2 a b c d g) ∧ |integral2 a b c d f| ≤ integral2 a b c d (fun x y => |f x y|) := by
  -- Scalar multiples of f and g are integrable.
  have hk : Integrable2 a b c d (fun x y => k * f x y) :=
    tIII115_scal a b c d k hab hcd f hf
  have hl : Integrable2 a b c d (fun x y => l * g x y) :=
    tIII115_scal a b c d l hab hcd g hg
  -- The absolute value of f is integrable.
  have habs : Integrable2 a b c d (fun x y => |f x y|) :=
    (tIII_1_14 a b c d 0 0 hab hcd f f hf hf).2.2
  refine ⟨?_, ?_, ?_⟩
  · -- Linearity of the integral.
    have e1 : integral2 a b c d (fun x y => k * f x y + l * g x y)
        = integral2 a b c d (fun x y => k * f x y) + integral2 a b c d (fun x y => l * g x y) :=
      tIII_1_15a a b c d hab hcd _ _ hk hl
    have e2 : integral2 a b c d (fun x y => k * f x y) = k * integral2 a b c d f :=
      tIII_1_15b a b c d k hab hcd f hf
    have e3 : integral2 a b c d (fun x y => l * g x y) = l * integral2 a b c d g :=
      tIII_1_15b a b c d l hab hcd g hg
    rw [e1, e2, e3]
  · -- Monotonicity of the integral.
    intro hfg
    exact tIII115_mono a b c d hab hcd f g hf hg hfg
  · -- The absolute value bound, from -|f| ≤ f ≤ |f|.
    have hnegabs : Integrable2 a b c d (fun x y => (-1) * |f x y|) :=
      tIII115_scal a b c d (-1) hab hcd (fun x y => |f x y|) habs
    have e1 : integral2 a b c d (fun x y => (-1) * |f x y|)
        = (-1) * integral2 a b c d (fun x y => |f x y|) :=
      tIII_1_15b a b c d (-1) hab hcd (fun x y => |f x y|) habs
    have m1 : integral2 a b c d (fun x y => (-1) * |f x y|) ≤ integral2 a b c d f :=
      tIII115_mono a b c d hab hcd (fun x y => (-1) * |f x y|) f hnegabs hf (by
        intro x hx y hy
        show (-1) * |f x y| ≤ f x y
        linarith [neg_abs_le (f x y)])
    have m2 : integral2 a b c d f ≤ integral2 a b c d (fun x y => |f x y|) :=
      tIII115_mono a b c d hab hcd f (fun x y => |f x y|) hf habs (by
        intro x hx y hy
        exact le_abs_self (f x y))
    rw [abs_le]
    constructor <;> linarith
end P_tIII_1_15
alias tIII_1_15 := P_tIII_1_15.tIII_1_15

/- III.1.16a: Functions below a function with integral zero -/
namespace P_tIII_1_16a
theorem tIII_1_16a (a b c d K : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hK : 0 ≤ K) (h g : ℝ → ℝ → ℝ) (hg : Integrable2 a b c d g) (h0 : integral2 a b c d g = 0) (hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |h x y| ≤ K * g x y) : Integrable2 a b c d h ∧ integral2 a b c d h = 0 := by
  obtain ⟨M, hM⟩ := hg.1
  -- The function K * g is nonnegative on the rectangle, and h is bounded by it.
  have hbd : Bdd2 a b c d h := ⟨K * M, fun x hx y hy => (hle x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx y hy)) hK)⟩
  -- On every grid the sums of h lie between -K and K times the upper sum of g.
  have cell : ∀ (P : Partition a b) (Q : Partition c d), ∀ x ∈ P.points.erase b,
      ∀ y ∈ Q.points.erase d, 0 ≤ (P.next x - x) * (Q.next y - y) ∧
      sSup (vals2 h x (P.next x) y (Q.next y)) ≤ K * sSup (vals2 g x (P.next x) y (Q.next y)) ∧
      -(K * sSup (vals2 g x (P.next x) y (Q.next y))) ≤
        sInf (vals2 h x (P.next x) y (Q.next y)) := by
    intro P Q x hx y hy
    obtain ⟨-, hx1, hx2, -⟩ := t6_0_1 a b P x hx
    obtain ⟨-, hy1, hy2, -⟩ := t6_0_1 c d Q y hy
    have hxa := (P.subset x (Finset.mem_of_mem_erase hx)).1
    have hyc := (Q.subset y (Finset.mem_of_mem_erase hy)).1
    have hin : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a b :=
      fun u hu => ⟨hxa.trans hu.1, hu.2.trans hx2⟩
    have hin' : ∀ v ∈ Set.Icc y (Q.next y), v ∈ Set.Icc c d :=
      fun v hv => ⟨hyc.trans hv.1, hv.2.trans hy2⟩
    have hba : BddAbove (vals2 g x (P.next x) y (Q.next y)) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact (le_abs_self _).trans (hM u (hin u hu) v (hin' v hv))
    have hne : (vals2 h x (P.next x) y (Q.next y)).Nonempty :=
      ⟨h x y, x, ⟨le_rfl, hx1.le⟩, y, ⟨le_rfl, hy1.le⟩, rfl⟩
    have hval : ∀ u ∈ Set.Icc x (P.next x), ∀ v ∈ Set.Icc y (Q.next y),
        |h u v| ≤ K * sSup (vals2 g x (P.next x) y (Q.next y)) := fun u hu v hv =>
      (hle u (hin u hu) v (hin' v hv)).trans
        (mul_le_mul_of_nonneg_left (le_csSup hba ⟨u, hu, v, hv, rfl⟩) hK)
    refine ⟨mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hy1.le), csSup_le hne ?_,
      le_csInf hne ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact (abs_le.mp (hval u hu v hv)).2
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact (abs_le.mp (hval u hu v hv)).1
  have hup : ∀ (P : Partition a b) (Q : Partition c d), upperSum2 h P Q ≤ K * upperSum2 g P Q := by
    intro P Q
    unfold upperSum2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    exact (mul_le_mul_of_nonneg_right (cell P Q x hx y hy).2.1 (cell P Q x hx y hy).1).trans_eq (by ring)
  have hlo : ∀ (P : Partition a b) (Q : Partition c d), -(K * upperSum2 g P Q) ≤ lowerSum2 h P Q := by
    intro P Q
    unfold upperSum2 lowerSum2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (cell P Q x hx y hy).2.2 (cell P Q x hx y hy).1)
  -- The upper sums of g become arbitrarily small because its integral is zero.
  have hsmall : ∀ ε > 0, ∃ (P : Partition a b) (Q : Partition c d), K * upperSum2 g P Q < ε := by
    intro ε hε
    obtain ⟨P, Q, hPQ⟩ := (tIII_1_13 a b c d hab hcd g hg.1).mp hg (ε / (K + 1)) (by positivity)
    have h1 := (tIII_1_4a a b c d g hg P Q).1
    rw [h0] at h1
    have h2 : 0 ≤ upperSum2 g P Q := h0 ▸ (tIII_1_4a a b c d g hg P Q).2
    have h3 : upperSum2 g P Q < ε / (K + 1) := by linarith
    have h4 : (K + 1) * upperSum2 g P Q < ε := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp h3
      linarith
    exact ⟨P, Q, by nlinarith⟩
  -- Hence h is integrable.
  have hh : Integrable2 a b c d h := by
    refine (tIII_1_13 a b c d hab hcd h hbd).mpr fun ε hε => ?_
    obtain ⟨P, Q, hPQ⟩ := hsmall (ε / 2) (by positivity)
    exact ⟨P, Q, by linarith [hup P Q, hlo P Q]⟩
  refine ⟨hh, ?_⟩
  -- Its integral is smaller than every positive number in absolute value.
  by_contra hne
  obtain ⟨P, Q, hPQ⟩ := hsmall |integral2 a b c d h| (abs_pos.mpr hne)
  have h1 := tIII_1_4a a b c d h hh P Q
  have h2 : |integral2 a b c d h| ≤ K * upperSum2 g P Q :=
    abs_le.mpr ⟨(hlo P Q).trans h1.1, h1.2.trans (hup P Q)⟩
  linarith
end P_tIII_1_16a
alias tIII_1_16a := P_tIII_1_16a.tIII_1_16a

/- III.1.16: The double integral over two regions with a common part of area zero -/
namespace P_tIII_1_16
theorem tIII_1_16 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (D₁ D₂ : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (hf : Bdd2 a b c d f) (h₁ : Integrable2 a b c d (cut2 D₁ f)) (h₂ : Integrable2 a b c d (cut2 D₂ f)) (hi : Integrable2 a b c d (cut2 (D₁ ∩ D₂) (fun _ _ => 1))) (h0 : integral2 a b c d (cut2 (D₁ ∩ D₂) (fun _ _ => 1)) = 0) : Integrable2 a b c d (cut2 (D₁ ∪ D₂) f) ∧ integral2 a b c d (cut2 (D₁ ∪ D₂) f) = integral2 a b c d (cut2 D₁ f) + integral2 a b c d (cut2 D₂ f) := by
  -- Take the bound K for |f| on the rectangle.
  obtain ⟨K, hKbound⟩ := hf
  -- The bound K is nonnegative, since it bounds the absolute value at the corner (a, c).
  have hK : 0 ≤ K := by
    have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
    have hc : c ∈ Set.Icc c d := ⟨le_refl c, hcd⟩
    exact le_trans (abs_nonneg (f a c)) (hKbound a ha c hc)
  -- The cutout of f to D₁ ∩ D₂ is bounded by K times the indicator of D₁ ∩ D₂.
  have hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      |cut2 (D₁ ∩ D₂) f x y| ≤ K * cut2 (D₁ ∩ D₂) (fun _ _ => 1) x y := by
    intro x hx y hy
    by_cases hm : (x, y) ∈ D₁ ∩ D₂
    · have h1 : cut2 (D₁ ∩ D₂) f x y = f x y := by simp only [cut2, if_pos hm]
      have h2 : cut2 (D₁ ∩ D₂) (fun _ _ => 1) x y = 1 := by simp only [cut2, if_pos hm]
      rw [h1, h2, mul_one]
      exact hKbound x hx y hy
    · have h1 : cut2 (D₁ ∩ D₂) f x y = 0 := by simp only [cut2, if_neg hm]
      have h2 : cut2 (D₁ ∩ D₂) (fun _ _ => 1) x y = 0 := by simp only [cut2, if_neg hm]
      rw [h1, h2]
      simp
  -- The intersection cutout is integrable and has integral zero, by the bounding lemma.
  have hCresult := tIII_1_16a a b c d K hab hcd hK (cut2 (D₁ ∩ D₂) f)
    (cut2 (D₁ ∩ D₂) (fun _ _ => 1)) hi h0 hle
  have hC : Integrable2 a b c d (cut2 (D₁ ∩ D₂) f) := hCresult.1
  have hCint : integral2 a b c d (cut2 (D₁ ∩ D₂) f) = 0 := hCresult.2
  -- The sum of the two cutouts is integrable.
  have hS : Integrable2 a b c d (fun x y => 1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y) :=
    (tIII_1_14 a b c d 1 1 hab hcd _ _ h₁ h₂).1
  -- Subtracting the intersection cutout keeps integrability.
  have hT : Integrable2 a b c d
      (fun x y => 1 * (1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y) + (-1) * cut2 (D₁ ∩ D₂) f x y) :=
    (tIII_1_14 a b c d 1 (-1) hab hcd _ _ hS hC).1
  -- Pointwise, the union cutout equals the sum of the two cutouts minus the intersection cutout.
  have hEq : ∀ x y, cut2 (D₁ ∪ D₂) f x y
      = 1 * (1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y) + (-1) * cut2 (D₁ ∩ D₂) f x y := by
    intro x y
    by_cases h1 : (x, y) ∈ D₁ <;> by_cases h2 : (x, y) ∈ D₂ <;>
      simp [cut2, h1, h2] <;> ring
  -- Equal functions on the rectangle have the same integrability and integral.
  have hTransfer := tIII_1_0 a b c d (cut2 (D₁ ∪ D₂) f)
    (fun x y => 1 * (1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y) + (-1) * cut2 (D₁ ∩ D₂) f x y)
    (fun x _ y _ => hEq x y)
  -- The integral is linear in the sum of the two cutouts.
  have hIntS : integral2 a b c d (fun x y => 1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y)
      = 1 * integral2 a b c d (cut2 D₁ f) + 1 * integral2 a b c d (cut2 D₂ f) :=
    (tIII_1_15 a b c d 1 1 hab hcd _ _ h₁ h₂).1
  -- The integral is linear in the difference with the intersection cutout.
  have hIntT : integral2 a b c d
      (fun x y => 1 * (1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y) + (-1) * cut2 (D₁ ∩ D₂) f x y)
      = 1 * integral2 a b c d (fun x y => 1 * cut2 D₁ f x y + 1 * cut2 D₂ f x y)
        + (-1) * integral2 a b c d (cut2 (D₁ ∩ D₂) f) :=
    (tIII_1_15 a b c d 1 (-1) hab hcd _ _ hS hC).1
  constructor
  · -- Integrability of the union cutout follows from integrability of the transferred sum.
    exact hTransfer.1.mpr hT
  · -- Combine the integral identities; the intersection integral is zero.
    rw [hTransfer.2, hIntT, hIntS, hCint]
    ring
end P_tIII_1_16
alias tIII_1_16 := P_tIII_1_16.tIII_1_16

