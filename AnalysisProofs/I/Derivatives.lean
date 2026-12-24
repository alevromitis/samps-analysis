import AnalysisProofs.I.Definitions
import AnalysisProofs.I.Continuity

/-! # Derivatives -/

open Course
set_option linter.all false

/- 4.1.2: Differentiable functions are continuous -/
namespace P_t4_1_2
theorem t4_1_2 (I : Set ℝ) (f : ℝ → ℝ) (x₀ d : ℝ) (h : HasDer I f x₀ d) : ContAt I f x₀ := by
  unfold ContAt
  intro ε hε
  -- Unfold the derivative hypothesis into its epsilon-delta form with ε = 1.
  have h' : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ I, x ≠ x₀ →
      |x - x₀| < δ → |(f x - f x₀) / (x - x₀) - d| < ε := h
  obtain ⟨δ₁, hδ₁, hquot⟩ := h' 1 one_pos
  -- The constant C = |d| + 1 is positive.
  have hC : 0 < |d| + 1 := by positivity
  -- The second neighbourhood radius is ε / C, which is positive.
  have hδ₂ : 0 < ε / (|d| + 1) := div_pos hε hC
  refine ⟨min δ₁ (ε / (|d| + 1)), lt_min hδ₁ hδ₂, ?_⟩
  intro x hxI hdist
  by_cases hx₀ : x = x₀
  · -- At x = x₀ the difference f x - f x₀ is zero, which is less than ε.
    rw [hx₀, sub_self, abs_zero]
    exact hε
  · -- Away from x₀, both neighbourhood conditions hold.
    have h1 : |x - x₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |x - x₀| < ε / (|d| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    -- The difference quotient is within 1 of d.
    have hq : |(f x - f x₀) / (x - x₀) - d| < 1 := hquot x hxI hx₀ h1
    have hden : x - x₀ ≠ 0 := sub_ne_zero.mpr hx₀
    have hdistPos : 0 < |x - x₀| := abs_pos.mpr hden
    -- Hence the difference quotient is bounded by |d| + 1.
    have hquotBound : |(f x - f x₀) / (x - x₀)| ≤ |d| + 1 := by
      have hq' := abs_lt.mp hq
      have hd1 := neg_abs_le d
      have hd2 := le_abs_self d
      apply abs_le.mpr
      constructor
      · linarith [hq'.1, hq'.2]
      · linarith [hq'.1, hq'.2]
    -- Multiplying the quotient by the distance recovers the function difference.
    have hmul : f x - f x₀ = ((f x - f x₀) / (x - x₀)) * (x - x₀) := by
      field_simp
    -- So |f x - f x₀| ≤ (|d| + 1) * |x - x₀|.
    have hfin : |f x - f x₀| ≤ (|d| + 1) * |x - x₀| := by
      rw [hmul, abs_mul]
      exact mul_le_mul_of_nonneg_right hquotBound (abs_nonneg _)
    -- The product (|d| + 1) * |x - x₀| is strictly less than ε.
    have hlt : (|d| + 1) * |x - x₀| < ε := by
      have hm := mul_lt_mul_of_pos_left h2 hC
      have hCε : (|d| + 1) * (ε / (|d| + 1)) = ε := by
        field_simp [hC.ne']
      linarith
    linarith [hfin, hlt]
end P_t4_1_2
alias t4_1_2 := P_t4_1_2.t4_1_2

/- 4.1.4a: Derivative of a sum -/
namespace P_t4_1_4a
theorem t4_1_4a (I : Set ℝ) (f g : ℝ → ℝ) (x₀ d e : ℝ) (hf : HasDer I f x₀ d) (hg : HasDer I g x₀ e) : HasDer I (fun x => f x + g x) x₀ (d + e) := by
  change FunLim I (fun x => (f x - f x₀) / (x - x₀)) x₀ d at hf
  change FunLim I (fun x => (g x - g x₀) / (x - x₀)) x₀ e at hg
  change FunLim I (fun x => ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)) x₀ (d + e)
  intro ε hε
  -- Half the tolerance is positive.
  have hhalf : 0 < ε / 2 := by linarith
  rcases hf (ε / 2) hhalf with ⟨δf, hδf, hboundf⟩
  rcases hg (ε / 2) hhalf with ⟨δg, hδg, hboundg⟩
  -- The smaller of the two radii is positive.
  have hδ : 0 < min δf δg := lt_min hδf hδg
  refine ⟨min δf δg, hδ, ?_⟩
  intro x hxI hne hx
  -- This distance is within each derivative's radius.
  have hxF : |x - x₀| < δf :=
    lt_of_lt_of_le hx (min_le_left δf δg)
  have hxG : |x - x₀| < δg :=
    lt_of_lt_of_le hx (min_le_right δf δg)
  have hboundF : |(f x - f x₀) / (x - x₀) - d| < ε / 2 :=
    hboundf x hxI hne hxF
  have hboundG : |(g x - g x₀) / (x - x₀) - e| < ε / 2 :=
    hboundg x hxI hne hxG
  -- The difference quotient for the sum splits into the two quotients.
  have hsplit :
      ((f x + g x) - (f x₀ + g x₀)) / (x - x₀) =
        (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀) := by
    ring
  -- The error of the sum quotient is the sum of the two quotient errors.
  have hquot :
      ((f x + g x) - (f x₀ + g x₀)) / (x - x₀) - (d + e) =
        ((f x - f x₀) / (x - x₀) - d) +
          ((g x - g x₀) / (x - x₀) - e) := by
    rw [hsplit]
    ring
  -- Triangle inequality for absolute values.
  have htri :
      |((f x - f x₀) / (x - x₀) - d) + ((g x - g x₀) / (x - x₀) - e)| ≤
        |(f x - f x₀) / (x - x₀) - d| + |(g x - g x₀) / (x - x₀) - e| :=
    abs_le.mpr ⟨by linarith [neg_abs_le ((f x - f x₀) / (x - x₀) - d),
                  neg_abs_le ((g x - g x₀) / (x - x₀) - e)],
                by linarith [le_abs_self ((f x - f x₀) / (x - x₀) - d),
                  le_abs_self ((g x - g x₀) / (x - x₀) - e)]⟩
  -- Goal in plain form, then combine the bounds.
  show |((f x + g x) - (f x₀ + g x₀)) / (x - x₀) - (d + e)| < ε
  rw [hquot]
  linarith
end P_t4_1_4a
alias t4_1_4a := P_t4_1_4a.t4_1_4a

/- 4.1.4b: Derivative of a product -/
namespace P_t4_1_4b
lemma tri_abs_aux (u v : ℝ) : |u + v| ≤ |u| + |v| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self u, le_abs_self v, neg_abs_le u, neg_abs_le v]

lemma funLim_add (X : Set ℝ) (f g : ℝ → ℝ) (x₀ a b : ℝ)
    (hf : FunLim X f x₀ a) (hg : FunLim X g x₀ b) :
    FunLim X (fun x => f x + g x) x₀ (a + b) := by
  -- Split ε into two halves, one for each summand.
  intro ε hε
  obtain ⟨δf, hδf, hfδ⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δg, hδg, hgδ⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro x hx hne hdist
  -- Both summands are close to their limits at x.
  have h1 := hfδ x hx hne (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 := hgδ x hx hne (lt_of_lt_of_le hdist (min_le_right _ _))
  -- Combine the two bounds: the sum is within ε/2 + ε/2 = ε of a + b.
  show |(f x + g x) - (a + b)| < ε
  have k1 := abs_lt.mp h1
  have k2 := abs_lt.mp h2
  rw [abs_lt]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

lemma funLim_mul (X : Set ℝ) (f g : ℝ → ℝ) (x₀ a b : ℝ)
    (hf : FunLim X f x₀ a) (hg : FunLim X g x₀ b) :
    FunLim X (fun x => f x * g x) x₀ (a * b) := by
  -- Positive denominators used to control the two cross terms.
  intro ε hε
  have hdenB : 0 < 2 * (|b| + 1) := by positivity
  have hdenA : 0 < 2 * (|a| + 1) := by positivity
  have hb1 : (|b| + 1) ≠ 0 := by positivity
  have ha1 : (|a| + 1) ≠ 0 := by positivity
  obtain ⟨δf, hδf, hfδ⟩ := hf (ε / (2 * (|b| + 1))) (div_pos hε hdenB)
  obtain ⟨δg, hδg, hgδ⟩ := hg (ε / (2 * (|a| + 1))) (div_pos hε hdenA)
  obtain ⟨δg1, hδg1, hg1⟩ := hg 1 (by norm_num)
  refine ⟨min δf (min δg δg1), lt_min hδf (lt_min hδg hδg1), ?_⟩
  intro x hx hne hdist
  have hfd := hfδ x hx hne (lt_of_lt_of_le hdist (min_le_left _ _))
  have hgd := hgδ x hx hne
    (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hg1d := hg1 x hx hne
    (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- g is bounded near x by |b| + 1.
  have hgb : |g x| ≤ |b| + 1 := by
    have k := abs_lt.mp hg1d
    rw [abs_le]
    constructor <;> linarith [k.1, k.2, le_abs_self b, neg_abs_le b]
  -- First cross term is below ε/2.
  have hfirst : |f x - a| * |g x| < ε / 2 := by
    calc
      |f x - a| * |g x| ≤ |f x - a| * (|b| + 1) :=
        mul_le_mul_of_nonneg_left hgb (abs_nonneg (f x - a))
      _ < (ε / (2 * (|b| + 1))) * (|b| + 1) :=
        mul_lt_mul_of_pos_right hfd (by positivity)
      _ = ε / 2 := by field_simp <;> ring
  -- Second cross term is below ε/2.
  have hsecond : |a| * |g x - b| < ε / 2 := by
    calc
      |a| * |g x - b| ≤ (|a| + 1) * |g x - b| :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (abs_nonneg (g x - b))
      _ < (|a| + 1) * (ε / (2 * (|a| + 1))) :=
        mul_lt_mul_of_pos_left hgd (by positivity)
      _ = ε / 2 := by field_simp <;> ring
  -- Algebraic splitting and the triangle inequality.
  have hid : f x * g x - a * b = (f x - a) * g x + a * (g x - b) := by ring
  have hfinal : |f x * g x - a * b| ≤ |f x - a| * |g x| + |a| * |g x - b| := by
    calc
      |f x * g x - a * b| = |(f x - a) * g x + a * (g x - b)| := by rw [hid]
      _ ≤ |(f x - a) * g x| + |a * (g x - b)| := tri_abs_aux _ _
      _ = |f x - a| * |g x| + |a| * |g x - b| := by rw [abs_mul, abs_mul]
  show |f x * g x - a * b| < ε
  linarith [hfirst, hsecond, hfinal]

lemma funLim_const (X : Set ℝ) (x₀ c : ℝ) :
    FunLim X (fun _ => c) x₀ c := by
  -- The difference is always 0, so any δ works.
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x hx hne hdist
  show |c - c| < ε
  simpa using hε

lemma contAt_funLim (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ)
    (hf : ContAt X f x₀) :
    FunLim X f x₀ (f x₀) := by
  -- Continuity gives the same δ, and the x ≠ x₀ condition is not needed.
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hne hdist
  exact hbound x hx hdist

theorem t4_1_4b (I : Set ℝ) (f g : ℝ → ℝ) (x₀ d e : ℝ) (hf : HasDer I f x₀ d) (hg : HasDer I g x₀ e) : HasDer I (fun x => f x * g x) x₀ (d * g x₀ + f x₀ * e) := by
  -- g is continuous at x₀, since it has a derivative there.
  have hcontg : ContAt I g x₀ := by
    exact t4_1_2 I g x₀ e hg
  have hlimA :
      FunLim I (fun x => (f x - f x₀) / (x - x₀)) x₀ d := hf
  have hlimB :
      FunLim I (fun x => (g x - g x₀) / (x - x₀)) x₀ e := hg
  -- The limit of g at x₀ is g x₀.
  have hlimG : FunLim I g x₀ (g x₀) := contAt_funLim I g x₀ hcontg
  -- Limit of the first product term.
  have hlimFirst :
      FunLim I
        (fun x => ((f x - f x₀) / (x - x₀)) * g x) x₀ (d * g x₀) :=
    funLim_mul I _ _ x₀ d (g x₀) hlimA hlimG
  -- A constant function has the constant limit.
  have hlimConst : FunLim I (fun _ => f x₀) x₀ (f x₀) :=
    funLim_const I x₀ (f x₀)
  -- Limit of the second product term.
  have hlimSecond :
      FunLim I
        (fun x => f x₀ * ((g x - g x₀) / (x - x₀))) x₀ (f x₀ * e) :=
    funLim_mul I _ _ x₀ (f x₀) e hlimConst hlimB
  -- Limit of the sum of the two terms.
  have hlimSum :
      FunLim I
        (fun x =>
          ((f x - f x₀) / (x - x₀)) * g x +
            f x₀ * ((g x - g x₀) / (x - x₀)))
        x₀ (d * g x₀ + f x₀ * e) :=
    funLim_add I _ _ x₀ (d * g x₀) (f x₀ * e) hlimFirst hlimSecond
  -- Rewrite the difference quotient of the product as that sum, then transfer the bound.
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hlimSum ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hne hdist
  have hden : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hpoint :
      (f x * g x - f x₀ * g x₀) / (x - x₀) =
        (f x - f x₀) / (x - x₀) * g x + f x₀ * ((g x - g x₀) / (x - x₀)) := by
    field_simp <;> ring
  show |(f x * g x - f x₀ * g x₀) / (x - x₀) - (d * g x₀ + f x₀ * e)| < ε
  rw [hpoint]
  exact hbound x hx hne hdist
end P_t4_1_4b
alias t4_1_4b := P_t4_1_4b.t4_1_4b

/- 4.1.0m: Restricting to a smaller set -/
namespace P_t4_1_0m
theorem t4_1_0m (I J : Set ℝ) (hJ : J ⊆ I) (f : ℝ → ℝ) (x₀ d : ℝ) : (ContAt I f x₀ → ContAt J f x₀) ∧ (HasDer I f x₀ d → HasDer J f x₀ d) := by
  constructor
  · intro h
    unfold ContAt at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    exact hbound x (hJ hx) hdist
  · intro h
    unfold HasDer FunLim at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hdist
    exact hbound x (hJ hx) hne hdist
end P_t4_1_0m
alias t4_1_0m := P_t4_1_0m.t4_1_0m

/- 4.1.0w: The course's derivative on a set agrees with Mathlib's -/
namespace P_t4_1_0w
-- The course's epsilon-delta derivative on I is the slope limit along I \ {x}, which is Mathlib's within-derivative.

theorem t4_1_0w (I : Set ℝ) (f : ℝ → ℝ) (x d : ℝ) : HasDer I f x d ↔ HasDerivWithinAt f d I x := by
  constructor
  · -- Forward direction: from the course's epsilon-delta limit, derive the slope limit.
    intro h
    unfold HasDer FunLim at h
    -- Mathlib's characterisation: the derivative within I is convergence of the slope along I \ {x}.
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    -- Take any epsilon and use the course's delta for it.
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    -- Every point of I \ {x} within distance δ of x is a point of I, not equal to x, within δ.
    intro y hy hd
    -- Show the slope value at y is within ε of d, using the course's bound.
    have hyI : y ∈ I := hy.1
    have hyne : y ≠ x := fun h' => hy.2 (Set.mem_singleton_iff.mpr h')
    have hdist : |y - x| < δ := by
      rw [Real.dist_eq] at hd
      exact hd
    have key : |(f y - f x) / (y - x) - d| < ε := hb y hyI hyne hdist
    -- Rewrite the slope as the difference quotient and conclude.
    rw [slope_def_field, Real.dist_eq]
    exact key
  · -- Backward direction: from Mathlib's slope limit, derive the course's epsilon-delta limit.
    intro h
    unfold HasDer FunLim
    -- Convert the goal to convergence of the slope along I \ {x}.
    rw [hasDerivWithinAt_iff_tendsto_slope] at h
    rw [Metric.tendsto_nhdsWithin_nhds] at h
    -- Take any epsilon and use Mathlib's delta for it.
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    -- Given y in I, y ≠ x, |y - x| < δ, the point y lies in I \ {x} and is within δ of x.
    intro y hy hyne hd
    have hmem : y ∈ I \ {x} := Set.mem_diff_of_mem hy (fun h' => hyne (Set.mem_singleton_iff.mp h'))
    have hdist : dist y x < δ := by
      rw [Real.dist_eq]
      exact hd
    -- Mathlib gives the slope bound, which is the difference quotient bound.
    have key : dist (slope f x y) d < ε := hb hmem hdist
    rw [slope_def_field, Real.dist_eq] at key
    exact key
end P_t4_1_0w
alias t4_1_0w := P_t4_1_0w.t4_1_0w

/- 4.1.0n: Derivative of c f(x) + m x -/
namespace P_t4_1_0n
theorem t4_1_0n (I : Set ℝ) (f : ℝ → ℝ) (x₀ d c m : ℝ) (h : HasDer I f x₀ d) : HasDer I (fun x => c * f x + m * x) x₀ (c * d + m) := by
  -- Unfold the definitions so that both hypothesis and goal are epsilon-delta statements.
  unfold HasDer FunLim at h ⊢
  -- Take an arbitrary tolerance ε > 0 for the new quotient.
  intro ε hε
  -- The scaling factor |c| + 1 is positive.
  have hden : 0 < |c| + 1 := by positivity
  have hne' : |c| + 1 ≠ 0 := ne_of_gt hden
  -- Apply the old limit property with tolerance ε / (|c| + 1).
  obtain ⟨δ, hδ, hδlim⟩ := h (ε / (|c| + 1)) (div_pos hε hden)
  -- The same δ works for the new quotient.
  refine ⟨δ, hδ, ?_⟩
  -- Take an arbitrary admissible point x.
  intro x hx hne hdist
  -- Restate the goal without the unreduced lambdas.
  show |((c * f x + m * x - (c * f x₀ + m * x₀)) / (x - x₀)) - (c * d + m)| < ε
  -- The denominator x - x₀ is nonzero.
  have hxx : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  -- Algebraic identity: the new quotient minus (c d + m) equals c times the old quotient minus d.
  have hquot :
      ((c * f x + m * x - (c * f x₀ + m * x₀)) / (x - x₀)) - (c * d + m) =
        c * (((f x - f x₀) / (x - x₀)) - d) := by
    field_simp
    <;> ring
  -- The old quotient is within ε / (|c| + 1) of d at this point.
  have hclose :
      |(f x - f x₀) / (x - x₀) - d| < ε / (|c| + 1) :=
    hδlim x hx hne hdist
  -- Rewrite the goal using the identity and |c * y| = |c| * |y|.
  rw [hquot, abs_mul]
  -- Bound |c| by |c| + 1 to pass from |c| * A to (|c| + 1) * A.
  have hle :
      |c| * |(f x - f x₀) / (x - x₀) - d| ≤
        (|c| + 1) * |(f x - f x₀) / (x - x₀) - d| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  -- The scaled bound (|c| + 1) * A is below (|c| + 1) * (ε / (|c| + 1)).
  have hlt :
      (|c| + 1) * |(f x - f x₀) / (x - x₀) - d| <
        (|c| + 1) * (ε / (|c| + 1)) :=
    mul_lt_mul_of_pos_left hclose hden
  -- The product (|c| + 1) * (ε / (|c| + 1)) equals ε.
  have hcancel : (|c| + 1) * (ε / (|c| + 1)) = ε := by
    field_simp
    <;> ring
  -- Combine the bounds to get |c| * A < ε.
  calc
    |c| * |(f x - f x₀) / (x - x₀) - d|
        ≤ (|c| + 1) * |(f x - f x₀) / (x - x₀) - d| := hle
    _ < (|c| + 1) * (ε / (|c| + 1)) := hlt
    _ = ε := hcancel
end P_t4_1_0n
alias t4_1_0n := P_t4_1_0n.t4_1_0n

/- 4.1.4c: Derivative of a quotient -/
namespace P_t4_1_4c
lemma recip_hasDer (I : Set ℝ) (g : ℝ → ℝ) (x₀ e : ℝ)
    (hx₀ : x₀ ∈ I) (h0 : ∀ x ∈ I, g x ≠ 0)
    (hg : HasDer I g x₀ e) :
    HasDer I (fun x => 1 / g x) x₀ (-(e / g x₀ ^ 2)) := by
  -- g(x₀) is nonzero, so c = |g(x₀)| is positive
  have hg0 : g x₀ ≠ 0 := h0 x₀ hx₀
  have hc : 0 < |g x₀| := abs_pos.mpr hg0
  -- the difference quotient of g tends to e
  have hsec : FunLim I (fun x => (g x - g x₀) / (x - x₀)) x₀ e := hg
  -- g is continuous at x₀
  have hcont : ContAt I g x₀ := t4_1_2 I g x₀ e hg
  show FunLim I (fun x => (1 / g x - 1 / g x₀) / (x - x₀)) x₀ (-(e / g x₀ ^ 2))
  intro ε hε
  -- choose δ₁ so the difference quotient of g is within ε c²/4 of e
  obtain ⟨δ₁, hδ₁, hsec'⟩ :=
    hsec (ε * |g x₀| ^ 2 / 4) (div_pos (mul_pos hε (pow_pos hc 2)) (by norm_num))
  -- choose δ₂ so g stays within min(c/2, ε c³/(4(|e|+1))) of g(x₀)
  obtain ⟨δ₂, hδ₂, hnear⟩ :=
    hcont (min (|g x₀| / 2) (ε * |g x₀| ^ 3 / (4 * (|e| + 1))))
      (lt_min (by linarith) (div_pos (mul_pos hε (pow_pos hc 3)) (by positivity)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx hneq hdist
  have hdist₁ : |x - x₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : |x - x₀| < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hgx : g x ≠ 0 := h0 x hx
  have hxx : x - x₀ ≠ 0 := sub_ne_zero.mpr hneq
  have hsecx : |(g x - g x₀) / (x - x₀) - e| < ε * |g x₀| ^ 2 / 4 :=
    hsec' x hx hneq hdist₁
  have hnearx : |g x - g x₀| < min (|g x₀| / 2) (ε * |g x₀| ^ 3 / (4 * (|e| + 1))) :=
    hnear x hx hdist₂
  have hnear₁ : |g x - g x₀| < |g x₀| / 2 := lt_of_lt_of_le hnearx (min_le_left _ _)
  have hnear₂ : |g x - g x₀| < ε * |g x₀| ^ 3 / (4 * (|e| + 1)) :=
    lt_of_lt_of_le hnearx (min_le_right _ _)
  -- g(x) stays at least c/2 in absolute value
  have hlow : |g x₀| / 2 < |g x| := by
    have h1 : |g x₀| - |g x| ≤ |g x₀ - g x| := abs_sub_abs_le_abs_sub (g x₀) (g x)
    have h2 : |g x₀ - g x| = |g x - g x₀| := abs_sub_comm _ _
    linarith
  have hgabs : 0 < |g x| := abs_pos.mpr hgx
  -- |g(x)| · c ≥ c²/2
  have hW : |g x₀| ^ 2 / 2 ≤ |g x| * |g x₀| := by
    nlinarith [mul_lt_mul_of_pos_right hlow hc]
  -- |g(x)| · c² ≥ c³/2
  have hW2 : |g x₀| ^ 3 / 2 ≤ |g x| * |g x₀| ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hlow (pow_pos hc 2)]
  -- the first error term is below ε/2
  have hA : |(g x - g x₀) / (x - x₀) - e| / (|g x| * |g x₀|) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hgabs hc)]
    nlinarith [mul_le_mul_of_nonneg_left hW hε.le]
  -- clear the denominator in the continuity bound
  have hnear_mul : |g x - g x₀| * (4 * (|e| + 1)) < ε * |g x₀| ^ 3 :=
    (lt_div_iff₀ (by positivity)).mp hnear₂
  have hsmall : |e| * |g x - g x₀| * 4 < ε * |g x₀| ^ 3 := by
    nlinarith [abs_nonneg (g x - g x₀), abs_nonneg e]
  -- the second error term is below ε/2
  have hB : |e| * |g x - g x₀| / (|g x| * |g x₀| ^ 2) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hgabs (pow_pos hc 2))]
    nlinarith [mul_le_mul_of_nonneg_left hW2 hε.le]
  -- algebraic identity splitting the reciprocal difference quotient
  have hidentity :
      (1 / g x - 1 / g x₀) / (x - x₀) - (-(e / g x₀ ^ 2)) =
        -(((g x - g x₀) / (x - x₀) - e) / (g x * g x₀)) +
          e * (g x - g x₀) / (g x * g x₀ ^ 2) := by
    field_simp
    ring
  -- bound the absolute values of the two pieces
  have hA' : |-(((g x - g x₀) / (x - x₀) - e) / (g x * g x₀))| < ε / 2 := by
    rw [abs_neg, abs_div, abs_mul]
    exact hA
  have hB' : |e * (g x - g x₀) / (g x * g x₀ ^ 2)| < ε / 2 := by
    simp only [abs_div, abs_mul, abs_pow]
    exact hB
  -- triangle inequality gives the total bound ε
  have key : |(1 / g x - 1 / g x₀) / (x - x₀) - (-(e / g x₀ ^ 2))| < ε := by
    rw [hidentity]
    have habs := abs_add_le (-(((g x - g x₀) / (x - x₀) - e) / (g x * g x₀)))
      (e * (g x - g x₀) / (g x * g x₀ ^ 2))
    linarith
  exact key

theorem t4_1_4c (I : Set ℝ) (f g : ℝ → ℝ) (x₀ d e : ℝ) (hx₀ : x₀ ∈ I) (h0 : ∀ x ∈ I, g x ≠ 0) (hf : HasDer I f x₀ d) (hg : HasDer I g x₀ e) : HasDer I (fun x => f x / g x) x₀ ((d * g x₀ - f x₀ * e) / g x₀ ^ 2) := by
  have hrec : HasDer I (fun x => 1 / g x) x₀ (-(e / g x₀ ^ 2)) :=
    recip_hasDer I g x₀ e hx₀ h0 hg
  -- product rule applied to f and 1/g
  have key : HasDer I (fun x => f x * (1 / g x)) x₀
      (d * (1 / g x₀) + f x₀ * (-(e / g x₀ ^ 2))) :=
    t4_1_4b I f (fun x => 1 / g x) x₀ d (-(e / g x₀ ^ 2)) hf hrec
  have hfun : (fun x => f x * (1 / g x)) = (fun x => f x / g x) := by
    funext x
    ring
  have hg0 : g x₀ ≠ 0 := h0 x₀ hx₀
  have hval : d * (1 / g x₀) + f x₀ * (-(e / g x₀ ^ 2))
      = (d * g x₀ - f x₀ * e) / g x₀ ^ 2 := by
    field_simp
    ring
  rw [hfun, hval] at key
  exact key
end P_t4_1_4c
alias t4_1_4c := P_t4_1_4c.t4_1_4c

/- 4.2.1: Chain rule -/
namespace P_t4_2_1
theorem t4_2_1 (I J : Set ℝ) (g f : ℝ → ℝ) (x₀ d e : ℝ) (hIJ : ∀ x ∈ I, g x ∈ J) (hg : HasDer I g x₀ d) (hf : HasDer J f (g x₀) e) : HasDer I (fun x => f (g x)) x₀ (e * d) := by
  unfold HasDer FunLim
  intro ε hε
  -- Step 1: choose η₁ > 0 with η₁ (|d| + 1) = ε / 2.
  obtain ⟨η₁, hη₁, hη₁c⟩ : ∃ η : ℝ, 0 < η ∧ η * (|d| + 1) = ε / 2 :=
    ⟨ε / (2 * (|d| + 1)), div_pos hε (by positivity), by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring⟩
  -- Step 2: choose η₂ > 0 with η₂ (|e| + 1) = ε / 2.
  obtain ⟨η₂, hη₂, hη₂c⟩ : ∃ η : ℝ, 0 < η ∧ η * (|e| + 1) = ε / 2 :=
    ⟨ε / (2 * (|e| + 1)), div_pos hε (by positivity), by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring⟩
  -- Step 3: get the radii from the hypotheses on f and g, and the continuity of g.
  obtain ⟨δf, hδf, hlimf⟩ := hf η₁ hη₁
  obtain ⟨δg₁, hδg₁, hlimg₁⟩ := hg 1 one_pos
  obtain ⟨δg₂, hδg₂, hlimg₂⟩ := hg η₂ hη₂
  obtain ⟨δc, hδc, hlimc⟩ := t4_1_2 I g x₀ d hg δf hδf
  -- Step 4: remainder bound for f near g x₀, with no division by g x - g x₀.
  have hrem : ∀ y ∈ J, |y - g x₀| < δf →
      |f y - f (g x₀) - e * (y - g x₀)| ≤ η₁ * |y - g x₀| := by
    intro y hyJ hyδ
    by_cases hy : y = g x₀
    · -- At y = g x₀ both sides vanish.
      rw [hy]
      simp
    · have hne : y - g x₀ ≠ 0 := sub_ne_zero.mpr hy
      have hquot : |(f y - f (g x₀)) / (y - g x₀) - e| < η₁ :=
        hlimf y hyJ hy hyδ
      -- The remainder equals the quotient error times (y - g x₀).
      have hid : f y - f (g x₀) - e * (y - g x₀)
          = ((f y - f (g x₀)) / (y - g x₀) - e) * (y - g x₀) := by
        rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
      rw [hid, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hquot) (abs_nonneg _)
  -- Step 5: take δ = min of the three radii and fix x with 0 < |x - x₀| < δ.
  refine ⟨min δc (min δg₁ δg₂), lt_min hδc (lt_min hδg₁ hδg₂), ?_⟩
  intro x hxI hxne hxδ
  show |(f (g x) - f (g x₀)) / (x - x₀) - e * d| < ε
  have hxne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne
  have hxpos : 0 < |x - x₀| := abs_pos.mpr hxne'
  have hxδc : |x - x₀| < δc := lt_of_lt_of_le hxδ (min_le_left _ _)
  have hxδg₁ : |x - x₀| < δg₁ :=
    lt_of_lt_of_le hxδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hxδg₂ : |x - x₀| < δg₂ :=
    lt_of_lt_of_le hxδ (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Step 6: g x is close to g x₀, and the difference quotient of g is close to d.
  have hgδ : |g x - g x₀| < δf := hlimc x hxI hxδc
  have hgo₁ : |(g x - g x₀) / (x - x₀) - d| < 1 := hlimg₁ x hxI hxne hxδg₁
  have hgo₂ : |(g x - g x₀) / (x - x₀) - d| < η₂ := hlimg₂ x hxI hxne hxδg₂
  have hremx : |f (g x) - f (g x₀) - e * (g x - g x₀)| ≤ η₁ * |g x - g x₀| :=
    hrem (g x) (hIJ x hxI) hgδ
  -- The difference quotient of g is within |d| + 1 in absolute value.
  have hq : |(g x - g x₀) / (x - x₀)| ≤ |d| + 1 := by
    have h := abs_sub_abs_le_abs_sub ((g x - g x₀) / (x - x₀)) d
    linarith [hgo₁]
  -- Bound |g x - g x₀| by (|d| + 1) |x - x₀|.
  have hqeq : (g x - g x₀) / (x - x₀) * (x - x₀) = g x - g x₀ := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hxne', mul_one]
  have habs : |g x - g x₀| = |(g x - g x₀) / (x - x₀)| * |x - x₀| := by
    rw [← abs_mul, hqeq]
  have hG : |g x - g x₀| ≤ (|d| + 1) * |x - x₀| := by
    rw [habs]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  -- The first piece is at most η₁ (|d| + 1) in absolute value.
  have hfirst : |(f (g x) - f (g x₀) - e * (g x - g x₀)) / (x - x₀)| ≤ η₁ * (|d| + 1) := by
    rw [abs_div, div_le_iff₀ hxpos]
    have hm := mul_le_mul_of_nonneg_left hG (le_of_lt hη₁)
    linarith [hremx, hm]
  -- The second piece is at most |e| η₂ in absolute value.
  have hsecond : |e * ((g x - g x₀) / (x - x₀) - d)| ≤ |e| * η₂ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_of_lt hgo₂) (abs_nonneg _)
  -- |e| η₂ is strictly below ε/2, because η₂ (|e| + 1) = ε/2.
  have hsmall : |e| * η₂ < ε / 2 := by
    have h3 : η₂ * (|e| + 1) = |e| * η₂ + η₂ := by ring
    linarith [h3, hη₂c, hη₂]
  -- Both pieces together are below ε, since η₁ (|d| + 1) = ε/2 and |e| η₂ < ε/2.
  have hmain : η₁ * (|d| + 1) + |e| * η₂ < ε := by
    linarith [hη₁c, hsmall]
  -- Split the target expression into the two pieces.
  have hsplit : (f (g x) - f (g x₀)) / (x - x₀) - e * d
      = (f (g x) - f (g x₀) - e * (g x - g x₀)) / (x - x₀)
        + e * ((g x - g x₀) / (x - x₀) - d) := by
    ring
  rw [hsplit]
  have hP := abs_le.mp hfirst
  have hQ := abs_le.mp hsecond
  -- Combine the two bounds to conclude |target| < ε.
  exact abs_lt.mpr ⟨by linarith [hP.1, hQ.1, hmain], by linarith [hP.2, hQ.2, hmain]⟩
end P_t4_2_1
alias t4_2_1 := P_t4_2_1.t4_2_1

/- 4.3.1: Fermat's theorem -/
namespace P_t4_3_1
theorem t4_3_1 (I : Set ℝ) (f : ℝ → ℝ) (x₀ d r : ℝ) (hr : 0 < r) (hI : Set.Ioo (x₀ - r) (x₀ + r) ⊆ I) (hext : (∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), f x ≤ f x₀) ∨ (∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), f x₀ ≤ f x)) (hd : HasDer I f x₀ d) : d = 0 := by
  -- Assume d ≠ 0 and derive a contradiction.
  by_contra hne
  have hdnz : d ≠ 0 := hne
  have habs : 0 < |d| := abs_pos.mpr hdnz
  -- Fix the tolerance ε = |d| / 2, which is positive.
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = |d| / 2 := ⟨_, rfl⟩
  have heps : 0 < ε := by
    rw [hε]
    linarith
  -- The derivative limit gives a radius δ for this tolerance.
  have hlim : FunLim I (fun x => (f x - f x₀) / (x - x₀)) x₀ d := hd
  obtain ⟨δ, hδpos, hδ⟩ := hlim ε heps
  -- Choose a small positive displacement t, smaller than r and δ.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (r / 2) (δ / 2) := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [ht]
    exact lt_min (by linarith) (by linarith)
  have htr : t < r := by
    have := min_le_left (r / 2) (δ / 2)
    rw [ht]
    linarith
  have htδ : t < δ := by
    have := min_le_right (r / 2) (δ / 2)
    rw [ht]
    linarith
  -- The points x₀ + t and x₀ - t lie in the interval, hence in I.
  have hxR : x₀ + t ∈ Set.Ioo (x₀ - r) (x₀ + r) :=
    Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  have hxL : x₀ - t ∈ Set.Ioo (x₀ - r) (x₀ + r) :=
    Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  have hIR : x₀ + t ∈ I := hI hxR
  have hIL : x₀ - t ∈ I := hI hxL
  -- The two points differ from x₀ and lie within distance δ of x₀.
  have hne1 : x₀ + t ≠ x₀ := by
    intro h
    linarith
  have hne2 : x₀ - t ≠ x₀ := by
    intro h
    linarith
  have hdist1 : |x₀ + t - x₀| < δ := by
    rw [show x₀ + t - x₀ = t by ring, abs_of_pos htpos]
    exact htδ
  have hdist2 : |x₀ - t - x₀| < δ := by
    rw [show x₀ - t - x₀ = -t by ring, abs_neg, abs_of_pos htpos]
    exact htδ
  -- Both difference quotients are within ε of d.
  have hcloseR : |(f (x₀ + t) - f x₀) / (x₀ + t - x₀) - d| < ε :=
    hδ (x₀ + t) hIR hne1 hdist1
  have hcloseL : |(f (x₀ - t) - f x₀) / (x₀ - t - x₀) - d| < ε :=
    hδ (x₀ - t) hIL hne2 hdist2
  -- Signs of the denominators.
  have hdenR : 0 < x₀ + t - x₀ := by linarith
  have hdenL : x₀ - t - x₀ < 0 := by linarith
  -- Split on the sign of d.
  by_cases hdpos : 0 < d
  · -- Case d > 0: ε = d / 2.
    have hepsval : ε = d / 2 := by
      rw [hε, abs_of_pos hdpos]
    rcases hext with hmax | hmin
    · -- Local maximum: the right quotient is nonpositive.
      have hnum : f (x₀ + t) - f x₀ ≤ 0 := by
        have := hmax (x₀ + t) hxR
        linarith
      have hq : (f (x₀ + t) - f x₀) / (x₀ + t - x₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum hdenR.le
      have h := (abs_lt.mp hcloseR).1
      linarith
    · -- Local minimum: the left quotient is nonpositive.
      have hnum : 0 ≤ f (x₀ - t) - f x₀ := by
        have := hmin (x₀ - t) hxL
        linarith
      have hq : (f (x₀ - t) - f x₀) / (x₀ - t - x₀) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hnum hdenL.le
      have h := (abs_lt.mp hcloseL).1
      linarith
  · -- Case d < 0: ε = -d / 2.
    have hdneg : d < 0 := lt_of_le_of_ne (not_lt.mp hdpos) hdnz
    have hepsval : ε = -d / 2 := by
      rw [hε, abs_of_neg hdneg]
    rcases hext with hmax | hmin
    · -- Local maximum: the left quotient is nonnegative.
      have hnum : f (x₀ - t) - f x₀ ≤ 0 := by
        have := hmax (x₀ - t) hxL
        linarith
      have hq : 0 ≤ (f (x₀ - t) - f x₀) / (x₀ - t - x₀) :=
        div_nonneg_of_nonpos hnum hdenL.le
      have h := (abs_lt.mp hcloseL).2
      linarith
    · -- Local minimum: the right quotient is nonnegative.
      have hnum : 0 ≤ f (x₀ + t) - f x₀ := by
        have := hmin (x₀ + t) hxR
        linarith
      have hq : 0 ≤ (f (x₀ + t) - f x₀) / (x₀ + t - x₀) :=
        div_nonneg hnum hdenR.le
      have h := (abs_lt.mp hcloseR).2
      linarith
end P_t4_3_1
alias t4_3_1 := P_t4_3_1.t4_3_1

/- 4.3.2: Rolle's theorem -/
namespace P_t4_3_2
lemma rolle_interior_aux (a b : ℝ) (f : ℝ → ℝ) (c d : ℝ) (hc : c ∈ Set.Ioo a b)
    (hder : HasDer (Set.Icc a b) f c d)
    (hglob : (∀ x ∈ Set.Icc a b, f x ≤ f c) ∨ (∀ x ∈ Set.Icc a b, f c ≤ f x)) : d = 0 := by
  -- Split the membership in the open interval into two inequalities.
  obtain ⟨hac, hcb⟩ := hc
  -- Choose a radius r = min (c - a) (b - c), which is positive.
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = min (c - a) (b - c) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hr_def]
    exact lt_min (by linarith) (by linarith)
  have hr1 : r ≤ c - a := by
    rw [hr_def]
    exact min_le_left _ _
  have hr2 : r ≤ b - c := by
    rw [hr_def]
    exact min_le_right _ _
  -- The neighbourhood (c - r, c + r) lies inside [a, b].
  have hI : Set.Ioo (c - r) (c + r) ⊆ Set.Icc a b := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hx
    rw [Set.mem_Icc]
    constructor <;> linarith
  -- The global extremum at c is a local extremum on this neighbourhood.
  have hext : (∀ x ∈ Set.Ioo (c - r) (c + r), f x ≤ f c) ∨
      (∀ x ∈ Set.Ioo (c - r) (c + r), f c ≤ f x) := by
    rcases hglob with h | h
    · left
      intro x hx
      exact h x (hI hx)
    · right
      intro x hx
      exact h x (hI hx)
  -- A local extremum at an interior point has derivative zero.
  exact t4_3_1 (Set.Icc a b) f c d r hr hI hext hder

theorem t4_3_2 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hd : ∀ x ∈ Set.Ioo a b, ∃ d, HasDer (Set.Icc a b) f x d) (heq : f a = f b) : ∃ ξ ∈ Set.Ioo a b, HasDer (Set.Icc a b) f ξ 0 := by
  -- Take the global minimum and maximum points of f on [a, b].
  obtain ⟨x₁, hx₁, x₂, hx₂, hbounds⟩ :=
    t3_5_8 a b (le_of_lt hab) f hf
  -- If the minimum is interior, its derivative is zero.
  by_cases h1 : x₁ ∈ Set.Ioo a b
  · obtain ⟨d, hder⟩ := hd x₁ h1
    have hz : d = 0 :=
      rolle_interior_aux a b f x₁ d h1 hder (Or.inr (fun x hx => (hbounds x hx).1))
    rw [hz] at hder
    exact ⟨x₁, h1, hder⟩
  -- If the maximum is interior, its derivative is zero.
  by_cases h2 : x₂ ∈ Set.Ioo a b
  · obtain ⟨d, hder⟩ := hd x₂ h2
    have hz : d = 0 :=
      rolle_interior_aux a b f x₂ d h2 hder (Or.inl (fun x hx => (hbounds x hx).2))
    rw [hz] at hder
    exact ⟨x₂, h2, hder⟩
  -- Otherwise both extremal points are endpoints, so f takes the value f a at them.
  have hend : ∀ x ∈ Set.Icc a b, x ∉ Set.Ioo a b → f x = f a := by
    intro x hx hn
    have hxab : x = a ∨ x = b := by
      obtain ⟨hxa, hxb⟩ := hx
      rcases eq_or_lt_of_le hxa with h | h
      · left
        exact h.symm
      · rcases eq_or_lt_of_le hxb with h' | h'
        · right
          exact h'
        · exact (hn (Set.mem_Ioo.mpr ⟨h, h'⟩)).elim
    rcases hxab with h | h
    · rw [h]
    · rw [h, heq]
  have hfx₁ : f x₁ = f a := hend x₁ hx₁ h1
  have hfx₂ : f x₂ = f a := hend x₂ hx₂ h2
  -- The bounds squeeze f between f a and f a, so f is constant on [a, b].
  have hconst : ∀ x ∈ Set.Icc a b, f x = f a := by
    intro x hx
    have hp := hbounds x hx
    rw [hfx₁, hfx₂] at hp
    exact le_antisymm hp.2 hp.1
  -- Use the midpoint of the interval.
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ : ℝ, ξ = (a + b) / 2 := ⟨_, rfl⟩
  have hξ : ξ ∈ Set.Ioo a b := by
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hξI : ξ ∈ Set.Icc a b :=
    Set.mem_Icc.mpr ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  -- On [a, b], f x - f ξ = 0, so every difference quotient is zero.
  have hfc : ∀ x ∈ Set.Icc a b, f x - f ξ = 0 := by
    intro x hx
    rw [hconst x hx, hconst ξ hξI]
    ring
  have hder0 : HasDer (Set.Icc a b) f ξ 0 := by
    unfold HasDer FunLim
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro x hx _ _
    show |(f x - f ξ) / (x - ξ) - 0| < ε
    rw [hfc x hx, zero_div, sub_zero, abs_zero]
    exact hε
  exact ⟨ξ, hξ, hder0⟩
end P_t4_3_2
alias t4_3_2 := P_t4_3_2.t4_3_2

/- 4.3.4: Mean value theorem -/
namespace P_t4_3_4
-- Helper: subtracting a linear term keeps continuity at a point.
lemma contAt_sub_linear (X : Set ℝ) (f : ℝ → ℝ) (x₀ s : ℝ)
    (hf : ContAt X f x₀) : ContAt X (fun x => f x - s * x) x₀ := by
  intro ε hε
  -- Continuity of f gives a radius where f moves by less than ε/2.
  obtain ⟨δf, hδf, hbound⟩ := hf (ε / 2) (by linarith)
  -- A second radius controls the linear term.
  have hpos : 0 < |s| + 1 := by positivity
  obtain ⟨δl, hδl_def⟩ : ∃ δl : ℝ, δl = ε / (2 * (|s| + 1)) := ⟨_, rfl⟩
  have hδl : 0 < δl := by
    rw [hδl_def]
    positivity
  -- The product (|s| + 1) * δl equals ε / 2.
  have key : (|s| + 1) * δl = ε / 2 := by
    rw [hδl_def]
    have hne : |s| + 1 ≠ 0 := ne_of_gt hpos
    field_simp
  refine ⟨min δf δl, lt_min hδf hδl, ?_⟩
  intro x hx hdist
  show |(f x - s * x) - (f x₀ - s * x₀)| < ε
  -- Both distances are below their radii.
  have h1 : |x - x₀| < δf := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |x - x₀| < δl := lt_of_lt_of_le hdist (min_le_right _ _)
  -- The change in f is below ε/2.
  have hA : |f x - f x₀| < ε / 2 := hbound x hx h1
  -- The change in the linear term is below ε/2.
  have hB : |s| * |x - x₀| < ε / 2 := by
    have h3 : |s| * |x - x₀| ≤ (|s| + 1) * |x - x₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h4 : (|s| + 1) * |x - x₀| < (|s| + 1) * δl :=
      mul_lt_mul_of_pos_left h2 hpos
    linarith
  have hC : |s * (x - x₀)| < ε / 2 := by
    rw [abs_mul]
    exact hB
  -- Rewrite the difference and split it into the two bounded parts.
  have hdecomp : (f x - s * x) - (f x₀ - s * x₀) = (f x - f x₀) - s * (x - x₀) := by
    ring
  rw [hdecomp]
  have hA' := abs_lt.mp hA
  have hC' := abs_lt.mp hC
  apply abs_lt.mpr
  constructor <;> linarith [hA'.1, hA'.2, hC'.1, hC'.2]

-- Helper: subtracting a linear term shifts the difference quotient limit by s.
lemma hasDer_sub_linear (I : Set ℝ) (f : ℝ → ℝ) (x₀ d s : ℝ)
    (hf : HasDer I f x₀ d) :
    HasDer I (fun x => f x - s * x) x₀ (d - s) := by
  have key : FunLim I (fun x => (f x - f x₀) / (x - x₀)) x₀ d := hf
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := key ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hne hdist
  have hlimx : |(f x - f x₀) / (x - x₀) - d| < ε := hlim x hx hne hdist
  show |((f x - s * x) - (f x₀ - s * x₀)) / (x - x₀) - (d - s)| < ε
  have hne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  -- The difference quotient of f - s * x is the quotient of f minus s.
  have hquot : ((f x - s * x) - (f x₀ - s * x₀)) / (x - x₀) =
      (f x - f x₀) / (x - x₀) - s := by
    have hrw : (f x - s * x) - (f x₀ - s * x₀) = (f x - f x₀) - s * (x - x₀) := by
      ring
    rw [hrw, sub_div, mul_div_assoc, div_self hne', mul_one]
  rw [hquot]
  have hsub : ((f x - f x₀) / (x - x₀) - s) - (d - s) = (f x - f x₀) / (x - x₀) - d := by
    ring
  rw [hsub]
  exact hlimx

-- Helper: a limit of a function along an interval around an interior point is unique.
lemma funLim_unique_interior (a b x₀ L M : ℝ)
    (hxi : x₀ ∈ Set.Ioo a b) (q : ℝ → ℝ)
    (hL : FunLim (Set.Icc a b) q x₀ L)
    (hM : FunLim (Set.Icc a b) q x₀ M) : L = M := by
  by_contra hne
  -- The two candidate limits are at positive distance.
  have hgap : 0 < |L - M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = |L - M| / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hε_def]
    linarith
  -- Get radii for both limits at the same tolerance ε.
  obtain ⟨δL, hδL, hboundL⟩ := hL ε hε
  obtain ⟨δM, hδM, hboundM⟩ := hM ε hε
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = min δL (min δM (b - x₀)) / 2 := ⟨_, rfl⟩
  have hmL : min δL (min δM (b - x₀)) ≤ δL := min_le_left _ _
  have hmM : min δL (min δM (b - x₀)) ≤ δM :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmb : min δL (min δM (b - x₀)) ≤ b - x₀ :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmpos : 0 < min δL (min δM (b - x₀)) :=
    lt_min hδL (lt_min hδM (by linarith [hxi.2]))
  -- A point r to the right of x₀ lies in the interval, is distinct from x₀,
  -- and is within both radii.
  have hr : 0 < r := by
    rw [hr_def]
    linarith
  have hrL : r < δL := by linarith
  have hrM : r < δM := by linarith
  have hrb : r < b - x₀ := by linarith
  have hdist : |(x₀ + r) - x₀| = r := by
    rw [show (x₀ + r) - x₀ = r by ring]
    exact abs_of_pos hr
  have hxI : x₀ + r ∈ Set.Icc a b := by
    constructor
    · linarith [hxi.1]
    · linarith
  have hxne : x₀ + r ≠ x₀ := by
    intro h
    linarith
  -- Both limit bounds apply at this point.
  have hqL := hboundL (x₀ + r) hxI hxne (by rw [hdist]; exact hrL)
  have hqM := hboundM (x₀ + r) hxI hxne (by rw [hdist]; exact hrM)
  -- The triangle inequality bounds |L - M| by the two distances.
  have htri : |L - M| ≤ |L - q (x₀ + r)| + |q (x₀ + r) - M| :=
    abs_sub_le L (q (x₀ + r)) M
  have h1 : |L - q (x₀ + r)| < ε := by
    rw [abs_sub_comm]
    exact hqL
  have h2 : |q (x₀ + r) - M| < ε := hqM
  -- Both distances are below ε = |L - M| / 2, which gives a contradiction.
  linarith

-- Main theorem: the mean value theorem, via Rolle applied to f x - s * x.

theorem t4_3_4 (a b : ℝ) (hab : a < b) (f f' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) f x (f' x)) : ∃ ξ ∈ Set.Ioo a b, f' ξ = (f b - f a) / (b - a) := by
  -- Let s be the constant rate of the chord between the endpoints.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (f b - f a) / (b - a) := ⟨_, rfl⟩
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  -- Multiplying back gives the chord identity s * (b - a) = f b - f a.
  have hsa : s * (b - a) = f b - f a := by
    rw [hs]
    field_simp <;> ring
  -- The auxiliary function f x - s * x is continuous on the interval.
  have hgc : ContOn (Set.Icc a b) (fun x => f x - s * x) := by
    intro x₀ hx₀
    exact contAt_sub_linear (Set.Icc a b) f x₀ s (hf x₀ hx₀)
  -- It has a derivative at each interior point.
  have hgd : ∀ x ∈ Set.Ioo a b, ∃ d, HasDer (Set.Icc a b) (fun x => f x - s * x) x (d) := by
    intro x hx
    exact ⟨f' x - s, hasDer_sub_linear (Set.Icc a b) f x (f' x) s (hd x hx)⟩
  -- The auxiliary function takes equal values at the endpoints.
  have hgeq : (fun x => f x - s * x) a = (fun x => f x - s * x) b := by
    show f a - s * a = f b - s * b
    linear_combination hsa
  -- Rolle's theorem gives an interior point with zero derivative.
  obtain ⟨ξ, hξ, hξd⟩ := t4_3_2 a b hab (fun x => f x - s * x) hgc hgd hgeq
  -- The same auxiliary function also has derivative f' ξ - s at ξ.
  have hξd' : HasDer (Set.Icc a b) (fun x => f x - s * x) ξ (f' ξ - s) :=
    hasDer_sub_linear (Set.Icc a b) f ξ (f' ξ) s (hd ξ hξ)
  -- Derivatives are unique at interior points, so the two values agree.
  have huniq : (0 : ℝ) = f' ξ - s :=
    funLim_unique_interior a b ξ 0 (f' ξ - s) hξ
      (fun x => ((f x - s * x) - (f ξ - s * ξ)) / (x - ξ)) hξd hξd'
  refine ⟨ξ, hξ, ?_⟩
  rw [← hs]
  linarith [huniq]
end P_t4_3_4
alias t4_3_4 := P_t4_3_4.t4_3_4

/- 4.3.0a: Falling at the left end -/
namespace P_t4_3_0a
theorem t4_3_0a (I : Set ℝ) (hI : IsInterval I) (g : ℝ → ℝ) (a b d : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hg : HasDer I g a d) (hd : d < 0) : ∃ x ∈ Set.Ioo a b, g x < g a := by
  -- Unfold the derivative hypothesis into the limit of the difference quotient at a.
  change FunLim I (fun x => (g x - g a) / (x - a)) a d at hg
  -- Choose the tolerance -d > 0, which forces the quotient to stay negative near a.
  have htol : 0 < -d := by linarith
  -- Get a neighbourhood radius δ from the limit definition.
  obtain ⟨δ, hδ, hδprop⟩ := hg (-d) htol
  -- Take a step t that is small enough for the neighbourhood and for the interval.
  have htpos : 0 < min (δ / 2) ((b - a) / 2) := by
    apply lt_min
    · linarith
    · linarith
  have htδ : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
  have htb : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
  -- The point x = a + t lies strictly between a and b.
  have hax : a < a + min (δ / 2) ((b - a) / 2) := by linarith
  have hxb : a + min (δ / 2) ((b - a) / 2) < b := by linarith
  -- The point x lies in the interval I, by the interval property.
  have hxI : a + min (δ / 2) ((b - a) / 2) ∈ I :=
    hI a ha b hb _ (le_of_lt hax) (le_of_lt hxb)
  -- The point x is distinct from a.
  have hxne : a + min (δ / 2) ((b - a) / 2) ≠ a := ne_of_gt hax
  -- The distance |x - a| equals the step t, which is below δ.
  have hxa : a + min (δ / 2) ((b - a) / 2) - a = min (δ / 2) ((b - a) / 2) := by ring
  have hdist : |a + min (δ / 2) ((b - a) / 2) - a| < δ := by
    rw [hxa, abs_of_pos htpos]
    linarith
  -- The limit estimate applies at this point.
  have hsmall : |(g (a + min (δ / 2) ((b - a) / 2)) - g a) / (a + min (δ / 2) ((b - a) / 2) - a) - d| < -d :=
    hδprop _ hxI hxne hdist
  -- Hence the difference quotient at this point is negative.
  have hq : (g (a + min (δ / 2) ((b - a) / 2)) - g a) / (a + min (δ / 2) ((b - a) / 2) - a) < 0 := by
    have h := (abs_lt.mp hsmall).2
    linarith
  -- The denominator x - a is positive.
  have hden : 0 < a + min (δ / 2) ((b - a) / 2) - a := by linarith
  -- So the numerator g x - g a, which is quotient times denominator, is negative.
  have hprod : ((g (a + min (δ / 2) ((b - a) / 2)) - g a) / (a + min (δ / 2) ((b - a) / 2) - a)) * (a + min (δ / 2) ((b - a) / 2) - a) < 0 :=
    mul_neg_of_neg_of_pos hq hden
  -- The quotient times its denominator equals the numerator.
  have hne : a + min (δ / 2) ((b - a) / 2) - a ≠ 0 := ne_of_gt hden
  have hmul : ((g (a + min (δ / 2) ((b - a) / 2)) - g a) / (a + min (δ / 2) ((b - a) / 2) - a)) * (a + min (δ / 2) ((b - a) / 2) - a) = g (a + min (δ / 2) ((b - a) / 2)) - g a := by
    field_simp
  -- Therefore g x - g a is negative, so g x < g a.
  have hneg : g (a + min (δ / 2) ((b - a) / 2)) - g a < 0 := by
    rw [← hmul]
    exact hprod
  have hvalue : g (a + min (δ / 2) ((b - a) / 2)) < g a := by linarith
  exact ⟨a + min (δ / 2) ((b - a) / 2), ⟨hax, hxb⟩, hvalue⟩
end P_t4_3_0a
alias t4_3_0a := P_t4_3_0a.t4_3_0a

/- 4.3.0b: Rising at the right end -/
namespace P_t4_3_0b
theorem t4_3_0b (I : Set ℝ) (hI : IsInterval I) (g : ℝ → ℝ) (a b d : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hg : HasDer I g b d) (hd : 0 < d) : ∃ x ∈ Set.Ioo a b, g x < g b := by
  unfold HasDer at hg
  rcases hg d hd with ⟨δ, hδpos, hδ⟩
  let t : ℝ := min (δ / 2) ((b - a) / 2)
  let x : ℝ := b - t
  -- The chosen step is positive and smaller than both bounds.
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htδ : t < δ := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hta : t ≤ (b - a) / 2 := by
    dsimp [t]
    exact min_le_right _ _
  -- This point lies strictly between the endpoints.
  have hxa : a < x := by
    dsimp [x]
    linarith
  have hxb : x < b := by
    dsimp [x]
    linarith
  have hxI : x ∈ I := by
    dsimp [x]
    exact hI a ha b hb (b - t) (le_of_lt hxa) (le_of_lt hxb)
  have hxne : x ≠ b := by
    dsimp [x]
    linarith
  have hdist : |x - b| < δ := by
    calc
      |x - b| = t := by simp [x, abs_of_pos htpos]
      _ < δ := htδ
  -- Near b, the difference quotient is greater than zero.
  have hclose : |(g x - g b) / (x - b) - d| < d :=
    hδ x hxI hxne hdist
  have hq : 0 < (g x - g b) / (x - b) := by
    have hlow : -d < (g x - g b) / (x - b) - d :=
      (abs_lt.mp hclose).1
    linarith
  -- The denominator is negative, so the numerator is negative.
  have hxbneg : x - b < 0 := by
    dsimp [x]
    linarith
  have hmul : ((g x - g b) / (x - b)) * (x - b) = g x - g b := by
    field_simp [sub_ne_zero.mpr hxne]
  have hprod : ((g x - g b) / (x - b)) * (x - b) < 0 :=
    mul_neg_of_pos_of_neg hq hxbneg
  have hnum : g x - g b < 0 := by
    calc
      g x - g b = ((g x - g b) / (x - b)) * (x - b) := hmul.symm
      _ < 0 := hprod
  exact ⟨x, ⟨hxa, hxb⟩, by linarith⟩
end P_t4_3_0b
alias t4_3_0b := P_t4_3_0b.t4_3_0b

/- 4.3.0c: A derivative that changes sign has a zero -/
namespace P_t4_3_0c
theorem t4_3_0c (I : Set ℝ) (hI : IsInterval I) (g g' : ℝ → ℝ) (hd : ∀ x ∈ I, HasDer I g x (g' x)) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (h₁ : g' a < 0) (h₂ : 0 < g' b) : ∃ ξ ∈ Set.Ioo a b, g' ξ = 0 := by
  -- The closed interval from a to b lies in I.
  have hIcc : Set.Icc a b ⊆ I := by
    intro x hx
    rcases hx with ⟨hax, hxb⟩
    exact hI a ha b hb x hax hxb
  -- The function is continuous on the closed interval.
  have hcont : ContOn (Set.Icc a b) g := by
    intro x hx
    have hxI : x ∈ I := hIcc hx
    have hder : HasDer I g x (g' x) := hd x hxI
    have hcontI : ContAt I g x := t4_1_2 I g x (g' x) hder
    exact (t4_1_0m I (Set.Icc a b) hIcc g x (g' x)).1 hcontI
  -- Choose a point where g attains its minimum on the interval.
  obtain ⟨ξ, hξ, η, hη, hmin⟩ := t3_5_8 a b (le_of_lt hab) g hcont
  -- The negative derivative at a rules out a as the minimum point.
  have hne_a : ξ ≠ a := by
    obtain ⟨x, hx, hlt⟩ := t4_3_0a I hI g a b (g' a) ha hb hab (hd a ha) h₁
    have hxIcc : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    intro heq
    have hle := (hmin x hxIcc).1
    rw [heq] at hle
    linarith
  -- The positive derivative at b rules out b as the minimum point.
  have hne_b : ξ ≠ b := by
    obtain ⟨x, hx, hlt⟩ := t4_3_0b I hI g a b (g' b) ha hb hab (hd b hb) h₂
    have hxIcc : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    intro heq
    have hle := (hmin x hxIcc).1
    rw [heq] at hle
    linarith
  -- The minimum point is strictly inside the interval.
  have hξa : a < ξ := by
    by_contra h
    have hle : ξ ≤ a := le_of_not_gt h
    have heq : ξ = a := le_antisymm hle hξ.1
    exact hne_a heq
  have hξb : ξ < b := by
    by_contra h
    have hle : b ≤ ξ := le_of_not_gt h
    have heq : ξ = b := le_antisymm hξ.2 hle
    exact hne_b heq
  -- A positive radius around ξ stays within [a,b].
  have hr : 0 < min (ξ - a) (b - ξ) :=
    lt_min (by linarith) (by linarith)
  -- The open neighborhood determined by this radius lies in I.
  have hrad : Set.Ioo (ξ - min (ξ - a) (b - ξ)) (ξ + min (ξ - a) (b - ξ)) ⊆ I := by
    intro x hx
    have hleft : min (ξ - a) (b - ξ) ≤ ξ - a := min_le_left _ _
    have hright : min (ξ - a) (b - ξ) ≤ b - ξ := min_le_right _ _
    apply hI a ha b hb x
    · linarith [hx.1]
    · linarith [hx.2]
  -- The minimum property makes ξ a local minimum on the neighborhood.
  have hext :
      (∀ x ∈ Set.Ioo (ξ - min (ξ - a) (b - ξ)) (ξ + min (ξ - a) (b - ξ)),
        g x ≤ g ξ) ∨
      (∀ x ∈ Set.Ioo (ξ - min (ξ - a) (b - ξ)) (ξ + min (ξ - a) (b - ξ)),
        g ξ ≤ g x) := by
    right
    intro x hx
    have hleft : min (ξ - a) (b - ξ) ≤ ξ - a := min_le_left _ _
    have hright : min (ξ - a) (b - ξ) ≤ b - ξ := min_le_right _ _
    -- The point x lies in [a, b], so the minimum property applies to it.
    have hxIcc : x ∈ Set.Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hmin x hxIcc).1
  -- A local extremum at a differentiable point has zero derivative.
  have hzero := t4_3_1 I g ξ (g' ξ) (min (ξ - a) (b - ξ)) hr hrad hext
    (hd ξ (hIcc hξ))
  exact ⟨ξ, ⟨hξa, hξb⟩, hzero⟩
end P_t4_3_0c
alias t4_3_0c := P_t4_3_0c.t4_3_0c

/- 4.3.3: Darboux's theorem -/
namespace P_t4_3_3
theorem hasDer_congr_aux (I : Set ℝ) (f g : ℝ → ℝ) (x d d' : ℝ)
    (hfg : ∀ y, f y = g y) (hdd : d = d') (h : HasDer I f x d) : HasDer I g x d' := by
  -- Unfold the definitions so the epsilon-delta condition is visible.
  simp only [HasDer, FunLim] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  refine ⟨δ, hδ, fun y hy hne hlt => ?_⟩
  -- The difference quotients of f and g, and the two limits, agree.
  have e : (g y - g x) / (y - x) - d' = (f y - f x) / (y - x) - d := by
    rw [hfg y, hfg x, hdd]
  rw [e]
  exact H y hy hne hlt

theorem t4_3_3 (I : Set ℝ) (hI : IsInterval I) (f f' : ℝ → ℝ) (hd : ∀ x ∈ I, HasDer I f x (f' x)) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (η : ℝ) (h : (f' a < η ∧ η < f' b) ∨ (f' b < η ∧ η < f' a)) : ∃ ξ ∈ Set.Ioo a b, f' ξ = η := by
  rcases h with h | h
  · -- Case f' a < η < f' b: subtract η x from f, so the derivative goes from negative to positive.
    have hdg : ∀ x ∈ I, HasDer I (fun y => f y - η * y) x (f' x - η) := by
      intro x hx
      -- Derivative of 1 * f + (-η) * x, rewritten to match f - η * x.
      have h1 := t4_1_0n I f x (f' x) 1 (-η) (hd x hx)
      exact hasDer_congr_aux I (fun y => 1 * f y + (-η) * y) (fun y => f y - η * y) x
        (1 * f' x + -η) (f' x - η) (fun y => by show 1 * f y + (-η) * y = f y - η * y; ring)
        (by ring) h1
    -- The transformed derivative is negative at a.
    have hleft : (fun y => f' y - η) a < 0 := by
      show f' a - η < 0
      linarith
    -- The transformed derivative is positive at b.
    have hright : 0 < (fun y => f' y - η) b := by
      show 0 < f' b - η
      linarith
    -- Darboux's zero-of-derivative result gives a point where the transformed derivative vanishes.
    obtain ⟨ξ, hξ, hz⟩ := t4_3_0c I hI (fun y => f y - η * y) (fun y => f' y - η) hdg a b ha hb hab hleft hright
    refine ⟨ξ, hξ, ?_⟩
    have hz' : f' ξ - η = 0 := hz
    linarith
  · -- Case f' b < η < f' a: use -f + η x, whose derivative goes from negative to positive.
    have hdg : ∀ x ∈ I, HasDer I (fun y => -f y + η * y) x (-f' x + η) := by
      intro x hx
      -- Derivative of (-1) * f + η * x, rewritten to match -f + η * x.
      have h1 := t4_1_0n I f x (f' x) (-1) η (hd x hx)
      exact hasDer_congr_aux I (fun y => -1 * f y + η * y) (fun y => -f y + η * y) x
        (-1 * f' x + η) (-f' x + η) (fun y => by show -1 * f y + η * y = -f y + η * y; ring)
        (by ring) h1
    -- The transformed derivative is negative at a.
    have hleft : (fun y => -f' y + η) a < 0 := by
      show -f' a + η < 0
      linarith
    -- The transformed derivative is positive at b.
    have hright : 0 < (fun y => -f' y + η) b := by
      show 0 < -f' b + η
      linarith
    -- Darboux's zero-of-derivative result gives a point where the transformed derivative vanishes.
    obtain ⟨ξ, hξ, hz⟩ := t4_3_0c I hI (fun y => -f y + η * y) (fun y => -f' y + η) hdg a b ha hb hab hleft hright
    refine ⟨ξ, hξ, ?_⟩
    have hz' : -f' ξ + η = 0 := hz
    linarith
end P_t4_3_3
alias t4_3_3 := P_t4_3_3.t4_3_3

/- 4.3.5a: Increasing functions and the derivative -/
namespace P_t4_3_5a
theorem t4_3_5a (a b : ℝ) (hab : a < b) (f f' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) f x (f' x)) : MonotoneOn f (Set.Icc a b) ↔ ∀ x ∈ Set.Ioo a b, 0 ≤ f' x := by
  constructor
  · intro hmono x hx
    have hax : a < x := hx.1
    have hxb : x < b := hx.2
    -- Suppose f' x < 0; then a small step to the right must decrease f, contradicting monotonicity.
    by_contra hnot
    have hdneg : f' x < 0 := not_le.mp hnot
    have heps : 0 < -f' x := by linarith
    obtain ⟨δ, hδ, hlim⟩ := hd x hx (-f' x) heps
    -- Choose a step size inside both δ and (b - x).
    have hbx : 0 < b - x := by linarith
    have hm : 0 < min δ (b - x) := lt_min hδ hbx
    have hstep : 0 < min δ (b - x) / 2 := half_pos hm
    have hstepδ : min δ (b - x) / 2 < δ := by
      have := min_le_left δ (b - x)
      linarith
    have hstepb : min δ (b - x) / 2 < b - x := by
      have := min_le_right δ (b - x)
      linarith
    -- The point y = x + step lies in (x, b) and is close to x.
    obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x + min δ (b - x) / 2 := ⟨_, rfl⟩
    have hyx : y - x = min δ (b - x) / 2 := by
      rw [hy_def]
      ring
    have hxy : x < y := by linarith
    have hylo : a ≤ y := by linarith
    have hyhi : y ≤ b := by linarith
    have hyclose : |y - x| < δ := by
      rw [hyx, abs_of_pos hstep]
      exact hstepδ
    -- Monotonicity gives f x ≤ f y, so the difference quotient is nonnegative.
    have hxmem : x ∈ Set.Icc a b := ⟨le_of_lt hax, le_of_lt hxb⟩
    have hymem : y ∈ Set.Icc a b := ⟨hylo, hyhi⟩
    have hmono' : f x ≤ f y := hmono hxmem hymem (le_of_lt hxy)
    have hquot : 0 ≤ (f y - f x) / (y - x) :=
      div_nonneg (by linarith) (by linarith)
    -- The derivative condition forces the quotient below 0 at y, a contradiction.
    have happrox : |(f y - f x) / (y - x) - f' x| < -f' x :=
      hlim y hymem hxy.ne' hyclose
    have hquotneg : (f y - f x) / (y - x) < 0 := by
      have h2 := (abs_lt.mp happrox).2
      linarith
    linarith
  · intro hnonneg x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | heq
    · -- Restrict continuity of f to the smaller interval [x, y].
      have hcontxy : ContOn (Set.Icc x y) f := by
        intro z hz
        have hzab : z ∈ Set.Icc a b := ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
        intro ε hε
        obtain ⟨δ, hδ, hlim⟩ := hf z hzab ε hε
        exact ⟨δ, hδ, fun w hw hwd => hlim w ⟨le_trans hx.1 hw.1, le_trans hw.2 hy.2⟩ hwd⟩
      -- Restrict the derivative hypothesis to the smaller interval [x, y].
      have hderxy : ∀ z ∈ Set.Ioo x y, HasDer (Set.Icc x y) f z (f' z) := by
        intro z hz
        have hzab : z ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
        have hdz := hd z hzab
        intro ε hε
        obtain ⟨δ, hδ, hlim⟩ := hdz ε hε
        refine ⟨δ, hδ, ?_⟩
        intro w hw hwne hwdist
        exact hlim w ⟨le_trans hx.1 hw.1, le_trans hw.2 hy.2⟩ hwne hwdist
      -- Mean value theorem: some ξ in (x, y) has f' ξ equal to the secant slope.
      obtain ⟨ξ, hξ, hmvt⟩ := t4_3_4 x y hlt f f' hcontxy hderxy
      have hξab : ξ ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hξ.1, lt_of_lt_of_le hξ.2 hy.2⟩
      have hξnonneg : 0 ≤ f' ξ := hnonneg ξ hξab
      have hden : 0 < y - x := by linarith
      have hne : y - x ≠ 0 := hden.ne'
      -- So the secant slope is nonnegative.
      have hquotnonneg : 0 ≤ (f y - f x) / (y - x) := by
        rw [← hmvt]
        exact hξnonneg
      -- Multiplying back by y - x gives f y - f x ≥ 0.
      have hmul : ((f y - f x) / (y - x)) * (y - x) = f y - f x := by
        field_simp [hne]
      have hprod : 0 ≤ ((f y - f x) / (y - x)) * (y - x) :=
        mul_nonneg hquotnonneg hden.le
      linarith
    · -- Trivial case x = y.
      exact le_of_eq (congrArg f heq)
end P_t4_3_5a
alias t4_3_5a := P_t4_3_5a.t4_3_5a

/- 4.3.5b: Decreasing functions and the derivative -/
namespace P_t4_3_5b
lemma contOn_neg (X : Set ℝ) (f : ℝ → ℝ) (hf : ContOn X f) :
    ContOn X (fun x => -f x) := by
  unfold ContOn ContAt at *
  intro x hx ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf x hx ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  -- Negating both values only flips the sign of their difference, so the absolute difference is unchanged.
  have h2 : |f y - f x| < ε := hbound y hy hdist
  have heq : |(-f y) - (-f x)| = |f y - f x| := by
    rw [show (-f y) - (-f x) = -(f y - f x) by ring, abs_neg]
  show |(-f y) - (-f x)| < ε
  rw [heq]
  exact h2

lemma hasDer_neg (I : Set ℝ) (f : ℝ → ℝ) (x d : ℝ)
    (h : HasDer I f x d) : HasDer I (fun y => -f y) x (-d) := by
  unfold HasDer FunLim at *
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyne hdist
  -- The difference quotient of the negated function is the negative of the original quotient minus d.
  have h2 : |((f y - f x) / (y - x)) - d| < ε := hbound y hy hyne hdist
  have heq : (((-f y) - (-f x)) / (y - x)) - (-d) = -(((f y - f x) / (y - x)) - d) := by
    ring
  show |(((-f y) - (-f x)) / (y - x)) - (-d)| < ε
  rw [heq, abs_neg]
  exact h2

theorem t4_3_5b (a b : ℝ) (hab : a < b) (f f' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) f x (f' x)) : AntitoneOn f (Set.Icc a b) ↔ ∀ x ∈ Set.Ioo a b, f' x ≤ 0 := by
  constructor
  · intro hanti
    -- Negating the function turns antitonicity into monotonicity.
    have hmono : MonotoneOn (fun x => -f x) (Set.Icc a b) := by
      intro x hx y hy hxy
      exact neg_le_neg (hanti hx hy hxy)
    -- The negated function is continuous on the interval.
    have hcontneg : ContOn (Set.Icc a b) (fun x => -f x) :=
      contOn_neg (Set.Icc a b) f hf
    -- Its derivative is the negation of the original derivative.
    have hderneg :
        ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) (fun y => -f y) x (-f' x) := by
      intro x hx
      exact hasDer_neg (Set.Icc a b) f x (f' x) (hd x hx)
    -- The derivative criterion gives a nonnegative negated derivative.
    have hcriterion :
        MonotoneOn (fun x => -f x) (Set.Icc a b) ↔
          ∀ x ∈ Set.Ioo a b, 0 ≤ -f' x :=
      t4_3_5a a b hab (fun x => -f x) (fun x => -f' x) hcontneg hderneg
    have hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ -f' x := hcriterion.mp hmono
    intro x hx
    have hpoint := hnonneg x hx
    linarith
  · intro hder
    -- The original derivative bound gives a nonnegative negated derivative.
    have hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ -f' x := by
      intro x hx
      have hpoint := hder x hx
      linarith
    -- The derivative criterion makes the negated function monotone.
    have hcontneg : ContOn (Set.Icc a b) (fun x => -f x) :=
      contOn_neg (Set.Icc a b) f hf
    have hderneg :
        ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) (fun y => -f y) x (-f' x) := by
      intro x hx
      exact hasDer_neg (Set.Icc a b) f x (f' x) (hd x hx)
    have hcriterion :
        MonotoneOn (fun x => -f x) (Set.Icc a b) ↔
          ∀ x ∈ Set.Ioo a b, 0 ≤ -f' x :=
      t4_3_5a a b hab (fun x => -f x) (fun x => -f' x) hcontneg hderneg
    have hmono : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
      hcriterion.mpr hnonneg
    -- Monotonicity of the negated function gives antitonicity of the original.
    intro x hx y hy hxy
    have hpoint : -f x ≤ -f y := hmono hx hy hxy
    linarith
end P_t4_3_5b
alias t4_3_5b := P_t4_3_5b.t4_3_5b

/- 4.3.6: Functions with zero derivative are constant -/
namespace P_t4_3_6
lemma contAt_of_subset {X Y : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ} (hXY : Y ⊆ X)
    (h : ContAt X f x₀) : ContAt Y f x₀ := by
  intro ε hε
  obtain ⟨δ, hδ, hk⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hd => hk x (hXY hx) hd⟩

theorem t4_3_6 (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (hd : ∀ x ∈ interior I, ∃ d, HasDer I f x d) : (∃ c, ∀ x ∈ I, f x = c) ↔ ∀ x ∈ interior I, HasDer I f x 0 := by
  constructor
  · -- If f is constant, its difference quotients are all zero, so the derivative is 0.
    rintro ⟨c, hc⟩ x hx
    have hxI : x ∈ I := interior_subset hx
    change FunLim I (fun y => (f y - f x) / (y - x)) x 0
    intro ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro y hy hyne hdist
    show |(f y - f x) / (y - x) - 0| < ε
    rw [hc y hy, hc x hxI]
    simp [hε]
  · -- If the derivative is 0 on the interior, f is constant on I.
    intro hzero
    -- Step 1: on any closed subinterval [a, b] of I, f takes equal values at a and b.
    have hordered : ∀ a ∈ I, ∀ b ∈ I, a < b → f a = f b := by
      intro a ha b hb hab
      -- The closed interval [a, b] lies inside I.
      have hsub : Set.Icc a b ⊆ I := by
        intro z hz
        exact hI a ha b hb z hz.1 hz.2
      -- f is continuous on [a, b], since it is continuous on I.
      have hcont : ContOn (Set.Icc a b) f := by
        intro z hz
        exact contAt_of_subset hsub (hf z (hsub hz))
      -- f has derivative 0 at every interior point of [a, b].
      obtain ⟨ξ, hξ, hmean⟩ :=
        t4_3_4 a b hab f (fun _ => 0) hcont (by
          intro z hz
          -- Points of the open interval (a, b) are interior points of I.
          have hzI : z ∈ interior I := by
            apply (mem_interior_iff_mem_nhds).2
            exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (by
              intro w hw
              exact hI a ha b hb w (le_of_lt hw.1) (le_of_lt hw.2))
          -- The derivative on I gives the derivative on [a, b].
          have hdz : HasDer I f z 0 := hzero z hzI
          have hdz' : HasDer (Set.Icc a b) f z 0 := by
            change FunLim I (fun y => (f y - f z) / (y - z)) z 0 at hdz
            change FunLim (Set.Icc a b) (fun y => (f y - f z) / (y - z)) z 0
            intro ε hε
            obtain ⟨δ, hδ, hlim⟩ := hdz ε hε
            refine ⟨δ, hδ, ?_⟩
            intro y hy hyne hdist
            exact hlim y (hsub hy) hyne hdist
          exact hdz')
      -- The mean value theorem gives 0 = (f b - f a) / (b - a).
      have hmean' : (0 : ℝ) = (f b - f a) / (b - a) := hmean
      -- Since b - a ≠ 0, the numerator f b - f a must vanish.
      have hden : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      have hq : (f b - f a) / (b - a) = 0 := hmean'.symm
      have hdiff : f b - f a = 0 := by
        rcases div_eq_zero_iff.mp hq with h | h
        · exact h
        · exact absurd h hden
      linarith
    -- Step 2: f takes the same value at any two points of I, by ordering the points.
    have hpair : ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · by_cases heq : x = y
        · subst y
          rfl
        · exact hordered x hx y hy (lt_of_le_of_ne hxy heq)
      · by_cases heq : y = x
        · subst y
          rfl
        · exact (hordered y hy x hx (lt_of_le_of_ne hyx heq)).symm
    -- Step 3: take the constant to be the value at a point of I, if I is nonempty.
    by_cases hne : ∃ x, x ∈ I
    · obtain ⟨a, ha⟩ := hne
      refine ⟨f a, ?_⟩
      intro x hx
      exact hpair x hx a ha
    · refine ⟨0, ?_⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim
end P_t4_3_6
alias t4_3_6 := P_t4_3_6.t4_3_6

/- 4.3.7: Bounded derivative and Lipschitz condition -/
namespace P_t4_3_7
theorem t4_3_7 (a b K : ℝ) (hab : a < b) (hK : 0 ≤ K) (f f' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) f x (f' x)) : (∀ x ∈ Set.Ioo a b, |f' x| ≤ K) ↔ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| := by
  constructor
  · intro hbound
    -- Step 1: for u < v in [a, b], the increment is bounded by K * (v - u).
    have hordered : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
        u < v → |f v - f u| ≤ K * (v - u) := by
      intro u v hu hv huv
      have hua : a ≤ u := hu.1
      have hub : u ≤ b := hu.2
      have hva : a ≤ v := hv.1
      have hvb : v ≤ b := hv.2
      -- f is continuous on the smaller interval [u, v].
      have hcont : ContOn (Set.Icc u v) f := by
        intro z hz
        have hza : z ∈ Set.Icc a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hc := hf z hza
        unfold ContAt at hc ⊢
        intro ε hε
        obtain ⟨δ, hδ, hnear⟩ := hc ε hε
        exact ⟨δ, hδ, fun w hw hdist =>
          hnear w ⟨by linarith [hw.1], by linarith [hw.2]⟩ hdist⟩
      -- f has derivative f' at each interior point of [u, v].
      have hder : ∀ z ∈ Set.Ioo u v, HasDer (Set.Icc u v) f z (f' z) := by
        intro z hz
        have hdz := hd z ⟨by linarith [hz.1], by linarith [hz.2]⟩
        unfold HasDer FunLim at hdz ⊢
        intro ε hε
        obtain ⟨δ, hδ, hnear⟩ := hdz ε hε
        exact ⟨δ, hδ, fun w hw hne hdist =>
          hnear w ⟨by linarith [hw.1], by linarith [hw.2]⟩ hne hdist⟩
      -- Mean value theorem: some interior point ξ has f' ξ = (f v - f u) / (v - u).
      obtain ⟨ξ, hξ, hmean⟩ := t4_3_4 u v huv f f' hcont hder
      have hξI : ξ ∈ Set.Ioo a b := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hpos : 0 < v - u := sub_pos.mpr huv
      have hne : v - u ≠ 0 := hpos.ne'
      -- Rewrite the increment as f' ξ times (v - u).
      have key : f v - f u = f' ξ * (v - u) := by
        rw [hmean]
        field_simp
      -- Take absolute values and use the derivative bound at ξ.
      have habs : |f v - f u| = |f' ξ| * (v - u) := by
        rw [key, abs_mul, abs_of_pos hpos]
      rw [habs]
      exact mul_le_mul_of_nonneg_right (hbound ξ hξI) hpos.le
    -- Step 2: compare any two points, splitting on their order.
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · have h2 : |x - y| = y - x := by
        rw [abs_sub_comm]
        exact abs_of_pos (sub_pos.mpr h)
      rw [h2, abs_sub_comm]
      exact hordered x y hx hy h
    · rw [h]
      simp
    · have h2 : |x - y| = x - y := abs_of_pos (sub_pos.mpr h)
      rw [h2]
      exact hordered y x hy hx h
  · intro hpair x hx
    -- Step 3: suppose |f' x| > K and derive a contradiction using a nearby difference quotient.
    have hxI : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hx1 : a < x := hx.1
    have hx2 : x < b := hx.2
    by_contra hnot
    have hgap : 0 < |f' x| - K := by
      have := not_le.mp hnot
      linarith
    -- The derivative definition gives a δ for the gap ε = |f' x| - K.
    have hlim := hd x hx
    unfold HasDer FunLim at hlim
    obtain ⟨δ, hδ, hclose⟩ := hlim (|f' x| - K) hgap
    -- Choose a small step t to the right of x, staying inside [a, b] and within δ.
    obtain ⟨t, htpos, htδ, htb⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧ t < b - x :=
      ⟨min (δ / 2) ((b - x) / 2), lt_min (by linarith) (by linarith),
       by linarith [min_le_left (δ / 2) ((b - x) / 2)],
       by linarith [min_le_right (δ / 2) ((b - x) / 2)]⟩
    have hz : x + t ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have habs : |x + t - x| = t := by
      rw [show x + t - x = t by ring]
      exact abs_of_pos htpos
    -- The Lipschitz hypothesis bounds the increment by K * t.
    have hpz := hpair (x + t) hz x hxI
    rw [habs] at hpz
    have hne : x + t ≠ x := by
      intro h
      linarith
    have hdist : |x + t - x| < δ := by
      rw [habs]
      exact htδ
    -- The difference quotient at x + t is within the gap of f' x.
    have hc : |(f (x + t) - f x) / ((x + t) - x) - f' x| < |f' x| - K :=
      hclose (x + t) hz hne hdist
    rw [show x + t - x = t by ring] at hc
    -- The difference quotient itself is bounded by K.
    have hqK : |(f (x + t) - f x) / t| ≤ K := by
      rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
      exact hpz
    obtain ⟨h1, h2⟩ := abs_le.mp hqK
    obtain ⟨h3, h4⟩ := abs_lt.mp hc
    -- Combining the two bounds contradicts |f' x| > K, in either sign case.
    rcases abs_cases (f' x) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> linarith
end P_t4_3_7
alias t4_3_7 := P_t4_3_7.t4_3_7

/- 4.3.4i: Mean value theorem between any two points of an interval -/
namespace P_t4_3_4i
theorem t4_3_4i (I : Set ℝ) (hI : IsInterval I) (f f' : ℝ → ℝ) (hd : ∀ x ∈ I, HasDer I f x (f' x)) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) : ∃ ξ ∈ Set.Ioo (min x y) (max x y), f x - f y = f' ξ * (x - y) := by
  rcases lt_or_ge x y with h | h
  · -- The interval from x to y is contained in I.
    have hsub : Set.Icc x y ⊆ I := by
      intro z hz
      exact hI x hx y hy z hz.1 hz.2
    -- The function is continuous on the closed interval [x, y].
    have hf : ContOn (Set.Icc x y) f := by
      intro z hz
      have hcont : ContAt I f z := t4_1_2 I f z (f' z) (hd z (hsub hz))
      exact (t4_1_0m I (Set.Icc x y) hsub f z (f' z)).1 hcont
    -- The derivative hypotheses restrict to the open interval (x, y).
    have hder : ∀ z ∈ Set.Ioo x y, HasDer (Set.Icc x y) f z (f' z) := by
      intro z hz
      have hzi : z ∈ I := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      exact (t4_1_0m I (Set.Icc x y) hsub f z (f' z)).2 (hd z hzi)
    -- Apply the mean value theorem on [x, y].
    obtain ⟨ξ, hξ, hval⟩ := t4_3_4 x y h f f' hf hder
    -- The endpoints are ordered as x and y, so ξ lies in the required open interval.
    have hξ' : ξ ∈ Set.Ioo (min x y) (max x y) := by
      simpa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using hξ
    -- Nonzero denominator y - x.
    have hden : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    refine ⟨ξ, hξ', ?_⟩
    -- Substitute the mean value identity and clear the denominator.
    rw [hval, div_mul_eq_mul_div, eq_div_iff hden]
    try ring
  · -- Since x ≠ y and x ≥ y, we have y < x.
    have h' : y < x := lt_of_le_of_ne h (Ne.symm hxy)
    -- The interval from y to x is contained in I.
    have hsub : Set.Icc y x ⊆ I := by
      intro z hz
      exact hI y hy x hx z hz.1 hz.2
    -- The function is continuous on the closed interval [y, x].
    have hf : ContOn (Set.Icc y x) f := by
      intro z hz
      have hcont : ContAt I f z := t4_1_2 I f z (f' z) (hd z (hsub hz))
      exact (t4_1_0m I (Set.Icc y x) hsub f z (f' z)).1 hcont
    -- The derivative hypotheses restrict to the open interval (y, x).
    have hder : ∀ z ∈ Set.Ioo y x, HasDer (Set.Icc y x) f z (f' z) := by
      intro z hz
      have hzi : z ∈ I := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      exact (t4_1_0m I (Set.Icc y x) hsub f z (f' z)).2 (hd z hzi)
    -- Apply the mean value theorem on [y, x].
    obtain ⟨ξ, hξ, hval⟩ := t4_3_4 y x h' f f' hf hder
    -- The endpoints are ordered as y and x, so ξ lies in the required open interval.
    have hξ' : ξ ∈ Set.Ioo (min x y) (max x y) := by
      simpa [min_eq_right (le_of_lt h'), max_eq_left (le_of_lt h')] using hξ
    -- Nonzero denominator x - y.
    have hden : x - y ≠ 0 := sub_ne_zero.mpr hxy
    refine ⟨ξ, hξ', ?_⟩
    -- Substitute the mean value identity and clear the denominator.
    rw [hval, div_mul_eq_mul_div, eq_div_iff hden]
    try ring
end P_t4_3_4i
alias t4_3_4i := P_t4_3_4i.t4_3_4i

/- 4.4.1: Cauchy's mean value theorem -/
namespace P_t4_4_1
lemma contAt_add_aux (X : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ)
    (hf : ContAt X f x₀) (hg : ContAt X g x₀) :
    ContAt X (fun x => f x + g x) x₀ := by
  intro ε hε
  obtain ⟨δf, hδf, hboundf⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δg, hδg, hboundg⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro x hx hdist
  have hf' := hboundf x hx (lt_of_lt_of_le hdist (min_le_left _ _))
  have hg' := hboundg x hx (lt_of_lt_of_le hdist (min_le_right _ _))
  have htri (u v : ℝ) : |u + v| ≤ |u| + |v| := by
    apply abs_le.mpr
    constructor
    · have hu : -u ≤ |u| := by simpa [abs_neg] using (le_abs_self (-u))
      have hv : -v ≤ |v| := by simpa [abs_neg] using (le_abs_self (-v))
      linarith
    · linarith [le_abs_self u, le_abs_self v]
  have hsum :
      (f x + g x) - (f x₀ + g x₀) =
        (f x - f x₀) + (g x - g x₀) := by ring
  rw [hsum]
  calc
    |(f x - f x₀) + (g x - g x₀)| ≤
        |f x - f x₀| + |g x - g x₀| :=
      htri _ _
    _ < ε := by linarith

lemma contAt_const_mul_aux (X : Set ℝ) (f : ℝ → ℝ) (x₀ c : ℝ)
    (hf : ContAt X f x₀) : ContAt X (fun x => c * f x) x₀ := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx hdist
    simp [hc, hε]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hbound⟩ := hf (ε / |c|) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    have hb := hbound x hx hdist
    have heq : c * f x - c * f x₀ = c * (f x - f x₀) := by ring
    rw [heq, abs_mul]
    calc
      |c| * |f x - f x₀| < |c| * (ε / |c|) :=
        mul_lt_mul_of_pos_left hb hcpos
      _ = ε := by field_simp

lemma contOn_add_aux (X : Set ℝ) (f g : ℝ → ℝ)
    (hf : ContOn X f) (hg : ContOn X g) :
    ContOn X (fun x => f x + g x) := by
  intro x₀ hx₀
  exact contAt_add_aux X f g x₀ (hf x₀ hx₀) (hg x₀ hx₀)

lemma contOn_const_mul_aux (X : Set ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hf : ContOn X f) : ContOn X (fun x => c * f x) := by
  intro x₀ hx₀
  exact contAt_const_mul_aux X f x₀ c (hf x₀ hx₀)

lemma hasDer_const_mul_aux (I : Set ℝ) (f : ℝ → ℝ) (x₀ d c : ℝ)
    (hf : HasDer I f x₀ d) :
    HasDer I (fun x => c * f x) x₀ (c * d) := by
  unfold HasDer FunLim at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx hne hdist
    simp [hc, hε]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hbound⟩ := hf (ε / |c|) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hdist
    have hb := hbound x hx hne hdist
    have heq :
        (c * f x - c * f x₀) / (x - x₀) =
          c * ((f x - f x₀) / (x - x₀)) := by
      rw [← mul_sub, mul_div_assoc]
    change
      |(c * f x - c * f x₀) / (x - x₀) - c * d| < ε
    rw [heq]
    have hmul :
        |c| * |(f x - f x₀) / (x - x₀) - d| < ε := by
      calc
        |c| * |(f x - f x₀) / (x - x₀) - d| <
            |c| * (ε / |c|) :=
          mul_lt_mul_of_pos_left hb hcpos
        _ = ε := by field_simp
    calc
      |c * ((f x - f x₀) / (x - x₀)) - c * d| =
          |c| * |(f x - f x₀) / (x - x₀) - d| := by
            rw [← mul_sub, abs_mul]
      _ < ε := hmul

theorem t4_4_1 (a b : ℝ) (hab : a < b) (f g f' g' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hg : ContOn (Set.Icc a b) g) (hdf : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) f x (f' x)) (hdg : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) g x (g' x)) (h0 : ∀ x ∈ Set.Ioo a b, g' x ≠ 0) : g b ≠ g a ∧ ∃ ξ ∈ Set.Ioo a b, f' ξ / g' ξ = (f b - f a) / (g b - g a) := by
  -- A mean value point for g is where g' is nonzero, so g b - g a ≠ 0.
  obtain ⟨η, hη, hηeq⟩ := t4_3_4 a b hab g g' hg hdg
  have hηne : g' η ≠ 0 := h0 η hη
  have hBne : g b - g a ≠ 0 := by
    intro h
    apply hηne
    rw [hηeq, h, zero_div]
  -- Names for the two differences.
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = f b - f a := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = g b - g a := ⟨_, rfl⟩
  have hBne' : B ≠ 0 := by
    rw [hBdef]
    exact hBne
  -- Auxiliary function F = B * f + (-A) * g.
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = B * f x + (-A) * g x :=
    ⟨fun x => B * f x + (-A) * g x, fun x => rfl⟩
  have hFeq : F = fun x => B * f x + (-A) * g x := funext hF
  -- F is continuous on the closed interval.
  have hFc : ContOn (Set.Icc a b) F := by
    rw [hFeq]
    exact contOn_add_aux (Set.Icc a b) (fun x => B * f x) (fun x => (-A) * g x)
      (contOn_const_mul_aux (Set.Icc a b) f B hf)
      (contOn_const_mul_aux (Set.Icc a b) g (-A) hg)
  -- Its derivative on the open interval is B * f' - A * g'.
  have hFd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) F x (B * f' x + (-A) * g' x) := by
    intro x hx
    rw [hFeq]
    exact t4_1_4a (Set.Icc a b) (fun x => B * f x) (fun x => (-A) * g x) x
      (B * f' x) ((-A) * g' x)
      (hasDer_const_mul_aux (Set.Icc a b) f x (f' x) B (hdf x hx))
      (hasDer_const_mul_aux (Set.Icc a b) g x (g' x) (-A) (hdg x hx))
  -- F takes the same value at a and at b.
  have hFend : F a = F b := by
    rw [hF a, hF b, hAdef, hBdef]
    ring
  -- The mean value theorem for F gives a point ξ where B * f' ξ - A * g' ξ = 0.
  obtain ⟨ξ, hξ, hξeq⟩ := t4_3_4 a b hab F (fun x => B * f' x + (-A) * g' x) hFc hFd
  have hz : B * f' ξ + (-A) * g' ξ = 0 := by
    have h1 : B * f' ξ + (-A) * g' ξ = (F b - F a) / (b - a) := hξeq
    rw [h1, hFend, sub_self, zero_div]
  have hgξ : g' ξ ≠ 0 := h0 ξ hξ
  -- Cross-multiplying gives the Cauchy quotient identity.
  refine ⟨sub_ne_zero.mp hBne, ξ, hξ, ?_⟩
  rw [← hAdef, ← hBdef, div_eq_div_iff hgξ hBne']
  linear_combination hz
end P_t4_4_1
alias t4_4_1 := P_t4_4_1.t4_4_1

/- 4.5.1: Derivative of the inverse function -/
namespace P_t4_5_1
lemma reciprocal_near (d q ε : ℝ) (hd : d ≠ 0) (hε : 0 < ε)
    (hq : |q - d| < min (|d| / 2) (ε * |d| ^ 2 / 2)) :
    |1 / q - 1 / d| < ε := by
  -- The absolute value of d is positive.
  have hdabs : 0 < |d| := abs_pos.mpr hd
  -- The difference |d - q| equals |q - d|.
  have hqd : |d - q| = |q - d| := by
    rw [show d - q = -(q - d) by ring, abs_neg]
  -- The difference from d is smaller than half of |d|.
  have hsmall : |q - d| < |d| / 2 :=
    lt_of_lt_of_le hq (min_le_left _ _)
  -- The triangle inequality |d| ≤ |q| + |d - q|, checked by cases on signs.
  have htri : |d| ≤ |q| + |d - q| := by
    rcases abs_cases d with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases q with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (d - q) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    linarith
  -- q stays more than half of |d| away from zero.
  have hqabs : |d| / 2 < |q| := by
    rw [hqd] at htri
    linarith
  -- In particular, q is nonzero.
  have hqne : q ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hqabs
    linarith
  -- The product in the reciprocal denominator is nonzero.
  have hdenpos : 0 < |q * d| :=
    abs_pos.mpr (mul_ne_zero hqne hd)
  -- Scale the bound on |q| by |d|.
  have hprod : (|d| / 2) * |d| < |q| * |d| :=
    mul_lt_mul_of_pos_right hqabs hdabs
  -- The absolute value of the product is bounded below.
  have hdenlower : |d| ^ 2 / 2 < |q * d| := by
    rw [abs_mul]
    nlinarith
  -- The numerator is small compared with epsilon times the denominator.
  have hqeps : |q - d| < ε * |d| ^ 2 / 2 :=
    lt_of_lt_of_le hq (min_le_right _ _)
  have hmul : ε * (|d| ^ 2 / 2) < ε * |q * d| :=
    mul_lt_mul_of_pos_left hdenlower hε
  have hnum : |d - q| < ε * |q * d| := by
    rw [hqd]
    calc
      |q - d| < ε * |d| ^ 2 / 2 := hqeps
      _ = ε * (|d| ^ 2 / 2) := by ring
      _ < ε * |q * d| := hmul
  -- Rewrite the reciprocal difference as a single quotient.
  have heq : 1 / q - 1 / d = (d - q) / (q * d) := by
    field_simp [hqne, hd]
    <;> ring
  -- Conclude using the quotient bound.
  rw [heq, abs_div]
  exact (div_lt_iff₀ hdenpos).2 hnum

theorem t4_5_1 (I : Set ℝ) (hI : IsInterval I) (f g : ℝ → ℝ) (hf : ContOn I f) (hm : StrictMonoOn f I ∨ StrictAntiOn f I) (hg : ∀ x ∈ I, g (f x) = x) (x₀ d : ℝ) (hx₀ : x₀ ∈ I) (hd : HasDer I f x₀ d) (hd0 : d ≠ 0) : HasDer (f '' I) g (f x₀) (1 / d) := by
  -- The inverse is continuous on the image of the interval.
  have hcont := (t3_7_4 I hI f g hf hg).1
  -- The point f x₀ belongs to that image.
  have hmem : f x₀ ∈ f '' I := ⟨x₀, hx₀, rfl⟩
  -- The inverse is continuous at f x₀.
  have hcont₀ : ContAt (f '' I) g (f x₀) := hcont (f x₀) hmem
  -- Unfold the derivative limit to prove it directly.
  change FunLim (f '' I) (fun y => (g y - g (f x₀)) / (y - f x₀))
    (f x₀) (1 / d)
  intro ε hε
  -- |d| is positive.
  have hdabs : 0 < |d| := abs_pos.mpr hd0
  -- Choose a tolerance for the difference quotient of f.
  have hη : 0 < min (|d| / 2) (ε * |d| ^ 2 / 2) :=
    lt_min (by linarith) (by
      have := mul_pos hε (pow_pos hdabs 2)
      linarith)
  -- The derivative definition supplies a neighborhood for that tolerance.
  obtain ⟨δ₁, hδ₁, hder⟩ := hd (min (|d| / 2) (ε * |d| ^ 2 / 2)) hη
  -- Continuity of g gives a neighborhood ρ of f x₀ mapping into the δ₁-ball.
  obtain ⟨ρ, hρ, hnear⟩ := hcont₀ δ₁ hδ₁
  -- Use ρ as the required neighborhood radius.
  refine ⟨ρ, hρ, ?_⟩
  -- Consider any image point distinct from f x₀ and close to it.
  intro y hy hyne hyclose
  rcases hy with ⟨x, hx, rfl⟩
  -- Unfold the function applied to f x.
  show |(g (f x) - g (f x₀)) / (f x - f x₀) - 1 / d| < ε
  -- x is different from x₀, since the image points differ.
  have hxne : x ≠ x₀ := fun h => hyne (by rw [h])
  -- Continuity of g makes x close to x₀.
  have hclose : |x - x₀| < δ₁ := by
    have h := hnear (f x) ⟨x, hx, rfl⟩ hyclose
    rw [hg x hx, hg x₀ hx₀] at h
    exact h
  -- The derivative quotient of f is within η of d.
  have hq : |(f x - f x₀) / (x - x₀) - d| < min (|d| / 2) (ε * |d| ^ 2 / 2) :=
    hder x hx hxne hclose
  -- The differences in the quotient are nonzero.
  have hfxne : f x - f x₀ ≠ 0 := sub_ne_zero.mpr hyne
  have hxn : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne
  -- The inverse difference quotient is the reciprocal of f's quotient.
  have hratio :
      (g (f x) - g (f x₀)) / (f x - f x₀) =
        1 / ((f x - f x₀) / (x - x₀)) := by
    rw [hg x hx, hg x₀ hx₀]
    field_simp [hxn, hfxne]
    <;> ring
  -- Apply the reciprocal estimate to finish the bound.
  rw [hratio]
  exact reciprocal_near d ((f x - f x₀) / (x - x₀)) ε hd0 hε hq
end P_t4_5_1
alias t4_5_1 := P_t4_5_1.t4_5_1

/- 4.6.0a: An end of an open interval is not inside it -/
namespace P_t4_6_0a
theorem t4_6_0a (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (x : ℝ) (hx : x ∈ I) : Pt.fin x ≠ p := by
  rcases hp with ⟨a, b, hab, hI, hp⟩ | ⟨b, hI, hp⟩ | ⟨a, hI, hp⟩
  · rw [hI] at hx
    change a < x ∧ x < b at hx
    rcases hx with ⟨hax, hxb⟩
    rcases hp with hpa | hpb
    · rw [hpa]
      intro h
      cases h
      linarith
    · rw [hpb]
      intro h
      cases h
      linarith
  · rw [hI] at hx
    rw [hp]
    intro h
    cases h
  · rw [hI] at hx
    rw [hp]
    intro h
    cases h
end P_t4_6_0a
alias t4_6_0a := P_t4_6_0a.t4_6_0a

/- 4.6.0b: Points between two points near an end are near that end -/
namespace P_t4_6_0b
theorem t4_6_0b (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (δ : ℝ) (hδ : 0 < δ) (x y z : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxp : x ∈ Near p δ) (hyp : y ∈ Near p δ) (h₁ : x ≤ z) (h₂ : z ≤ y) : z ∈ I ∧ z ∈ Near p δ := by
  rcases hp with ⟨a, b, hab, hI, hp⟩ | ⟨b, hI, hp⟩ | ⟨a, hI, hp⟩
  · rcases hp with rfl | rfl
    · simp only [Near, Set.mem_setOf_eq] at hxp hyp ⊢
      -- The point between x and y stays inside the interval.
      have hzI : z ∈ I := by
        rw [hI] at hx hy
        change a < x ∧ x < b at hx
        change a < y ∧ y < b at hy
        rw [hI]
        change a < z ∧ z < b
        exact ⟨by linarith [hx.1, h₁], by linarith [hy.2, h₂]⟩
      -- Unpack the two distance bounds at the endpoint a.
      have h1 := abs_lt.mp hxp
      have h2 := abs_lt.mp hyp
      -- Since x ≤ z ≤ y, z is within δ of a.
      have hzNear : |z - a| < δ :=
        abs_lt.mpr ⟨by linarith [h1.1], by linarith [h2.2]⟩
      exact ⟨hzI, hzNear⟩
    · simp only [Near, Set.mem_setOf_eq] at hxp hyp ⊢
      -- The point between x and y stays inside the interval.
      have hzI : z ∈ I := by
        rw [hI] at hx hy
        change a < x ∧ x < b at hx
        change a < y ∧ y < b at hy
        rw [hI]
        change a < z ∧ z < b
        exact ⟨by linarith [hx.1, h₁], by linarith [hy.2, h₂]⟩
      -- Unpack the two distance bounds at the endpoint b.
      have h1 := abs_lt.mp hxp
      have h2 := abs_lt.mp hyp
      -- Since x ≤ z ≤ y, z is within δ of b.
      have hzNear : |z - b| < δ :=
        abs_lt.mpr ⟨by linarith [h1.1], by linarith [h2.2]⟩
      exact ⟨hzI, hzNear⟩
  · subst p
    simp only [Near, Set.mem_setOf_eq] at hxp hyp ⊢
    -- The point between x and y remains below the ray's endpoint.
    have hzI : z ∈ I := by
      rw [hI] at hy
      change y < b at hy
      rw [hI]
      change z < b
      linarith
    -- Since y is near the endpoint, so is z.
    have hzNear : z < -(1 / δ) := by
      linarith
    exact ⟨hzI, hzNear⟩
  · subst p
    simp only [Near, Set.mem_setOf_eq] at hxp hyp ⊢
    -- The point between x and y remains above the ray's endpoint.
    have hzI : z ∈ I := by
      rw [hI] at hx
      change a < x at hx
      rw [hI]
      change a < z
      linarith
    -- Since x is near the endpoint, so is z.
    have hzNear : 1 / δ < z := by
      linarith
    exact ⟨hzI, hzNear⟩
end P_t4_6_0b
alias t4_6_0b := P_t4_6_0b.t4_6_0b

/- 4.6.0c: There are other points near an end -/
namespace P_t4_6_0c
lemma t4_6_0c_choose (I : Set ℝ) (p : Pt) (δ x y₁ y₂ : ℝ)
    (hy₁ : y₁ ∈ I) (hy₂ : y₂ ∈ I) (hne : y₁ ≠ y₂)
    (hn₁ : y₁ ∈ Near p δ) (hn₂ : y₂ ∈ Near p δ) :
    ∃ y ∈ I, y ≠ x ∧ y ∈ Near p δ := by
  -- If y₁ equals x, then y₂ differs from x, since y₁ and y₂ are distinct.
  by_cases h : y₁ = x
  · refine ⟨y₂, hy₂, ?_, hn₂⟩
    intro h₂
    apply hne
    exact h.trans h₂.symm
  -- Otherwise y₁ itself is a valid choice.
  · exact ⟨y₁, hy₁, h, hn₁⟩

lemma t4_6_0c_left_pair (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∃ y₁ y₂ : ℝ,
      y₁ ∈ Set.Ioo a b ∧ y₂ ∈ Set.Ioo a b ∧ y₁ ≠ y₂ ∧
      y₁ ∈ Near (.fin a) δ ∧ y₂ ∈ Near (.fin a) δ := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min δ (b - a) := ⟨_, rfl⟩
  -- The step length t is positive.
  have htpos : 0 < t := by
    rw [htdef]
    exact lt_min hδ (sub_pos.mpr hab)
  -- The step length is at most δ.
  have htd : t ≤ δ := by
    rw [htdef]
    exact min_le_left _ _
  -- The step length is at most the interval length.
  have htb : t ≤ b - a := by
    rw [htdef]
    exact min_le_right _ _
  refine ⟨a + t / 3, a + 2 * t / 3, ?_, ?_, ?_, ?_, ?_⟩
  -- The first point lies inside (a, b).
  · rw [Set.mem_Ioo]
    constructor <;> linarith
  -- The second point lies inside (a, b).
  · rw [Set.mem_Ioo]
    constructor <;> linarith
  -- The two points are distinct, since t > 0.
  · intro heq
    linarith
  -- The first point is within δ of a.
  · simp only [Near, Set.mem_setOf_eq]
    rw [abs_lt]
    constructor <;> linarith
  -- The second point is within δ of a.
  · simp only [Near, Set.mem_setOf_eq]
    rw [abs_lt]
    constructor <;> linarith

lemma t4_6_0c_right_pair (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∃ y₁ y₂ : ℝ,
      y₁ ∈ Set.Ioo a b ∧ y₂ ∈ Set.Ioo a b ∧ y₁ ≠ y₂ ∧
      y₁ ∈ Near (.fin b) δ ∧ y₂ ∈ Near (.fin b) δ := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min δ (b - a) := ⟨_, rfl⟩
  -- The step length t is positive.
  have htpos : 0 < t := by
    rw [htdef]
    exact lt_min hδ (sub_pos.mpr hab)
  -- The step length is at most δ.
  have htd : t ≤ δ := by
    rw [htdef]
    exact min_le_left _ _
  -- The step length is at most the interval length.
  have htb : t ≤ b - a := by
    rw [htdef]
    exact min_le_right _ _
  refine ⟨b - t / 3, b - 2 * t / 3, ?_, ?_, ?_, ?_, ?_⟩
  -- The first point lies inside (a, b).
  · rw [Set.mem_Ioo]
    constructor <;> linarith
  -- The second point lies inside (a, b).
  · rw [Set.mem_Ioo]
    constructor <;> linarith
  -- The two points are distinct, since t > 0.
  · intro heq
    linarith
  -- The first point is within δ of b.
  · simp only [Near, Set.mem_setOf_eq]
    rw [abs_lt]
    constructor <;> linarith
  -- The second point is within δ of b.
  · simp only [Near, Set.mem_setOf_eq]
    rw [abs_lt]
    constructor <;> linarith

lemma t4_6_0c_top_pair (a δ : ℝ) :
    ∃ y₁ y₂ : ℝ,
      y₁ ∈ Set.Ioi a ∧ y₂ ∈ Set.Ioi a ∧ y₁ ≠ y₂ ∧
      y₁ ∈ Near .top δ ∧ y₂ ∈ Near .top δ := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max a (1 / δ) := ⟨_, rfl⟩
  -- m is at least a.
  have hma : a ≤ m := by
    rw [hmdef]
    exact le_max_left _ _
  -- m is at least 1/δ.
  have hmδ : 1 / δ ≤ m := by
    rw [hmdef]
    exact le_max_right _ _
  refine ⟨m + 1, m + 2, ?_, ?_, ?_, ?_, ?_⟩
  -- The first point lies above a.
  · rw [Set.mem_Ioi]
    linarith
  -- The second point lies above a.
  · rw [Set.mem_Ioi]
    linarith
  -- The two points are distinct.
  · intro heq
    linarith
  -- The first point lies above 1/δ.
  · simp only [Near, Set.mem_setOf_eq]
    linarith
  -- The second point lies above 1/δ.
  · simp only [Near, Set.mem_setOf_eq]
    linarith

lemma t4_6_0c_bot_pair (b δ : ℝ) :
    ∃ y₁ y₂ : ℝ,
      y₁ ∈ Set.Iio b ∧ y₂ ∈ Set.Iio b ∧ y₁ ≠ y₂ ∧
      y₁ ∈ Near .bot δ ∧ y₂ ∈ Near .bot δ := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min b (-(1 / δ)) := ⟨_, rfl⟩
  -- m is at most b.
  have hmb : m ≤ b := by
    rw [hmdef]
    exact min_le_left _ _
  -- m is at most -(1/δ).
  have hmδ : m ≤ -(1 / δ) := by
    rw [hmdef]
    exact min_le_right _ _
  refine ⟨m - 1, m - 2, ?_, ?_, ?_, ?_, ?_⟩
  -- The first point lies below b.
  · rw [Set.mem_Iio]
    linarith
  -- The second point lies below b.
  · rw [Set.mem_Iio]
    linarith
  -- The two points are distinct.
  · intro heq
    linarith
  -- The first point lies below -(1/δ).
  · simp only [Near, Set.mem_setOf_eq]
    linarith
  -- The second point lies below -(1/δ).
  · simp only [Near, Set.mem_setOf_eq]
    linarith

theorem t4_6_0c (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) : ∃ y ∈ I, y ≠ x ∧ y ∈ Near p δ := by
  rcases hp with hbounded | hbot | htop
  · rcases hbounded with ⟨a, b, hab, hI, hp⟩
    subst hI
    rcases hp with hp | hp
    -- Case: p is the left end a of (a, b).
    · subst hp
      obtain ⟨y₁, y₂, hy₁, hy₂, hne, hn₁, hn₂⟩ := t4_6_0c_left_pair a b δ hab hδ
      exact t4_6_0c_choose _ _ δ x y₁ y₂ hy₁ hy₂ hne hn₁ hn₂
    -- Case: p is the right end b of (a, b).
    · subst hp
      obtain ⟨y₁, y₂, hy₁, hy₂, hne, hn₁, hn₂⟩ := t4_6_0c_right_pair a b δ hab hδ
      exact t4_6_0c_choose _ _ δ x y₁ y₂ hy₁ hy₂ hne hn₁ hn₂
  -- Case: I = (-∞, b) and p = -∞.
  · obtain ⟨b, hI, hp⟩ := hbot
    subst hI
    subst hp
    obtain ⟨y₁, y₂, hy₁, hy₂, hne, hn₁, hn₂⟩ := t4_6_0c_bot_pair b δ
    exact t4_6_0c_choose _ _ δ x y₁ y₂ hy₁ hy₂ hne hn₁ hn₂
  -- Case: I = (a, ∞) and p = +∞.
  · obtain ⟨a, hI, hp⟩ := htop
    subst hI
    subst hp
    obtain ⟨y₁, y₂, hy₁, hy₂, hne, hn₁, hn₂⟩ := t4_6_0c_top_pair a δ
    exact t4_6_0c_choose _ _ δ x y₁ y₂ hy₁ hy₂ hne hn₁ hn₂
end P_t4_6_0c
alias t4_6_0c := P_t4_6_0c.t4_6_0c

/- 4.6.0d: Smaller δ, smaller neighbourhood -/
namespace P_t4_6_0d
theorem t4_6_0d (p : Pt) (δ δ' : ℝ) (hδ : 0 < δ) (h : δ ≤ δ') : Near p δ ⊆ Near p δ' := by
  -- The larger radius is positive.
  have hδ' : 0 < δ' := by
    linarith
  -- The reciprocal decreases as the positive radius increases.
  have hrec : 1 / δ' ≤ 1 / δ := by
    rw [div_le_div_iff₀ hδ' hδ]
    norm_num
    exact h
  intro x hx
  cases p with
  | fin r =>
      change |x - r| < δ at hx
      change |x - r| < δ'
      exact lt_of_lt_of_le hx h
  | top =>
      change 1 / δ < x at hx
      change 1 / δ' < x
      exact lt_of_le_of_lt hrec hx
  | bot =>
      change x < -(1 / δ) at hx
      change x < -(1 / δ')
      linarith
end P_t4_6_0d
alias t4_6_0d := P_t4_6_0d.t4_6_0d

/- 4.6.0e: Cauchy's quotient near an end -/
namespace P_t4_6_0e
lemma t4_6_0e_swap_quotient (a b c d : ℝ) :
    (a - b) / (c - d) = (b - a) / (d - c) := by
  -- Both differences change sign, and the two sign changes cancel in the quotient.
  rw [show b - a = -(a - b) by ring, show d - c = -(c - d) by ring, neg_div_neg_eq]

lemma t4_6_0e_lt
    (I : Set ℝ) (p : Pt) (hp : IsEnd I p)
    (f g f' g' : ℝ → ℝ)
    (hdf : ∀ x ∈ I, HasDer I f x (f' x))
    (hdg : ∀ x ∈ I, HasDer I g x (g' x))
    (hg'0 : ∀ x ∈ I, g' x ≠ 0)
    (δ : ℝ) (hδ : 0 < δ)
    (x y : ℝ) (hxy : x < y)
    (hx : x ∈ I) (hy : y ∈ I)
    (hxp : x ∈ Near p δ) (hyp : y ∈ Near p δ) :
    g x ≠ g y ∧
      ∃ ξ ∈ I, ξ ∈ Near p δ ∧
        f' ξ / g' ξ = (f x - f y) / (g x - g y) := by
  -- The closed interval between the points lies in I.
  have hsub : Set.Icc x y ⊆ I := by
    intro z hz
    exact (t4_6_0b I p hp δ hδ x y z hx hy hxp hyp hz.1 hz.2).1
  -- The functions are continuous on the closed interval.
  have hf : ContOn (Set.Icc x y) f := by
    intro z hz
    have hzI : z ∈ I := hsub hz
    have hcont : ContAt I f z := t4_1_2 I f z (f' z) (hdf z hzI)
    exact (t4_1_0m I (Set.Icc x y) hsub f z (f' z)).1 hcont
  have hg : ContOn (Set.Icc x y) g := by
    intro z hz
    have hzI : z ∈ I := hsub hz
    have hcont : ContAt I g z := t4_1_2 I g z (g' z) (hdg z hzI)
    exact (t4_1_0m I (Set.Icc x y) hsub g z (g' z)).1 hcont
  -- The derivatives on the open interval restrict to the closed interval.
  have hdf' : ∀ z ∈ Set.Ioo x y, HasDer (Set.Icc x y) f z (f' z) := by
    intro z hz
    have hzI : z ∈ I := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact (t4_1_0m I (Set.Icc x y) hsub f z (f' z)).2 (hdf z hzI)
  have hdg' : ∀ z ∈ Set.Ioo x y, HasDer (Set.Icc x y) g z (g' z) := by
    intro z hz
    have hzI : z ∈ I := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact (t4_1_0m I (Set.Icc x y) hsub g z (g' z)).2 (hdg z hzI)
  -- The derivative of g is nonzero throughout the open interval.
  have hnonzero : ∀ z ∈ Set.Ioo x y, g' z ≠ 0 := by
    intro z hz
    have hzI : z ∈ I := hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact hg'0 z hzI
  -- Cauchy's mean value theorem gives a point in the open interval.
  obtain ⟨hgyx, ξ, hξ, hquot⟩ :=
    t4_4_1 x y hxy f g f' g' hf hg hdf' hdg' hnonzero
  -- The point furnished by the theorem is in I and near the end.
  have hξI : ξ ∈ I :=
    (t4_6_0b I p hp δ hδ x y ξ hx hy hxp hyp
      (le_of_lt hξ.1) (le_of_lt hξ.2)).1
  have hξnear : ξ ∈ Near p δ :=
    (t4_6_0b I p hp δ hδ x y ξ hx hy hxp hyp
      (le_of_lt hξ.1) (le_of_lt hξ.2)).2
  -- Reversing both differences leaves the quotient unchanged.
  have hswap :
      (f y - f x) / (g y - g x) =
        (f x - f y) / (g x - g y) :=
    t4_6_0e_swap_quotient (f y) (f x) (g y) (g x)
  exact ⟨Ne.symm hgyx, ξ, hξI, hξnear, hquot.trans hswap⟩

theorem t4_6_0e (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (f g f' g' : ℝ → ℝ) (hdf : ∀ x ∈ I, HasDer I f x (f' x)) (hdg : ∀ x ∈ I, HasDer I g x (g' x)) (hg'0 : ∀ x ∈ I, g' x ≠ 0) (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) (hxp : x ∈ Near p δ) (hyp : y ∈ Near p δ) : g x ≠ g y ∧ ∃ ξ ∈ I, ξ ∈ Near p δ ∧ f' ξ / g' ξ = (f x - f y) / (g x - g y) := by
  -- Either x is left of y or y is left of x.
  rcases lt_or_ge x y with hlt | hge
  · exact t4_6_0e_lt I p hp f g f' g' hdf hdg hg'0 δ hδ x y hlt hx hy hxp hyp
  · have hyx : y < x := lt_of_le_of_ne hge (Ne.symm hxy)
    -- Apply the increasing-order result with the points exchanged.
    obtain ⟨hgyx, ξ, hξI, hξnear, hquot⟩ :=
      t4_6_0e_lt I p hp f g f' g' hdf hdg hg'0 δ hδ y x hyx hy hx hyp hxp
    -- Reversing both differences gives the requested quotient.
    have hswap :
        (f y - f x) / (g y - g x) =
          (f x - f y) / (g x - g y) :=
      t4_6_0e_swap_quotient (f y) (f x) (g y) (g x)
    exact ⟨Ne.symm hgyx, ξ, hξI, hξnear, hquot.trans hswap⟩
end P_t4_6_0e
alias t4_6_0e := P_t4_6_0e.t4_6_0e

/- 4.6.0f: A limit of points near L is near L -/
namespace P_t4_6_0f
theorem t4_6_0f (L : Pt) (ε : ℝ) (hε : 0 < ε) (u : ℝ) (h : ∀ η > 0, ∃ v ∈ Near L ε, |u - v| < η) : u ∈ Near L (2 * ε) := by
  cases L with
  | fin r =>
      -- A point near a finite limit is within ε of that limit.
      rcases h ε hε with ⟨v, hv, hclose⟩
      have hv' : |v - r| < ε := by
        change |v - r| < ε at hv
        exact hv
      -- The triangle inequality bounds the distance to the limit.
      have htri : |u - r| ≤ |u - v| + |v - r| := abs_sub_le u v r
      change |u - r| < 2 * ε
      linarith
  | top =>
      -- The reciprocal gap is positive.
      have hden : (1 : ℝ) / ε - 1 / (2 * ε) = 1 / (2 * ε) := by
        field_simp [ne_of_gt hε, ne_of_gt (show 0 < 2 * ε by positivity)]
        <;> ring
      have hη : 0 < 1 / ε - 1 / (2 * ε) := by
        rw [hden]
        positivity
      -- A point near positive infinity remains above the target threshold.
      rcases h (1 / ε - 1 / (2 * ε)) hη with ⟨v, hv, hclose⟩
      change 1 / ε < v at hv
      have hlow : -(1 / ε - 1 / (2 * ε)) < u - v :=
        (abs_lt.mp hclose).1
      change 1 / (2 * ε) < u
      linarith
  | bot =>
      -- The reciprocal gap is positive.
      have hden : (1 : ℝ) / ε - 1 / (2 * ε) = 1 / (2 * ε) := by
        field_simp [ne_of_gt hε, ne_of_gt (show 0 < 2 * ε by positivity)]
        <;> ring
      have hη : 0 < 1 / ε - 1 / (2 * ε) := by
        rw [hden]
        positivity
      -- A point near negative infinity remains below the target threshold.
      rcases h (1 / ε - 1 / (2 * ε)) hη with ⟨v, hv, hclose⟩
      change v < -(1 / ε) at hv
      have hup : u - v < 1 / ε - 1 / (2 * ε) :=
        (abs_lt.mp hclose).2
      change u < -(1 / (2 * ε))
      linarith
end P_t4_6_0f
alias t4_6_0f := P_t4_6_0f.t4_6_0f

/- 4.6.0h: A quotient changes little -/
namespace P_t4_6_0h
theorem t4_6_0h (A B η : ℝ) (hB : B ≠ 0) (hη : 0 < η) : ∃ ρ > 0, ∀ u v : ℝ, |u| < ρ → |v| < ρ → |A / B - (A - u) / (B - v)| < η := by
  -- Basic positivity facts about B and the sum |A| + |B|.
  have hBabs : 0 < |B| := abs_pos.mpr hB
  have hBsq : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (Ne.symm (pow_ne_zero 2 hB))
  have h4 : 0 < 4 * (|A| + |B|) := by linarith [abs_nonneg A]
  have hfirst : 0 < |B| / 2 := half_pos hBabs
  have hsecond : 0 < η * B ^ 2 / (4 * (|A| + |B|)) := div_pos (mul_pos hη hBsq) h4
  -- Choose the radius ρ = min (|B|/2) (η B² / (4(|A|+|B|))) and record its two bounds.
  have key : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ |B| / 2 ∧ ρ * (4 * (|A| + |B|)) ≤ η * B ^ 2 := by
    have hr2 : min (|B| / 2) (η * B ^ 2 / (4 * (|A| + |B|))) ≤ η * B ^ 2 / (4 * (|A| + |B|)) :=
      min_le_right _ _
    exact ⟨min (|B| / 2) (η * B ^ 2 / (4 * (|A| + |B|))), lt_min hfirst hsecond,
      min_le_left _ _, (le_div_iff₀ h4).mp hr2⟩
  obtain ⟨ρ, hρpos, hρB, hρN⟩ := key
  refine ⟨ρ, hρpos, ?_⟩
  intro u v hu hv
  -- |v| is small compared with |B|.
  have hvB : |v| < |B| / 2 := lt_of_lt_of_le hv hρB
  -- Triangle inequality gives |B| ≤ |B - v| + |v|.
  have htriangle : |B| ≤ |B - v| + |v| := by
    have h := abs_add_le (B - v) v
    rw [sub_add_cancel] at h
    exact h
  -- Hence |B - v| is larger than |B| / 2, so B - v ≠ 0.
  have hBvlarge : |B| / 2 < |B - v| := by linarith
  have hBvpos : 0 < |B - v| := by linarith
  have hBv : B - v ≠ 0 := abs_pos.mp hBvpos
  -- Combine the two quotients over one denominator.
  have hident :
      A / B - (A - u) / (B - v) = (u * B - v * A) / (B * (B - v)) := by
    rw [div_sub_div _ _ hB hBv]
    congr 1
    ring
  -- The numerator is bounded by |u||B| + |v||A|.
  have h1 : |u * B - v * A| ≤ |u| * |B| + |v| * |A| := by
    have := abs_add_le (u * B) (-(v * A))
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul] at this
    exact this
  -- Using |u|, |v| < ρ, this is at most ρ(|A| + |B|).
  have hnumle : |u| * |B| + |v| * |A| ≤ ρ * (|A| + |B|) := by
    have hu' : |u| ≤ ρ := le_of_lt hu
    have hv' : |v| ≤ ρ := le_of_lt hv
    nlinarith [mul_le_mul_of_nonneg_right hu' (abs_nonneg B),
      mul_le_mul_of_nonneg_right hv' (abs_nonneg A)]
  -- The radius choice makes ρ(|A| + |B|) at most η B² / 4.
  have hρsum : ρ * (|A| + |B|) ≤ η * B ^ 2 / 4 := by
    nlinarith [hρN]
  -- The denominator |B| |B - v| is at least B² / 2.
  have hdenlow : B ^ 2 / 2 ≤ |B| * |B - v| := by
    have hm : |B| * (|B| / 2) ≤ |B| * |B - v| :=
      mul_le_mul_of_nonneg_left (le_of_lt hBvlarge) (le_of_lt hBabs)
    have hsq : |B| ^ 2 = B ^ 2 := sq_abs B
    nlinarith [hm, hsq]
  -- Scale the denominator bound by η.
  have hmul : η * (B ^ 2 / 2) ≤ η * (|B| * |B - v|) :=
    mul_le_mul_of_nonneg_left hdenlow (le_of_lt hη)
  have hηB : 0 < η * B ^ 2 := mul_pos hη hBsq
  -- Rewrite the goal and clear the denominator.
  rw [hident, abs_div, abs_mul, div_lt_iff₀ (mul_pos hBabs hBvpos)]
  -- Chain: numerator ≤ η B² / 4 < η B² / 2 ≤ η |B| |B - v|.
  nlinarith [h1, hnumle, hρsum, hmul, hηB]
end P_t4_6_0h
alias t4_6_0h := P_t4_6_0h.t4_6_0h

/- 4.6.0g: Letting the second point go to the end -/
namespace P_t4_6_0g
theorem t4_6_0g (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (f g : ℝ → ℝ) (hf : GenLim I f p (.fin 0)) (hg : GenLim I g p (.fin 0)) (x : ℝ) (hgx : g x ≠ 0) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) : ∃ y ∈ I, y ≠ x ∧ y ∈ Near p δ ∧ |f x / g x - (f x - f y) / (g x - g y)| < η := by
  -- Get a radius ρ so that small perturbations of the numerator and denominator keep the quotient within η.
  obtain ⟨ρ, hρ, hpert⟩ := t4_6_0h (f x) (g x) η hgx hη
  -- The limit of f at the endpoint gives a neighborhood radius δ₁ where f is within ρ of 0.
  obtain ⟨δ₁, hδ₁, hfδ⟩ := hf ρ hρ
  -- The limit of g at the endpoint gives a neighborhood radius δ₂ where g is within ρ of 0.
  obtain ⟨δ₂, hδ₂, hgδ⟩ := hg ρ hρ
  -- The minimum of δ, δ₁, δ₂ is a positive radius that is below all three.
  have hr : 0 < min δ (min δ₁ δ₂) := lt_min hδ (lt_min hδ₁ hδ₂)
  -- The common radius is at most δ.
  have hrδ : min δ (min δ₁ δ₂) ≤ δ := min_le_left _ _
  -- The common radius is at most δ₁.
  have hrδ₁ : min δ (min δ₁ δ₂) ≤ δ₁ :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  -- The common radius is at most δ₂.
  have hrδ₂ : min δ (min δ₁ δ₂) ≤ δ₂ :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  -- Pick a point y in I, different from x, close to the endpoint within the common radius.
  obtain ⟨y, hyI, hyx, hyr⟩ := t4_6_0c I p hp (min δ (min δ₁ δ₂)) hr x
  -- The point y lies in the neighborhood of radius δ.
  have hyδ : y ∈ Near p δ :=
    t4_6_0d p (min δ (min δ₁ δ₂)) δ hr hrδ hyr
  -- The point y lies in the neighborhood of radius δ₁.
  have hyr₁ : y ∈ Near p δ₁ :=
    t4_6_0d p (min δ (min δ₁ δ₂)) δ₁ hr hrδ₁ hyr
  -- The point y lies in the neighborhood of radius δ₂.
  have hyr₂ : y ∈ Near p δ₂ :=
    t4_6_0d p (min δ (min δ₁ δ₂)) δ₂ hr hrδ₂ hyr
  -- The point y is not the endpoint itself.
  have hyneq : Pt.fin y ≠ p := t4_6_0a I p hp y hyI
  -- So f(y) is within ρ of 0.
  have hfy0 : f y ∈ Near (.fin 0) ρ := hfδ y hyI hyneq hyr₁
  -- So g(y) is within ρ of 0.
  have hgy0 : g y ∈ Near (.fin 0) ρ := hgδ y hyI hyneq hyr₂
  -- Rewrite the membership as the absolute value bound |f y| < ρ.
  have hfy : |f y| < ρ := by
    have h := hfy0
    simp only [Near, Set.mem_setOf_eq, sub_zero] at h
    exact h
  -- Rewrite the membership as the absolute value bound |g y| < ρ.
  have hgy : |g y| < ρ := by
    have h := hgy0
    simp only [Near, Set.mem_setOf_eq, sub_zero] at h
    exact h
  -- The perturbation estimate turns these small values into the required quotient bound.
  have hbound : |f x / g x - (f x - f y) / (g x - g y)| < η :=
    hpert (f y) (g y) hfy hgy
  -- Combine the point y with all the properties established above.
  exact ⟨y, hyI, hyx, hyδ, hbound⟩
end P_t4_6_0g
alias t4_6_0g := P_t4_6_0g.t4_6_0g

/- 4.6.1: L'Hôpital's rule for 0/0 -/
namespace P_t4_6_1
theorem t4_6_1 (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (f g f' g' : ℝ → ℝ) (hdf : ∀ x ∈ I, HasDer I f x (f' x)) (hdg : ∀ x ∈ I, HasDer I g x (g' x)) (hg0 : ∀ x ∈ I, g x ≠ 0) (hg'0 : ∀ x ∈ I, g' x ≠ 0) (hf : GenLim I f p (.fin 0)) (hg : GenLim I g p (.fin 0)) (L : Pt) (h : GenLim I (fun x => f' x / g' x) p L) : GenLim I (fun x => f x / g x) p L := by
  -- Fix a tolerance ε > 0 to be shown for the quotient f / g.
  intro ε hε
  -- Half of the tolerance is positive.
  have hε2 : 0 < ε / 2 := by linarith
  -- The derivative quotient f' / g' is within ε/2 of L near p.
  obtain ⟨δ, hδ, hδlim⟩ := h (ε / 2) hε2
  -- The same δ works for f / g.
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxp hxd
  -- For each η, find a secant quotient within η of f x / g x whose value lies near L with radius ε/2.
  have happrox : ∀ η > 0, ∃ v ∈ Near L (ε / 2), |f x / g x - v| < η := by
    intro η hη
    -- Cauchy-type step: a secant point y near p gives a quotient within η of f x / g x.
    obtain ⟨y, hy, hxy, hynear, hclose⟩ :=
      t4_6_0g I p hp f g hf hg x (hg0 x hx) η δ hη hδ
    -- The mean value result gives a point ξ near p where f' ξ / g' ξ equals the secant quotient.
    obtain ⟨_, hsec⟩ :=
      t4_6_0e I p hp f g f' g' hdf hdg hg'0 δ hδ x y hx hy hxy.symm hxd hynear
    rcases hsec with ⟨ξ, hξI, hξnear, hratio⟩
    -- The point ξ is not the limit point p.
    have hξnot : Pt.fin ξ ≠ p := t4_6_0a I p hp ξ hξI
    -- Since ξ is near p, the derivative quotient at ξ lies within ε/2 of L.
    have hξlim : f' ξ / g' ξ ∈ Near L (ε / 2) :=
      hδlim ξ hξI hξnot hξnear
    -- Transfer that bound to the secant quotient using the equality from the mean value step.
    have hsecnear : (f x - f y) / (g x - g y) ∈ Near L (ε / 2) := by
      rw [hratio] at hξlim
      exact hξlim
    exact ⟨(f x - f y) / (g x - g y), hsecnear, hclose⟩
  -- Approximation lemma: the quotient lies within 2 * (ε/2) = ε of L.
  have hout := t4_6_0f L (ε / 2) hε2 (f x / g x) happrox
  -- Simplify the tolerance 2 * (ε / 2) to ε.
  rw [show 2 * (ε / 2) = ε by ring] at hout
  exact hout
end P_t4_6_1
alias t4_6_1 := P_t4_6_1.t4_6_1

/- 4.6.0i: Near L after a small change -/
namespace P_t4_6_0i
theorem t4_6_0i (L : Pt) (ε : ℝ) (hε : 0 < ε) : ∃ ε' > 0, ∃ η > 0, η < 1 ∧ ∀ q ∈ Near L ε', ∀ s t : ℝ, |s| < η → |t| < η → q * (1 - s) + t ∈ Near L ε := by
  cases L with
  | fin r =>
    -- Choose ε' = min 1 (ε/4) and η = min (1/2) (ε/(4(|r|+2))), with positivity and η < 1.
    refine ⟨min 1 (ε / 4), lt_min one_pos (by linarith),
      min (1 / 2) (ε / (4 * (|r| + 2))), lt_min (by norm_num) (div_pos hε (by positivity)),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    intro q hq s t hs ht
    change |q - r| < min 1 (ε / 4) at hq
    show |q * (1 - s) + t - r| < ε
    -- Extract the separate bounds on |q - r|, |q - r| < 1, |s| and |t|.
    have h1 : |q - r| < ε / 4 := lt_of_lt_of_le hq (min_le_right _ _)
    have h1' : |q - r| < 1 := lt_of_lt_of_le hq (min_le_left _ _)
    have hsη : |s| < ε / (4 * (|r| + 2)) := lt_of_lt_of_le hs (min_le_right _ _)
    have htη : |t| < ε / (4 * (|r| + 2)) := lt_of_lt_of_le ht (min_le_right _ _)
    have hD : (0:ℝ) < 4 * (|r| + 2) := by positivity
    -- Clear the denominator: |s| * (4(|r|+2)) < ε and |t| * (4(|r|+2)) < ε.
    have hs2 : |s| * (4 * (|r| + 2)) < ε := (lt_div_iff₀ hD).mp hsη
    have ht2 : |t| * (4 * (|r| + 2)) < ε := (lt_div_iff₀ hD).mp htη
    -- Since |q - r| < 1, we get |q| < |r| + 1.
    have hq_abs : |q| < |r| + 1 := by
      have := abs_sub_abs_le_abs_sub q r
      linarith
    -- So (|r|+2)|s| < ε/4.
    have hsA : (|r| + 2) * |s| < ε / 4 := by linarith
    -- Hence |q| |s| < ε/4.
    have hqs : |q| * |s| < ε / 4 := by
      have h3 := mul_le_mul_of_nonneg_right hq_abs.le (abs_nonneg s)
      nlinarith [abs_nonneg s]
    -- Hence |t| < ε/4.
    have htA : |t| < ε / 4 := by
      nlinarith [abs_nonneg t, abs_nonneg r, mul_nonneg (abs_nonneg t) (abs_nonneg r)]
    -- Split the error term: q(1-s)+t-r = (q-r) + (-(q s)) + t.
    have t1 := abs_add_le (q - r) (-(q * s))
    have t2 := abs_add_le ((q - r) + -(q * s)) t
    have t3 : |-(q * s)| = |q * s| := abs_neg _
    have e : q * (1 - s) + t - r = (q - r) + -(q * s) + t := by ring
    -- Triangle inequality for the three pieces.
    have hE : |q * (1 - s) + t - r| ≤ |q - r| + |q * s| + |t| := by
      rw [e]
      linarith
    rw [abs_mul] at hE
    -- The three pieces are each below ε/4, so the total is below ε.
    linarith
  | top =>
    -- Choose ε' = 1/(2(1/ε+1)) and η = 1/2.
    have ha : 0 < 1 / ε := one_div_pos.mpr hε
    refine ⟨1 / (2 * (1 / ε + 1)), div_pos one_pos (by linarith), 1 / 2,
      by norm_num, by norm_num, ?_⟩
    intro q hq s t hs ht
    change 1 / (1 / (2 * (1 / ε + 1))) < q at hq
    rw [one_div_one_div] at hq
    show 1 / ε < q * (1 - s) + t
    -- Unpack the bounds on s and t.
    obtain ⟨hs1, hs2⟩ := abs_lt.mp hs
    obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
    -- q is large and positive, so q(1-s) is at least q/2 minus a little.
    have hq0 : 0 < q := by linarith
    have hm : 0 < q * (1 / 2 - s) := mul_pos hq0 (by linarith)
    -- Combine: q(1-s) + t > q/2 - 1/2 > 1/ε.
    nlinarith
  | bot =>
    -- Choose ε' = 1/(2(1/ε+1)) and η = 1/2.
    have ha : 0 < 1 / ε := one_div_pos.mpr hε
    refine ⟨1 / (2 * (1 / ε + 1)), div_pos one_pos (by linarith), 1 / 2,
      by norm_num, by norm_num, ?_⟩
    intro q hq s t hs ht
    change q < -(1 / (1 / (2 * (1 / ε + 1)))) at hq
    rw [one_div_one_div] at hq
    show q * (1 - s) + t < -(1 / ε)
    -- Unpack the bounds on s and t.
    obtain ⟨hs1, hs2⟩ := abs_lt.mp hs
    obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
    -- q is very negative, so q(1-s) is at most q/2 plus a little.
    have hq0 : q < 0 := by linarith
    have hm : q * (1 / 2 - s) < 0 := mul_neg_of_neg_of_pos hq0 (by linarith)
    -- Combine: q(1-s) + t < q/2 + 1/2 < -1/ε.
    nlinarith
end P_t4_6_0i
alias t4_6_0i := P_t4_6_0i.t4_6_0i

/- 4.6.0j: A constant over an unbounded function -/
namespace P_t4_6_0j
theorem t4_6_0j (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (g : ℝ → ℝ) (hg : GenLim I (fun x => |g x|) p .top) (c η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ x ∈ I, x ∈ Near p δ → |c / g x| < η := by
  -- Choose a positive bound that makes the eventual lower bound on |g x| strong enough.
  have he : 0 < η / (|c| + 1) := div_pos hη (by positivity)
  obtain ⟨δ, hδ, hgδ⟩ := hg (η / (|c| + 1)) he
  refine ⟨δ, hδ, ?_⟩
  intro x hx hnear
  -- The limit hypothesis gives a lower bound on |g x|.
  have hlarge : 1 / (η / (|c| + 1)) < |g x| := by
    have h := hgδ x hx (t4_6_0a I p hp x hx) hnear
    simpa [Near] using h
  -- Rewrite the lower bound in a form that can be multiplied by η.
  have hrec : 1 / (η / (|c| + 1)) = (|c| + 1) / η := by
    field_simp [ne_of_gt hη, ne_of_gt (by positivity : 0 < |c| + 1)]
  rw [hrec] at hlarge
  have hbase : (|c| + 1) / η < |g x| := hlarge
  -- Multiplying by η shows that |g x| is large enough for the desired estimate.
  have hmul : |c| + 1 < |g x| * η :=
    (div_lt_iff₀ hη).mp hbase
  have hpos : 0 < |g x| := by
    have : 0 < (|c| + 1) / η := div_pos (by positivity) hη
    exact lt_trans this hbase
  -- Convert the quotient to absolute values and apply the positive-denominator inequality.
  rw [abs_div]
  rw [div_lt_iff₀ hpos]
  nlinarith [hmul]
end P_t4_6_0j
alias t4_6_0j := P_t4_6_0j.t4_6_0j

/- 4.6.2: L'Hôpital's rule for infinite denominators -/
namespace P_t4_6_2
theorem t4_6_2 (I : Set ℝ) (p : Pt) (hp : IsEnd I p) (f g f' g' : ℝ → ℝ) (hdf : ∀ x ∈ I, HasDer I f x (f' x)) (hdg : ∀ x ∈ I, HasDer I g x (g' x)) (hg0 : ∀ x ∈ I, g x ≠ 0) (hg'0 : ∀ x ∈ I, g' x ≠ 0) (hg : GenLim I (fun x => |g x|) p .top) (L : Pt) (h : GenLim I (fun x => f' x / g' x) p L) : GenLim I (fun x => f x / g x) p L := by
  intro ε hε
  -- Choose ε' and η from the approximation lemma.
  obtain ⟨ε', hε', η, hη, hηlt, happrox⟩ := t4_6_0i L ε hε
  -- The quotient f'/g' is within ε' of L on a neighborhood of radius δ1.
  obtain ⟨δ1, hδ1, hlim⟩ := h ε' hε'
  -- Pick a point y of I inside the radius δ1 (this does not depend on the final radius).
  obtain ⟨y, hyI, _, hyp⟩ := t4_6_0c I p hp δ1 hδ1 0
  -- Control |g y / g x| and |f y / g x| for x near p.
  obtain ⟨δ2, hδ2, hj2⟩ := t4_6_0j I p hp g hg (g y) η hη
  obtain ⟨δ3, hδ3, hj3⟩ := t4_6_0j I p hp g hg (f y) η hη
  -- The final radius is the smallest of the three radii.
  obtain ⟨δf, hδf, hle1, hle2, hle3⟩ : ∃ δf > 0, δf ≤ δ1 ∧ δf ≤ δ2 ∧ δf ≤ δ3 :=
    ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min hδ2 hδ3), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  refine ⟨δf, hδf, ?_⟩
  intro x hxI hxp hxnear
  -- The point x lies in each of the three neighborhoods.
  have hxnear1 : x ∈ Near p δ1 := t4_6_0d p δf δ1 hδf hle1 hxnear
  have hxnear2 : x ∈ Near p δ2 := t4_6_0d p δf δ2 hδf hle2 hxnear
  have hxnear3 : x ∈ Near p δ3 := t4_6_0d p δf δ3 hδf hle3 hxnear
  -- The two error terms are below η.
  have hs : |g y / g x| < η := hj2 x hxI hxnear2
  have ht : |f y / g x| < η := hj3 x hxI hxnear3
  have hgx : g x ≠ 0 := hg0 x hxI
  -- x and y are different, since otherwise |g y / g x| = 1 which is not below η < 1.
  have hxy : x ≠ y := by
    intro hxy
    rw [← hxy, div_self hgx, abs_one] at hs
    linarith
  -- Cauchy mean value step: there is ξ near p with the quotient equal to f'ξ/g'ξ.
  obtain ⟨hxyg, ξ, hξI, hξnear, hξeq⟩ :=
    t4_6_0e I p hp f g f' g' hdf hdg hg'0 δ1 hδ1 x y hxI hyI hxy hxnear1 hyp
  -- ξ is not the endpoint.
  have hξp : Pt.fin ξ ≠ p := t4_6_0a I p hp ξ hξI
  have hden : g x - g y ≠ 0 := sub_ne_zero.mpr hxyg
  -- The quotient (f x - f y)/(g x - g y) lies within ε' of L.
  have hq : (f x - f y) / (g x - g y) ∈ Near L ε' := by
    rw [← hξeq]
    exact hlim ξ hξI hξp hξnear
  -- Algebraic identity: f x / g x = q * (1 - g y / g x) + f y / g x.
  have hid : f x / g x = ((f x - f y) / (g x - g y)) * (1 - g y / g x) + f y / g x := by
    field_simp <;> ring
  -- The approximation lemma places the rewritten quotient within ε of L.
  have hresult := happrox _ hq (g y / g x) (f y / g x) hs ht
  show f x / g x ∈ Near L ε
  rw [hid]
  exact hresult
end P_t4_6_2
alias t4_6_2 := P_t4_6_2.t4_6_2

/- 4.7.3: Derivative of a Taylor polynomial -/
namespace P_t4_7_3
theorem hasDer_of_hasDerivAt_univ (f : ℝ → ℝ) (x₀ d : ℝ) (h : HasDerivAt f d x₀) :
    HasDer Set.univ f x₀ d := by
  -- The derivative is the limit of the slope as the point tends to x₀ within {x₀}ᶜ.
  have ht := hasDerivAt_iff_tendsto_slope.mp h
  rw [Metric.tendsto_nhdsWithin_nhds] at ht
  -- Unfold the epsilon-delta definition of HasDer.
  unfold HasDer FunLim
  intro ε hε
  -- Get the delta from the slope limit.
  obtain ⟨δ, hδ, hball⟩ := ht ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x _ hne hdist
  -- The slope at x is within ε of d.
  have h1 : dist (slope f x₀ x) d < ε :=
    hball (Set.mem_compl_singleton_iff.mpr hne) (by rw [Real.dist_eq]; exact hdist)
  -- Identify the slope with the difference quotient.
  have h2 : slope f x₀ x = (f x - f x₀) / (x - x₀) := by
    first
      | rw [slope_def_field]
      | simp [slope, div_eq_inv_mul, vsub_eq_sub, smul_eq_mul]
  rw [h2, Real.dist_eq] at h1
  exact h1

theorem t4_7_3 (n : ℕ) (c : ℕ → ℝ) (a x : ℝ) : HasDer Set.univ (fun x => ∑ k ∈ Finset.range (n + 2), c k / (k.factorial : ℝ) * (x - a) ^ k) x (∑ k ∈ Finset.range (n + 1), c (k + 1) / (k.factorial : ℝ) * (x - a) ^ k) := by
  -- Each term c(k+1)/(k+1)! * (y-a)^(k+1) has derivative c(k+1)/k! * (y-a)^k.
  have hterm : ∀ k : ℕ, ∀ y : ℝ,
      HasDerivAt (fun y => c (k + 1) / ((k + 1).factorial : ℝ) * (y - a) ^ (k + 1))
        (c (k + 1) / (k.factorial : ℝ) * (y - a) ^ k) y := by
    intro k y
    -- The power (y-a)^(k+1) has derivative (k+1)*(y-a)^k, via the shift y ↦ y - a.
    have hp : HasDerivAt (fun y : ℝ => (y - a) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (y - a) ^ k) y := by
      have h0 : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (y - a) ^ (k + 1 - 1)) (y - a) :=
        hasDerivAt_pow (k + 1) (y - a)
      have h1 := h0.comp_sub_const y a
      simpa using h1
    -- Multiply by the constant c(k+1)/(k+1)! and match the derivative.
    refine (hp.const_mul (c (k + 1) / ((k + 1).factorial : ℝ))).congr_deriv ?_
    -- Cancel (k+1) against (k+1)! = (k+1) * k!.
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    try ring
  -- Sums of differentiable terms are differentiable, with the sum of derivatives.
  have hsum : ∀ m : ℕ, ∀ y : ℝ,
      HasDerivAt (fun y => ∑ k ∈ Finset.range m, c (k + 1) / ((k + 1).factorial : ℝ) * (y - a) ^ (k + 1))
        (∑ k ∈ Finset.range m, c (k + 1) / (k.factorial : ℝ) * (y - a) ^ k) y := by
    intro m y
    induction m with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact hasDerivAt_const y 0
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hterm m y)
  -- Reduce the goal to a derivative statement at x.
  refine hasDer_of_hasDerivAt_univ _ _ _ ?_
  -- Split off the k = 0 term, which is constant.
  have hfun : (fun x : ℝ => ∑ k ∈ Finset.range (n + 2), c k / (k.factorial : ℝ) * (x - a) ^ k)
      = fun x => (∑ k ∈ Finset.range (n + 1), c (k + 1) / ((k + 1).factorial : ℝ) * (x - a) ^ (k + 1))
          + c 0 / ((0 : ℕ).factorial : ℝ) * (x - a) ^ 0 := by
    funext x
    rw [show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ']
  -- The constant term has derivative zero.
  have hconst : HasDerivAt (fun x : ℝ => c 0 / ((0 : ℕ).factorial : ℝ) * (x - a) ^ 0) 0 x := by
    simpa using hasDerivAt_const x (c 0)
  -- Combine the derivative of the shifted sum with the constant term.
  have h2 := (hsum (n + 1) x).add hconst
  rw [add_zero] at h2
  rw [hfun]
  exact h2
end P_t4_7_3
alias t4_7_3 := P_t4_7_3.t4_7_3

/- 4.7.0a: Derivative of the Taylor sum in its centre -/
namespace P_t4_7_0a
theorem t4_7_0a (n : ℕ) (I : Set ℝ) (F : ℕ → ℝ → ℝ) (x t : ℝ) (ht : t ∈ I) (hF : ∀ k ≤ n, HasDer I (F k) t (F (k + 1) t)) : HasDer I (fun s => ∑ k ∈ Finset.range (n + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k) t (F (n + 1) t / (n.factorial : ℝ) * (x - t) ^ n) := by
  induction n with
  | zero =>
      rw [t4_1_0w]
      have hzero : HasDerivWithinAt (F 0) (F 1 t) I t :=
        (t4_1_0w I (F 0) t (F 1 t)).mp (hF 0 (by omega))
      simpa [Finset.sum_range_succ] using hzero
  | succ n ih =>
      -- Induction hypothesis: the Taylor sum of order n has derivative F (n+1) t / n! * (x-t)^n at t.
      have hprev : HasDer I
          (fun s => ∑ k ∈ Finset.range (n + 1),
            F k s / (k.factorial : ℝ) * (x - s) ^ k)
          t (F (n + 1) t / (n.factorial : ℝ) * (x - t) ^ n) :=
        ih (fun k hk => hF k (by omega))
      have hprev' := (t4_1_0w I _ t _).mp hprev
      -- The next coefficient function F (n+1) has derivative F (n+2) t at t.
      have hF' : HasDerivWithinAt (F (n + 1)) (F (n + 1 + 1) t) I t :=
        (t4_1_0w I (F (n + 1)) t (F (n + 1 + 1) t)).mp (hF (n + 1) (by omega))
      -- The map s ↦ x - s has derivative -1.
      have hlinear : HasDerivWithinAt (fun s : ℝ => x - s) (-1) I t :=
        (hasDerivWithinAt_id t I).const_sub x
      -- The power (x - s)^(n+1) has derivative (n+1) (x-t)^n * (-1).
      have hpower : HasDerivWithinAt (fun s : ℝ => (x - s) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (x - t) ^ n * (-1)) I t :=
        hlinear.pow (n + 1)
      -- Product rule for the new term F (n+1) s / (n+1)! * (x-s)^(n+1).
      have hterm : HasDerivWithinAt
          (fun s => F (n + 1) s / (Nat.factorial (n + 1) : ℝ) * (x - s) ^ (n + 1))
          (F (n + 1 + 1) t / (Nat.factorial (n + 1) : ℝ) * (x - t) ^ (n + 1)
            + F (n + 1) t / (Nat.factorial (n + 1) : ℝ)
              * (((n + 1 : ℕ) : ℝ) * (x - t) ^ n * (-1))) I t :=
        (hF'.div_const (Nat.factorial (n + 1) : ℝ)).mul hpower
      -- Splitting off the last term of the sum of order n+1.
      have hsum : ∀ s, ∑ k ∈ Finset.range (n + 1 + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k
          = (∑ k ∈ Finset.range (n + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k)
            + F (n + 1) s / (Nat.factorial (n + 1) : ℝ) * (x - s) ^ (n + 1) := by
        intro s
        rw [Finset.sum_range_succ]
      have hfun : (fun s => ∑ k ∈ Finset.range (n + 1 + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k)
          = fun s => (∑ k ∈ Finset.range (n + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k)
            + F (n + 1) s / (Nat.factorial (n + 1) : ℝ) * (x - s) ^ (n + 1) :=
        funext hsum
      refine (t4_1_0w I _ t _).mpr ?_
      rw [hfun]
      -- Add the two derivatives, then check the resulting coefficient identity.
      refine (hprev'.add hterm).congr_deriv ?_
      -- Express (n+1)! as (n+1) * n!.
      have hn1 : ((Nat.factorial (n + 1)) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      -- The two F (n+1) t terms cancel, leaving F (n+2) t / (n+1)! * (x-t)^(n+1).
      rw [hn1]
      push_cast
      field_simp
      ring
end P_t4_7_0a
alias t4_7_0a := P_t4_7_0a.t4_7_0a

/- 4.7.0b: Derivative of (x - s)^(n+1) -/
namespace P_t4_7_0b
theorem t4_7_0b (n : ℕ) (I : Set ℝ) (x t : ℝ) : HasDer I (fun s => (x - s) ^ (n + 1)) t (-(((n : ℝ) + 1) * (x - t) ^ n)) := by
  apply (t4_1_0w I (fun s => (x - s) ^ (n + 1)) t
    (-(((n : ℝ) + 1) * (x - t) ^ n))).2
  -- The inner function s ↦ x - s has derivative -1 at t.
  have h : HasDerivAt (fun s : ℝ => x - s) (-1) t :=
    (hasDerivAt_id t).const_sub x
  -- Raising to the power n+1 gives the chain-rule derivative (n+1) * (x - t)^n * (-1).
  have hp := h.pow (n + 1)
  -- Simplify the coefficient to -((n+1) * (x - t)^n).
  have h' : HasDerivAt (fun s : ℝ => (x - s) ^ (n + 1))
      (-(((n : ℝ) + 1) * (x - t) ^ n)) t :=
    hp.congr_deriv (by
      rw [Nat.add_sub_cancel]
      push_cast
      ring)
  -- A derivative at a point gives the derivative within the set I.
  exact h'.hasDerivWithinAt
end P_t4_7_0b
alias t4_7_0b := P_t4_7_0b.t4_7_0b

/- 4.7.4: Taylor's theorem with Lagrange's remainder -/
namespace P_t4_7_4
theorem t4_7_4 (n : ℕ) (I : Set ℝ) (hI : IsInterval I) (F : ℕ → ℝ → ℝ) (hF : ∀ k ≤ n, ∀ x ∈ I, HasDer I (F k) x (F (k + 1) x)) (a x : ℝ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) : ∃ ξ ∈ Set.Ioo (min a x) (max a x), F 0 x = ∑ k ∈ Finset.range (n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k + F (n + 1) ξ / ((n + 1).factorial : ℝ) * (x - a) ^ (n + 1) := by
  -- Let u and v be the smaller and larger of a and x.
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min a x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = max a x := ⟨_, rfl⟩

  -- Both endpoints lie in I.
  have huI : u ∈ I := by
    rw [hu]
    rcases le_total a x with h | h
    · rw [min_eq_left h]; exact ha
    · rw [min_eq_right h]; exact hx
  have hvI : v ∈ I := by
    rw [hv]
    rcases le_total a x with h | h
    · rw [max_eq_right h]; exact hx
    · rw [max_eq_left h]; exact ha

  -- The endpoints are distinct, so the interval is nondegenerate.
  have hab : u < v := by
    rw [hu, hv]
    rcases le_total a x with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact lt_of_le_of_ne h (Ne.symm hne)
    · rw [min_eq_right h, max_eq_left h]
      exact lt_of_le_of_ne h hne

  -- The closed interval between u and v lies in I.
  have hsub : Set.Icc u v ⊆ I := fun z hz => hI u huI v hvI z hz.1 hz.2

  -- The polynomial expression φ and the power expression ψ, with their derivatives.
  let φ : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (n + 1), F k s / (k.factorial : ℝ) * (x - s) ^ k
  let ψ : ℝ → ℝ := fun s => (x - s) ^ (n + 1)
  let P : ℝ := ∑ k ∈ Finset.range (n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k
  let dφ : ℝ → ℝ := fun s => F (n + 1) s / (n.factorial : ℝ) * (x - s) ^ n
  let dψ : ℝ → ℝ := fun s => -(((n : ℝ) + 1) * (x - s) ^ n)

  -- φ and ψ have the stated derivatives at every point of I.
  have hφder : ∀ y ∈ I, HasDer I φ y (dφ y) := by
    intro y hy
    dsimp [φ, dφ]
    apply t4_7_0a n I F x y hy
    intro k hk
    exact hF k hk y hy
  have hψder : ∀ y ∈ I, HasDer I ψ y (dψ y) := by
    intro y hy
    dsimp [ψ, dψ]
    exact t4_7_0b n I x y

  -- φ and ψ are continuous on the closed interval between u and v.
  have hφcont : ContOn (Set.Icc u v) φ := by
    intro y hy
    exact (t4_1_0m I (Set.Icc u v) hsub φ y (dφ y)).1
      (t4_1_2 I φ y (dφ y) (hφder y (hsub hy)))
  have hψcont : ContOn (Set.Icc u v) ψ := by
    intro y hy
    exact (t4_1_0m I (Set.Icc u v) hsub ψ y (dψ y)).1
      (t4_1_2 I ψ y (dψ y) (hψder y (hsub hy)))

  -- The derivatives hold on the open interval as derivatives on the closed interval.
  have hφderJ : ∀ y ∈ Set.Ioo u v, HasDer (Set.Icc u v) φ y (dφ y) := by
    intro y hy
    apply (t4_1_0m I (Set.Icc u v) hsub φ y (dφ y)).2
    exact hφder y (hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  have hψderJ : ∀ y ∈ Set.Ioo u v, HasDer (Set.Icc u v) ψ y (dψ y) := by
    intro y hy
    apply (t4_1_0m I (Set.Icc u v) hsub ψ y (dψ y)).2
    exact hψder y (hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩)

  -- Points strictly between u and v are different from x, since x is an endpoint.
  have hyx_all : ∀ y ∈ Set.Ioo u v, y ≠ x := by
    intro y hy
    rw [hu, hv] at hy
    rcases le_total a x with h | h
    · rw [min_eq_left h, max_eq_right h] at hy
      exact ne_of_lt hy.2
    · rw [min_eq_right h, max_eq_left h] at hy
      exact ne_of_gt hy.1

  -- The derivative of ψ does not vanish on the open interval.
  have hψnonzero : ∀ y ∈ Set.Ioo u v, dψ y ≠ 0 := by
    intro y hy
    have hyx := hyx_all y hy
    have hcoef : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show -(((n : ℝ) + 1) * (x - y) ^ n) ≠ 0
    exact neg_ne_zero.mpr
      (mul_ne_zero hcoef.ne' (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hyx))))

  -- Values of φ and ψ at x and a.
  have hφx : φ x = F 0 x := by
    dsimp [φ]
    rw [Finset.sum_range_succ']
    simp
  have hφa : φ a = P := by
    rfl
  have hψx : ψ x = 0 := by
    dsimp [ψ]
    simp
  have hψa : ψ a = (x - a) ^ (n + 1) := by
    rfl

  -- The power (x - a)^(n+1) is nonzero.
  have hH : (x - a) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr hne)

  -- Apply Cauchy's mean value theorem on [u, v].
  obtain ⟨_, ξ, hξ, heq⟩ :=
    t4_4_1 u v hab φ ψ dφ dψ hφcont hψcont hφderJ hψderJ hψnonzero

  -- The Cauchy quotient at ξ simplifies to -F(n+1) ξ / (n+1)!.
  have hξx := hyx_all ξ hξ
  have hquot : dφ ξ / dψ ξ = -(F (n + 1) ξ / ((n + 1).factorial : ℝ)) := by
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hc : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hpow : (x - ξ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hξx))
    show (F (n + 1) ξ / (n.factorial : ℝ) * (x - ξ) ^ n) / (-(((n : ℝ) + 1) * (x - ξ) ^ n))
      = -(F (n + 1) ξ / ((n + 1).factorial : ℝ))
    rw [Nat.factorial_succ]
    push_cast
    field_simp

  have heq' : -(F (n + 1) ξ / ((n + 1).factorial : ℝ)) = (φ v - φ u) / (ψ v - ψ u) :=
    hquot.symm.trans heq

  -- Turn the Cauchy identity into the Taylor identity, in either order of a and x.
  have hfin : F 0 x - P = F (n + 1) ξ / ((n + 1).factorial : ℝ) * (x - a) ^ (n + 1) := by
    rcases le_total a x with h | h
    · have hu' : u = a := by rw [hu, min_eq_left h]
      have hv' : v = x := by rw [hv, max_eq_right h]
      rw [hu', hv', hφx, hφa, hψx, hψa] at heq'
      have hd : (0 - (x - a) ^ (n + 1)) ≠ 0 := by
        rw [zero_sub]; exact neg_ne_zero.mpr hH
      rw [eq_div_iff hd] at heq'
      linear_combination -heq'
    · have hu' : u = x := by rw [hu, min_eq_right h]
      have hv' : v = a := by rw [hv, max_eq_left h]
      rw [hu', hv', hφx, hφa, hψx, hψa] at heq'
      have hd : ((x - a) ^ (n + 1) - 0) ≠ 0 := by
        rw [sub_zero]; exact hH
      rw [eq_div_iff hd] at heq'
      linear_combination heq'

  -- Conclude with the point ξ between min a x and max a x.
  have hξ' : ξ ∈ Set.Ioo (min a x) (max a x) := by
    rw [← hu, ← hv]
    exact hξ
  refine ⟨ξ, hξ', ?_⟩
  show F 0 x = P + F (n + 1) ξ / ((n + 1).factorial : ℝ) * (x - a) ^ (n + 1)
  linarith [hfin]
end P_t4_7_4
alias t4_7_4 := P_t4_7_4.t4_7_4

/- 4.7.0c: Derivative of the remainder -/
namespace P_t4_7_0c
theorem t4_7_0c (n : ℕ) (I : Set ℝ) (F : ℕ → ℝ → ℝ) (a x : ℝ) (h : HasDer I (F 0) x (F 1 x)) : HasDer I (fun t => F 0 t - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (t - a) ^ k) x (F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) := by
  let P : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (t - a) ^ k
  let D : ℝ :=
    ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k
  -- The given derivative is a derivative within I.
  have hF : HasDerivWithinAt (F 0) (F 1 x) I x :=
    (t4_1_0w I (F 0) x (F 1 x)).mp h
  -- The polynomial has its stated derivative on the whole real line.
  have hP_univ : HasDerivWithinAt P D Set.univ x := by
    simpa [P, D] using
      (t4_1_0w Set.univ
        (fun t => ∑ k ∈ Finset.range (n + 2),
          F k a / (k.factorial : ℝ) * (t - a) ^ k)
        x
        (∑ k ∈ Finset.range (n + 1),
          F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k)).mp
        (t4_7_3 n (fun k => F k a) a x)
  -- The polynomial derivative also holds within I.
  have hP : HasDerivWithinAt P D I x :=
    hP_univ.mono (Set.subset_univ I)
  -- Subtracting the derivatives gives the derivative of the remainder.
  have hsub : HasDerivWithinAt (fun t => F 0 t - P t) (F 1 x - D) I x :=
    hF.sub hP
  -- Rewrite the polynomial notation to match the required remainder.
  have hresult :
      HasDerivWithinAt
        (fun t => F 0 t -
          ∑ k ∈ Finset.range (n + 2),
            F k a / (k.factorial : ℝ) * (t - a) ^ k)
        (F 1 x -
          ∑ k ∈ Finset.range (n + 1),
            F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k)
        I x := by
    simpa [P, D] using hsub
  exact
    (t4_1_0w I
      (fun t => F 0 t -
        ∑ k ∈ Finset.range (n + 2),
          F k a / (k.factorial : ℝ) * (t - a) ^ k)
      x
      (F 1 x -
        ∑ k ∈ Finset.range (n + 1),
          F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k)).mpr hresult
end P_t4_7_0c
alias t4_7_0c := P_t4_7_0c.t4_7_0c

/- 4.7.0d: Integrating a bound -/
namespace P_t4_7_0d
theorem t4_7_0d (I : Set ℝ) (hI : IsInterval I) (R R' : ℝ → ℝ) (a δ ε : ℝ) (m : ℕ) (ha : a ∈ I) (hδ : 0 < δ) (hε : 0 ≤ ε) (hd : ∀ t ∈ I, |t - a| < δ → HasDer I R t (R' t)) (h0 : R a = 0) (hb : ∀ t ∈ I, |t - a| < δ → |R' t| ≤ ε * |t - a| ^ m) : ∀ x ∈ I, |x - a| < δ → |R x| ≤ ε * |x - a| ^ (m + 1) := by
  intro x hx hxδ
  by_cases hxa : x = a
  · -- If x = a, both sides vanish since R a = 0.
    rw [hxa, h0]
    simp
  · -- The set J = {t ∈ I | |t - a| < δ} is an interval.
    have hJI : IsInterval {t | t ∈ I ∧ |t - a| < δ} := by
      intro u hu v hv z huz hzv
      obtain ⟨huI, hua⟩ := hu
      obtain ⟨hvI, hva⟩ := hv
      have h1 := abs_lt.mp hua
      have h2 := abs_lt.mp hva
      exact ⟨hI u huI v hvI z huz hzv,
        abs_lt.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩⟩
    -- J is contained in I.
    have hJsub : {t | t ∈ I ∧ |t - a| < δ} ⊆ I := fun t ht => ht.1
    -- The derivative of R on J is the same as on I.
    have hdJ : ∀ t ∈ {t | t ∈ I ∧ |t - a| < δ},
        HasDer {t | t ∈ I ∧ |t - a| < δ} R t (R' t) := by
      intro t ht
      exact (t4_1_0m I _ hJsub R t (R' t)).2 (hd t ht.1 ht.2)
    have hxJ : x ∈ {t | t ∈ I ∧ |t - a| < δ} := ⟨hx, hxδ⟩
    have haJ : a ∈ {t | t ∈ I ∧ |t - a| < δ} :=
      ⟨ha, by rw [sub_self, abs_zero]; exact hδ⟩
    -- The mean value theorem gives a point between x and a.
    have hmean_exists :
        ∃ ξ ∈ Set.Ioo (min x a) (max x a), R x - R a = R' ξ * (x - a) :=
      t4_3_4i _ hJI R R' hdJ x a hxJ haJ hxa
    obtain ⟨ξ, hξ, hmean⟩ := hmean_exists
    -- The intermediate point belongs to I.
    have hξI : ξ ∈ I := by
      by_cases hle : x ≤ a
      · have hleft : x < ξ := by
          simpa [min_eq_left hle] using hξ.1
        have hright : ξ < a := by
          simpa [max_eq_right hle] using hξ.2
        exact hI x hx a ha ξ (le_of_lt hleft) (le_of_lt hright)
      · have hax : a < x := lt_of_not_ge hle
        have hleft : a < ξ := by
          simpa [min_eq_right (le_of_lt hax)] using hξ.1
        have hright : ξ < x := by
          simpa [max_eq_left (le_of_lt hax)] using hξ.2
        exact hI a ha x hx ξ (le_of_lt hleft) (le_of_lt hright)
    -- The distance from ξ to a is at most the distance from x to a.
    have hdist : |ξ - a| ≤ |x - a| := by
      by_cases hle : x ≤ a
      · have hleft : x < ξ := by
          simpa [min_eq_left hle] using hξ.1
        have hright : ξ < a := by
          simpa [max_eq_right hle] using hξ.2
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hright)),
          abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · have hax : a < x := lt_of_not_ge hle
        have hleft : a < ξ := by
          simpa [min_eq_right (le_of_lt hax)] using hξ.1
        have hright : ξ < x := by
          simpa [max_eq_left (le_of_lt hax)] using hξ.2
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hleft)),
          abs_of_nonneg (sub_nonneg.mpr (le_of_lt hax))]
        linarith
    -- The intermediate point lies within the neighborhood.
    have hξδ : |ξ - a| < δ := lt_of_le_of_lt hdist hxδ
    -- The bound on R' applies at the intermediate point.
    have hbnd : |R' ξ| ≤ ε * |ξ - a| ^ m :=
      hb ξ hξI hξδ
    -- The power of the intermediate distance is at most the power at x.
    have hpow : |ξ - a| ^ m ≤ |x - a| ^ m := by
      gcongr
    -- Since R a = 0, the mean value identity gives R x = R' ξ * (x - a).
    have heq : R x = R' ξ * (x - a) := by
      linarith [hmean, h0]
    -- Multiply the derivative bound by the distance |x - a|.
    have hprod :
        |R' ξ| * |x - a| ≤ (ε * |x - a| ^ m) * |x - a| := by
      calc
        |R' ξ| * |x - a| ≤ (ε * |ξ - a| ^ m) * |x - a| :=
          mul_le_mul_of_nonneg_right hbnd (abs_nonneg (x - a))
        _ ≤ (ε * |x - a| ^ m) * |x - a| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hε) (abs_nonneg (x - a))
    -- Take absolute values in the mean value identity.
    have habs : |R x| = |R' ξ| * |x - a| := by
      rw [heq, abs_mul]
    calc
      |R x| = |R' ξ| * |x - a| := habs
      _ ≤ (ε * |x - a| ^ m) * |x - a| := hprod
      _ = ε * |x - a| ^ (m + 1) := by
        rw [pow_succ]
        ring
end P_t4_7_0d
alias t4_7_0d := P_t4_7_0d.t4_7_0d

/- 4.7.0e: One step of Peano's remainder -/
namespace P_t4_7_0e
theorem t4_7_0e (I : Set ℝ) (hI : IsInterval I) (R R' : ℝ → ℝ) (a r : ℝ) (m : ℕ) (ha : a ∈ I) (hr : 0 < r) (hd : ∀ t ∈ I, |t - a| < r → HasDer I R t (R' t)) (h0 : R a = 0) (h0' : R' a = 0) (hl : FunLim I (fun x => R' x / (x - a) ^ m) a 0) : FunLim I (fun x => R x / (x - a) ^ (m + 1)) a 0 := by
  unfold FunLim at hl ⊢
  -- Fix a target accuracy ε > 0.
  intro ε hε
  -- Use hl with ε/2 to get a neighbourhood radius δ₁ where |R'(t)/(t-a)^m| is small.
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hl (ε / 2) (by linarith)
  -- Take the radius min δ₁ r so that both the differentiability and the bound apply.
  have hδpos : 0 < min δ₁ r := lt_min hδ₁pos hr
  -- Step 1: show |R'(t)| ≤ (ε/2) |t-a|^m near a.
  have hb : ∀ t ∈ I, |t - a| < min δ₁ r → |R' t| ≤ ε / 2 * |t - a| ^ m := by
    intro t ht htd
    have htδ : |t - a| < δ₁ := lt_of_lt_of_le htd (min_le_left _ _)
    by_cases hta : t = a
    · -- At t = a, R' a = 0, so both sides are handled directly.
      rw [hta, h0', sub_self, abs_zero]
      exact mul_nonneg (by linarith) (pow_nonneg (le_refl (0:ℝ)) _)
    · -- For t ≠ a, write R' t = (R' t / (t-a)^m) * (t-a)^m and bound the quotient.
      have hpow : (t - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hta)
      have hq := hδ₁ t ht hta htδ
      simp only [sub_zero] at hq
      have hR : R' t / (t - a) ^ m * (t - a) ^ m = R' t := by field_simp
      have habs : |R' t| = |R' t / (t - a) ^ m| * |t - a| ^ m := by
        rw [← abs_pow, ← abs_mul, hR]
      rw [habs]
      exact mul_le_mul_of_nonneg_right hq.le (pow_nonneg (abs_nonneg _) _)
  -- Step 2: differentiability of R on the small neighbourhood.
  have hd' : ∀ t ∈ I, |t - a| < min δ₁ r → HasDer I R t (R' t) :=
    fun t ht htd => hd t ht (lt_of_lt_of_le htd (min_le_right _ _))
  -- Step 3: apply the earlier theorem to get |R x| ≤ (ε/2) |x-a|^(m+1).
  have key := t4_7_0d I hI R R' a (min δ₁ r) (ε / 2) m ha hδpos (by linarith) hd' h0 hb
  refine ⟨min δ₁ r, hδpos, ?_⟩
  intro x hx hxne hxd
  show |R x / (x - a) ^ (m + 1) - 0| < ε
  have hmain := key x hx hxd
  -- Step 4: divide by (x-a)^(m+1); the case x = a is trivial since the quotient is 0.
  by_cases hxa : x = a
  · have hz : (x - a) ^ (m + 1) = 0 := by
      rw [hxa, sub_self]
      exact zero_pow (Nat.succ_ne_zero m)
    rw [hz, div_zero, sub_zero, abs_zero]
    exact hε
  · -- For x ≠ a, |R x / (x-a)^(m+1)| = |R x| / |x-a|^(m+1) ≤ ε/2 < ε.
    have hne' : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hP : 0 < |x - a| ^ (m + 1) := pow_pos (abs_pos.mpr hne') _
    rw [sub_zero, abs_div, abs_pow, div_lt_iff₀ hP]
    nlinarith [mul_pos hε hP]
end P_t4_7_0e
alias t4_7_0e := P_t4_7_0e.t4_7_0e

/- 4.7.6a: Peano's remainder for n = 1 -/
namespace P_t4_7_6a
theorem t4_7_6a (I : Set ℝ) (a : ℝ) (F : ℕ → ℝ → ℝ) (h : HasDer I (F 0) a (F 1 a)) : FunLim I (fun x => (F 0 x - ∑ k ∈ Finset.range 2, F k a / (k.factorial : ℝ) * (x - a) ^ k) / (x - a) ^ 1) a 0 := by
  -- Unfold the definitions of the difference-quotient limit and of the goal.
  unfold HasDer FunLim at h
  unfold FunLim
  intro ε hε
  -- Use the hypothesis that the difference quotient tends to F 1 a.
  obtain ⟨δ, hδ, hder⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hxI hne hdist
  -- Expand the finite sum of the Taylor polynomial of degree 1.
  have hsum :
      (∑ k ∈ Finset.range 2, F k a / (k.factorial : ℝ) * (x - a) ^ k) =
        F 0 a + F 1 a * (x - a) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  -- Show x - a is nonzero so that we can clear denominators.
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hne
  -- Rewrite the remainder quotient as the difference quotient minus the slope.
  have hquot :
      (F 0 x - ∑ k ∈ Finset.range 2, F k a / (k.factorial : ℝ) * (x - a) ^ k) /
          (x - a) ^ 1 =
        (F 0 x - F 0 a) / (x - a) - F 1 a := by
    rw [hsum, pow_one]
    field_simp <;> ring
  -- The hypothesis gives the bound for the difference quotient minus the slope.
  have h2 : |(F 0 x - F 0 a) / (x - a) - F 1 a| < ε := hder x hxI hne hdist
  -- Put the goal in explicit form, then rewrite with the quotient identity.
  show |(F 0 x - ∑ k ∈ Finset.range 2, F k a / (k.factorial : ℝ) * (x - a) ^ k) /
      (x - a) ^ 1 - 0| < ε
  rw [hquot, sub_zero]
  exact h2
end P_t4_7_6a
alias t4_7_6a := P_t4_7_6a.t4_7_6a

/- 4.7.6b: Peano's remainder, induction step -/
namespace P_t4_7_6b
theorem t4_7_6b (n : ℕ) (I : Set ℝ) (hI : IsInterval I) (a r : ℝ) (ha : a ∈ I) (hr : 0 < r) (F : ℕ → ℝ → ℝ) (hF : ∀ x ∈ I, |x - a| < r → HasDer I (F 0) x (F 1 x)) (ih : FunLim I (fun x => (F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) / (x - a) ^ n) a 0) : FunLim I (fun x => (F 0 x - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (x - a) ^ k) / (x - a) ^ (n + 1)) a 0 := by
  -- At the point a, only the constant term of the first sum survives.
  have hs0 : ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (a - a) ^ k = F 0 a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hne
      rw [sub_self, zero_pow hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (show 0 < n + 2 by omega)) h

  -- At the point a, only the constant term of the second sum survives.
  have hs1 : ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (a - a) ^ k = F 1 a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hne
      rw [sub_self, zero_pow hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (show 0 < n + 1 by omega)) h

  -- The remainder R vanishes at a.
  have h0 : (fun x => F 0 x - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (x - a) ^ k) a = 0 := by
    show F 0 a - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (a - a) ^ k = 0
    rw [hs0, sub_self]

  -- The derivative R' vanishes at a.
  have h0' : (fun x => F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) a = 0 := by
    show F 1 a - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (a - a) ^ k = 0
    rw [hs1, sub_self]

  -- Near a, R has derivative R' (the Taylor remainder derivative theorem).
  have hd : ∀ t ∈ I, |t - a| < r → HasDer I (fun x => F 0 x - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (x - a) ^ k) t ((fun x => F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) t) := by
    intro t ht htr
    exact t4_7_0c n I F a t (hF t ht htr)

  -- The induction hypothesis gives the required limit for R' / (x - a)^n.
  have hl : FunLim I (fun x => (fun x => F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) x / (x - a) ^ n) a 0 := by
    exact ih

  -- Apply the general lemma with m = n to get the limit for R / (x - a)^(n + 1).
  exact t4_7_0e I hI (fun x => F 0 x - ∑ k ∈ Finset.range (n + 2), F k a / (k.factorial : ℝ) * (x - a) ^ k) (fun x => F 1 x - ∑ k ∈ Finset.range (n + 1), F (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) a r n ha hr hd h0 h0' hl
end P_t4_7_6b
alias t4_7_6b := P_t4_7_6b.t4_7_6b

/- 4.7.6: Taylor's theorem with Peano's remainder -/
namespace P_t4_7_6
theorem t4_7_6 (n : ℕ) (hn : 1 ≤ n) (I : Set ℝ) (hI : IsInterval I) (a r : ℝ) (ha : a ∈ I) (hr : 0 < r) (F : ℕ → ℝ → ℝ) (hF : ∀ k, k + 1 < n → ∀ x ∈ I, |x - a| < r → HasDer I (F k) x (F (k + 1) x)) (hn' : HasDer I (F (n - 1)) a (F n a)) : FunLim I (fun x => (F 0 x - ∑ k ∈ Finset.range (n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k) / (x - a) ^ n) a 0 := by
  have aux : ∀ m : ℕ, ∀ G : ℕ → ℝ → ℝ,
      (∀ k, k + 1 < m + 1 → ∀ x ∈ I, |x - a| < r →
        HasDer I (G k) x (G (k + 1) x)) →
      HasDer I (G m) a (G (m + 1) a) →
      FunLim I
        (fun x => (G 0 x - ∑ k ∈ Finset.range (m + 2),
          G k a / (k.factorial : ℝ) * (x - a) ^ k) / (x - a) ^ (m + 1)) a 0 := by
    intro m
    induction m with
    | zero =>
        intro G hG hG'
        simpa using (t4_7_6a I a G hG')
    | succ m ih =>
        intro G hG hG'
        -- The induction hypothesis gives the remainder limit for the shifted sequence.
        have hshift : FunLim I
            (fun x => (G 1 x - ∑ k ∈ Finset.range (m + 2),
              G (k + 1) a / (k.factorial : ℝ) * (x - a) ^ k) /
              (x - a) ^ (m + 1)) a 0 := by
          apply ih (fun k => G (k + 1))
          · intro k hk x hx hxr
            apply hG (k + 1)
            · omega
            · exact hx
            · exact hxr
          · simpa using hG'
        -- The original derivative hypothesis supplies the local derivative needed.
        have hlocal : ∀ x ∈ I, |x - a| < r →
            HasDer I (G 0) x (G 1 x) := by
          intro x hx hxr
          exact hG 0 (by omega) x hx hxr
        exact t4_7_6b (m + 1) I hI a r ha hr G hlocal hshift
  cases n with
  | zero =>
      omega
  | succ m =>
      simpa using (aux m F hF hn')
end P_t4_7_6
alias t4_7_6 := P_t4_7_6.t4_7_6

/- 4.1.0: The course's derivative agrees with Mathlib's -/
namespace P_t4_1_0
theorem t4_1_0 (f : ℝ → ℝ) (x d : ℝ) : HasDer Set.univ f x d ↔ HasDerivAt f d x := by
  -- The course definition is equivalent to the epsilon-delta form with `dist` and the quotient written directly.
  have key : HasDer Set.univ f x d ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, y ≠ x → dist y x < δ →
        |(f y - f x) / (y - x) - d| < ε := by
    unfold HasDer FunLim
    constructor
    · -- The course limit gives the `dist` form, since `dist y x = |y - x|`.
      intro h ε hε
      obtain ⟨δ, hδ, h'⟩ := h ε hε
      refine ⟨δ, hδ, ?_⟩
      intro y hy hd
      have hd' : |y - x| < δ := by rw [Real.dist_eq] at hd; exact hd
      exact h' y (Set.mem_univ y) hy hd'
    · -- The `dist` form gives the course limit on the whole line.
      intro h ε hε
      obtain ⟨δ, hδ, h'⟩ := h ε hε
      refine ⟨δ, hδ, ?_⟩
      intro y _ hy hd
      have hd' : dist y x < δ := by rw [Real.dist_eq]; exact hd
      exact h' y hy hd'
  -- The slope of `f` at `x` is the course quotient.
  have e : ∀ y : ℝ, slope f x y = (f y - f x) / (y - x) := by
    intro y
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    ring
  -- Rewrite both sides into the forms that Mathlib and the course use.
  rw [key, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · -- A course-style limit gives convergence of the slopes on `{x}ᶜ`.
    intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hd
    have hy' : y ≠ x := by simpa using hy
    have h2 := h' y hy' hd
    rw [e y, Real.dist_eq]
    exact h2
  · -- Convergence of the slopes on `{x}ᶜ` gives the course-style limit.
    intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hd
    have hy' : y ∈ ({x}ᶜ : Set ℝ) := by simpa using hy
    have h2 := h' hy' hd
    rw [e y, Real.dist_eq] at h2
    exact h2
end P_t4_1_0
alias t4_1_0 := P_t4_1_0.t4_1_0

/- 4.1.4d: Derivative of a multiple -/
namespace P_t4_1_4d
theorem t4_1_4d (I : Set ℝ) (f : ℝ → ℝ) (x₀ c d : ℝ) (hf : HasDer I f x₀ d) : HasDer I (fun x => c * f x) x₀ (c * d) := by
  -- Adding a zero multiple of the identity gives the desired derivative.
  have hstep := t4_1_0n I f x₀ d c 0 hf
  simpa [HasDer, FunLim] using hstep
end P_t4_1_4d
alias t4_1_4d := P_t4_1_4d.t4_1_4d

/- 4.6.0k: An open interval near one of its ends -/
namespace P_t4_6_0k
theorem t4_6_0k (I : Set ℝ) (hI : IsInterval I) (ho : ∀ x ∈ I, ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ I) (p : Pt) (hp : ∀ x ∈ I, Pt.fin x ≠ p) (ha : GenAcc I p) : ∃ J : Set ℝ, J ⊆ I ∧ IsEnd J p ∧ ∃ δ > 0, ∀ x ∈ I, x ∈ Near p δ → x ∈ J := by
  -- Choose a point of the interval from the accumulation property.
  rcases ha 1 (by norm_num) with ⟨c, hcI, hcne, hcnear⟩
  cases p with
  | fin r =>
      -- The chosen point is distinct from the finite endpoint.
      have hcrne : c ≠ r := by
        intro h
        exact hcne (congrArg Pt.fin h)
      rcases lt_or_ge c r with hcr | hge
      · -- Points in the interval must lie below the endpoint.
        have hside : ∀ x, x ∈ I → x < r := by
          intro x hx
          by_contra hn
          have hrx : r ≤ x := not_lt.mp hn
          have hrI : r ∈ I := hI c hcI x hx r (le_of_lt hcr) hrx
          exact (hp r hrI) rfl
        refine ⟨Set.Ioo c r, ?_, ?_, ?_⟩
        · -- Points between c and r belong to I.
          intro y hy
          have hy1 : c < y := hy.1
          have hy2 : y < r := hy.2
          rcases ha (r - y) (by linarith) with ⟨x, hxI, hxne, hnear⟩
          change |x - r| < r - y at hnear
          have hlo : -(r - y) < x - r := (abs_lt.mp hnear).1
          have hyx : y < x := by linarith
          have hxr : x < r := hside x hxI
          exact hI c hcI x hxI y (le_of_lt hy1) (le_of_lt hyx)
        · -- This open interval has the required finite end.
          unfold IsEnd
          exact Or.inl ⟨c, r, hcr, rfl, Or.inr rfl⟩
        · -- Points sufficiently close to r lie between c and r.
          refine ⟨r - c, by linarith, ?_⟩
          intro x hx hxnear
          change |x - r| < r - c at hxnear
          have hlo : -(r - c) < x - r := (abs_lt.mp hxnear).1
          have hxr : x < r := hside x hx
          change c < x ∧ x < r
          constructor <;> linarith
      · -- In the other case, c lies above the endpoint.
        have hrc : r < c := by
          by_contra hn
          have hle : c ≤ r := not_lt.mp hn
          exact hcrne (le_antisymm hle hge)
        -- Points in the interval must lie above the endpoint.
        have hside : ∀ x, x ∈ I → r < x := by
          intro x hx
          by_contra hn
          have hxr : x ≤ r := not_lt.mp hn
          have hrI : r ∈ I := hI x hx c hcI r hxr (le_of_lt hrc)
          exact (hp r hrI) rfl
        refine ⟨Set.Ioo r c, ?_, ?_, ?_⟩
        · -- Points between r and c belong to I.
          intro y hy
          have hy1 : r < y := hy.1
          have hy2 : y < c := hy.2
          rcases ha (y - r) (by linarith) with ⟨x, hxI, hxne, hnear⟩
          change |x - r| < y - r at hnear
          have hhi : x - r < y - r := (abs_lt.mp hnear).2
          have hxy : x < y := by linarith
          have hxr : r < x := hside x hxI
          exact hI x hxI c hcI y (le_of_lt hxy) (le_of_lt hy2)
        · -- This open interval has the required finite end.
          unfold IsEnd
          exact Or.inl ⟨r, c, hrc, rfl, Or.inl rfl⟩
        · -- Points sufficiently close to r lie between r and c.
          refine ⟨c - r, by linarith, ?_⟩
          intro x hx hxnear
          change |x - r| < c - r at hxnear
          have hhi : x - r < c - r := (abs_lt.mp hxnear).2
          have hxr : r < x := hside x hx
          change r < x ∧ x < c
          constructor <;> linarith
  | top =>
      -- Points above c in the ray belong to I, using a point of I far to the right.
      refine ⟨Set.Ioi c, ?_, ?_, ?_⟩
      · intro y hy
        have hy' : c < y := hy
        have h1 : y ≤ |y| := le_abs_self y
        have h2 : 0 ≤ |c| := abs_nonneg c
        have hpos : 0 < 1 / (|y| + |c| + 2) := by positivity
        rcases ha (1 / (|y| + |c| + 2)) hpos with ⟨x, hxI, _, hnear⟩
        change 1 / (1 / (|y| + |c| + 2)) < x at hnear
        rw [one_div_one_div] at hnear
        have hyx : y ≤ x := by linarith
        exact hI c hcI x hxI y (le_of_lt hy') hyx
      · -- The ray has +∞ as its end.
        unfold IsEnd
        exact Or.inr (Or.inr ⟨c, rfl, rfl⟩)
      · -- A sufficiently large threshold puts points of I into the ray.
        refine ⟨1 / (|c| + 1), by positivity, ?_⟩
        intro x hx hxnear
        change 1 / (1 / (|c| + 1)) < x at hxnear
        rw [one_div_one_div] at hxnear
        change c < x
        have h1 : c ≤ |c| := le_abs_self c
        have h2 : 0 ≤ |c| := abs_nonneg c
        linarith
  | bot =>
      -- Points below c in the ray belong to I, using a point of I far to the left.
      refine ⟨Set.Iio c, ?_, ?_, ?_⟩
      · intro y hy
        have hy' : y < c := hy
        have h1 : -|y| ≤ y := neg_abs_le y
        have h2 : 0 ≤ |c| := abs_nonneg c
        have hpos : 0 < 1 / (|y| + |c| + 2) := by positivity
        rcases ha (1 / (|y| + |c| + 2)) hpos with ⟨x, hxI, _, hnear⟩
        change x < -(1 / (1 / (|y| + |c| + 2))) at hnear
        rw [one_div_one_div] at hnear
        have hxy : x ≤ y := by linarith
        exact hI x hxI c hcI y hxy (le_of_lt hy')
      · -- The ray has -∞ as its end.
        unfold IsEnd
        exact Or.inr (Or.inl ⟨c, rfl, rfl⟩)
      · -- A sufficiently large threshold puts points of I into the ray.
        refine ⟨1 / (|c| + 1), by positivity, ?_⟩
        intro x hx hxnear
        change x < -(1 / (1 / (|c| + 1))) at hxnear
        rw [one_div_one_div] at hxnear
        change x < c
        have h1 : -|c| ≤ c := neg_abs_le c
        have h2 : 0 ≤ |c| := abs_nonneg c
        linarith
end P_t4_6_0k
alias t4_6_0k := P_t4_6_0k.t4_6_0k

/- 4.6.1e: L'Hôpital's rule for 0/0 on any open interval -/
namespace P_t4_6_1e
-- Shrinking the radius keeps points inside the neighborhood: if |x - p| < a and a ≤ b, then |x - p| < b.
theorem t4_6_1e_near_mono (q : Pt) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (x : ℝ)
    (hx : x ∈ Near q a) : x ∈ Near q b := by
  -- The reciprocal of the larger radius is the smaller one.
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrec : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  cases q with
  | fin r =>
    change |x - r| < a at hx
    change |x - r| < b
    linarith
  | top =>
    change 1 / a < x at hx
    change 1 / b < x
    linarith
  | bot =>
    change x < -(1 / a) at hx
    change x < -(1 / b)
    linarith

theorem t4_6_1e (I : Set ℝ) (hI : IsInterval I) (ho : ∀ x ∈ I, ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ I) (p : Pt) (hp : ∀ x ∈ I, Pt.fin x ≠ p) (ha : GenAcc I p) (f g f' g' : ℝ → ℝ) (hdf : ∀ x ∈ I, HasDer I f x (f' x)) (hdg : ∀ x ∈ I, HasDer I g x (g' x)) (hg0 : ∀ x ∈ I, g x ≠ 0) (hg'0 : ∀ x ∈ I, g' x ≠ 0) (hf : GenLim I f p (.fin 0)) (hg : GenLim I g p (.fin 0)) (L : Pt) (h : GenLim I (fun x => f' x / g' x) p L) : GenLim I (fun x => f x / g x) p L := by
  -- Find an open interval end J ⊆ I that captures all points of I near p.
  obtain ⟨J, hJI, hend, δ₀, hδ₀, hnearJ⟩ := t4_6_0k I hI ho p hp ha

  -- The derivative of f on I restricts to J.
  have hdfJ : ∀ x ∈ J, HasDer J f x (f' x) := by
    intro x hx
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hdf x (hJI hx) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyne hdist
    exact hlim y (hJI hy) hyne hdist

  -- The derivative of g on I restricts to J.
  have hdgJ : ∀ x ∈ J, HasDer J g x (g' x) := by
    intro x hx
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hdg x (hJI hx) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyne hdist
    exact hlim y (hJI hy) hyne hdist

  -- g is nonzero on J.
  have hg0J : ∀ x ∈ J, g x ≠ 0 := by
    intro x hx
    exact hg0 x (hJI hx)

  -- g' is nonzero on J.
  have hg'0J : ∀ x ∈ J, g' x ≠ 0 := by
    intro x hx
    exact hg'0 x (hJI hx)

  -- The limit of f restricts to J.
  have hfJ : GenLim J f p (.fin 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hf ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hneq hnear
    exact hlim x (hJI hx) hneq hnear

  -- The limit of g restricts to J.
  have hgJ : GenLim J g p (.fin 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hg ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hneq hnear
    exact hlim x (hJI hx) hneq hnear

  -- The limit of f'/g' restricts to J.
  have hJ : GenLim J (fun x => f' x / g' x) p L := by
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hneq hnear
    exact hlim x (hJI hx) hneq hnear

  -- Apply L'Hôpital's rule on the open interval end J.
  have hres : GenLim J (fun x => f x / g x) p L :=
    t4_6_1 J p hend f g f' g' hdfJ hdgJ hg0J hg'0J hfJ hgJ L hJ

  -- Choose the radius min δ δ₀ for the limit on I.
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := hres ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, ?_⟩
  intro x hx hneq hnear

  -- Shrinking to min δ δ₀ puts x within δ₀ of p, so x lies in J.
  have hnear0 : x ∈ Near p δ₀ :=
    t4_6_1e_near_mono p (min δ δ₀) δ₀ (lt_min hδ hδ₀) (min_le_right δ δ₀) x hnear
  have hxJ : x ∈ J := hnearJ x hx hnear0

  -- Since min δ δ₀ ≤ δ, x is also within δ of p.
  have hnearδ : x ∈ Near p δ :=
    t4_6_1e_near_mono p (min δ δ₀) δ (lt_min hδ hδ₀) (min_le_left δ δ₀) x hnear

  -- Conclude from the limit on J.
  exact hlim x hxJ hneq hnearδ
end P_t4_6_1e
alias t4_6_1e := P_t4_6_1e.t4_6_1e

/- 4.6.2e: L'Hôpital's rule for infinite denominators on any open interval -/
namespace P_t4_6_2e
theorem t4_6_2e (I : Set ℝ) (hI : IsInterval I) (ho : ∀ x ∈ I, ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ I) (p : Pt) (hp : ∀ x ∈ I, Pt.fin x ≠ p) (ha : GenAcc I p) (f g f' g' : ℝ → ℝ) (hdf : ∀ x ∈ I, HasDer I f x (f' x)) (hdg : ∀ x ∈ I, HasDer I g x (g' x)) (hg0 : ∀ x ∈ I, g x ≠ 0) (hg'0 : ∀ x ∈ I, g' x ≠ 0) (hg : GenLim I (fun x => |g x|) p .top) (L : Pt) (h : GenLim I (fun x => f' x / g' x) p L) : GenLim I (fun x => f x / g x) p L := by
  -- Find an interval ending at the given point that contains all sufficiently near points of I.
  obtain ⟨J, hJI, hJend, δ0, hδ0, hnear⟩ :=
    t4_6_0k I hI ho p hp ha

  -- Restrict the derivative of f to the smaller interval.
  have hdfJ : ∀ x ∈ J, HasDer J f x (f' x) := by
    intro x hx
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hdf x (hJI hx) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyne hyclose
    exact hb y (hJI hy) hyne hyclose

  -- Restrict the derivative of g to the smaller interval.
  have hdgJ : ∀ x ∈ J, HasDer J g x (g' x) := by
    intro x hx
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hdg x (hJI hx) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyne hyclose
    exact hb y (hJI hy) hyne hyclose

  -- Restrict the nonvanishing assumptions to the smaller interval.
  have hg0J : ∀ x ∈ J, g x ≠ 0 := by
    intro x hx
    exact hg0 x (hJI hx)

  -- Restrict the derivative nonvanishing assumption to the smaller interval.
  have hg'0J : ∀ x ∈ J, g' x ≠ 0 := by
    intro x hx
    exact hg'0 x (hJI hx)

  -- Restrict the infinite-denominator limit to the smaller interval.
  have hgJ : GenLim J (fun x => |g x|) p .top := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hg ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxne hxnear
    exact hb x (hJI hx) hxne hxnear

  -- Restrict the derivative-ratio limit to the smaller interval.
  have hJ : GenLim J (fun x => f' x / g' x) p L := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxne hxnear
    exact hb x (hJI hx) hxne hxnear

  -- Apply L'Hôpital's rule on the interval with endpoint p.
  have hquotJ : GenLim J (fun x => f x / g x) p L :=
    t4_6_2 J p hJend f g f' g' hdfJ hdgJ hg0J hg'0J hgJ L hJ

  -- The reciprocal thresholds are ordered for the two infinite-point neighborhoods.
  intro ε hε
  obtain ⟨δJ, hδJ, hlimJ⟩ := hquotJ ε hε
  have hδ : 0 < min δJ δ0 := lt_min hδJ hδ0
  have hrecJ : 1 / δJ ≤ 1 / min δJ δ0 :=
    one_div_le_one_div_of_le hδ (min_le_left δJ δ0)
  have hrec0 : 1 / δ0 ≤ 1 / min δJ δ0 :=
    one_div_le_one_div_of_le hδ (min_le_right δJ δ0)

  -- Use the smaller neighborhood to transfer the limit back to I.
  refine ⟨min δJ δ0, hδ, ?_⟩
  intro x hx hxne hxnear
  have hxnearJ : x ∈ Near p δJ := by
    cases p with
    | fin r =>
        change |x - r| < min δJ δ0 at hxnear
        change |x - r| < δJ
        exact lt_of_lt_of_le hxnear (min_le_left δJ δ0)
    | top =>
        change 1 / min δJ δ0 < x at hxnear
        change 1 / δJ < x
        exact lt_of_le_of_lt hrecJ hxnear
    | bot =>
        change x < -(1 / min δJ δ0) at hxnear
        change x < -(1 / δJ)
        exact lt_of_lt_of_le hxnear (neg_le_neg hrecJ)
  have hxnear0 : x ∈ Near p δ0 := by
    cases p with
    | fin r =>
        change |x - r| < min δJ δ0 at hxnear
        change |x - r| < δ0
        exact lt_of_lt_of_le hxnear (min_le_right δJ δ0)
    | top =>
        change 1 / min δJ δ0 < x at hxnear
        change 1 / δ0 < x
        exact lt_of_le_of_lt hrec0 hxnear
    | bot =>
        change x < -(1 / min δJ δ0) at hxnear
        change x < -(1 / δ0)
        exact lt_of_lt_of_le hxnear (neg_le_neg hrec0)
  -- The neighborhood theorem places x in J.
  have hxJ : x ∈ J := hnear x hx hxnear0
  exact hlimJ x hxJ hxne hxnearJ
end P_t4_6_2e
alias t4_6_2e := P_t4_6_2e.t4_6_2e

/- 4.7.7: Higher derivative test for extrema -/
namespace P_t4_7_7
theorem t4_7_7 (n : ℕ) (hn : 1 ≤ n) (I : Set ℝ) (hI : IsInterval I) (a r : ℝ) (ha : a ∈ I) (hr : 0 < r) (F : ℕ → ℝ → ℝ) (hF : ∀ k, k + 1 < 2 * n → ∀ x ∈ I, |x - a| < r → HasDer I (F k) x (F (k + 1) x)) (hn' : HasDer I (F (2 * n - 1)) a (F (2 * n) a)) (h0 : ∀ k, 1 ≤ k → k < 2 * n → F k a = 0) : (0 < F (2 * n) a → ∃ δ > 0, ∀ x ∈ I, x ≠ a → |x - a| < δ → F 0 a < F 0 x) ∧ (F (2 * n) a < 0 → ∃ δ > 0, ∀ x ∈ I, x ≠ a → |x - a| < δ → F 0 x < F 0 a) := by
  -- The factorial of 2n is positive.
  have hfac : 0 < ((2 * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  -- Name the leading Taylor coefficient c = F(2n)(a) / (2n)!.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = F (2 * n) a / ((2 * n).factorial : ℝ) := ⟨_, rfl⟩
  -- The Taylor remainder quotient tends to 0 (by t4_7_6 with 2n in place of n).
  have ht := t4_7_6 (2 * n) (by omega) I hI a r ha hr F hF hn'
  -- All intermediate Taylor terms vanish, so the Taylor polynomial is F 0 a + c (x - a)^(2n).
  have hsum : ∀ x : ℝ,
      (∑ k ∈ Finset.range (2 * n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k) =
        F 0 a + c * (x - a) ^ (2 * n) := by
    intro x
    have hinner : (∑ k ∈ Finset.range (2 * n), F k a / (k.factorial : ℝ) * (x - a) ^ k) =
        F 0 a / ((Nat.factorial 0 : ℕ) : ℝ) * (x - a) ^ 0 := by
      apply Finset.sum_eq_single 0
      · intro b hb hne
        have hbpos : 1 ≤ b := by omega
        have hblt : b < 2 * n := Finset.mem_range.mp hb
        rw [h0 b hbpos hblt]
        simp
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [Finset.sum_range_succ, hinner, hc]
    simp
  -- Algebra: (A - (B + C p)) / p = (A - B) / p - C, for p ≠ 0.
  have key : ∀ A B C p : ℝ, p ≠ 0 → (A - (B + C * p)) / p = (A - B) / p - C := by
    intro A B C p hp
    have e : (A - (B + C * p)) / p = (A - B) / p - C * p / p := by ring
    rw [e, mul_div_assoc, div_self hp, mul_one]
  -- Algebra: A / p * p = A for p ≠ 0.
  have hdiv : ∀ A p : ℝ, p ≠ 0 → A / p * p = A := by
    intro A p hp
    field_simp
  -- For x ≠ a, the even power (x - a)^(2n) is strictly positive.
  have hposp : ∀ x : ℝ, x ≠ a → 0 < (x - a) ^ (2 * n) := by
    intro x hxne
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hsq : 0 < (x - a) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    rw [pow_mul]
    exact pow_pos hsq n
  -- Near a, the difference quotient is within any ε of c.
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ I, x ≠ a → |x - a| < δ →
      |(F 0 x - F 0 a) / (x - a) ^ (2 * n) - c| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := ht ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxne hd
    have h1 : |(F 0 x - ∑ k ∈ Finset.range (2 * n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k) /
        (x - a) ^ (2 * n) - 0| < ε := hH x hx hxne hd
    have hp : (x - a) ^ (2 * n) ≠ 0 := ne_of_gt (hposp x hxne)
    rw [hsum x, key (F 0 x) (F 0 a) c ((x - a) ^ (2 * n)) hp, sub_zero] at h1
    exact h1
  constructor
  · intro hlead
    -- A positive leading coefficient c.
    have hcpos : 0 < c := by
      rw [hc]
      exact div_pos hlead hfac
    obtain ⟨δ, hδ, hH⟩ := hnear c hcpos
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxne hd
    have h2 := hH x hx hxne hd
    have h3 : -c < (F 0 x - F 0 a) / (x - a) ^ (2 * n) - c := (abs_lt.mp h2).1
    have hq : 0 < (F 0 x - F 0 a) / (x - a) ^ (2 * n) := by linarith
    have hpow := hposp x hxne
    have hm := hdiv (F 0 x - F 0 a) ((x - a) ^ (2 * n)) (ne_of_gt hpow)
    have hpos := mul_pos hq hpow
    linarith
  · intro hlead
    -- A negative leading coefficient c.
    have hcneg : c < 0 := by
      rw [hc]
      exact div_neg_of_neg_of_pos hlead hfac
    obtain ⟨δ, hδ, hH⟩ := hnear (-c) (by linarith)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxne hd
    have h2 := hH x hx hxne hd
    have h3 : (F 0 x - F 0 a) / (x - a) ^ (2 * n) - c < -c := (abs_lt.mp h2).2
    have hq : (F 0 x - F 0 a) / (x - a) ^ (2 * n) < 0 := by linarith
    have hpow := hposp x hxne
    have hm := hdiv (F 0 x - F 0 a) ((x - a) ^ (2 * n)) (ne_of_gt hpow)
    have hneg := mul_neg_of_neg_of_pos hq hpow
    linarith
end P_t4_7_7
alias t4_7_7 := P_t4_7_7.t4_7_7

