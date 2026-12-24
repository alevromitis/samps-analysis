import AnalysisProofs.I.Definitions
import AnalysisProofs.I.Derivatives
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Inverse trigonometric and hyperbolic functions -/

open Course
set_option linter.all false

/- 5.1.1: Derivative of arctan -/
namespace P_t5_1_1
theorem t5_1_1 (y : ℝ) : HasDer Set.univ Real.arctan y (1 / (y ^ 2 + 1)) := by
  rw [t4_1_0]
  -- The cosine at arctan y is nonzero.
  have hcos : Real.cos (Real.arctan y) ≠ 0 :=
    ne_of_gt (Real.cos_arctan_pos y)
  -- Tangent has a nonzero derivative at arctan y.
  have htan :
      HasDerivAt Real.tan (1 / Real.cos (Real.arctan y) ^ 2) (Real.arctan y) :=
    Real.hasDerivAt_tan hcos
  have hnonzero : 1 / Real.cos (Real.arctan y) ^ 2 ≠ 0 := by
    apply div_ne_zero
    · norm_num
    · exact pow_ne_zero 2 hcos
  -- Tangent composed with arctan is locally the identity.
  have hleft : ∀ᶠ z : ℝ in nhds y, Real.tan (Real.arctan z) = z := by
    filter_upwards [] with z
    exact Real.tan_arctan z
  -- The local inverse theorem gives the derivative of arctan.
  have hd :
      HasDerivAt Real.arctan
        (1 / Real.cos (Real.arctan y) ^ 2)⁻¹ y :=
    HasDerivAt.of_local_left_inverse Real.continuousAt_arctan htan hnonzero hleft
  -- The inverse derivative simplifies to the required value.
  have hval :
      (1 / Real.cos (Real.arctan y) ^ 2)⁻¹ = 1 / (y ^ 2 + 1) := by
    calc
      (1 / Real.cos (Real.arctan y) ^ 2)⁻¹ =
          Real.cos (Real.arctan y) ^ 2 := by simp [one_div]
      _ = 1 / (1 + y ^ 2) := Real.cos_sq_arctan y
      _ = 1 / (y ^ 2 + 1) := by congr 1 <;> ring
  rw [hval] at hd
  exact hd
end P_t5_1_1
alias t5_1_1 := P_t5_1_1.t5_1_1

/- 5.1.3: Derivative of arcsin -/
namespace P_t5_1_3
theorem t5_1_3 (y : ℝ) (h₁ : -1 < y) (h₂ : y < 1) : HasDer Set.univ Real.arcsin y (1 / Real.sqrt (1 - y ^ 2)) := by
  -- The product (y + 1) * (1 - y) is positive since -1 < y < 1.
  have hprod : 0 < (y + 1) * (1 - y) := by
    exact mul_pos (by linarith) (by linarith)
  -- Hence 1 - y ^ 2 > 0, because (y + 1) * (1 - y) = 1 - y ^ 2.
  have hpos : 0 < 1 - y ^ 2 := by
    nlinarith [hprod]
  -- cos (arcsin y) equals the square root of 1 - y ^ 2 (no hypotheses needed).
  have hcos : Real.cos (Real.arcsin y) = Real.sqrt (1 - y ^ 2) := by
    exact Real.cos_arcsin y
  -- The cosine at arcsin y is nonzero, so the local inverse theorem applies.
  have hne : Real.cos (Real.arcsin y) ≠ 0 := by
    rw [hcos]
    exact (Real.sqrt_pos.2 hpos).ne'
  -- arcsin is continuous at y.
  have hcont : ContinuousAt Real.arcsin y := Real.continuous_arcsin.continuousAt
  -- sin has derivative cos (arcsin y) at arcsin y.
  have hsin : HasDerivAt Real.sin (Real.cos (Real.arcsin y)) (Real.arcsin y) :=
    Real.hasDerivAt_sin (Real.arcsin y)
  -- sin (arcsin z) = z for z in a neighbourhood of y, since z lies in (-1, 1).
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds y := isOpen_Ioo.mem_nhds ⟨h₁, h₂⟩
  have hloc : ∀ᶠ z in nhds y, Real.sin (Real.arcsin z) = z := by
    filter_upwards [hmem] with z hz
    exact Real.sin_arcsin hz.1.le hz.2.le
  -- The local left inverse theorem gives the derivative of arcsin at y as (cos (arcsin y))⁻¹.
  have h := HasDerivAt.of_local_left_inverse hcont hsin hne hloc
  -- Rewrite cos (arcsin y) as sqrt (1 - y ^ 2) and 1 / x as x⁻¹.
  rw [Real.cos_arcsin] at h
  have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - y ^ 2)) y := by
    rw [one_div]
    exact h
  -- Convert the HasDerivAt statement to the limit definition of HasDer.
  exact (t4_1_0 Real.arcsin y (1 / Real.sqrt (1 - y ^ 2))).2 h2
end P_t5_1_3
alias t5_1_3 := P_t5_1_3.t5_1_3

/- 5.1.2: Derivative of arccos -/
namespace P_t5_1_2
theorem t5_1_2 (y : ℝ) (h₁ : -1 < y) (h₂ : y < 1) : HasDer Set.univ Real.arccos y (-(1 / Real.sqrt (1 - y ^ 2))) := by
  -- The arcsine difference quotient tends to its known derivative.
  have harcsin :
      FunLim Set.univ
        (fun x => (Real.arcsin x - Real.arcsin y) / (x - y))
        y (1 / Real.sqrt (1 - y ^ 2)) :=
    t5_1_3 y h₁ h₂
  -- Unfold the goal into the epsilon-delta form.
  change ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.univ, x ≠ y →
    |x - y| < δ →
    |(Real.arccos x - Real.arccos y) / (x - y) -
      (-(1 / Real.sqrt (1 - y ^ 2)))| < ε
  intro ε hε
  obtain ⟨δ, hδ, hquot⟩ := harcsin ε hε
  -- Both distances to the endpoints of (-1, 1) are positive.
  have h1 : 0 < (y + 1) / 2 := by linarith
  have h2 : 0 < (1 - y) / 2 := by linarith
  -- Choose a radius that is at most δ and keeps x inside (-1, 1).
  obtain ⟨ρ, hρ, hρδ, hρleft, hρright⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ρ ≤ (y + 1) / 2 ∧ ρ ≤ (1 - y) / 2 :=
    ⟨min δ (min ((y + 1) / 2) ((1 - y) / 2)),
      lt_min hδ (lt_min h1 h2),
      min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  refine ⟨ρ, hρ, ?_⟩
  intro x hx hxy hdist
  -- The arcsine estimate applies at x, since |x - y| < ρ ≤ δ.
  have hdist' : |x - y| < δ := lt_of_lt_of_le hdist hρδ
  -- The point x lies strictly between -1 and 1.
  have hxlo : -1 < x := by
    have h := (abs_lt.mp hdist).1
    linarith
  have hxhi : x < 1 := by
    have h := (abs_lt.mp hdist).2
    linarith
  -- On (-1, 1), arccos equals pi/2 minus arcsin (valid for all real x).
  have hxid : Real.arccos x = Real.pi / 2 - Real.arcsin x :=
    Real.arccos_eq_pi_div_two_sub_arcsin x
  have hyid : Real.arccos y = Real.pi / 2 - Real.arcsin y :=
    Real.arccos_eq_pi_div_two_sub_arcsin y
  -- The arccos difference quotient is the negative of the arcsin one.
  have key :
      (Real.arccos x - Real.arccos y) / (x - y) -
        (-(1 / Real.sqrt (1 - y ^ 2))) =
      -((Real.arcsin x - Real.arcsin y) / (x - y) - 1 / Real.sqrt (1 - y ^ 2)) := by
    rw [hxid, hyid]
    ring
  -- Apply the arcsine estimate at x.
  have hfinal : |(Real.arcsin x - Real.arcsin y) / (x - y) - 1 / Real.sqrt (1 - y ^ 2)| < ε :=
    hquot x hx hxy hdist'
  -- The absolute value is unchanged by the sign flip, so the bound transfers.
  rw [key, abs_neg]
  exact hfinal
end P_t5_1_2
alias t5_1_2 := P_t5_1_2.t5_1_2

/- 5.2.2a: The inverse of sinh -/
namespace P_t5_2_2a
theorem t5_2_2a (x : ℝ) : Real.sinh (Real.log (x + Real.sqrt (x ^ 2 + 1))) = x ∧ Real.log (Real.sinh x + Real.sqrt (Real.sinh x ^ 2 + 1)) = x := by
  constructor
  · -- The square of the square root is the radicand.
    have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    -- The square root is nonnegative.
    have hs0 : 0 ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_nonneg _
    -- The base x + sqrt(x^2+1) is positive, since otherwise the product of two nonnegative factors would give x^2 - s^2 ≥ 0, contradicting s^2 = x^2 + 1.
    have ht : 0 < x + Real.sqrt (x ^ 2 + 1) := by
      by_contra h
      push_neg at h
      nlinarith [mul_nonneg (show 0 ≤ -x - Real.sqrt (x ^ 2 + 1) by linarith)
        (show 0 ≤ -x + Real.sqrt (x ^ 2 + 1) by linarith)]
    -- The product (x + s)(s - x) equals s^2 - x^2, which is 1.
    have hmul : (x + Real.sqrt (x ^ 2 + 1)) * (Real.sqrt (x ^ 2 + 1) - x) = 1 := by
      linear_combination hsq
    -- So the reciprocal of x + s is s - x.
    have hinv : (x + Real.sqrt (x ^ 2 + 1))⁻¹ = Real.sqrt (x ^ 2 + 1) - x :=
      inv_eq_of_mul_eq_one_right hmul
    -- Unfold sinh into exponentials, and use exp(log t) = t and exp(-log t) = 1/t.
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log ht, hinv]
    -- The expression ((x + s) - (s - x)) / 2 simplifies to x.
    ring
  · -- Adding sinh x to sqrt(sinh^2 x + 1) gives exp x, because sqrt(sinh^2 x + 1) = cosh x.
    have h1 : Real.sinh x ^ 2 + 1 = Real.cosh x ^ 2 := by
      rw [Real.cosh_sq]
    -- Since cosh x is positive, the square root of cosh^2 x is cosh x.
    have h2 : Real.sqrt (Real.sinh x ^ 2 + 1) = Real.cosh x := by
      rw [h1]
      exact Real.sqrt_sq (Real.cosh_pos x).le
    -- The sum sinh x + cosh x equals exp x.
    have h3 : Real.sinh x + Real.sqrt (Real.sinh x ^ 2 + 1) = Real.exp x := by
      rw [h2]
      linarith [Real.cosh_add_sinh x]
    -- The logarithm of exp x is x.
    rw [h3, Real.log_exp]
end P_t5_2_2a
alias t5_2_2a := P_t5_2_2a.t5_2_2a

/- 5.2.2b: The derivative of the inverse of sinh -/
namespace P_t5_2_2b
theorem t5_2_2b (x : ℝ) : HasDer Set.univ (fun x => Real.log (x + Real.sqrt (x ^ 2 + 1))) x (1 / Real.sqrt (x ^ 2 + 1)) := by
  -- The derivative of y ↦ y^2 + 1 at x is 2x.
  have hq : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const 1
  -- The quantity x^2 + 1 is positive.
  have hqpos : 0 < x ^ 2 + 1 := by
    positivity
  -- The square root is positive and its square is x^2 + 1.
  have hspos : 0 < Real.sqrt (x ^ 2 + 1) :=
    Real.sqrt_pos.2 hqpos
  have hs2 : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 :=
    Real.sq_sqrt hqpos.le
  have hs0 : 0 ≤ Real.sqrt (x ^ 2 + 1) :=
    Real.sqrt_nonneg _
  -- By the chain rule, sqrt(x^2 + 1) has derivative 2x / (2 sqrt(x^2 + 1)).
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1))
      (2 * x / (2 * Real.sqrt (x ^ 2 + 1))) x :=
    hq.sqrt hqpos.ne'
  -- Simplify this derivative to x / sqrt(x^2 + 1).
  have hsqrt' : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1))
      (x / Real.sqrt (x ^ 2 + 1)) x := by
    have e : 2 * x / (2 * Real.sqrt (x ^ 2 + 1)) = x / Real.sqrt (x ^ 2 + 1) := by
      ring
    rw [e] at hsqrt
    exact hsqrt
  -- The inner function y ↦ y + sqrt(y^2 + 1) has derivative 1 + x / sqrt(x^2 + 1).
  have hsum : HasDerivAt (fun y : ℝ => y + Real.sqrt (y ^ 2 + 1))
      (1 + x / Real.sqrt (x ^ 2 + 1)) x :=
    (hasDerivAt_id' x).add hsqrt'
  -- The inner expression x + sqrt(x^2 + 1) is positive.
  have hpos : 0 < x + Real.sqrt (x ^ 2 + 1) := by
    nlinarith [hs2, hs0]
  have hpos' : x + Real.sqrt (x ^ 2 + 1) ≠ 0 :=
    hpos.ne'
  have hspos' : Real.sqrt (x ^ 2 + 1) ≠ 0 :=
    hspos.ne'
  -- Simplify (1 + x/s) / (x + s) to 1/s, where s = sqrt(x^2 + 1).
  have key : (1 + x / Real.sqrt (x ^ 2 + 1)) / (x + Real.sqrt (x ^ 2 + 1))
      = 1 / Real.sqrt (x ^ 2 + 1) := by
    field_simp [hpos', hspos'] <;> ring
  -- By the chain rule for log, the composition has derivative (1 + x/s) / (x + s).
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y + Real.sqrt (y ^ 2 + 1)))
      ((1 + x / Real.sqrt (x ^ 2 + 1)) / (x + Real.sqrt (x ^ 2 + 1))) x :=
    hsum.log hpos'
  -- Rewrite that derivative as 1 / sqrt(x^2 + 1).
  have hfinal : HasDerivAt (fun y : ℝ => Real.log (y + Real.sqrt (y ^ 2 + 1)))
      (1 / Real.sqrt (x ^ 2 + 1)) x := by
    rw [key] at hlog
    exact hlog
  rw [t4_1_0]
  exact hfinal
end P_t5_2_2b
alias t5_2_2b := P_t5_2_2b.t5_2_2b

/- 5.2.3a: The inverse of cosh on [0, ∞) -/
namespace P_t5_2_3a
theorem t5_2_3a_aux (a b : ℝ) (hab : a * b = 1) (hba : b ≤ a) :
    Real.log ((a + b) / 2 + Real.sqrt (((a + b) / 2) ^ 2 - 1)) = Real.log a := by
  -- The radicand equals the square of half the difference, using ab = 1.
  have h1 : ((a + b) / 2) ^ 2 - 1 = ((a - b) / 2) ^ 2 := by
    linear_combination hab
  -- The square root of that nonnegative square is half the difference.
  have h2 : Real.sqrt (((a + b) / 2) ^ 2 - 1) = (a - b) / 2 := by
    rw [h1]
    exact Real.sqrt_sq (by linarith)
  -- The sum of the two halves is a.
  have h3 : (a + b) / 2 + (a - b) / 2 = a := by
    ring
  rw [h2, h3]

theorem t5_2_3a : (∀ x : ℝ, 1 ≤ x → Real.cosh (Real.log (x + Real.sqrt (x ^ 2 - 1))) = x) ∧ ∀ x : ℝ, 0 ≤ x → Real.log (Real.cosh x + Real.sqrt (Real.cosh x ^ 2 - 1)) = x := by
  constructor
  · intro x hx
    -- The radicand x^2 - 1 is nonnegative.
    have hrad : 0 ≤ x ^ 2 - 1 := by nlinarith
    -- The square of the square root is the radicand.
    have hs2 : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hrad
    -- The square root is nonnegative.
    have hs0 : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    -- The logarithm's argument x + s is positive.
    have hy : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
    -- The product (x + s)(x - s) equals x^2 - s^2, which is 1.
    have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
      have h : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1))
          = x ^ 2 - Real.sqrt (x ^ 2 - 1) ^ 2 := by ring
      rw [h, hs2]
      ring
    -- Hence the reciprocal of x + s is x - s.
    have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right hprod
    -- Expand cosh into exponentials, use exp(log y) = y and exp(-t) = (exp t)⁻¹, then substitute the reciprocal.
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hy, hinv]
    ring
  · intro x hx
    -- The two exponential factors multiply to one.
    have hab : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    -- Nonnegativity of x orders the two exponential factors.
    have hba : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    -- The helper lemma gives the logarithm of the expression as log(exp x).
    have key := t5_2_3a_aux (Real.exp x) (Real.exp (-x)) hab hba
    -- Rewrite cosh as the average of the exponentials and apply the helper.
    rw [Real.cosh_eq, key]
    exact Real.log_exp x
end P_t5_2_3a
alias t5_2_3a := P_t5_2_3a.t5_2_3a

/- 5.2.3b: The derivative of the inverse of cosh -/
namespace P_t5_2_3b
theorem t5_2_3b (x : ℝ) (hx : 1 < x) : HasDer Set.univ (fun x => Real.log (x + Real.sqrt (x ^ 2 - 1))) x (1 / Real.sqrt (x ^ 2 - 1)) := by
  -- The expression under the square root is positive since x > 1.
  have ht : 0 < x ^ 2 - 1 := by
    nlinarith
  -- Its square root is positive, so it is nonzero.
  have hs : 0 < Real.sqrt (x ^ 2 - 1) :=
    Real.sqrt_pos.2 ht
  have hs' : Real.sqrt (x ^ 2 - 1) ≠ 0 := ne_of_gt hs
  -- The argument of the logarithm is positive, since x > 1 and the square root is nonnegative.
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by
    have := Real.sqrt_nonneg (x ^ 2 - 1)
    linarith
  have hpos' : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := ne_of_gt hpos
  -- The polynomial y ^ 2 - 1 has derivative 2 * x at x.
  have hq : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const 1
  -- Chain rule for the square root: the derivative of sqrt(y ^ 2 - 1) at x.
  have hroot : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 - 1))
      (2 * x / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    hq.sqrt ht.ne'
  -- The argument y + sqrt(y ^ 2 - 1) has derivative 1 + 2 * x / (2 * sqrt(x ^ 2 - 1)).
  have hsum : HasDerivAt (fun y : ℝ => y + Real.sqrt (y ^ 2 - 1))
      (1 + 2 * x / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    (hasDerivAt_id' x).add hroot
  -- Algebra: the bracket 1 + 2x / (2s) equals (x + s) / s, where s = sqrt(x ^ 2 - 1).
  have h1 : 1 + 2 * x / (2 * Real.sqrt (x ^ 2 - 1)) = (x + Real.sqrt (x ^ 2 - 1)) / Real.sqrt (x ^ 2 - 1) := by
    field_simp <;> ring
  -- Algebra: dividing (x + s) / s by (x + s) gives 1 / s.
  have heq : (1 + 2 * x / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1)) = 1 / Real.sqrt (x ^ 2 - 1) := by
    rw [h1]
    field_simp <;> ring
  -- Chain rule for the logarithm, then rewrite the derivative with the algebra above.
  have hder : HasDerivAt (fun y : ℝ => Real.log (y + Real.sqrt (y ^ 2 - 1)))
      (1 / Real.sqrt (x ^ 2 - 1)) x := by
    have h := hsum.log hpos'
    exact h.congr_deriv heq
  -- Convert the derivative statement to the HasDer form.
  exact (t4_1_0 _ _ _).2 hder
end P_t5_2_3b
alias t5_2_3b := P_t5_2_3b.t5_2_3b

/- 5.2.4: The inverse of tanh and its derivative -/
namespace P_t5_2_4
theorem t5_2_4 (x : ℝ) (h₁ : -1 < x) (h₂ : x < 1) : Real.tanh (1 / 2 * Real.log ((1 + x) / (1 - x))) = x ∧ HasDer Set.univ (fun x => 1 / 2 * Real.log ((1 + x) / (1 - x))) x (1 / (1 - x ^ 2)) := by
  -- Basic positivity facts about 1 + x, 1 - x and the quotient.
  have hnum : 0 < 1 + x := by linarith
  have hden : 0 < 1 - x := by linarith
  have hden0 : 1 - x ≠ 0 := ne_of_gt hden
  have hne1 : 1 + x ≠ 0 := ne_of_gt hnum
  have hq : 0 < (1 + x) / (1 - x) := div_pos hnum hden
  have hq0 : (1 + x) / (1 - x) ≠ 0 := ne_of_gt hq
  -- The denominator 1 - x^2 is positive since |x| < 1.
  have h2pos : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hnum hden]
  have h2 : 1 - x ^ 2 ≠ 0 := ne_of_gt h2pos
  constructor
  · -- Let E = exp(y) with y = 1/2 * log q. Then E * E = q.
    have he : Real.exp (1 / 2 * Real.log ((1 + x) / (1 - x))) * Real.exp (1 / 2 * Real.log ((1 + x) / (1 - x))) = (1 + x) / (1 - x) := by
      rw [← Real.exp_add, show (1 / 2 * Real.log ((1 + x) / (1 - x))) + (1 / 2 * Real.log ((1 + x) / (1 - x))) = Real.log ((1 + x) / (1 - x)) by ring]
      exact Real.exp_log hq
    -- Rewrite tanh using exponentials, so exp(-y) becomes the inverse of E.
    rw [Real.tanh_eq, Real.exp_neg]
    generalize hE : Real.exp (1 / 2 * Real.log ((1 + x) / (1 - x))) = E at he ⊢
    -- E is positive, hence nonzero.
    have hEpos : 0 < E := by
      rw [← hE]
      exact Real.exp_pos _
    have hE0 : E ≠ 0 := ne_of_gt hEpos
    -- E times its inverse is one.
    have hinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0
    -- The denominator E + E⁻¹ is nonzero.
    have hsum : E + E⁻¹ ≠ 0 := ne_of_gt (add_pos hEpos (inv_pos.mpr hEpos))
    -- Algebra: E^2 - 1 = x (E^2 + 1), since E^2 = (1+x)/(1-x).
    have key : E * E - 1 = x * (E * E + 1) := by
      rw [he]
      field_simp <;> ring
    -- Clear the denominator and cancel the factor E.
    rw [div_eq_iff hsum]
    apply mul_left_cancel₀ hE0
    linear_combination key - (1 + x) * hinv
  · -- Derivatives of the affine pieces 1 + z and 1 - z.
    have hA : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id' x).const_add 1
    have hB : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := (hasDerivAt_id' x).const_sub 1
    -- Quotient rule gives the derivative of (1+z)/(1-z), written with an explicit lambda.
    have hQ : HasDerivAt (fun z : ℝ => (1 + z) / (1 - z)) ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      hA.div hB hden0
    -- Chain rule with the logarithm.
    have hL := hQ.log hq0
    -- Multiply by 1/2 and simplify the resulting expression to 1/(1 - x^2).
    have hF : HasDerivAt (fun z : ℝ => 1 / 2 * Real.log ((1 + z) / (1 - z))) (1 / (1 - x ^ 2)) x := by
      convert hL.const_mul (1 / 2) using 1
      field_simp
      ring
    -- Transfer the derivative statement to the HasDer form.
    exact (t4_1_0 (fun z => 1 / 2 * Real.log ((1 + z) / (1 - z))) x (1 / (1 - x ^ 2))).2 hF
end P_t5_2_4
alias t5_2_4 := P_t5_2_4.t5_2_4

/- 5.2.4b: The inverse of tanh, second part -/
namespace P_t5_2_4b
theorem t5_2_4b (x : ℝ) : 1 / 2 * Real.log ((1 + Real.tanh x) / (1 - Real.tanh x)) = x := by
  -- The hyperbolic cosine is nonzero.
  have hcosh : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  -- Rewrite the numerator using the exponential identity.
  have hnum : 1 + Real.sinh x / Real.cosh x = Real.exp x / Real.cosh x := by
    rw [← Real.cosh_add_sinh]
    field_simp [hcosh]
    <;> ring
  -- Rewrite the denominator using the exponential identity.
  have hden : 1 - Real.sinh x / Real.cosh x = Real.exp (-x) / Real.cosh x := by
    rw [← Real.cosh_sub_sinh]
    field_simp [hcosh]
    <;> ring
  -- The quotient of these expressions is the exponential of twice the input.
  have hquot : (Real.exp x / Real.cosh x) / (Real.exp (-x) / Real.cosh x) =
      Real.exp (2 * x) := by
    calc
      (Real.exp x / Real.cosh x) / (Real.exp (-x) / Real.cosh x) =
          Real.exp x / Real.exp (-x) := by
            field_simp [hcosh, ne_of_gt (Real.exp_pos (-x))]
            <;> ring
      _ = Real.exp (2 * x) := by
        rw [← Real.exp_sub]
        congr 1
        ring
  -- Replace tanh's expression by the exponential quotient.
  have harg : (1 + Real.sinh x / Real.cosh x) /
      (1 - Real.sinh x / Real.cosh x) = Real.exp (2 * x) := by
    rw [hnum, hden, hquot]
  -- Taking the logarithm gives twice the input.
  rw [Real.tanh_eq_sinh_div_cosh, harg, Real.log_exp]
  ring
end P_t5_2_4b
alias t5_2_4b := P_t5_2_4b.t5_2_4b

