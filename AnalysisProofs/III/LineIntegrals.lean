import AnalysisProofs.III.Definitions
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.II.Differentiation
import AnalysisProofs.III.Integrals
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

/-! # Line integrals and Green's theorem -/

open Course
set_option linter.all false

/- III.4.0a: The derivative as a linear approximation -/
namespace P_tIII_4_0a
theorem tIII_4_0a_aux (f : ℝ → ℝ) (x d s : ℝ) (hne : s ≠ x) :
    |f s - f x - d * (s - x)| = |s - x| * |(f s - f x) / (s - x) - d| := by
  -- The linear-approximation error factors as (s - x) times the quotient error.
  have hne' : s - x ≠ 0 := sub_ne_zero.mpr hne
  have key : f s - f x - d * (s - x) = (s - x) * ((f s - f x) / (s - x) - d) := by
    field_simp [hne']
    <;> ring
  -- Taking absolute values, |s - x| comes out as a factor.
  rw [key, abs_mul]

theorem tIII_4_0a (I : Set ℝ) (f : ℝ → ℝ) (x d : ℝ) : HasDer I f x d ↔ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ I, |s - x| < δ → |f s - f x - d * (s - x)| ≤ ε * |s - x| := by
  unfold HasDer FunLim
  constructor
  · intro h ε hε
    -- Use the limit definition with the same ε and δ.
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro s hs hdist
    by_cases hne : s ≠ x
    · -- For s ≠ x, the quotient error is below ε.
      have hquot : |(f s - f x) / (s - x) - d| < ε := hlim s hs hne hdist
      -- The error |f s - f x - d(s - x)| equals |s - x| times the quotient error.
      have habs := tIII_4_0a_aux f x d s hne
      have hpos : 0 ≤ |s - x| := abs_nonneg _
      -- Multiply the quotient bound by |s - x| ≥ 0.
      have h1 : |s - x| * |(f s - f x) / (s - x) - d| ≤ |s - x| * ε :=
        mul_le_mul_of_nonneg_left hquot.le hpos
      rw [habs]
      nlinarith
    · -- At s = x, both sides are zero.
      have hsx : s = x := not_not.mp hne
      subst hsx
      simp
  · intro h ε hε
    -- Apply the approximation bound with ε / 2 to get strict inequality later.
    obtain ⟨δ, hδ, hb⟩ := h (ε / 2) (by linarith)
    refine ⟨δ, hδ, ?_⟩
    intro s hs hne hdist
    show |(f s - f x) / (s - x) - d| < ε
    -- The approximation bound holds at s.
    have hb' : |f s - f x - d * (s - x)| ≤ ε / 2 * |s - x| := hb s hs hdist
    -- Since s ≠ x, |s - x| is positive.
    have hpos : 0 < |s - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    -- Rewrite the error as |s - x| times the quotient error.
    have habs := tIII_4_0a_aux f x d s hne
    -- Compare |s - x| * quotient error with |s - x| * (ε / 2).
    have h2 : |s - x| * |(f s - f x) / (s - x) - d| ≤ |s - x| * (ε / 2) := by
      nlinarith
    -- Cancel the positive factor |s - x|.
    have hq : |(f s - f x) / (s - x) - d| ≤ ε / 2 :=
      le_of_mul_le_mul_left h2 hpos
    -- Half of ε is strictly less than ε.
    linarith
end P_tIII_4_0a
alias tIII_4_0a := P_tIII_4_0a.tIII_4_0a

/- III.4.0b: Chain rule for functions of two variables along a curve -/
namespace P_tIII_4_0b
theorem tIII_4_0b (U : Set (ℝ × ℝ)) (hU : Open2 U) (I : Set ℝ) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (X Y : ℝ → ℝ) (t p q : ℝ) (ht : t ∈ I) (hz : (X t, Y t) ∈ U) (hX : HasDer I X t p) (hY : HasDer I Y t q) : HasDer I (fun s => f (X s) (Y s)) t (fx (X t) (Y t) * p + fy (X t) (Y t) * q) := by
  let A := fx (X t) (Y t)
  let B := fy (X t) (Y t)
  let M := |p| + |q| + 2

  -- Reduce the derivative goal to a first-order estimate.
  apply (tIII_4_0a I (fun s => f (X s) (Y s)) t (A * p + B * q)).2
  intro ε hε
  let η := min ε 1
  let D := 2 * M + |A| + |B| + 1
  let e := η / D

  -- Choose a positive tolerance no larger than ε or 1.
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min hε zero_lt_one
  have hηε : η ≤ ε := by
    dsimp [η]
    exact min_le_left _ _
  have hη1 : η ≤ 1 := by
    dsimp [η]
    exact min_le_right _ _

  -- Bound the constants used in the error estimates.
  have hM : 2 ≤ M := by
    dsimp [M]
    nlinarith [abs_nonneg p, abs_nonneg q]
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hD1 : 1 ≤ D := by
    dsimp [D]
    nlinarith [hM, abs_nonneg A, abs_nonneg B]

  -- The chosen tolerance is positive and at most 1.
  have he : 0 < e := by
    dsimp [e]
    exact div_pos hη hD
  have he1 : e ≤ 1 := by
    have hηD : η ≤ D := le_trans hη1 hD1
    dsimp [e]
    apply (div_le_iff₀ hD).2
    simpa using hηD

  -- The total error coefficient is no larger than ε.
  have hCD : M + |A| + |B| ≤ D := by
    dsimp [D]
    nlinarith [hM]
  have hfrac : (M + |A| + |B|) / D ≤ 1 := by
    apply (div_le_iff₀ hD).2
    simpa using hCD
  have hcoeff : e * (M + |A| + |B|) ≤ ε := by
    have hηnonneg : 0 ≤ η := le_of_lt hη
    calc
      e * (M + |A| + |B|) =
          η * ((M + |A| + |B|) / D) := by
            dsimp [e]
            ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hfrac hηnonneg
      _ = η := by ring
      _ ≤ ε := hηε

  -- Obtain first-order error estimates for the two coordinates.
  obtain ⟨δx, hδxpos, hXapprox⟩ :=
    (tIII_4_0a I X t p).mp hX e he
  obtain ⟨δy, hδypos, hYapprox⟩ :=
    (tIII_4_0a I Y t q).mp hY e he

  -- Obtain the first-order estimate for f at the point on the curve.
  obtain ⟨δf, hδfpos, hfapprox⟩ :=
    tIII_0_9 U hU f fx fy hf (X t) (Y t) hz e he

  -- Choose one parameter radius that works for all three estimates.
  let cX := |p| + 1
  let cY := |q| + 1
  let δ := min δx (min δy (min (δf / cX) (δf / cY)))
  have hcX : 0 < cX := by
    dsimp [cX]
    positivity
  have hcY : 0 < cY := by
    dsimp [cY]
    positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδx : δ ≤ δx := by
    dsimp [δ]
    exact min_le_left _ _
  have hδy : δ ≤ δy := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδcX : δ ≤ δf / cX := by
    dsimp [δ]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδcY : δ ≤ δf / cY := by
    dsimp [δ]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))

  -- Fix a nearby parameter and apply the coordinate estimates.
  refine ⟨δ, hδpos, ?_⟩
  intro s hsI hs
  have hsx : |s - t| < δx := lt_of_lt_of_le hs hδx
  have hsy : |s - t| < δy := lt_of_lt_of_le hs hδy
  have hXsRem : |X s - X t - p * (s - t)| ≤ e * |s - t| :=
    hXapprox s hsI hsx
  have hYsRem : |Y s - Y t - q * (s - t)| ≤ e * |s - t| :=
    hYapprox s hsI hsy

  -- Bound the coordinate displacements by their linear growth constants.
  have hdx : |X s - X t| ≤ cX * |s - t| := by
    calc
      |X s - X t| =
          |(X s - X t - p * (s - t)) + p * (s - t)| := by
            congr 1 <;> ring
      _ ≤ |X s - X t - p * (s - t)| + |p * (s - t)| :=
        abs_add_le _ _
      _ ≤ e * |s - t| + |p| * |s - t| := by
        apply add_le_add hXsRem
        simp [abs_mul]
      _ ≤ cX * |s - t| := by
        dsimp [cX]
        nlinarith [mul_nonneg (sub_nonneg.mpr he1) (abs_nonneg (s - t))]
  have hdy : |Y s - Y t| ≤ cY * |s - t| := by
    calc
      |Y s - Y t| =
          |(Y s - Y t - q * (s - t)) + q * (s - t)| := by
            congr 1 <;> ring
      _ ≤ |Y s - Y t - q * (s - t)| + |q * (s - t)| :=
        abs_add_le _ _
      _ ≤ e * |s - t| + |q| * |s - t| := by
        apply add_le_add hYsRem
        simp [abs_mul]
      _ ≤ cY * |s - t| := by
        dsimp [cY]
        nlinarith [mul_nonneg (sub_nonneg.mpr he1) (abs_nonneg (s - t))]

  -- The coordinate displacements are small enough to use the estimate for f.
  have hdtX : |s - t| < δf / cX := lt_of_lt_of_le hs hδcX
  have hdtY : |s - t| < δf / cY := lt_of_lt_of_le hs hδcY
  have hXf : |X s - X t| < δf := by
    calc
      |X s - X t| ≤ cX * |s - t| := hdx
      _ < cX * (δf / cX) := mul_lt_mul_of_pos_left hdtX hcX
      _ = δf := by field_simp [ne_of_gt hcX]
  have hYf : |Y s - Y t| < δf := by
    calc
      |Y s - Y t| ≤ cY * |s - t| := hdy
      _ < cY * (δf / cY) := mul_lt_mul_of_pos_left hdtY hcY
      _ = δf := by field_simp [ne_of_gt hcY]

  -- Bound the Taylor remainder of f by e M |s - t|.
  have hRf :
      |f (X s) (Y s) - f (X t) (Y t) -
        A * (X s - X t) - B * (Y s - Y t)| ≤
        e * M * |s - t| := by
    calc
      _ ≤ e * (|X s - X t| + |Y s - Y t|) :=
        hfapprox (X s) (Y s) hXf hYf
      _ ≤ e * (cX * |s - t| + cY * |s - t|) :=
        mul_le_mul_of_nonneg_left (add_le_add hdx hdy) (le_of_lt he)
      _ = e * M * |s - t| := by
        dsimp [cX, cY, M]
        ring

  -- Bound the two coordinate remainder terms.
  have hRA :
      |A * (X s - X t - p * (s - t))| ≤
        |A| * e * |s - t| := by
    calc
      |A * (X s - X t - p * (s - t))| =
          |A| * |X s - X t - p * (s - t)| := abs_mul _ _
      _ ≤ |A| * (e * |s - t|) :=
        mul_le_mul_of_nonneg_left hXsRem (abs_nonneg A)
      _ = |A| * e * |s - t| := by ring
  have hRB :
      |B * (Y s - Y t - q * (s - t))| ≤
        |B| * e * |s - t| := by
    calc
      |B * (Y s - Y t - q * (s - t))| =
          |B| * |Y s - Y t - q * (s - t)| := abs_mul _ _
      _ ≤ |B| * (e * |s - t|) :=
        mul_le_mul_of_nonneg_left hYsRem (abs_nonneg B)
      _ = |B| * e * |s - t| := by ring

  -- Decompose the full derivative error into the three bounded errors.
  have hdecomp :
      f (X s) (Y s) - f (X t) (Y t) - (A * p + B * q) * (s - t) =
        (f (X s) (Y s) - f (X t) (Y t) -
          A * (X s - X t) - B * (Y s - Y t)) +
        A * (X s - X t - p * (s - t)) +
        B * (Y s - Y t - q * (s - t)) := by
    ring
  have hsum :
      |f (X s) (Y s) - f (X t) (Y t) -
        (A * p + B * q) * (s - t)| ≤
        |f (X s) (Y s) - f (X t) (Y t) -
          A * (X s - X t) - B * (Y s - Y t)| +
        |A * (X s - X t - p * (s - t))| +
        |B * (Y s - Y t - q * (s - t))| := by
    rw [hdecomp]
    have h₁ := abs_add_le (f (X s) (Y s) - f (X t) (Y t) - A * (X s - X t) - B * (Y s - Y t) + A * (X s - X t - p * (s - t))) (B * (Y s - Y t - q * (s - t)))
    have h₂ := abs_add_le (f (X s) (Y s) - f (X t) (Y t) - A * (X s - X t) - B * (Y s - Y t)) (A * (X s - X t - p * (s - t)))
    linarith

  -- Combine the three error bounds and apply the choice of tolerance.
  calc
    |f (X s) (Y s) - f (X t) (Y t) -
        (A * p + B * q) * (s - t)| ≤
        e * M * |s - t| + |A| * e * |s - t| +
          |B| * e * |s - t| := by
      calc
        _ ≤
          |f (X s) (Y s) - f (X t) (Y t) -
            A * (X s - X t) - B * (Y s - Y t)| +
          |A * (X s - X t - p * (s - t))| +
          |B * (Y s - Y t - q * (s - t))| := hsum
        _ ≤ e * M * |s - t| + |A| * e * |s - t| +
            |B| * e * |s - t| := by
          exact add_le_add (add_le_add hRf hRA) hRB
    _ = (e * (M + |A| + |B|)) * |s - t| := by ring
    _ ≤ ε * |s - t| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (s - t))
end P_tIII_4_0b
alias tIII_4_0b := P_tIII_4_0b.tIII_4_0b

/- III.4.0c: Substituting into a function with continuous partial derivatives -/
namespace P_tIII_4_0c
theorem tIII_4_0c (U V : Set (ℝ × ℝ)) (hU : Open2 U) (hV : Open2 V) (f fx fy X Y Xu Xv Yu Yv : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hT : ∀ u v, (u, v) ∈ V → (X u v, Y u v) ∈ U) : C1On V (fun u v => f (X u v) (Y u v)) (fun u v => fx (X u v) (Y u v) * Xu u v + fy (X u v) (Y u v) * Yu u v) (fun u v => fx (X u v) (Y u v) * Xv u v + fy (X u v) (Y u v) * Yv u v) := by
  -- Fix a point (u, v) of V; the image point (X u v, Y u v) lies in U.
  intro u v hv
  have hout : (X u v, Y u v) ∈ U := hT u v hv
  -- f has continuous partial derivatives at the image point.
  have hfxC : Cts2 fx (X u v) (Y u v) := (hf (X u v) (Y u v) hout).2.2.1
  have hfyC : Cts2 fy (X u v) (Y u v) := (hf (X u v) (Y u v) hout).2.2.2
  -- X and Y are continuous at (u, v).
  have hXc : Cts2 X u v := tIII_0_4a V hV X Xu Xv hX u v hv
  have hYc : Cts2 Y u v := tIII_0_4a V hV Y Yu Yv hY u v hv
  -- The partial derivatives of X and Y are continuous at (u, v).
  have hXuC : Cts2 Xu u v := (hX u v hv).2.2.1
  have hXvC : Cts2 Xv u v := (hX u v hv).2.2.2
  have hYuC : Cts2 Yu u v := (hY u v hv).2.2.1
  have hYvC : Cts2 Yv u v := (hY u v hv).2.2.2
  -- Convert the Cts2 facts into ContinuousAt statements on pairs.
  have hXat : ContinuousAt (fun p : ℝ × ℝ => X p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 X u v).1 hXc
  have hYat : ContinuousAt (fun p : ℝ × ℝ => Y p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 Y u v).1 hYc
  have hXuAt : ContinuousAt (fun p : ℝ × ℝ => Xu p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 Xu u v).1 hXuC
  have hYuAt : ContinuousAt (fun p : ℝ × ℝ => Yu p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 Yu u v).1 hYuC
  have hXvAt : ContinuousAt (fun p : ℝ × ℝ => Xv p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 Xv u v).1 hXvC
  have hYvAt : ContinuousAt (fun p : ℝ × ℝ => Yv p.1 p.2) (u, v) :=
    ((tIII_0_0c).1 Yv u v).1 hYvC
  -- fx and fy are continuous at the image point, as functions of a pair.
  have hfxAt : ContinuousAt (fun p : ℝ × ℝ => fx p.1 p.2) (X u v, Y u v) :=
    ((tIII_0_0c).1 fx (X u v) (Y u v)).1 hfxC
  have hfyAt : ContinuousAt (fun p : ℝ × ℝ => fy p.1 p.2) (X u v, Y u v) :=
    ((tIII_0_0c).1 fy (X u v) (Y u v)).1 hfyC
  -- The pair (X, Y) is continuous at (u, v).
  have hPair : ContinuousAt (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2)) (u, v) :=
    hXat.prodMk hYat
  -- Composing gives continuity of fx and fy along the pair (explicit arguments avoid unification trouble).
  have hfxComp : ContinuousAt (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2)) (u, v) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
      (g := fun p : ℝ × ℝ => fx p.1 p.2) (x := (u, v)) hfxAt hPair
  have hfyComp : ContinuousAt (fun p : ℝ × ℝ => fy (X p.1 p.2) (Y p.1 p.2)) (u, v) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
      (g := fun p : ℝ × ℝ => fy p.1 p.2) (x := (u, v)) hfyAt hPair
  -- The first new partial derivative is continuous at (u, v).
  have hGu : ContinuousAt
      (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2) * Xu p.1 p.2 + fy (X p.1 p.2) (Y p.1 p.2) * Yu p.1 p.2) (u, v) :=
    (hfxComp.mul hXuAt).add (hfyComp.mul hYuAt)
  -- The second new partial derivative is continuous at (u, v).
  have hGv : ContinuousAt
      (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2) * Xv p.1 p.2 + fy (X p.1 p.2) (Y p.1 p.2) * Yv p.1 p.2) (u, v) :=
    (hfxComp.mul hXvAt).add (hfyComp.mul hYvAt)
  -- Chain rule in the first variable (u varies, v fixed).
  have hderU : HasDer Set.univ (fun s => f (X s v) (Y s v)) u
      (fx (X u v) (Y u v) * Xu u v + fy (X u v) (Y u v) * Yu u v) :=
    tIII_4_0b U hU Set.univ f fx fy hf (fun s => X s v) (fun s => Y s v) u (Xu u v) (Yu u v)
      (Set.mem_univ u) hout (hX u v hv).1 (hY u v hv).1
  -- Chain rule in the second variable (v varies, u fixed).
  have hderV : HasDer Set.univ (fun s => f (X u s) (Y u s)) v
      (fx (X u v) (Y u v) * Xv u v + fy (X u v) (Y u v) * Yv u v) :=
    tIII_4_0b U hU Set.univ f fx fy hf (fun s => X u s) (fun s => Y u s) v (Xv u v) (Yv u v)
      (Set.mem_univ v) hout (hX u v hv).2.1 (hY u v hv).2.1
  -- Assemble the four components of C1On at (u, v).
  refine ⟨hderU, hderV, ?_, ?_⟩
  · -- Continuity of the first partial derivative at (u, v).
    exact ((tIII_0_0c).1
      (fun u v => fx (X u v) (Y u v) * Xu u v + fy (X u v) (Y u v) * Yu u v) u v).2 hGu
  · -- Continuity of the second partial derivative at (u, v).
    exact ((tIII_0_0c).1
      (fun u v => fx (X u v) (Y u v) * Xv u v + fy (X u v) (Y u v) * Yv u v) u v).2 hGv
end P_tIII_4_0c
alias tIII_4_0c := P_tIII_4_0c.tIII_4_0c

/- III.4.1: Line integrals do not depend on the parametrisation -/
namespace P_tIII_4_1
theorem tIII_4_1 (α β c d : ℝ) (hαβ : α < β) (hcd : c < d) (g h h' : ℝ → ℝ) (hg : ContOn (Set.Icc α β) g) (hh : ∀ s ∈ Set.Icc c d, h s ∈ Set.Icc α β ∧ HasDer (Set.Icc c d) h s (h' s)) (hh' : ContOn (Set.Icc c d) h') (hc : h c = α) (hd : h d = β) : integral c d (fun s => g (h s) * h' s) = integral α β g := by
  -- The derivative is integrable on the parameter interval.
  have hInt : Integrable c d h' :=
    t6_1_9 c d (le_of_lt hcd) h' hh'
  -- The endpoint values are ordered.
  have hle : h c ≤ h d := by
    rw [hc, hd]
    exact le_of_lt hαβ
  -- Apply the change-of-variables theorem and rewrite the endpoints.
  simpa only [hc, hd] using
    (t6_6_3 α β c d hαβ hcd g h h' hg hh hInt hle)
end P_tIII_4_1
alias tIII_4_1 := P_tIII_4_1.tIII_4_1

/- III.4.1c: Arc length integrals do not depend on the parametrisation -/
namespace P_tIII_4_1c
theorem integral_congr_on_Icc (c d : ℝ) (F G : ℝ → ℝ)
    (hFG : ∀ s ∈ Set.Icc c d, F s = G s) : integral c d F = integral c d G := by
  unfold integral lowerInt
  congr 1
  funext P
  unfold lowerSum
  apply Finset.sum_congr rfl
  intro x hx
  -- the point x lies in [c, d) and the next partition point lies in (x, d]
  have hxmem : x ∈ P.points := Finset.mem_of_mem_erase hx
  have hxne : x ≠ d := Finset.ne_of_mem_erase hx
  have hxb : x ≤ d := (P.subset x hxmem).2
  have hxc : c ≤ x := (P.subset x hxmem).1
  have hxlt : x < d := lt_of_le_of_ne hxb hxne
  have hbmem : d ∈ {y : ℝ | y ∈ P.points ∧ x < y} := ⟨P.right_mem, hxlt⟩
  -- the next point after x is at most d
  have hnext_le : P.next x ≤ d :=
    csInf_le ⟨x, fun y hy => le_of_lt hy.2⟩ hbmem
  -- on the interval [x, next x] the two functions agree, so their images agree
  have himg : F '' Set.Icc x (P.next x) = G '' Set.Icc x (P.next x) := by
    apply Set.image_congr
    intro t ht
    apply hFG
    exact ⟨le_trans hxc ht.1, le_trans ht.2 hnext_le⟩
  rw [himg]

theorem tIII_4_1c (α β c d : ℝ) (hαβ : α < β) (hcd : c < d) (f : ℝ → ℝ → ℝ) (X Y X' Y' h h' : ℝ → ℝ) (hg : ContOn (Set.Icc α β) (fun t => f (X t) (Y t) * Real.sqrt (X' t ^ 2 + Y' t ^ 2))) (hh : ∀ s ∈ Set.Icc c d, h s ∈ Set.Icc α β ∧ HasDer (Set.Icc c d) h s (h' s)) (hh' : ContOn (Set.Icc c d) h') (h0 : ∀ s ∈ Set.Icc c d, 0 ≤ h' s) (hc : h c = α) (hd : h d = β) : arcInt c d f (fun s => X (h s)) (fun s => Y (h s)) (fun s => X' (h s) * h' s) (fun s => Y' (h s) * h' s) = arcInt α β f X Y X' Y' := by
  -- pointwise on [c, d]: the square root factors as sqrt(X'^2+Y'^2) * h'
  have hpoint : ∀ s ∈ Set.Icc c d,
      f (X (h s)) (Y (h s)) * Real.sqrt ((X' (h s) * h' s) ^ 2 + (Y' (h s) * h' s) ^ 2) =
        f (X (h s)) (Y (h s)) * Real.sqrt (X' (h s) ^ 2 + Y' (h s) ^ 2) * h' s := by
    intro s hs
    have hnonneg : 0 ≤ h' s := h0 s hs
    have hS := Real.sq_sqrt (show (0:ℝ) ≤ X' (h s) ^ 2 + Y' (h s) ^ 2 by positivity)
    have key : (X' (h s) * h' s) ^ 2 + (Y' (h s) * h' s) ^ 2
        = (Real.sqrt (X' (h s) ^ 2 + Y' (h s) ^ 2) * h' s) ^ 2 := by
      linear_combination (-(h' s) ^ 2) * hS
    have hsq : Real.sqrt ((X' (h s) * h' s) ^ 2 + (Y' (h s) * h' s) ^ 2)
        = Real.sqrt (X' (h s) ^ 2 + Y' (h s) ^ 2) * h' s := by
      rw [key]
      exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hnonneg)
    rw [hsq]
    ring
  -- the integrands agree on [c, d], so the integrals agree
  have hL : integral c d (fun s => f (X (h s)) (Y (h s)) *
        Real.sqrt ((X' (h s) * h' s) ^ 2 + (Y' (h s) * h' s) ^ 2))
      = integral c d (fun s => f (X (h s)) (Y (h s)) *
        Real.sqrt (X' (h s) ^ 2 + Y' (h s) ^ 2) * h' s) :=
    integral_congr_on_Icc c d _ _ (fun s hs => hpoint s hs)
  -- change of variables with tIII_4_1
  unfold arcInt
  exact hL.trans (tIII_4_1 α β c d hαβ hcd
    (fun t => f (X t) (Y t) * Real.sqrt (X' t ^ 2 + Y' t ^ 2)) h h' hg hh hh' hc hd)
end P_tIII_4_1c
alias tIII_4_1c := P_tIII_4_1c.tIII_4_1c

/- III.4.1b: Reversing the direction changes the sign -/
namespace P_tIII_4_1b
theorem tIII_4_1b (α β : ℝ) (hαβ : α < β) (P Q : ℝ → ℝ → ℝ) (X Y X' Y' : ℝ → ℝ) (hg : ContOn (Set.Icc α β) (fun t => P (X t) (Y t) * X' t + Q (X t) (Y t) * Y' t)) : lineInt α β P Q (fun t => X (α + β - t)) (fun t => Y (α + β - t)) (fun t => -X' (α + β - t)) (fun t => -Y' (α + β - t)) = -lineInt α β P Q X Y X' Y' := by
  let g : ℝ → ℝ := fun t => P (X t) (Y t) * X' t + Q (X t) (Y t) * Y' t
  let φ : ℝ → ℝ := fun t => α + β - t
  -- The original integrand is integrable.
  have hgInt : Integrable α β g := by
    exact t6_1_9 α β (le_of_lt hαβ) g hg
  -- An antiderivative exists for the original integrand.
  obtain ⟨F, hF⟩ := t6_5_7 α β hαβ g hg
  -- The antiderivative is continuous on the closed interval.
  have hFc : ContOn (Set.Icc α β) F := by
    intro t ht
    exact t4_1_2 (Set.Icc α β) F t (g t) (hF t ht)
  -- The antiderivative has derivative g on the open interval.
  have hd : ∀ x ∈ Set.Ioo α β, HasDer (Set.Icc α β) F x (g x) := by
    intro x hx
    exact hF x (Set.mem_Icc.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  -- The integral of the original integrand is the endpoint difference of F.
  have hIntF : integral α β g = F β - F α :=
    t6_5_1 α β hαβ g F hgInt hFc hd
  -- Reversing the parameter keeps points in the interval.
  have hmap : Set.MapsTo φ (Set.Icc α β) (Set.Icc α β) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    show α + β - t ∈ Set.Icc α β
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  -- The reversed antiderivative has derivative minus the reversed integrand.
  let R : ℝ → ℝ := fun t => F (φ t)
  have hRder : ∀ t ∈ Set.Icc α β, HasDer (Set.Icc α β) R t (-g (φ t)) := by
    intro t ht
    have hz : φ t ∈ Set.Icc α β := hmap ht
    have houter : HasDerivWithinAt F (g (φ t)) (Set.Icc α β) (φ t) :=
      (t4_1_0w (Set.Icc α β) F (φ t) (g (φ t))).mp (hF (φ t) hz)
    have hinner : HasDerivWithinAt φ (-1) (Set.Icc α β) t := by
      have hda : HasDerivAt (fun x : ℝ => α + β - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (α + β)
      exact hda.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun u => F (φ u))
        (g (φ t) * -1) (Set.Icc α β) t :=
      houter.comp t hinner hmap
    have hder : HasDer (Set.Icc α β) R t (-g (φ t)) := by
      rw [show -g (φ t) = g (φ t) * -1 by ring]
      exact (t4_1_0w (Set.Icc α β) R t (g (φ t) * -1)).mpr hcomp
    exact hder
  -- The reversed antiderivative is continuous on the interval.
  have hRcont : ContOn (Set.Icc α β) R := by
    intro t ht
    exact t4_1_2 (Set.Icc α β) R t (-g (φ t)) (hRder t ht)
  -- The reversed integrand is continuous on the interval.
  have hφcont : ContinuousOn φ (Set.Icc α β) := by
    show ContinuousOn (fun t : ℝ => α + β - t) (Set.Icc α β)
    fun_prop
  have hgcont : ContinuousOn g (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) g).mp hg
  let k : ℝ → ℝ := fun t => -g (φ t)
  have hkcont : ContOn (Set.Icc α β) k := by
    rw [tIII_0_0d]
    exact ContinuousOn.neg (hgcont.comp hφcont hmap)
  -- The reversed integrand is integrable.
  have hkInt : Integrable α β k := by
    exact t6_1_9 α β (le_of_lt hαβ) k hkcont
  -- Its integral is the endpoint difference of the reversed antiderivative.
  have hIntR : integral α β k = R β - R α := by
    apply t6_5_1 α β hαβ k R hkInt hRcont
    intro t ht
    exact hRder t (Set.mem_Icc.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  -- The reversed antiderivative has the original endpoint values in reverse order.
  have hRβ : R β = F α := by
    show F (α + β - β) = F α
    rw [show α + β - β = α by ring]
  have hRα : R α = F β := by
    show F (α + β - α) = F β
    rw [show α + β - α = β by ring]
  -- The reversed integral is the negative of the original integral.
  have hIntRev : integral α β k = -integral α β g := by
    rw [hIntR, hRβ, hRα, hIntF]
    ring
  -- The transformed line-integral integrand equals the reversed integrand.
  have hEq : ∀ t ∈ Set.Icc α β,
      P (X (φ t)) (Y (φ t)) * (-X' (φ t)) +
        Q (X (φ t)) (Y (φ t)) * (-Y' (φ t)) = k t := by
    intro t ht
    dsimp [k, g, φ]
    ring
  -- Replace the transformed integrand by the reversed integrand.
  unfold lineInt
  change integral α β
      (fun t => P (X (φ t)) (Y (φ t)) * (-X' (φ t)) +
        Q (X (φ t)) (Y (φ t)) * (-Y' (φ t))) = -integral α β g
  have hEqInt := (tIII_1_0a α β
    (fun t => P (X (φ t)) (Y (φ t)) * (-X' (φ t)) +
      Q (X (φ t)) (Y (φ t)) * (-Y' (φ t))) k hEq).2
  rw [hEqInt, hIntRev]
end P_tIII_4_1b
alias tIII_4_1b := P_tIII_4_1b.tIII_4_1b

/- III.4.2: Fundamental theorem for line integrals -/
namespace P_tIII_4_2
theorem tIII_4_2 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (α β : ℝ) (hαβ : α < β) (X Y X' Y' : ℝ → ℝ) (hγ : Curve2 U α β X Y X' Y') : lineInt α β fx fy X Y X' Y' = f (X β) (Y β) - f (X α) (Y α) := by
  let I : Set ℝ := Set.Icc α β
  let F : ℝ → ℝ := fun t => f (X t) (Y t)
  let g : ℝ → ℝ := fun t => fx (X t) (Y t) * X' t + fy (X t) (Y t) * Y' t

  -- The curve coordinates are continuous on the interval because they have derivatives there.
  have hXcont : ContOn I X := by
    intro t ht
    exact t4_1_2 I X t (X' t) (hγ.1 t ht).2.1
  -- The second coordinate is continuous for the same reason.
  have hYcont : ContOn I Y := by
    intro t ht
    exact t4_1_2 I Y t (Y' t) (hγ.1 t ht).2.2
  -- The derivative coordinates are continuous by the curve hypothesis.
  have hX'cont : ContOn I X' := hγ.2.1
  have hY'cont : ContOn I Y' := hγ.2.2
  -- Convert these continuity statements to Mathlib's form.
  have hXtop : ContinuousOn X I := (tIII_0_0d I X).mp hXcont
  -- Convert continuity of the second coordinate.
  have hYtop : ContinuousOn Y I := (tIII_0_0d I Y).mp hYcont
  -- Convert continuity of the first derivative coordinate.
  have hX'top : ContinuousOn X' I := (tIII_0_0d I X').mp hX'cont
  -- Convert continuity of the second derivative coordinate.
  have hY'top : ContinuousOn Y' I := (tIII_0_0d I Y').mp hY'cont

  -- The chain rule gives the derivative of the composition along the curve.
  have hFder : ∀ t ∈ I, HasDer I F t (g t) := by
    intro t ht
    exact tIII_4_0b U hU I f fx fy hf X Y t (X' t) (Y' t) ht
      (hγ.1 t ht).1 (hγ.1 t ht).2.1 (hγ.1 t ht).2.2
  -- The composition is continuous because it has a derivative at every interval point.
  have hFcont : ContOn I F := by
    intro t ht
    exact t4_1_2 I F t (g t) (hFder t ht)

  -- The integrand is continuous within the interval at each of its points.
  have hgTop : ContinuousOn g I := by
    intro t ht
    have hXt : ContinuousWithinAt X I t := hXtop t ht
    have hYt : ContinuousWithinAt Y I t := hYtop t ht
    have hX't : ContinuousWithinAt X' I t := hX'top t ht
    have hY't : ContinuousWithinAt Y' I t := hY'top t ht
    -- The curve as a pair is continuous within the interval.
    have hpair : ContinuousWithinAt (fun s : ℝ => (X s, Y s)) I t :=
      hXt.prodMk hYt
    -- The partial derivative functions are continuous at the point on the curve.
    have hfxAt : ContinuousAt (fun p : ℝ × ℝ => fx p.1 p.2) (X t, Y t) :=
      (tIII_0_0c.1 fx (X t) (Y t)).mp
        ((hf (X t) (Y t) (hγ.1 t ht).1).2.2.1)
    -- The other partial derivative is continuous at that point as well.
    have hfyAt : ContinuousAt (fun p : ℝ × ℝ => fy p.1 p.2) (X t, Y t) :=
      (tIII_0_0c.1 fy (X t) (Y t)).mp
        ((hf (X t) (Y t) (hγ.1 t ht).1).2.2.2)
    -- Composing with the curve preserves continuity within the interval.
    have hfx : ContinuousWithinAt (fun s => fx (X s) (Y s)) I t := by
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun p : ℝ × ℝ => fx p.1 p.2)
        (f := fun s : ℝ => (X s, Y s)) hfxAt hpair
    -- The same composition argument applies to the other partial derivative.
    have hfy : ContinuousWithinAt (fun s => fy (X s) (Y s)) I t := by
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun p : ℝ × ℝ => fy p.1 p.2)
        (f := fun s : ℝ => (X s, Y s)) hfyAt hpair
    -- Products and sums of these continuous functions give continuity of the integrand.
    change ContinuousWithinAt
      (fun s => fx (X s) (Y s) * X' s + fy (X s) (Y s) * Y' s) I t
    exact (hfx.mul hX't).add (hfy.mul hY't)

  -- The integrand is continuous on the interval in the original notation.
  have hgcont : ContOn I g := (tIII_0_0d I g).mpr hgTop
  -- Continuity implies integrability on the interval.
  have hgint : Integrable α β g := by
    apply t6_1_9 α β (le_of_lt hαβ) g
    simpa [I] using hgcont
  -- The composition is continuous on the interval in the original notation.
  have hFcont' : ContOn (Set.Icc α β) F := by
    simpa [I] using hFcont
  -- Its derivative agrees with the integrand at every interior point.
  have hder : ∀ t ∈ Set.Ioo α β, HasDer (Set.Icc α β) F t (g t) := by
    intro t ht
    have htI : t ∈ I := by
      dsimp [I]
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact hFder t htI
  -- Apply the fundamental theorem of calculus to the composition.
  have hFTC : integral α β g = F β - F α :=
    t6_5_1 α β hαβ g F hgint hFcont' hder
  -- Unfold the line integral and the composed function to obtain the result.
  simpa [lineInt, g, F] using hFTC
end P_tIII_4_2
alias tIII_4_2 := P_tIII_4_2.tIII_4_2

/- III.4.3: Gradient fields have zero integral along closed curves -/
namespace P_tIII_4_3
theorem tIII_4_3 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (α β : ℝ) (hαβ : α < β) (X Y X' Y' : ℝ → ℝ) (hγ : Curve2 U α β X Y X' Y') (hX : X α = X β) (hY : Y α = Y β) : lineInt α β fx fy X Y X' Y' = 0 := by
  -- The line integral equals the difference of the endpoint values.
  have hfund :
      lineInt α β fx fy X Y X' Y' =
        f (X β) (Y β) - f (X α) (Y α) :=
    tIII_4_2 U hU f fx fy hf α β hαβ X Y X' Y' hγ
  -- Equal endpoints make that difference zero.
  rw [hfund]
  simp [hX, hY]
end P_tIII_4_3
alias tIII_4_3 := P_tIII_4_3.tIII_4_3

/- III.4.4: A gradient field has equal mixed derivatives -/
namespace P_tIII_4_4
theorem tIII_4_4 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f P Q Px Py Qx Qy : ℝ → ℝ → ℝ) (hf : C1On U f P Q) (hP : C1On U P Px Py) (hQ : C1On U Q Qx Qy) : ∀ x y, (x, y) ∈ U → Py x y = Qx x y := by
  intro x y hxy
  -- Choose a neighborhood of the point contained in U.
  obtain ⟨r, hr, hball⟩ := hU x y hxy
  -- Collect the four derivative identities throughout that neighborhood.
  have hder : ∀ u v, |u - x| < r → |v - y| < r →
      HasDer Set.univ (fun s => f s v) u (P u v) ∧
      HasDer Set.univ (fun t => f u t) v (Q u v) ∧
      HasDer Set.univ (fun t => P u t) v (Py u v) ∧
      HasDer Set.univ (fun s => Q s v) u (Qx u v) := by
    intro u v hu hv
    have hmem : (u, v) ∈ U := hball u v hu hv
    have hfuv := hf u v hmem
    have hPuv := hP u v hmem
    have hQuv := hQ u v hmem
    exact ⟨hfuv.1, hfuv.2.1, hPuv.2.1, hQuv.1⟩
  -- The mixed derivative fields are continuous at the chosen point.
  have h₁ : Cts2 Py x y := (hP x y hxy).2.2.2
  have h₂ : Cts2 Qx x y := (hQ x y hxy).2.2.1
  -- Apply equality of mixed derivatives on the neighborhood.
  exact tII_6_11 f P Q Py Qx x y r hr hder h₁ h₂
end P_tIII_4_4
alias tIII_4_4 := P_tIII_4_4.tIII_4_4

/- III.4.5a: A neighbourhood of a segment from the origin -/
namespace P_tIII_4_5a
theorem tIII_4_5a (U : Set (ℝ × ℝ)) (hU : Open2 U) (hs : ∀ x y, (x, y) ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * x, t * y) ∈ U) (x y : ℝ) (h : (x, y) ∈ U) : ∃ r > 0, ∀ u v, |u - x| ≤ r → |v - y| ≤ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * u, t * v) ∈ U := by
  obtain ⟨ρ, hρ, hball⟩ := hU x y h
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro u v hu hv t ht0 ht1
  -- The horizontal bound is strictly smaller than the open-ball radius.
  have hu' : |u - x| < ρ := by
    have hhalf : ρ / 2 < ρ := by linarith
    exact lt_of_le_of_lt hu hhalf
  -- The vertical bound is strictly smaller than the open-ball radius.
  have hv' : |v - y| < ρ := by
    have hhalf : ρ / 2 < ρ := by linarith
    exact lt_of_le_of_lt hv hhalf
  -- The point lies in the open set.
  have huv : (u, v) ∈ U := hball u v hu' hv'
  exact hs u v huv t ht0 ht1
end P_tIII_4_5a
alias tIII_4_5a := P_tIII_4_5a.tIII_4_5a

/- III.4.5b: The integrand of the potential, differentiated in x -/
namespace P_tIII_4_5b
theorem tIII_4_5b (U : Set (ℝ × ℝ)) (hU : Open2 U) (P Q Px Py Qx Qy : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) (hQ : C1On U Q Qx Qy) (x y r : ℝ) (hr : 0 < r) (h : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * s, t * y) ∈ U) : CtsRect (x - r) (x + r) 0 1 (fun s t => s * P (t * s) (t * y) + y * Q (t * s) (t * y)) ∧ CtsRect (x - r) (x + r) 0 1 (fun s t => P (t * s) (t * y) + s * (t * Px (t * s) (t * y)) + y * (t * Qx (t * s) (t * y))) ∧ ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDer Set.univ (fun u => u * P (t * u) (t * y) + y * Q (t * u) (t * y)) s (P (t * s) (t * y) + s * (t * Px (t * s) (t * y)) + y * (t * Qx (t * s) (t * y))) := by
  -- A continuous coefficient stays continuous after the substitution (s, t) ↦ (ts, ty).
  have key : ∀ G : ℝ → ℝ → ℝ, (∀ a b, (a, b) ∈ U → Cts2 G a b) →
      ContinuousOn (fun p : ℝ × ℝ => G (p.2 * p.1) (p.2 * y))
        (Set.Icc (x - r) (x + r) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro G hG p hp
    have h1 : ContinuousAt (fun q : ℝ × ℝ => G q.1 q.2) (p.2 * p.1, p.2 * y) :=
      (tIII_0_0c.1 G _ _).mp (hG _ _ (h p.1 hp.1 p.2 hp.2))
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.2 * q.1, q.2 * y)) p := by fun_prop
    exact (ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.2 * q.1, q.2 * y))
      (g := fun q : ℝ × ℝ => G q.1 q.2) h1 h2).continuousWithinAt
  have hPc := key P (fun a b hab => tIII_0_4a U hU P Px Py hP a b hab)
  have hQc := key Q (fun a b hab => tIII_0_4a U hU Q Qx Qy hQ a b hab)
  have hPxc := key Px (fun a b hab => (hP a b hab).2.2.1)
  have hQxc := key Qx (fun a b hab => (hQ a b hab).2.2.1)
  refine ⟨(tIII_0_0a _ _ _ _ _).mpr ?_, (tIII_0_0a _ _ _ _ _).mpr ?_, ?_⟩
  -- The integrand is a sum of products of continuous functions.
  · exact (continuousOn_fst.mul hPc).add (continuousOn_const.mul hQc)
  -- The same holds for its derivative.
  · exact (hPc.add (continuousOn_fst.mul (continuousOn_snd.mul hPxc))).add
      (continuousOn_const.mul (continuousOn_snd.mul hQxc))
  -- The derivative in s comes from the chain rule and the product rule.
  · intro s hs t ht
    have hmem := h s hs t ht
    have hlin : HasDerivAt (fun u : ℝ => t * u) t s :=
      ((hasDerivAt_id' s).const_mul t).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun v => P v (t * y)) (Px (t * s) (t * y)) (t * s) :=
      (t4_1_0 _ _ _).mp (hP _ _ hmem).1
    have hq1 : HasDerivAt (fun v => Q v (t * y)) (Qx (t * s) (t * y)) (t * s) :=
      (t4_1_0 _ _ _).mp (hQ _ _ hmem).1
    have hp2 : HasDerivAt (fun u => P (t * u) (t * y)) (Px (t * s) (t * y) * t) s :=
      HasDerivAt.comp (h₂ := fun v => P v (t * y)) (h := fun u : ℝ => t * u) s hp1 hlin
    have hq2 : HasDerivAt (fun u => Q (t * u) (t * y)) (Qx (t * s) (t * y) * t) s :=
      HasDerivAt.comp (h₂ := fun v => Q v (t * y)) (h := fun u : ℝ => t * u) s hq1 hlin
    have hfin := ((hasDerivAt_id' s).mul hp2).add (hq2.const_mul y)
    exact (t4_1_0 _ _ _).mpr (hfin.congr_deriv (by ring))
end P_tIII_4_5b
alias tIII_4_5b := P_tIII_4_5b.tIII_4_5b

/- III.4.5c: The derivative of t P(tx, ty) -/
namespace P_tIII_4_5c
theorem tIII_4_5c (U : Set (ℝ × ℝ)) (hU : Open2 U) (P Px Py : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) (x y : ℝ) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * x, t * y) ∈ U) : integral 0 1 (fun t => P (t * x) (t * y) + t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y)) = P x y := by
  -- Linear maps s ↦ s * c have derivative c.
  have hlin : ∀ (c t : ℝ), HasDerivAt (fun s : ℝ => s * c) c t := by
    intro c t
    have h0 : HasDerivAt (fun s : ℝ => s * c) (1 * c) t :=
      (hasDerivAt_id' t).mul_const c
    exact h0.congr_deriv (by ring)
  -- Continuity in the plane gives continuity along the line.
  have key : ∀ (G : ℝ → ℝ → ℝ) (t : ℝ), Cts2 G (t * x) (t * y) →
      ContinuousAt (fun s : ℝ => G (s * x) (s * y)) t := by
    intro G t hG
    have h1 : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2)
        ((fun s : ℝ => (s * x, s * y)) t) :=
      (tIII_0_0c.1 G (t * x) (t * y)).mp hG
    have h2 : ContinuousAt (fun s : ℝ => (s * x, s * y)) t := by
      fun_prop
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ => G p.1 p.2)
      (f := fun s : ℝ => (s * x, s * y)) h1 h2
  -- P(sx, sy) is continuous on the interval.
  have hPc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => P (s * x) (s * y)) t :=
    fun t ht => key P t (tIII_0_4a U hU P Px Py hP (t * x) (t * y) (h t ht))
  -- The partial derivatives along the line are continuous.
  have hXc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => Px (s * x) (s * y)) t :=
    fun t ht => key Px t ((hP (t * x) (t * y) (h t ht)).2.2.1)
  have hYc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => Py (s * x) (s * y)) t :=
    fun t ht => key Py t ((hP (t * x) (t * y) (h t ht)).2.2.2)
  -- The integrand is continuous, hence integrable.
  have hfc : ContinuousOn
      (fun s : ℝ => P (s * x) (s * y) + s *
        (Px (s * x) (s * y) * x + Py (s * x) (s * y) * y))
      (Set.Icc 0 1) := by
    intro t ht
    have hs : ContinuousAt (fun s : ℝ => s) t := by fun_prop
    have hcx : ContinuousAt (fun _ : ℝ => x) t := continuousAt_const
    have hcy : ContinuousAt (fun _ : ℝ => y) t := continuousAt_const
    exact ((hPc t ht).add
      (hs.mul
        (((hXc t ht).mul hcx).add
          ((hYc t ht).mul hcy)))).continuousWithinAt
  have hf : Integrable 0 1
      (fun s : ℝ => P (s * x) (s * y) + s *
        (Px (s * x) (s * y) * x + Py (s * x) (s * y) * y)) :=
    t6_1_9 0 1 (by norm_num) _
      ((tIII_0_0d _ _).mpr hfc)
  -- F(s) = s * P(sx, sy) is continuous on the interval.
  have hFc : ContinuousOn (fun s : ℝ => s * P (s * x) (s * y))
      (Set.Icc 0 1) := by
    intro t ht
    have hs : ContinuousAt (fun s : ℝ => s) t := by fun_prop
    exact (hs.mul (hPc t ht)).continuousWithinAt
  have hF : ContOn (Set.Icc 0 1) (fun s : ℝ => s * P (s * x) (s * y)) :=
    (tIII_0_0d _ _).mpr hFc
  -- F has the integrand as its derivative in the open interval.
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDer (Set.Icc 0 1) (fun s : ℝ => s * P (s * x) (s * y)) t
        (P (t * x) (t * y) +
          t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y)) := by
    intro t ht'
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht'
    -- The two coordinate functions have derivatives x and y.
    have hX : HasDer (Set.Icc 0 1) (fun s : ℝ => s * x) t x :=
      (t4_1_0w _ _ _ _).mpr (hlin x t).hasDerivWithinAt
    have hY : HasDer (Set.Icc 0 1) (fun s : ℝ => s * y) t y :=
      (t4_1_0w _ _ _ _).mpr (hlin y t).hasDerivWithinAt
    -- The chain rule differentiates P along the line.
    have hG := tIII_4_0b U hU (Set.Icc 0 1) P Px Py hP
      (fun s => s * x) (fun s => s * y) t x y ht (h t ht) hX hY
    have hGh : HasDer (Set.Icc 0 1)
        (fun s : ℝ => P (s * x) (s * y)) t
        (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y) := hG
    -- The identity function has derivative 1.
    have hid : HasDer (Set.Icc 0 1) (fun s : ℝ => s) t 1 :=
      (t4_1_0w _ _ _ _).mpr (hasDerivAt_id' t).hasDerivWithinAt
    -- The product rule gives the derivative of F.
    have hprod := t4_1_4b (Set.Icc 0 1) (fun s : ℝ => s)
      (fun s : ℝ => P (s * x) (s * y)) t 1 _ hid hGh
    have e : P (t * x) (t * y) +
          t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y)
        = 1 * P (t * x) (t * y) +
          t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y) := by
      ring
    rw [e]
    exact hprod
  -- The fundamental theorem evaluates the integral.
  have hint := t6_5_1 0 1 (by norm_num)
    (fun s : ℝ => P (s * x) (s * y) + s *
      (Px (s * x) (s * y) * x + Py (s * x) (s * y) * y))
    (fun s : ℝ => s * P (s * x) (s * y)) hf hF hd
  rw [hint]
  norm_num
end P_tIII_4_5c
alias tIII_4_5c := P_tIII_4_5c.tIII_4_5c

/- III.4.5d: The potential has the derivative P in x -/
namespace P_tIII_4_5d
theorem tIII_4_5d (U : Set (ℝ × ℝ)) (hU : Open2 U) (hs : ∀ x y, (x, y) ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * x, t * y) ∈ U) (P Q Px Py Qx Qy : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) (hQ : C1On U Q Qx Qy) (h : ∀ x y, (x, y) ∈ U → Py x y = Qx x y) (x y : ℝ) (hxy : (x, y) ∈ U) : HasDer Set.univ (fun s => integral 0 1 (fun t => s * P (t * s) (t * y) + y * Q (t * s) (t * y))) x (P x y) := by
  -- Obtain a rectangle around x whose radial segments stay in U.
  obtain ⟨r, hr, hrad⟩ := tIII_4_5a U hU hs x y hxy

  let F : ℝ → ℝ → ℝ := fun s t =>
    s * P (t * s) (t * y) + y * Q (t * s) (t * y)
  let G : ℝ → ℝ → ℝ := fun s t =>
    P (t * s) (t * y) + s * (t * Px (t * s) (t * y)) +
      y * (t * Qx (t * s) (t * y))

  -- Every point (t*s, t*y) with s in [x-r, x+r] and t in [0,1] lies in U.
  have hbox : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t * s, t * y) ∈ U := by
    intro s hs' t ht'
    rcases hs' with ⟨h1, h2⟩
    rcases ht' with ⟨ht0, ht1⟩
    -- The horizontal distance |s - x| is at most r.
    have hsabs : |s - x| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    -- The vertical distance |y - y| is zero, hence at most r.
    have hyabs : |y - y| ≤ r := by
      rw [sub_self, abs_zero]
      exact hr.le
    exact hrad s y hsabs hyabs t ht0 ht1

  -- The integrand F and its s-derivative G are continuous and differentiable on the box.
  have hb := tIII_4_5b U hU P Q Px Py Qx Qy hP hQ x y r hr hbox
  rcases hb with ⟨hctsF, hctsG, hder⟩
  have hctsF' : CtsRect (x - r) (x + r) 0 1 F := hctsF
  have hctsG' : CtsRect (x - r) (x + r) 0 1 G := hctsG
  have hder' : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDer Set.univ (fun u => F u t) s (G s t) :=
    fun s hs' t ht' => hder s hs' t ht'

  -- Differentiating the integral in s gives the integral of G at x.
  have hderiv := tIII_1_10c x r 0 1 hr (by norm_num) F G hctsF' hctsG' hder'

  -- At x, the integrand G x t equals P(tx, ty) + t(Px·x + Py·y), using Qx = Py.
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G x t = P (t * x) (t * y) +
        t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y) := by
    intro t ht
    have hu : (t * x, t * y) ∈ U := hs x y hxy t ht.1 ht.2
    have hxy' := h (t * x) (t * y) hu
    change P (t * x) (t * y) + x * (t * Px (t * x) (t * y)) +
        y * (t * Qx (t * x) (t * y)) =
      P (t * x) (t * y) +
        t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y)
    rw [← hxy']
    ring

  -- Replace the integral of G x by the radial integrand, pointwise on [0,1].
  have hIntEq := tIII_1_0a 0 1 (fun t => G x t)
    (fun t => P (t * x) (t * y) +
      t * (Px (t * x) (t * y) * x + Py (t * x) (t * y) * y)) hpoint
  rcases hIntEq with ⟨_, hIntEq⟩

  -- The radial integral equals P x y by the earlier theorem.
  have hradial := tIII_4_5c U hU P Px Py hP x y
    (fun t ht => hs x y hxy t ht.1 ht.2)
  have hInt : integral 0 1 (fun t => G x t) = P x y :=
    hIntEq.trans hradial

  -- Substitute this value into the derivative of the integral.
  have hfinal : integral 0 1 (G x) = P x y := hInt
  rw [hfinal] at hderiv
  exact hderiv
end P_tIII_4_5d
alias tIII_4_5d := P_tIII_4_5d.tIII_4_5d

/- III.4.5: Poincaré's lemma on star-shaped sets -/
namespace P_tIII_4_5
theorem tIII_4_5 (U : Set (ℝ × ℝ)) (hU : Open2 U) (hs : ∀ x y, (x, y) ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * x, t * y) ∈ U) (P Q Px Py Qx Qy : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) (hQ : C1On U Q Qx Qy) (h : ∀ x y, (x, y) ∈ U → Py x y = Qx x y) : ∃ f : ℝ → ℝ → ℝ, C1On U f P Q := by
  have sw : ∀ (g : ℝ → ℝ → ℝ) (a b : ℝ), Cts2 g b a → Cts2 (fun y x => g x y) a b := by
    intro g a b hg ε hε
    obtain ⟨δ, hδ, h'⟩ := hg ε hε
    exact ⟨δ, hδ, fun u v hu hv => h' v u hv hu⟩
  -- The same situation with the two variables exchanged.
  have hUo : Open2 {p : ℝ × ℝ | (p.2, p.1) ∈ U} := fun a b hab => by
    obtain ⟨r, hr, h'⟩ := hU b a hab
    exact ⟨r, hr, fun u v hu hv => h' v u hv hu⟩
  have hQo : C1On {p : ℝ × ℝ | (p.2, p.1) ∈ U} (fun y x => Q x y) (fun y x => Qy x y)
      (fun y x => Qx x y) := fun a b hab =>
    ⟨(hQ b a hab).2.1, (hQ b a hab).1, sw Qy a b (hQ b a hab).2.2.2, sw Qx a b (hQ b a hab).2.2.1⟩
  have hPo : C1On {p : ℝ × ℝ | (p.2, p.1) ∈ U} (fun y x => P x y) (fun y x => Py x y)
      (fun y x => Px x y) := fun a b hab =>
    ⟨(hP b a hab).2.1, (hP b a hab).1, sw Py a b (hP b a hab).2.2.2, sw Px a b (hP b a hab).2.2.1⟩
  -- The potential is the integral along the segment from the origin.
  refine ⟨fun x y => integral 0 1 (fun t => x * P (t * x) (t * y) + y * Q (t * x) (t * y)), ?_⟩
  intro x y hxy
  refine ⟨tIII_4_5d U hU hs P Q Px Py Qx Qy hP hQ h x y hxy, ?_,
    tIII_0_4a U hU P Px Py hP x y hxy, tIII_0_4a U hU Q Qx Qy hQ x y hxy⟩
  have h1 := tIII_4_5d {p : ℝ × ℝ | (p.2, p.1) ∈ U} hUo (fun a b hab t h0 h1 => hs b a hab t h0 h1)
    (fun y x => Q x y) (fun y x => P x y) (fun y x => Qy x y) (fun y x => Qx x y)
    (fun y x => Py x y) (fun y x => Px x y) hQo hPo (fun a b hab => (h b a hab).symm) y x hxy
  have e : (fun s => integral 0 1 (fun t => x * P (t * x) (t * s) + s * Q (t * x) (t * s))) =
      fun s => integral 0 1 (fun t => s * Q (t * x) (t * s) + x * P (t * x) (t * s)) := by
    funext s
    congr 1
    funext t
    ring
  show HasDer Set.univ
    (fun s => integral 0 1 (fun t => x * P (t * x) (t * s) + s * Q (t * x) (t * s))) y (Q x y)
  rw [e]
  exact h1
end P_tIII_4_5
alias tIII_4_5 := P_tIII_4_5.tIII_4_5

/- III.4.6f: A quadratic bound makes the derivative zero -/
namespace P_tIII_4_6f
theorem tIII_4_6f (S : ℝ → ℝ) (t C : ℝ) (hC : 0 < C) (h : ∀ s, |S s - S t| ≤ C * (s - t) ^ 2) : HasDer Set.univ S t 0 := by
  unfold HasDer FunLim
  intro ε hε
  -- Choose δ = ε / C, which is positive since ε and C are positive.
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro s _ hsne hdist
  -- The distance |s - t| is positive because s ≠ t.
  have hden : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hsne)
  -- The quadratic bound, rewritten using |s - t|^2 = (s - t)^2.
  have hsq : |S s - S t| ≤ C * |s - t| ^ 2 := by
    rw [sq_abs]
    exact h s
  -- From |s - t| < ε / C we get C * |s - t| < ε.
  have hlt : C * |s - t| < ε := by
    have h1 : |s - t| * C < ε := (lt_div_iff₀ hC).mp hdist
    rw [mul_comm]
    exact h1
  -- Multiply the linear bound by |s - t| > 0 to get the quadratic bound below ε * |s - t|.
  have h3 : C * |s - t| * |s - t| < ε * |s - t| := mul_lt_mul_of_pos_right hlt hden
  have h4 : C * |s - t| ^ 2 = C * |s - t| * |s - t| := by ring
  have h5 : |S s - S t| < ε * |s - t| :=
    lt_of_le_of_lt (hsq.trans h4.le) h3
  -- Turn the goal into |S s - S t| / |s - t| < ε and conclude.
  show |(S s - S t) / (s - t) - 0| < ε
  rw [sub_zero, abs_div]
  rw [div_lt_iff₀ hden]
  exact h5
end P_tIII_4_6f
alias tIII_4_6f := P_tIII_4_6f.tIII_4_6f

/- III.4.6g: Bounds for the cubic step -/
namespace P_tIII_4_6g
theorem tIII_4_6g (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ 3 * t ^ 2 - 2 * t ^ 3 ∧ 3 * t ^ 2 - 2 * t ^ 3 ≤ 1 ∧ 3 * t ^ 2 - 2 * t ^ 3 ≤ 3 * t ^ 2 ∧ 1 - (3 * t ^ 2 - 2 * t ^ 3) ≤ 3 * (t - 1) ^ 2 := by
  constructor
  · -- The cubic is nonnegative because both factors are nonnegative.
    have hfactor : 0 ≤ 3 - 2 * t := by linarith
    have hprod : 0 ≤ t ^ 2 * (3 - 2 * t) :=
      mul_nonneg (sq_nonneg t) hfactor
    nlinarith
  constructor
  · -- The difference from one is a product of nonnegative factors.
    have hprod : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) :=
      mul_nonneg (sq_nonneg (1 - t)) (by nlinarith [h₀])
    nlinarith
  constructor
  · -- The cubic term being subtracted is nonnegative.
    nlinarith [pow_nonneg h₀ 3]
  · -- The remaining difference is twice a nonnegative cube.
    have hcube : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
end P_tIII_4_6g
alias tIII_4_6g := P_tIII_4_6g.tIII_4_6g

/- III.4.6h: The derivative inside the step -/
namespace P_tIII_4_6h
theorem tIII_4_6h (S : ℝ → ℝ) (hS : ∀ s, 0 ≤ s → s ≤ 1 → S s = 3 * s ^ 2 - 2 * s ^ 3) (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : HasDer Set.univ S t (6 * (t * (1 - t))) := by
  -- The derivative of 3x^2 at t is 6t.
  have hA : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_mul 3
    refine h.congr_deriv ?_
    norm_num <;> ring
  -- The derivative of 2x^3 at t is 6t^2.
  have hB : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
    have h := (hasDerivAt_pow 3 t).const_mul 2
    refine h.congr_deriv ?_
    norm_num <;> ring
  -- The polynomial 3x^2 - 2x^3 has derivative 6t - 6t^2 = 6t(1 - t) at t.
  have hpoly : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * (t * (1 - t))) t := by
    refine (hA.sub hB).congr_deriv ?_
    ring
  -- S agrees with the polynomial on a neighbourhood of t, since 0 < t < 1.
  have heq : S =ᶠ[nhds t] (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with x hx
    exact hS x (le_of_lt hx.1) (le_of_lt hx.2)
  -- Transfer the derivative from the polynomial to S.
  have hSderiv : HasDerivAt S (6 * (t * (1 - t))) t :=
    hpoly.congr_of_eventuallyEq heq
  -- Convert the derivative statement to the definition of HasDer.
  exact (t4_1_0 S t (6 * (t * (1 - t)))).2 hSderiv
end P_tIII_4_6h
alias tIII_4_6h := P_tIII_4_6h.tIII_4_6h

/- III.4.6i: A function that is constant near a point -/
namespace P_tIII_4_6i
theorem tIII_4_6i (S : ℝ → ℝ) (t c r : ℝ) (hr : 0 < r) (h : ∀ s, |s - t| < r → S s = c) : HasDer Set.univ S t 0 := by
  -- Unfold the derivative and limit definitions.
  unfold HasDer FunLim
  intro ε hε
  -- Use the neighborhood on which the function is constant.
  refine ⟨r, hr, ?_⟩
  intro x hx hne hdist
  -- The function takes the constant value at the point.
  have ht : S t = c := by
    apply h
    simpa using hr
  -- The function takes the constant value at the nearby point.
  have hs : S x = c := h x hdist
  -- The difference quotient is zero, so it is within ε of zero.
  simpa [hs, ht] using hε
end P_tIII_4_6i
alias tIII_4_6i := P_tIII_4_6i.tIII_4_6i

/- III.4.6a: A smooth step -/
namespace P_tIII_4_6a
theorem tIII_4_6a : ∃ S S' : ℝ → ℝ, (∀ t, HasDer Set.univ S t (S' t)) ∧ ContOn Set.univ S' ∧ (∀ t, 0 ≤ S t ∧ S t ≤ 1) ∧ (∀ t ≤ 0, S t = 0 ∧ S' t = 0) ∧ ∀ t ≥ 1, S t = 1 ∧ S' t = 0 := by
  let S : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3
  let S' : ℝ → ℝ := fun t => 6 * max 0 (t * (1 - t))
  -- The step function is given by its defining cases.
  have hS : ∀ t, S t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3 := by
    intro t
    rfl
  -- The derivative candidate is given by its defining formula.
  have hS' : ∀ t, S' t = 6 * max 0 (t * (1 - t)) := by
    intro t
    rfl
  -- The step function is zero on the left.
  have hleft : ∀ t, t ≤ 0 → S t = 0 := by
    intro t ht
    rw [hS, if_pos ht]
  -- The step function is one on the right.
  have hright : ∀ t, 1 ≤ t → S t = 1 := by
    intro t ht
    rw [hS, if_neg (by linarith : ¬ t ≤ 0), if_pos ht]
  -- The step function agrees with the cubic on the unit interval.
  have hformula : ∀ s, 0 ≤ s → s ≤ 1 → S s = 3 * s ^ 2 - 2 * s ^ 3 := by
    intro s hs0 hs1
    by_cases h0 : s = 0
    · subst s
      rw [hS]
      norm_num
    · by_cases h1 : s = 1
      · subst s
        rw [hS, if_neg (by norm_num), if_pos (le_refl 1)]
        norm_num
      · rw [hS, if_neg (by
          intro h
          exact h0 (le_antisymm h hs0))]
        rw [if_neg (by
          intro h
          exact h1 (le_antisymm hs1 h))]
  -- The values of the step function lie between zero and one.
  have hSrange : ∀ t, 0 ≤ S t ∧ S t ≤ 1 := by
    intro t
    by_cases ht : t ≤ 0
    · rw [hleft t ht]
      norm_num
    · by_cases ht1 : 1 ≤ t
      · rw [hright t ht1]
        norm_num
      · have ht0 : 0 < t := not_le.mp ht
        have ht1' : t < 1 := not_le.mp ht1
        rw [hformula t ht0.le ht1'.le]
        exact ⟨(tIII_4_6g t ht0.le ht1'.le).1,
          (tIII_4_6g t ht0.le ht1'.le).2.1⟩
  -- The derivative candidate is zero on the left.
  have hS'left : ∀ t, t ≤ 0 → S' t = 0 := by
    intro t ht
    have hprod : t * (1 - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht (by linarith)
    rw [hS', max_eq_left hprod]
    ring
  -- The derivative candidate is zero on the right.
  have hS'right : ∀ t, 1 ≤ t → S' t = 0 := by
    intro t ht
    have hprod : t * (1 - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [hS', max_eq_left hprod]
    ring
  -- On the unit interval, the derivative candidate is the polynomial derivative.
  have hS'formula : ∀ t, 0 ≤ t → t ≤ 1 → S' t = 6 * (t * (1 - t)) := by
    intro t ht0 ht1
    have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    rw [hS', max_eq_right hprod]
  -- The step function is bounded by three times the square of its argument.
  have hbound0 : ∀ s, |S s| ≤ 3 * s ^ 2 := by
    intro s
    by_cases hs : s ≤ 0
    · rw [hleft s hs]
      simp
      positivity
    · by_cases hs1 : 1 ≤ s
      · rw [hright s hs1]
        simp
        nlinarith
      · have hs0 : 0 < s := not_le.mp hs
        have hs1' : s < 1 := not_le.mp hs1
        have hg := tIII_4_6g s hs0.le hs1'.le
        rw [hformula s hs0.le hs1'.le, abs_of_nonneg hg.1]
        exact hg.2.2.1
  -- The distance from the step function to one is bounded near one.
  have hbound1 : ∀ s, |S s - 1| ≤ 3 * (s - 1) ^ 2 := by
    intro s
    by_cases hs1 : 1 ≤ s
    · rw [hright s hs1]
      simp
      positivity
    · by_cases hs : s ≤ 0
      · rw [hleft s hs]
        simp
        nlinarith [sq_nonneg s]
      · have hs0 : 0 < s := not_le.mp hs
        have hs1' : s < 1 := not_le.mp hs1
        have hval := hformula s hs0.le hs1'.le
        have hfactor : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (s - 1) ^ 2 * (1 + 2 * s) := by
          ring
        have hprod : 0 ≤ (3 - (1 + 2 * s)) * (s - 1) ^ 2 :=
          mul_nonneg (by nlinarith) (sq_nonneg (s - 1))
        rw [hval, abs_le]
        constructor <;> nlinarith [hfactor, hprod]
  -- The step function has the required derivative at every point.
  have hder : ∀ t, HasDer Set.univ S t (S' t) := by
    intro t
    by_cases htneg : t < 0
    · have hconst : ∀ s, |s - t| < -t → S s = 0 := by
        intro s hdist
        have hh := abs_lt.mp hdist
        have hsneg : s < 0 := by
          linarith [hh.2]
        exact hleft s hsneg.le
      have hd : HasDer Set.univ S t 0 :=
        tIII_4_6i S t 0 (-t) (by linarith) hconst
      rw [hS'left t (le_of_lt htneg)]
      exact hd
    · by_cases hteq0 : t = 0
      · have hSzero : S 0 = 0 := hleft 0 (le_refl 0)
        have hineq : ∀ s, |S s - S 0| ≤ 3 * (s - 0) ^ 2 := by
          intro s
          rw [hSzero]
          simpa using hbound0 s
        have hd : HasDer Set.univ S 0 0 :=
          tIII_4_6f S 0 3 (by norm_num) hineq
        subst t
        rw [hS'left 0 (le_refl 0)]
        exact hd
      · have htpos : 0 < t := by
          by_contra h
          have htle : t ≤ 0 := le_of_not_gt h
          exact hteq0 (le_antisymm htle (le_of_not_gt htneg))
        by_cases htlt : t < 1
        · have hd : HasDer Set.univ S t (6 * (t * (1 - t))) :=
            tIII_4_6h S hformula t htpos htlt
          rw [hS'formula t htpos.le htlt.le]
          exact hd
        · have htge : 1 ≤ t := le_of_not_gt htlt
          by_cases hteq1 : t = 1
          · have hSone : S 1 = 1 := hright 1 (le_refl 1)
            have hineq : ∀ s, |S s - S 1| ≤ 3 * (s - 1) ^ 2 := by
              intro s
              rw [hSone]
              exact hbound1 s
            have hd : HasDer Set.univ S 1 0 :=
              tIII_4_6f S 1 3 (by norm_num) hineq
            subst t
            rw [hS'right 1 (le_refl 1)]
            exact hd
          · have htgt : 1 < t := by
              by_contra h
              exact hteq1 (le_antisymm (le_of_not_gt h) htge)
            have hconst : ∀ s, |s - t| < t - 1 → S s = 1 := by
              intro s hdist
              have hh := abs_lt.mp hdist
              have hspos : 1 < s := by
                linarith [hh.1]
              exact hright s hspos.le
            have hd : HasDer Set.univ S t 0 :=
              tIII_4_6i S t 1 (t - 1) (by linarith) hconst
            rw [hS'right t htge]
            exact hd
  -- The derivative candidate is continuous.
  have hcont : ContOn Set.univ S' :=
    (tIII_0_0d Set.univ S').2 (Continuous.continuousOn (by fun_prop))
  refine ⟨S, S', hder, hcont, hSrange, ?_, ?_⟩
  · intro t ht
    exact ⟨hleft t ht, hS'left t ht⟩
  · intro t ht
    exact ⟨hright t ht, hS'right t ht⟩
end P_tIII_4_6a
alias tIII_4_6a := P_tIII_4_6a.tIII_4_6a

/- III.4.6b: Two segments as one smooth curve -/
namespace P_tIII_4_6b
theorem tIII_4_6b (U : Set (ℝ × ℝ)) (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ U) (S S' : ℝ → ℝ) (h₁ : ∀ t, HasDer Set.univ S t (S' t)) (h₂ : ContOn Set.univ S') (h₃ : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (h₄ : ∀ t ≤ 0, S t = 0 ∧ S' t = 0) (h₅ : ∀ t ≥ 1, S t = 1 ∧ S' t = 0) (p q r : ℝ × ℝ) (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) : Curve2 U 0 1 (fun t => p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1)) (fun t => p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)) (fun t => 2 * S' (2 * t) * (q.1 - p.1) + 2 * S' (2 * t - 1) * (r.1 - q.1)) (fun t => 2 * S' (2 * t) * (q.2 - p.2) + 2 * S' (2 * t - 1) * (r.2 - q.2)) := by
  unfold Curve2
  -- Convert the given derivatives of the smoothing function to ordinary derivatives.
  have hS : ∀ x, HasDerivAt S (S' x) x := fun x =>
    hasDerivWithinAt_univ.mp ((t4_1_0w Set.univ S x (S' x)).mp (h₁ x))
  -- The map t ↦ 2 * t has derivative 2.
  have hlin0 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 t := fun t =>
    ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
  -- The map t ↦ 2 * t - 1 has derivative 2.
  have hlin1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := fun t =>
    (hlin0 t).sub_const 1
  -- Chain rule for S (2 * t) and S (2 * t - 1).
  have hc0 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => S (2 * x)) (S' (2 * t) * 2) t := fun t =>
    (hS (2 * t)).comp t (hlin0 t)
  have hc1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => S (2 * x - 1)) (S' (2 * t - 1) * 2) t := fun t =>
    (hS (2 * t - 1)).comp t (hlin1 t)
  -- The first coordinate is differentiable with the stated derivative.
  have hX : ∀ t : ℝ,
      HasDerivAt
        (fun x => p.1 + S (2 * x) * (q.1 - p.1) + S (2 * x - 1) * (r.1 - q.1))
        (2 * S' (2 * t) * (q.1 - p.1) + 2 * S' (2 * t - 1) * (r.1 - q.1)) t := by
    intro t
    have hs := (((hc0 t).mul_const (q.1 - p.1)).const_add p.1).add
      ((hc1 t).mul_const (r.1 - q.1))
    exact hs.congr_deriv (by ring)
  -- The second coordinate is differentiable with the stated derivative.
  have hY : ∀ t : ℝ,
      HasDerivAt
        (fun x => p.2 + S (2 * x) * (q.2 - p.2) + S (2 * x - 1) * (r.2 - q.2))
        (2 * S' (2 * t) * (q.2 - p.2) + 2 * S' (2 * t - 1) * (r.2 - q.2)) t := by
    intro t
    have hs := (((hc0 t).mul_const (q.2 - p.2)).const_add p.2).add
      ((hc1 t).mul_const (r.2 - q.2))
    exact hs.congr_deriv (by ring)
  -- The derivative S' is continuous, since ContOn on univ is continuity on univ.
  have hscont : Continuous S' := continuousOn_univ.mp ((tIII_0_0d Set.univ S').mp h₂)
  have hc2 : Continuous (fun t : ℝ => S' (2 * t)) :=
    hscont.comp (continuous_const.mul continuous_id)
  have hc3 : Continuous (fun t : ℝ => S' (2 * t - 1)) :=
    hscont.comp ((continuous_const.mul continuous_id).sub continuous_const)
  -- The velocity components are continuous.
  have hXcont : Continuous (fun t : ℝ =>
      2 * S' (2 * t) * (q.1 - p.1) + 2 * S' (2 * t - 1) * (r.1 - q.1)) := by
    fun_prop
  have hYcont : Continuous (fun t : ℝ =>
      2 * S' (2 * t) * (q.2 - p.2) + 2 * S' (2 * t - 1) * (r.2 - q.2)) := by
    fun_prop
  -- The curve stays in U for every parameter in [0, 1].
  have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1),
       p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)) ∈ U := by
    intro t ht0 ht1
    by_cases hmid : t ≤ 1 / 2
    · -- For t ≤ 1/2 the second smoothing term vanishes, so the point lies on the segment p q.
      have harg : 2 * t - 1 ≤ 0 := by linarith
      have hzero : S (2 * t - 1) = 0 := (h₄ (2 * t - 1) harg).1
      have hseg := hconv p hp q hq (S (2 * t)) (h₃ (2 * t)).1 (h₃ (2 * t)).2
      have e1 : p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1)
          = p.1 + S (2 * t) * (q.1 - p.1) := by
        rw [hzero]; ring
      have e2 : p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)
          = p.2 + S (2 * t) * (q.2 - p.2) := by
        rw [hzero]; ring
      rw [e1, e2]
      exact hseg
    · -- For t > 1/2 the first smoothing term equals one, so the point lies on the segment q r.
      push_neg at hmid
      have harg : 1 ≤ 2 * t := by linarith
      have hone : S (2 * t) = 1 := (h₅ (2 * t) harg).1
      have hseg := hconv q hq r hr (S (2 * t - 1)) (h₃ (2 * t - 1)).1 (h₃ (2 * t - 1)).2
      have e1 : p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1)
          = q.1 + S (2 * t - 1) * (r.1 - q.1) := by
        rw [hone]; ring
      have e2 : p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)
          = q.2 + S (2 * t - 1) * (r.2 - q.2) := by
        rw [hone]; ring
      rw [e1, e2]
      exact hseg
  -- Assemble the curve conditions.
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · refine ⟨hmem t ht.1 ht.2, ?_, ?_⟩
    · exact (t4_1_0w _ _ _ _).mpr (hX t).hasDerivWithinAt
    · exact (t4_1_0w _ _ _ _).mpr (hY t).hasDerivWithinAt
  · -- The first velocity component is continuous on [0, 1].
    exact (tIII_0_0d _ _).mpr hXcont.continuousOn
  · -- The second velocity component is continuous on [0, 1].
    exact (tIII_0_0d _ _).mpr hYcont.continuousOn
end P_tIII_4_6b
alias tIII_4_6b := P_tIII_4_6b.tIII_4_6b

/- III.4.6c: The line integral along two segments -/
namespace P_tIII_4_6c
theorem tIII_4_6c (U : Set (ℝ × ℝ)) (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ U) (P Q : ℝ → ℝ → ℝ) (hc : ∀ x y, (x, y) ∈ U → Cts2 P x y ∧ Cts2 Q x y) (S S' : ℝ → ℝ) (h₁ : ∀ t, HasDer Set.univ S t (S' t)) (h₂ : ContOn Set.univ S') (h₃ : ∀ t, 0 ≤ S t ∧ S t ≤ 1) (h₄ : ∀ t ≤ 0, S t = 0 ∧ S' t = 0) (h₅ : ∀ t ≥ 1, S t = 1 ∧ S' t = 0) (p q r : ℝ × ℝ) (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) : lineInt 0 1 P Q (fun t => p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1)) (fun t => p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)) (fun t => 2 * S' (2 * t) * (q.1 - p.1) + 2 * S' (2 * t - 1) * (r.1 - q.1)) (fun t => 2 * S' (2 * t) * (q.2 - p.2) + 2 * S' (2 * t - 1) * (r.2 - q.2)) = integral 0 1 (fun t => P (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2)) * (q.1 - p.1) + Q (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2)) * (q.2 - p.2)) + integral 0 1 (fun t => P (q.1 + t * (r.1 - q.1)) (q.2 + t * (r.2 - q.2)) * (r.1 - q.1) + Q (q.1 + t * (r.1 - q.1)) (q.2 + t * (r.2 - q.2)) * (r.2 - q.2)) := by
  have hS : ∀ t, HasDerivAt S (S' t) t := fun t =>
    hasDerivWithinAt_univ.mp ((t4_1_0w _ _ _ _).mp (h₁ t))
  have hSc : Continuous S' := continuousOn_univ.mp ((tIII_0_0d _ _).mp h₂)
  have d1 : ∀ t, HasDerivAt (fun t : ℝ => S (2 * t)) (2 * S' (2 * t)) t := by
    intro t
    have h := HasDerivAt.comp (h₂ := S) (h := fun t : ℝ => 2 * t) t (hS (2 * t))
      ((hasDerivAt_id' t).const_mul 2)
    exact h.congr_deriv (by ring)
  have d2 : ∀ t, HasDerivAt (fun t : ℝ => S (2 * t - 1)) (2 * S' (2 * t - 1)) t := by
    intro t
    have h := HasDerivAt.comp (h₂ := S) (h := fun t : ℝ => 2 * t - 1) t (hS (2 * t - 1))
      (((hasDerivAt_id' t).const_mul 2).sub_const 1)
    exact h.congr_deriv (by ring)
  -- The integrand along a segment in U is continuous.
  have gc : ∀ u ∈ U, ∀ v ∈ U, ContOn (Set.Icc 0 1)
      (fun t => P (u.1 + t * (v.1 - u.1)) (u.2 + t * (v.2 - u.2)) * (v.1 - u.1) +
        Q (u.1 + t * (v.1 - u.1)) (u.2 + t * (v.2 - u.2)) * (v.2 - u.2)) := by
    intro u hu v hv
    refine (tIII_0_0d _ _).mpr ?_
    intro t ht
    have hm := hc _ _ (hconv u hu v hv t ht.1 ht.2)
    have path : ContinuousAt (fun t : ℝ => (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2))) t := by
      fun_prop
    have hPc := ContinuousAt.comp (g := fun z : ℝ × ℝ => P z.1 z.2)
      (f := fun t : ℝ => (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)))
      ((tIII_0_0c.1 P _ _).mp hm.1) path
    have hQc := ContinuousAt.comp (g := fun z : ℝ × ℝ => Q z.1 z.2)
      (f := fun t : ℝ => (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)))
      ((tIII_0_0c.1 Q _ _).mp hm.2) path
    exact ((hPc.mul continuousAt_const).add (hQc.mul continuousAt_const)).continuousWithinAt
  -- Substitution of a time change that runs from 0 to 1.
  have subst : ∀ (u v : ℝ) (g H H' : ℝ → ℝ), u < v → ContOn (Set.Icc 0 1) g →
      (∀ s, HasDerivAt H (H' s) s) → Continuous H' → (∀ s, H s ∈ Set.Icc (0 : ℝ) 1) →
      H u = 0 → H v = 1 → Integrable u v (fun s => g (H s) * H' s) ∧
        integral u v (fun s => g (H s) * H' s) = integral 0 1 g := by
    intro u v g H H' huv hg hd hH' hm h0 h1
    have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    refine ⟨t6_1_9 u v huv.le _ ((tIII_0_0d _ _).mpr ?_), ?_⟩
    · exact (((tIII_0_0d _ _).mp hg).comp hHc.continuousOn (fun s _ => hm s)).mul
        hH'.continuousOn
    · exact tIII_4_1 0 1 u v one_pos huv g H H' hg
        (fun s _ => ⟨hm s, (t4_1_0w _ _ _ _).mpr (hd s).hasDerivWithinAt⟩)
        ((tIII_0_0d _ _).mpr hH'.continuousOn) h0 h1
  have k1 := subst 0 (1 / 2) _ (fun s => S (2 * s)) (fun s => 2 * S' (2 * s)) (by norm_num)
    (gc p hp q hq) d1 (by fun_prop) (fun s => h₃ _) (h₄ _ (by norm_num)).1 (h₅ _ (by norm_num)).1
  have k2 := subst (1 / 2) 1 _ (fun s => S (2 * s - 1)) (fun s => 2 * S' (2 * s - 1)) (by norm_num)
    (gc q hq r hr) d2 (by fun_prop) (fun s => h₃ _) (h₄ _ (by norm_num)).1 (h₅ _ (by norm_num)).1
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t =>
      P (p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1))
        (p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)) *
        (2 * S' (2 * t) * (q.1 - p.1) + 2 * S' (2 * t - 1) * (r.1 - q.1)) +
      Q (p.1 + S (2 * t) * (q.1 - p.1) + S (2 * t - 1) * (r.1 - q.1))
        (p.2 + S (2 * t) * (q.2 - p.2) + S (2 * t - 1) * (r.2 - q.2)) *
        (2 * S' (2 * t) * (q.2 - p.2) + 2 * S' (2 * t - 1) * (r.2 - q.2)) := ⟨_, rfl⟩
  -- On the first half the curve is the first segment.
  have i1 := tIII_1_0a 0 (1 / 2) J _ (fun s hs => by
    obtain ⟨z1, z2⟩ := h₄ (2 * s - 1) (by linarith [hs.2])
    have e : J s = (P (p.1 + S (2 * s) * (q.1 - p.1)) (p.2 + S (2 * s) * (q.2 - p.2)) *
        (q.1 - p.1) + Q (p.1 + S (2 * s) * (q.1 - p.1)) (p.2 + S (2 * s) * (q.2 - p.2)) *
        (q.2 - p.2)) * (2 * S' (2 * s)) := by
      rw [hJ]
      beta_reduce
      rw [z1, z2]
      simp only [zero_mul, mul_zero, add_zero]
      ring
    exact e)
  -- On the second half it is the second segment.
  have i2 := tIII_1_0a (1 / 2) 1 J _ (fun s hs => by
    obtain ⟨o1, o2⟩ := h₅ (2 * s) (by linarith [hs.1])
    have e : J s = (P (q.1 + S (2 * s - 1) * (r.1 - q.1)) (q.2 + S (2 * s - 1) * (r.2 - q.2)) *
        (r.1 - q.1) + Q (q.1 + S (2 * s - 1) * (r.1 - q.1)) (q.2 + S (2 * s - 1) * (r.2 - q.2)) *
        (r.2 - q.2)) * (2 * S' (2 * s - 1)) := by
      have a1 : p.1 + 1 * (q.1 - p.1) + S (2 * s - 1) * (r.1 - q.1) =
          q.1 + S (2 * s - 1) * (r.1 - q.1) := by ring
      have a2 : p.2 + 1 * (q.2 - p.2) + S (2 * s - 1) * (r.2 - q.2) =
          q.2 + S (2 * s - 1) * (r.2 - q.2) := by ring
      rw [hJ]
      beta_reduce
      rw [o1, o2, a1, a2]
      ring
    exact e)
  have sp := t6_4_5 0 1 (1 / 2) (by norm_num) (by norm_num) J
  have tot := sp.2 (sp.1.mpr ⟨i1.1.mpr k1.1, i2.1.mpr k2.1⟩)
  rw [i1.2, i2.2, k1.2, k2.2] at tot
  unfold lineInt
  rw [← hJ]
  exact tot
end P_tIII_4_6c
alias tIII_4_6c := P_tIII_4_6c.tIII_4_6c

/- III.4.6d: The integrals along the sides of a triangle -/
namespace P_tIII_4_6d
theorem tIII_4_6d (U : Set (ℝ × ℝ)) (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ U) (P Q : ℝ → ℝ → ℝ) (hc : ∀ x y, (x, y) ∈ U → Cts2 P x y ∧ Cts2 Q x y) (h : ∀ X Y X' Y' X₁ Y₁ X₁' Y₁' : ℝ → ℝ, Curve2 U 0 1 X Y X' Y' → Curve2 U 0 1 X₁ Y₁ X₁' Y₁' → X 0 = X₁ 0 → Y 0 = Y₁ 0 → X 1 = X₁ 1 → Y 1 = Y₁ 1 → lineInt 0 1 P Q X Y X' Y' = lineInt 0 1 P Q X₁ Y₁ X₁' Y₁') (p q r : ℝ × ℝ) (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) : integral 0 1 (fun t => P (p.1 + t * (r.1 - p.1)) (p.2 + t * (r.2 - p.2)) * (r.1 - p.1) + Q (p.1 + t * (r.1 - p.1)) (p.2 + t * (r.2 - p.2)) * (r.2 - p.2)) = integral 0 1 (fun t => P (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2)) * (q.1 - p.1) + Q (p.1 + t * (q.1 - p.1)) (p.2 + t * (q.2 - p.2)) * (q.2 - p.2)) + integral 0 1 (fun t => P (q.1 + t * (r.1 - q.1)) (q.2 + t * (r.2 - q.2)) * (r.1 - q.1) + Q (q.1 + t * (r.1 - q.1)) (q.2 + t * (r.2 - q.2)) * (r.2 - q.2)) := by
  obtain ⟨S, S', h₁, h₂, h₃, h₄, h₅⟩ := tIII_4_6a
  have s0 : S (2 * 0) = 0 := (h₄ _ (by norm_num)).1
  have s1 : S (2 * 0 - 1) = 0 := (h₄ _ (by norm_num)).1
  have s2 : S (2 * 1) = 1 := (h₅ _ (by norm_num)).1
  have s3 : S (2 * 1 - 1) = 1 := (h₅ _ (by norm_num)).1
  -- The curves p → q → r and p → r → r have the same end points.
  have c1 := tIII_4_6b U hconv S S' h₁ h₂ h₃ h₄ h₅ p q r hp hq hr
  have c2 := tIII_4_6b U hconv S S' h₁ h₂ h₃ h₄ h₅ p r r hp hr hr
  have e := h _ _ _ _ _ _ _ _ c1 c2
    (by beta_reduce; rw [s0, s1]; ring) (by beta_reduce; rw [s0, s1]; ring)
    (by beta_reduce; rw [s2, s3]; ring) (by beta_reduce; rw [s2, s3]; ring)
  have k1 := tIII_4_6c U hconv P Q hc S S' h₁ h₂ h₃ h₄ h₅ p q r hp hq hr
  have k2 := tIII_4_6c U hconv P Q hc S S' h₁ h₂ h₃ h₄ h₅ p r r hp hr hr
  -- The integral from r to r is zero.
  have z : integral 0 1 (fun t => P (r.1 + t * (r.1 - r.1)) (r.2 + t * (r.2 - r.2)) * (r.1 - r.1) +
      Q (r.1 + t * (r.1 - r.1)) (r.2 + t * (r.2 - r.2)) * (r.2 - r.2)) = 0 := by
    rw [(tIII_1_0a 0 1 _ (fun _ => 0) (fun t _ => by ring)).2, (t6_4_6a 0 1 0 zero_le_one).2]
    ring
  have f := k1.symm.trans (e.trans k2)
  rw [z, add_zero] at f
  exact f.symm
end P_tIII_4_6d
alias tIII_4_6d := P_tIII_4_6d.tIII_4_6d

/- III.4.6e: The mean of a continuous function over a short segment -/
namespace P_tIII_4_6e
theorem tIII_4_6e (P : ℝ → ℝ → ℝ) (x y r : ℝ) (hr : 0 < r) (hc : ∀ s, |s - x| < r → Cts2 P s y) (F : ℝ → ℝ) (hF : ∀ s, |s - x| < r → F s - F x = integral 0 1 (fun t => P (x + t * (s - x)) y * (s - x))) : HasDer Set.univ F x (P x y) := by
  -- Use the first-order criterion for the derivative.
  apply (tIII_4_0a Set.univ F x (P x y)).2
  intro ε hε
  -- Continuity of P in its first argument at x, with y fixed.
  have hcx : Cts2 P x y := hc x (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨ρ, hρ, hρprop⟩ := hcx ε hε
  -- The radius min r ρ works.
  refine ⟨min r ρ, lt_min hr hρ, ?_⟩
  intro s _ hs
  have hsr : |s - x| < r := lt_of_lt_of_le hs (min_le_left r ρ)
  have hsρ : |s - x| < ρ := lt_of_lt_of_le hs (min_le_right r ρ)
  -- Abbreviate d = s - x.
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = s - x := ⟨_, rfl⟩
  have hdr : |d| < r := by rw [hd]; exact hsr
  have hdρ : |d| < ρ := by rw [hd]; exact hsρ
  have hfs : F s - F x = integral 0 1 (fun t => P (x + t * d) y * d) := by
    rw [hd]
    exact hF s hsr
  rw [← hd]
  -- The integrand is continuous on [0, 1].
  have hq : ContOn (Set.Icc 0 1) (fun t => P (x + t * d) y * d) := by
    unfold ContOn
    intro t ht
    unfold ContAt
    intro η hη
    have htabs : |t| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2
    -- The point x + t * d stays within r of x.
    have hu : |(x + t * d) - x| < r := by
      have h1 : (x + t * d) - x = t * d := by ring
      rw [h1, abs_mul]
      have h2 : |t| * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right htabs (abs_nonneg d)
      linarith
    -- Continuity of P at (x + t * d, y) gives the needed radius.
    obtain ⟨κ, hκ, hκprop⟩ := hc (x + t * d) hu (η / (|d| + 1)) (div_pos hη (by positivity))
    have hpos : (0:ℝ) < |d| + 1 := by positivity
    refine ⟨κ / (|d| + 1), div_pos hκ hpos, ?_⟩
    intro v _ hvt
    -- Control |v - t| * |d| using the radius.
    have h6 : |v - t| * (|d| + 1) < κ := (lt_div_iff₀ hpos).mp hvt
    have h7 : |v - t| * |d| ≤ |v - t| * (|d| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg d]) (abs_nonneg _)
    have harg : |(x + v * d) - (x + t * d)| < κ := by
      have h3 : (x + v * d) - (x + t * d) = (v - t) * d := by ring
      rw [h3, abs_mul]
      linarith
    have hp := hκprop (x + v * d) y harg (by rw [sub_self, abs_zero]; exact hκ)
    -- Turn the continuity bound into a bound on the integrand.
    show |P (x + v * d) y * d - P (x + t * d) y * d| < η
    have h4 : P (x + v * d) y * d - P (x + t * d) y * d
        = (P (x + v * d) y - P (x + t * d) y) * d := by ring
    rw [h4, abs_mul]
    have h6' : |P (x + v * d) y - P (x + t * d) y| * (|d| + 1) < η :=
      (lt_div_iff₀ hpos).mp hp
    have h8 : |P (x + v * d) y - P (x + t * d) y| * |d|
        ≤ |P (x + v * d) y - P (x + t * d) y| * (|d| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg d]) (abs_nonneg _)
    linarith
  -- The integrand is integrable on [0, 1].
  have hqi : Integrable 0 1 (fun t => P (x + t * d) y * d) := t6_1_9 0 1 (by norm_num) _ hq
  -- The integrand lies between two constants.
  have hval : ∀ t ∈ Set.Icc (0:ℝ) 1,
      P x y * d - ε * |d| ≤ P (x + t * d) y * d ∧ P (x + t * d) y * d ≤ P x y * d + ε * |d| := by
    intro t ht
    have htabs : |t| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have hu : |(x + t * d) - x| < ρ := by
      have h1 : (x + t * d) - x = t * d := by ring
      rw [h1, abs_mul]
      have h2 : |t| * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right htabs (abs_nonneg d)
      linarith
    have hp := hρprop (x + t * d) y hu (by rw [sub_self, abs_zero]; exact hρ)
    have hdiff : |P (x + t * d) y * d - P x y * d| ≤ ε * |d| := by
      have h8 : P (x + t * d) y * d - P x y * d = (P (x + t * d) y - P x y) * d := by ring
      rw [h8, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hp) (abs_nonneg d)
    have hb := abs_le.mp hdiff
    constructor
    · linarith [hb.1, hb.2]
    · linarith [hb.1, hb.2]
  -- The integral is squeezed between the two bounds.
  have hI := t6_4_6b 0 1 (P x y * d - ε * |d|) (P x y * d + ε * |d|) (by norm_num)
    (fun t => P (x + t * d) y * d) hqi hval
  -- Conclude the derivative bound from the increment formula.
  rw [hfs]
  exact abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
end P_tIII_4_6e
alias tIII_4_6e := P_tIII_4_6e.tIII_4_6e

/- III.4.6: Path independence gives a potential -/
namespace P_tIII_4_6
theorem tIII_4_6 (U : Set (ℝ × ℝ)) (hU : Open2 U) (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ U) (P Q : ℝ → ℝ → ℝ) (hc : ∀ x y, (x, y) ∈ U → Cts2 P x y ∧ Cts2 Q x y) (h : ∀ X Y X' Y' X₁ Y₁ X₁' Y₁' : ℝ → ℝ, Curve2 U 0 1 X Y X' Y' → Curve2 U 0 1 X₁ Y₁ X₁' Y₁' → X 0 = X₁ 0 → Y 0 = Y₁ 0 → X 1 = X₁ 1 → Y 1 = Y₁ 1 → lineInt 0 1 P Q X Y X' Y' = lineInt 0 1 P Q X₁ Y₁ X₁' Y₁') : ∃ f : ℝ → ℝ → ℝ, C1On U f P Q := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨fun _ _ => 0, fun x y hxy => hxy.elim⟩
  -- The potential is the integral along the segment from a fixed point p.
  refine ⟨fun x y => integral 0 1 (fun t =>
    P (p.1 + t * (x - p.1)) (p.2 + t * (y - p.2)) * (x - p.1) +
    Q (p.1 + t * (x - p.1)) (p.2 + t * (y - p.2)) * (y - p.2)), ?_⟩
  intro x y hxy
  obtain ⟨r, hr, hr'⟩ := hU x y hxy
  refine ⟨?_, ?_, (hc x y hxy).1, (hc x y hxy).2⟩
  -- Moving x: the triangle p, (x, y), (s, y).
  · refine tIII_4_6e P x y r hr (fun s hs => (hc s y (hr' s y hs (by simpa using hr))).1) _
      (fun s hs => ?_)
    have d := tIII_4_6d U hconv P Q hc h p (x, y) (s, y) hp hxy (hr' s y hs (by simpa using hr))
    dsimp only at d ⊢
    have e : integral 0 1 (fun t => P (x + t * (s - x)) (y + t * (y - y)) * (s - x) +
        Q (x + t * (s - x)) (y + t * (y - y)) * (y - y)) =
        integral 0 1 (fun t => P (x + t * (s - x)) y * (s - x)) :=
      (tIII_1_0a 0 1 _ _ fun t _ => by simp only [sub_self, mul_zero, add_zero]).2
    rw [e] at d
    rw [d]
    ring
  -- Moving y: the triangle p, (x, y), (x, s).
  · have sw : ∀ s, |s - y| < r → Cts2 (fun y x => Q x y) s x := by
      intro s hs ε hε
      obtain ⟨δ, hδ, h'⟩ := (hc x s (hr' x s (by simpa using hr) hs)).2 ε hε
      exact ⟨δ, hδ, fun u v hu hv => h' v u hv hu⟩
    refine tIII_4_6e (fun y x => Q x y) y x r hr sw _ (fun s hs => ?_)
    have d := tIII_4_6d U hconv P Q hc h p (x, y) (x, s) hp hxy (hr' x s (by simpa using hr) hs)
    dsimp only at d ⊢
    have e : integral 0 1 (fun t => P (x + t * (x - x)) (y + t * (s - y)) * (x - x) +
        Q (x + t * (x - x)) (y + t * (s - y)) * (s - y)) =
        integral 0 1 (fun t => Q x (y + t * (s - y)) * (s - y)) :=
      (tIII_1_0a 0 1 _ _ fun t _ => by simp only [sub_self, mul_zero, add_zero, zero_add]).2
    rw [e] at d
    rw [d]
    ring
end P_tIII_4_6
alias tIII_4_6 := P_tIII_4_6.tIII_4_6

/- III.5.1a: The part of Green's theorem with P -/
namespace P_tIII_5_1a
theorem tIII_5_1a (a b c d : ℝ) (hab : a < b) (hcd : c < d) (P Py : ℝ → ℝ → ℝ) (hP : CtsRect a b c d P) (hPy : CtsRect a b c d Py) (h₁ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc c d) (fun t => P x t) y (Py x y)) : integral2 a b c d Py = integral a b (fun x => P x d) - integral a b (fun x => P x c) := by
  -- The double integral is the corresponding iterated integral.
  have hdouble : integral2 a b c d Py = integral a b (fun x => integral c d (fun y => Py x y)) :=
    (tIII_1_6 a b c d (le_of_lt hab) (le_of_lt hcd) Py hPy).2
  -- The inner integral is the change in P between c and d.
  have hinner : ∀ x ∈ Set.Icc a b, integral c d (fun y => Py x y) = P x d - P x c := by
    intro x hx
    -- The section of Py is integrable on [c,d].
    have hpyint : Integrable c d (fun y => Py x y) :=
      t6_1_9 c d (le_of_lt hcd) (fun y => Py x y) ((tIII_0_3 a b c d Py Py 1 hPy hPy).1 x hx)
    -- P's section is continuous on [c,d].
    have hpcont : ContOn (Set.Icc c d) (fun y => P x y) := by
      intro y hy
      exact t4_1_2 (Set.Icc c d) (fun t => P x t) y (Py x y) (h₁ x hx y hy)
    -- P's section has derivative Py in the open interval.
    have hpder : ∀ y ∈ Set.Ioo c d, HasDer (Set.Icc c d) (fun t => P x t) y (Py x y) := by
      intro y hy
      have hycc : y ∈ Set.Icc c d := by
        exact ⟨(Set.mem_Ioo.mp hy).1.le, (Set.mem_Ioo.mp hy).2.le⟩
      exact h₁ x hx y hycc
    exact t6_5_1 c d hcd (fun y => Py x y) (fun y => P x y) hpyint hpcont hpder
  -- Replace the iterated integrand by the difference of the boundary sections.
  have hpoint : ∀ x ∈ Set.Icc a b, integral c d (fun y => Py x y) = P x d - P x c := by
    exact hinner
  have hreplace :
      integral a b (fun x => integral c d (fun y => Py x y)) =
        integral a b (fun x => P x d - P x c) :=
    (tIII_1_0a a b (fun x => integral c d (fun y => Py x y))
      (fun x => P x d - P x c) hpoint).2
  -- The boundary sections are continuous, hence integrable on [a,b].
  have hsections : ∀ y ∈ Set.Icc c d, ContOn (Set.Icc a b) (fun x => P x y) :=
    (tIII_0_3 a b c d P P 1 hP hP).2.1
  -- The endpoint d belongs to [c,d].
  have hdcc : d ∈ Set.Icc c d := ⟨le_of_lt hcd, le_rfl⟩
  -- The endpoint c belongs to [c,d].
  have hccc : c ∈ Set.Icc c d := ⟨le_rfl, le_of_lt hcd⟩
  -- The section at d is integrable on [a,b].
  have hfd : Integrable a b (fun x => P x d) :=
    t6_1_9 a b (le_of_lt hab) (fun x => P x d) (hsections d hdcc)
  -- The section at c is integrable on [a,b].
  have hfc : Integrable a b (fun x => P x c) :=
    t6_1_9 a b (le_of_lt hab) (fun x => P x c) (hsections c hccc)
  -- The integral of the difference is the difference of the integrals.
  have hsplit :
      integral a b (fun x => P x d - P x c) =
        integral a b (fun x => P x d) - integral a b (fun x => P x c) :=
    (tIII_1_0b a b (le_of_lt hab) (fun x => P x d) (fun x => P x c) hfd hfc).2
  calc
    integral2 a b c d Py =
        integral a b (fun x => integral c d (fun y => Py x y)) := hdouble
    _ = integral a b (fun x => P x d - P x c) := hreplace
    _ = integral a b (fun x => P x d) - integral a b (fun x => P x c) := hsplit
end P_tIII_5_1a
alias tIII_5_1a := P_tIII_5_1a.tIII_5_1a

/- III.5.1b: The part of Green's theorem with Q -/
namespace P_tIII_5_1b
theorem tIII_5_1b (a b c d : ℝ) (hab : a < b) (hcd : c < d) (Q Qx : ℝ → ℝ → ℝ) (hQ : CtsRect a b c d Q) (hQx : CtsRect a b c d Qx) (h₂ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => Q s y) x (Qx x y)) : integral2 a b c d Qx = integral c d (fun y => Q b y) - integral c d (fun y => Q a y) := by
  -- The exchanged function Q is continuous on the exchanged rectangle.
  have hQswap : CtsRect c d a b (fun y x => Q x y) :=
    (tIII_0_3 a b c d Q Q 1 hQ hQ).2.2.1
  -- The exchanged function Qx is continuous on the exchanged rectangle.
  have hQxswap : CtsRect c d a b (fun y x => Qx x y) :=
    (tIII_0_3 a b c d Qx Qx 1 hQx hQx).2.2.1
  -- The derivative hypothesis has the required exchanged order.
  have hderiv : ∀ y ∈ Set.Icc c d, ∀ x ∈ Set.Icc a b,
      HasDer (Set.Icc a b) (fun t => (fun y x => Q x y) y t) x
        ((fun y x => Qx x y) y x) := by
    intro y hy x hx
    simpa using h₂ x hx y hy
  -- Apply the Q-part of Green's theorem to the exchanged functions.
  have hGreen := tIII_5_1a c d a b hcd hab
    (fun y x => Q x y) (fun y x => Qx x y) hQswap hQxswap hderiv
  -- Fubini identifies the original double integral with the exchanged one.
  have hExchange :
      integral2 a b c d Qx = integral2 c d a b (fun y x => Qx x y) := by
    calc
      integral2 a b c d Qx =
          integral a b (fun x => integral c d (Qx x)) :=
        (tIII_1_6 a b c d hab.le hcd.le Qx hQx).2
      _ = integral c d (fun y => integral a b (fun x => Qx x y)) :=
        tIII_1_7 a b c d hab.le hcd.le Qx hQx
      _ = integral2 c d a b (fun y x => Qx x y) :=
        (tIII_1_6 c d a b hcd.le hab.le (fun y x => Qx x y) hQxswap).2.symm
  calc
    integral2 a b c d Qx =
        integral2 c d a b (fun y x => Qx x y) := hExchange
    _ = integral c d (fun y => Q b y) - integral c d (fun y => Q a y) :=
      hGreen
end P_tIII_5_1b
alias tIII_5_1b := P_tIII_5_1b.tIII_5_1b

/- III.5.1: Green's theorem on a rectangle -/
namespace P_tIII_5_1
theorem tIII_5_1 (a b c d : ℝ) (hab : a < b) (hcd : c < d) (P Q Py Qx : ℝ → ℝ → ℝ) (hP : CtsRect a b c d P) (hQ : CtsRect a b c d Q) (hPy : CtsRect a b c d Py) (hQx : CtsRect a b c d Qx) (h₁ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc c d) (fun t => P x t) y (Py x y)) (h₂ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => Q s y) x (Qx x y)) : integral2 a b c d (fun x y => Qx x y - Py x y) = integral a b (fun x => P x c) + integral c d (fun y => Q b y) - integral a b (fun x => P x d) - integral c d (fun y => Q a y) := by
  -- The difference agrees pointwise with a linear combination.
  have hpoint : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      Qx x y - Py x y = Qx x y + (-1) * Py x y := by
    intro x hx y hy
    ring
  -- Replace the difference by that linear combination in the integral.
  have hreplace :
      integral2 a b c d (fun x y => Qx x y - Py x y) =
        integral2 a b c d (fun x y => Qx x y + (-1) * Py x y) :=
    (tIII_1_0 a b c d (fun x y => Qx x y - Py x y)
      (fun x y => Qx x y + (-1) * Py x y) hpoint).2
  -- Split the double integral into the two component integrals.
  have hsplit := (tIII_1_9 a b c d (-1) (le_of_lt hab) (le_of_lt hcd)
      Qx Py hQx hPy).1
  -- Integrate the derivative of P along the vertical sides.
  have hPside := tIII_5_1a a b c d hab hcd P Py hP hPy h₁
  -- Integrate the derivative of Q along the horizontal sides.
  have hQside := tIII_5_1b a b c d hab hcd Q Qx hQ hQx h₂
  -- Combine the component identities into the boundary formula.
  linarith
end P_tIII_5_1
alias tIII_5_1 := P_tIII_5_1.tIII_5_1

/- III.5.3a: Continuity on a rectangle from continuity at its points -/
namespace P_tIII_5_3a
theorem tIII_5_3a (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, Cts2 f x y) : CtsRect a b c d f := by
  intro x hx y hy ε hε
  -- Continuity at this point supplies a radius for the given tolerance.
  have hcont : Cts2 f x y := h x hx y hy
  obtain ⟨δ, hδpos, hδworks⟩ := hcont ε hε
  -- Use that same radius for every pair of points in the rectangle.
  refine ⟨δ, hδpos, ?_⟩
  intro u hu v hv huδ hvδ
  exact hδworks u v huδ hvδ
end P_tIII_5_3a
alias tIII_5_3a := P_tIII_5_3a.tIII_5_3a

/- III.5.1c: Green's theorem on a rectangle for functions with continuous partial derivatives -/
namespace P_tIII_5_1c
theorem tIII_5_1c (V : Set (ℝ × ℝ)) (hV : Open2 V) (p p₁ p₂ q q₁ q₂ : ℝ → ℝ → ℝ) (hp : C1On V p p₁ p₂) (hq : C1On V q q₁ q₂) (a b c d : ℝ) (hab : a < b) (hcd : c < d) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) : integral2 a b c d (fun u v => q₁ u v - p₂ u v) = integral a b (fun u => p u c) + integral c d (fun v => q b v) - integral a b (fun u => p u d) - integral c d (fun v => q a v) := by
  -- The function p is continuous on the rectangle.
  have hP : CtsRect a b c d p := by
    refine tIII_5_3a a b c d p ?_
    intro x hx y hy
    exact tIII_0_4a V hV p p₁ p₂ hp x y (hR x hx y hy)
  -- The function q is continuous on the rectangle.
  have hQ : CtsRect a b c d q := by
    refine tIII_5_3a a b c d q ?_
    intro x hx y hy
    exact tIII_0_4a V hV q q₁ q₂ hq x y (hR x hx y hy)
  -- The partial derivative p₂ is continuous on the rectangle.
  have hP₂ : CtsRect a b c d p₂ := by
    refine tIII_5_3a a b c d p₂ ?_
    intro x hx y hy
    exact (hp x y (hR x hx y hy)).2.2.2
  -- The partial derivative q₁ is continuous on the rectangle.
  have hQ₁ : CtsRect a b c d q₁ := by
    refine tIII_5_3a a b c d q₁ ?_
    intro x hx y hy
    exact (hq x y (hR x hx y hy)).2.2.1
  -- The derivative of p in the second variable restricts to the rectangle.
  have h₁ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      HasDer (Set.Icc c d) (fun t => p x t) y (p₂ x y) := by
    intro x hx y hy
    have hder : HasDer Set.univ (fun t => p x t) y (p₂ x y) :=
      (hp x y (hR x hx y hy)).2.1
    exact (t4_1_0m Set.univ (Set.Icc c d) (Set.subset_univ _) (fun t => p x t) y (p₂ x y)).2 hder
  -- The derivative of q in the first variable restricts to the rectangle.
  have h₂ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      HasDer (Set.Icc a b) (fun s => q s y) x (q₁ x y) := by
    intro x hx y hy
    have hder : HasDer Set.univ (fun s => q s y) x (q₁ x y) :=
      (hq x y (hR x hx y hy)).1
    exact (t4_1_0m Set.univ (Set.Icc a b) (Set.subset_univ _) (fun s => q s y) x (q₁ x y)).2 hder
  exact tIII_5_1 a b c d hab hcd p q p₂ q₁ hP hQ hP₂ hQ₁ h₁ h₂
end P_tIII_5_1c
alias tIII_5_1c := P_tIII_5_1c.tIII_5_1c

/- III.5.2b: A short piece of an integral -/
namespace P_tIII_5_2b
theorem tIII_5_2b (c d : ℝ) (g : ℝ → ℝ) (hg : Integrable c d g) (u v m e : ℝ) (hu : u ∈ Set.Icc c d) (hv : v ∈ Set.Icc c d) (he : 0 ≤ e) (h : ∀ y, min u v ≤ y → y ≤ max u v → |g y - m| ≤ e) : |integral c v g - integral c u g - m * (v - u)| ≤ e * |v - u| := by
  rcases le_total u v with huv | hvu
  · -- Case u ≤ v: split the integral over [u, v].
    have hsplit := t6_4_5d c d g hg u v hu.1 huv hv.2
    -- On [u, v], g stays within e of m.
    have hbounds : ∀ x ∈ Set.Icc u v, m - e ≤ g x ∧ g x ≤ m + e := by
      intro x hx
      have h1 : min u v ≤ x := by
        rw [min_eq_left huv]
        exact hx.1
      have h2 : x ≤ max u v := by
        rw [max_eq_right huv]
        exact hx.2
      have hpoint := h x h1 h2
      obtain ⟨k1, k2⟩ := abs_le.mp hpoint
      constructor <;> linarith
    -- Integral bounds on [u, v] from the pointwise bounds.
    have hest := t6_4_6b u v (m - e) (m + e) huv g hsplit.1 hbounds
    -- The interval length is nonnegative.
    have hlen : 0 ≤ v - u := sub_nonneg.mpr huv
    -- Rewrite the target using the split integral and interval length.
    rw [hsplit.2, abs_of_nonneg hlen]
    -- Turn the two integral bounds into the absolute-value estimate.
    apply abs_le.mpr
    constructor
    · nlinarith [hest.1]
    · nlinarith [hest.2]
  · -- Case v ≤ u: split the integral over [v, u].
    have hsplit := t6_4_5d c d g hg v u hv.1 hvu hu.2
    -- On [v, u], g stays within e of m.
    have hbounds : ∀ x ∈ Set.Icc v u, m - e ≤ g x ∧ g x ≤ m + e := by
      intro x hx
      have h1 : min u v ≤ x := by
        rw [min_eq_right hvu]
        exact hx.1
      have h2 : x ≤ max u v := by
        rw [max_eq_left hvu]
        exact hx.2
      have hpoint := h x h1 h2
      obtain ⟨k1, k2⟩ := abs_le.mp hpoint
      constructor <;> linarith
    -- Integral bounds on [v, u].
    have hest := t6_4_6b v u (m - e) (m + e) hvu g hsplit.1 hbounds
    -- The interval length u - v is nonnegative.
    have hlen : 0 ≤ u - v := sub_nonneg.mpr hvu
    -- Error estimate for the reversed interval.
    have hresult : |integral c u g - integral c v g - m * (u - v)| ≤ e * |u - v| := by
      rw [hsplit.2, abs_of_nonneg hlen]
      apply abs_le.mpr
      constructor
      · nlinarith [hest.1]
      · nlinarith [hest.2]
    -- The target expression is the negative of the reversed one.
    have hneg : integral c v g - integral c u g - m * (v - u) =
        -(integral c u g - integral c v g - m * (u - v)) := by ring
    -- |v - u| = |u - v| by symmetry of distance.
    have habs : |v - u| = |u - v| := abs_sub_comm v u
    -- Combine the rewritten target with the reversed estimate.
    rw [hneg, abs_neg, habs]
    exact hresult
end P_tIII_5_2b
alias tIII_5_2b := P_tIII_5_2b.tIII_5_2b

/- III.5.2c: An integral with a moving upper limit -/
namespace P_tIII_5_2c
theorem tIII_5_2c (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (φ : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ d) (x φ' : ℝ) (hx : x ∈ Set.Icc a b) (hd : HasDer (Set.Icc a b) φ x φ') : HasDer (Set.Icc a b) (fun s => integral c (φ s) (f s) - integral c (φ x) (f s)) x (f x (φ x) * φ') := by
  apply (tIII_4_0a (Set.Icc a b)
    (fun s => integral c (φ s) (f s) - integral c (φ x) (f s))
    x (f x (φ x) * φ')).2
  intro ε hε
  let m : ℝ := f x (φ x)
  let E : ℝ := |φ'| + |m| + 2
  let e : ℝ := min 1 (ε / E)
  have hE : 0 < E := by
    dsimp [E]
    positivity
  have he : 0 < e := by
    dsimp [e]
    positivity
  have he1 : e ≤ 1 := by
    dsimp [e]
    exact min_le_left _ _
  have heE : e * E ≤ ε := by
    have hle : e ≤ ε / E := by
      dsimp [e]
      exact min_le_right _ _
    exact (le_div_iff₀ hE).mp hle
  have hrect : φ x ∈ Set.Icc c d := by
    exact hφ x hx
  have hcontφ : ContAt (Set.Icc a b) φ x := by
    exact t4_1_2 (Set.Icc a b) φ x φ' hd
  -- Rectangular continuity controls changes in both coordinates.
  obtain ⟨δr, hδr, hrectnear⟩ := hf x hx (φ x) hrect e he
  -- Continuity of φ keeps its values close to φ x.
  obtain ⟨δφ, hδφ, hφnear⟩ := hcontφ δr hδr
  -- The derivative estimate controls the error in the increment of φ.
  have happrox := (tIII_4_0a (Set.Icc a b) φ x φ').mp hd
  obtain ⟨δd, hδd, hdernear⟩ := happrox e he
  refine ⟨min δφ (min δd δr), lt_min hδφ (lt_min hδd hδr), ?_⟩
  intro s hs hdist
  have hsφ : |φ s - φ x| < δr :=
    hφnear s hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have hsder : |s - x| < δd :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hsr : |s - x| < δr :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hφs : c ≤ φ s ∧ φ s ≤ d := hφ s hs
  -- The integrand is integrable on the interval of possible upper limits.
  have hInt : Integrable c d (f s) := by
    have hcs : ContOn (Set.Icc c d) (f s) :=
      (tIII_0_3 a b c d f f 0 hf hf).1 s hs
    exact t6_1_9 c d (le_of_lt hcd) (f s) hcs
  -- Points between the two upper limits remain in [c,d].
  have hbetween : ∀ y, min (φ x) (φ s) ≤ y → y ≤ max (φ x) (φ s) →
      y ∈ Set.Icc c d ∧ |y - φ x| ≤ |φ s - φ x| := by
    intro y hmin hmax
    rcases le_total (φ x) (φ s) with horder | horder
    · have hlow : φ x ≤ y := by
        simpa [min_eq_left horder] using hmin
      have hhigh : y ≤ φ s := by
        simpa [max_eq_right horder] using hmax
      constructor
      · exact ⟨by linarith [hrect.1, hφs.1], by linarith [hrect.2, hφs.2]⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hlow),
          abs_of_nonneg (sub_nonneg.mpr horder)]
        linarith
    · have hlow : φ s ≤ y := by
        simpa [min_eq_right horder] using hmin
      have hhigh : y ≤ φ x := by
        simpa [max_eq_left horder] using hmax
      constructor
      · exact ⟨by linarith [hrect.1, hφs.1], by linarith [hrect.2, hφs.2]⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hhigh),
          abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith
  -- Continuity bounds the integrand's deviation on the interval between endpoints.
  have hbound : ∀ y, min (φ x) (φ s) ≤ y → y ≤ max (φ x) (φ s) →
      |f s y - m| ≤ e := by
    intro y hy1 hy2
    obtain ⟨hy, hyclose⟩ := hbetween y hy1 hy2
    have hys : |y - φ x| < δr := lt_of_le_of_lt hyclose hsφ
    have hxy := hrectnear s hs y hy hsr hys
    dsimp [m]
    exact le_of_lt hxy
  -- Apply the integral estimate to the moving endpoints.
  have hint := tIII_5_2b c d (f s) hInt (φ x) (φ s) m e hrect
    (hφ s hs) (le_of_lt he) hbound
  have hder := hdernear s hs hsder
  have hΔ : |φ s - φ x| ≤ (|φ'| + 1) * |s - x| := by
    have hsum := abs_add_le (φ s - φ x - φ' * (s - x)) (φ' * (s - x))
    have hmul : |φ' * (s - x)| = |φ'| * |s - x| := abs_mul _ _
    have hdistnon : 0 ≤ |s - x| := abs_nonneg _
    have hedist : e * |s - x| ≤ |s - x| := by
      nlinarith [mul_le_mul_of_nonneg_right he1 hdistnon]
    rw [hmul] at hsum
    calc
      |φ s - φ x| =
          |(φ s - φ x - φ' * (s - x)) + φ' * (s - x)| := by
            congr 1
            ring
      _ ≤ |φ s - φ x - φ' * (s - x)| + |φ'| * |s - x| := hsum
      _ ≤ e * |s - x| + |φ'| * |s - x| := by nlinarith [hder]
      _ ≤ (|φ'| + 1) * |s - x| := by nlinarith [hedist]
  -- Combine the endpoint-integral error with the derivative error.
  have hmult :
      |m * (φ s - φ x - φ' * (s - x))| ≤ |m| * (e * |s - x|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hder (abs_nonneg m)
  have hErr :
      |(integral c (φ s) (f s) - integral c (φ x) (f s) -
          m * (φ s - φ x)) +
        m * (φ s - φ x - φ' * (s - x))| ≤
        e * |φ s - φ x| + |m| * (e * |s - x|) := by
    calc
      _ ≤ |integral c (φ s) (f s) - integral c (φ x) (f s) -
            m * (φ s - φ x)| +
          |m * (φ s - φ x - φ' * (s - x))| := abs_add_le _ _
      _ ≤ e * |φ s - φ x| + |m| * (e * |s - x|) :=
        add_le_add hint hmult
  have hcoeff : e * (|φ'| + 1 + |m|) ≤ e * E := by
    have hcoeff' : |φ'| + 1 + |m| ≤ E := by
      dsimp [E]
      linarith
    exact mul_le_mul_of_nonneg_left hcoeff' (le_of_lt he)
  have hfinalbound :
      e * |φ s - φ x| + |m| * (e * |s - x|) ≤ ε * |s - x| := by
    calc
      e * |φ s - φ x| + |m| * (e * |s - x|) ≤
          e * ((|φ'| + 1) * |s - x|) + |m| * (e * |s - x|) :=
        add_le_add (mul_le_mul_of_nonneg_left hΔ (le_of_lt he)) (le_refl _)
      _ = (e * (|φ'| + 1 + |m|)) * |s - x| := by ring
      _ ≤ (e * E) * |s - x| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ ≤ ε * |s - x| :=
        mul_le_mul_of_nonneg_right heE (abs_nonneg _)
  have hiden :
      integral c (φ s) (f s) - integral c (φ x) (f s) -
          m * φ' * (s - x) =
        (integral c (φ s) (f s) - integral c (φ x) (f s) -
          m * (φ s - φ x)) +
          m * (φ s - φ x - φ' * (s - x)) := by
    dsimp [m]
    ring
  have hgoal :
      |integral c (φ s) (f s) - integral c (φ x) (f s) -
          m * φ' * (s - x)| ≤ ε * |s - x| := by
    rw [hiden]
    exact le_trans hErr hfinalbound
  simpa [m] using hgoal
end P_tIII_5_2c
alias tIII_5_2c := P_tIII_5_2c.tIII_5_2c

/- III.5.2a: Differentiating an integral with variable limits -/
namespace P_tIII_5_2a
theorem tIII_5_2a (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f fx : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) (hfx : CtsRect a b c d fx) (hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => f s y) x (fx x y)) (φ φ' : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ d ∧ HasDer (Set.Icc a b) φ x (φ' x)) (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDer (Set.Icc a b) (fun s => integral c (φ s) (f s)) x (integral c (φ x) (fx x) + f x (φ x) * φ' x) := by
  -- Record the bounds on the variable upper limit at the point of differentiation.
  have hφx : c ≤ φ x ∧ φ x ≤ d := ⟨(hφ x hx).1, (hφ x hx).2.1⟩
  -- Extract the derivative of the upper limit at this point.
  have hφder : HasDer (Set.Icc a b) φ x (φ' x) := (hφ x hx).2.2
  -- Drop the derivative part of the hypothesis on the upper limit, keeping only the bounds.
  have hφ2 : ∀ t ∈ Set.Icc a b, c ≤ φ t ∧ φ t ≤ d :=
    fun t ht => ⟨(hφ t ht).1, (hφ t ht).2.1⟩
  -- Restrict continuity of the integrand to the smaller rectangle [a, b] × [c, φ x].
  have hfsmall : CtsRect a b c (φ x) f := by
    intro x₁ hx₁ y₁ hy₁ ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      hf x₁ hx₁ y₁ ⟨hy₁.1, le_trans hy₁.2 hφx.2⟩ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv huδ hvδ
    exact hclose u hu v ⟨hv.1, le_trans hv.2 hφx.2⟩ huδ hvδ
  -- Restrict continuity of the partial derivative to the smaller rectangle.
  have hfxsmall : CtsRect a b c (φ x) fx := by
    intro x₁ hx₁ y₁ hy₁ ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      hfx x₁ hx₁ y₁ ⟨hy₁.1, le_trans hy₁.2 hφx.2⟩ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv huδ hvδ
    exact hclose u hu v ⟨hv.1, le_trans hv.2 hφx.2⟩ huδ hvδ
  -- Differentiate the integral over [c, φ x] with the upper limit frozen at φ x.
  have hfirst : HasDer (Set.Icc a b) (fun s => integral c (φ x) (f s)) x
      (integral c (φ x) (fx x)) :=
    tIII_1_10 a b c (φ x) hab hφx.1 f fx hfsmall hfxsmall
      (fun x₁ hx₁ y₁ hy₁ => hd x₁ hx₁ y₁ ⟨hy₁.1, le_trans hy₁.2 hφx.2⟩) x hx
  -- Differentiate the contribution from the moving upper limit.
  have hsecond : HasDer (Set.Icc a b)
      (fun s => integral c (φ s) (f s) - integral c (φ x) (f s)) x
      (f x (φ x) * φ' x) :=
    tIII_5_2c a b c d hab hcd f hf φ hφ2 x (φ' x) hx hφder
  -- Add the two derivative results.
  have hadd : HasDer (Set.Icc a b)
      (fun s => integral c (φ x) (f s) +
        (integral c (φ s) (f s) - integral c (φ x) (f s))) x
      (integral c (φ x) (fx x) + f x (φ x) * φ' x) :=
    t4_1_4a (Set.Icc a b)
      (fun s => integral c (φ x) (f s))
      (fun s => integral c (φ s) (f s) - integral c (φ x) (f s))
      x (integral c (φ x) (fx x)) (f x (φ x) * φ' x) hfirst hsecond
  -- Rewrite the integral with variable limit as the sum of the two pieces.
  have hfun :
      (fun s : ℝ => integral c (φ s) (f s)) =
        (fun s => integral c (φ x) (f s) +
          (integral c (φ s) (f s) - integral c (φ x) (f s))) := by
    funext s
    ring
  rw [hfun]
  exact hadd
end P_tIII_5_2a
alias tIII_5_2a := P_tIII_5_2a.tIII_5_2a

/- III.5.2d: The integral of Q between two graphs, differentiated -/
namespace P_tIII_5_2d
theorem tIII_5_2d (a b c d : ℝ) (hab : a < b) (hcd : c < d) (Q Qx : ℝ → ℝ → ℝ) (hQ : CtsRect a b c d Q) (hQx : CtsRect a b c d Qx) (h₂ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => Q s y) x (Qx x y)) (φ ψ φ' ψ' : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d ∧ HasDer (Set.Icc a b) φ x (φ' x) ∧ HasDer (Set.Icc a b) ψ x (ψ' x)) (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDer (Set.Icc a b) (fun s => integral (φ s) (ψ s) (Q s)) x (integral (φ x) (ψ x) (Qx x) + Q x (ψ x) * ψ' x - Q x (φ x) * φ' x) := by
  -- A derivative on I only depends on the values of the function on I.
  have htransfer : ∀ (f g : ℝ → ℝ) (x₀ d : ℝ), x₀ ∈ Set.Icc a b →
      (∀ s ∈ Set.Icc a b, f s = g s) → HasDer (Set.Icc a b) f x₀ d →
      HasDer (Set.Icc a b) g x₀ d := by
    intro f g x₀ d hx₀ hfg hf
    have hf' := (tIII_4_0a (Set.Icc a b) f x₀ d).1 hf
    refine (tIII_4_0a (Set.Icc a b) g x₀ d).2 ?_
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hf' ε hε
    refine ⟨δ, hδ, fun s hs hsx => ?_⟩
    have h2 := h s hs hsx
    rw [hfg s hs, hfg x₀ hx₀] at h2
    exact h2
  -- Continuity on a larger interval gives continuity on a smaller one.
  have hrestr : ∀ (p q r : ℝ) (f : ℝ → ℝ), r ≤ q →
      ContOn (Set.Icc p q) f → ContOn (Set.Icc p r) f := by
    intro p q r f hrq hf
    unfold ContOn ContAt at hf ⊢
    intro x₀ hx₀ ε hε
    obtain ⟨δ, hδ, h⟩ := hf x₀ ⟨hx₀.1, hx₀.2.trans hrq⟩ ε hε
    exact ⟨δ, hδ, fun y hy hyd => h y ⟨hy.1, hy.2.trans hrq⟩ hyd⟩
  -- Continuity of the integrands in the variable y.
  have hcontQ := (tIII_0_3 a b c d Q Qx 0 hQ hQx).1
  have hcontQx := (tIII_0_3 a b c d Qx Qx 0 hQx hQx).1
  -- Split the integral between the graphs into two integrals from c, for each s.
  have hsplit : ∀ s ∈ Set.Icc a b,
      integral (φ s) (ψ s) (Q s) = integral c (ψ s) (Q s) - integral c (φ s) (Q s) := by
    intro s hs
    have hle : c ≤ ψ s := (hφ s hs).1.trans (hφ s hs).2.1
    have hψd : ψ s ≤ d := (hφ s hs).2.2.1
    have hI : Integrable c (ψ s) (Q s) :=
      t6_1_9 c (ψ s) hle (Q s) (hrestr c d (ψ s) (Q s) hψd (hcontQ s hs))
    have h2 := t6_4_5d c (ψ s) (Q s) hI (φ s) (ψ s) (hφ s hs).1 (hφ s hs).2.1 le_rfl
    exact h2.2.symm
  -- The same split at the fixed point, for Qx.
  have hsplitx : integral (φ x) (ψ x) (Qx x) = integral c (ψ x) (Qx x) - integral c (φ x) (Qx x) := by
    have hle : c ≤ ψ x := (hφ x hx).1.trans (hφ x hx).2.1
    have hψd : ψ x ≤ d := (hφ x hx).2.2.1
    have hI : Integrable c (ψ x) (Qx x) :=
      t6_1_9 c (ψ x) hle (Qx x) (hrestr c d (ψ x) (Qx x) hψd (hcontQx x hx))
    have h2 := t6_4_5d c (ψ x) (Qx x) hI (φ x) (ψ x) (hφ x hx).1 (hφ x hx).2.1 le_rfl
    exact h2.2.symm
  -- Hypotheses for the upper graph ψ, in the form needed by tIII_5_2a.
  have hψp : ∀ s ∈ Set.Icc a b, c ≤ ψ s ∧ ψ s ≤ d ∧ HasDer (Set.Icc a b) ψ s (ψ' s) :=
    fun s hs => ⟨(hφ s hs).1.trans (hφ s hs).2.1, (hφ s hs).2.2.1, (hφ s hs).2.2.2.2⟩
  -- Hypotheses for the lower graph φ, in the form needed by tIII_5_2a.
  have hφp : ∀ s ∈ Set.Icc a b, c ≤ φ s ∧ φ s ≤ d ∧ HasDer (Set.Icc a b) φ s (φ' s) :=
    fun s hs => ⟨(hφ s hs).1, (hφ s hs).2.1.trans (hφ s hs).2.2.1, (hφ s hs).2.2.2.1⟩
  -- Derivative of the integral from c up to ψ at x.
  have hupper := tIII_5_2a a b c d hab hcd Q Qx hQ hQx h₂ ψ ψ' hψp x hx
  -- Derivative of the integral from c up to φ at x.
  have hlower := tIII_5_2a a b c d hab hcd Q Qx hQ hQx h₂ φ φ' hφp x hx
  -- Derivative of the difference of the two integrals from c.
  have hsum : HasDer (Set.Icc a b)
      (fun s => integral c (ψ s) (Q s) + (-1) * integral c (φ s) (Q s)) x
      ((integral c (ψ x) (Qx x) + Q x (ψ x) * ψ' x)      + (-1) * (integral c (φ x) (Qx x) + Q x (φ x) * φ' x)) := by
    exact t4_1_4a (Set.Icc a b) (fun s => integral c (ψ s) (Q s))
      (fun s => (-1) * integral c (φ s) (Q s)) x
      (integral c (ψ x) (Qx x) + Q x (ψ x) * ψ' x)
      ((-1) * (integral c (φ x) (Qx x) + Q x (φ x) * φ' x))
      hupper
      (t4_1_4d (Set.Icc a b) (fun s => integral c (φ s) (Q s)) x (-1)
        (integral c (φ x) (Qx x) + Q x (φ x) * φ' x) hlower)
  -- On [a, b] the integral between the graphs equals the combined difference.
  have hfun : ∀ s ∈ Set.Icc a b,
      integral (φ s) (ψ s) (Q s) = integral c (ψ s) (Q s) + (-1) * integral c (φ s) (Q s) := by
    intro s hs
    rw [hsplit s hs]
    ring
  -- The derivative of the combined difference, written in the target form at x.
  have hE : (integral c (ψ x) (Qx x) + Q x (ψ x) * ψ' x) +
      (-1) * (integral c (φ x) (Qx x) + Q x (φ x) * φ' x) =
      integral (φ x) (ψ x) (Qx x) + Q x (ψ x) * ψ' x - Q x (φ x) * φ' x := by
    rw [hsplitx]
    ring
  -- Transfer the derivative from the combined difference to the integral between the graphs.
  have key := htransfer
    (fun s => integral c (ψ s) (Q s) + (-1) * integral c (φ s) (Q s))
    (fun s => integral (φ s) (ψ s) (Q s)) x _ hx
    (fun s hs => (hfun s hs).symm) hsum
  rw [hE] at key
  exact key
end P_tIII_5_2d
alias tIII_5_2d := P_tIII_5_2d.tIII_5_2d

/- III.5.2e: Integrals between two graphs depend continuously on the parameter -/
namespace P_tIII_5_2e
theorem tIII_5_2e (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (g : ℝ → ℝ → ℝ) (hg : CtsRect a b c d g) (φ ψ : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d) (h₁ : ContOn (Set.Icc a b) φ) (h₂ : ContOn (Set.Icc a b) ψ) : ContOn (Set.Icc a b) (fun x => integral (φ x) (ψ x) (g x)) := by
  -- A uniform bound controls the integrand on the rectangle.
  obtain ⟨K, hK⟩ := tIII_0_2 a b c d g hg
  -- The bound is nonnegative.
  have hKnonneg : 0 ≤ K := by
    have hcorner := hK a ⟨le_rfl, hab⟩ c ⟨le_rfl, hcd⟩
    linarith [abs_nonneg (g a c)]
  -- The vertical sections are continuous on the full interval.
  have hsections := tIII_0_3 a b c d g g 0 hg hg
  -- Each vertical section is integrable on the full interval.
  have sectionIntegrableFull (s : ℝ) (hs : s ∈ Set.Icc a b) :
      Integrable c d (g s) := by
    have hcont : ContOn (Set.Icc c d) (g s) := hsections.1 s hs
    exact t6_1_9 c d hcd (g s) hcont
  -- Restricting a section to a shorter interval preserves continuity and integrability.
  have sectionIntegrable (s : ℝ) (hs : s ∈ Set.Icc a b) (z : ℝ)
      (hz : z ∈ Set.Icc c d) : Integrable c z (g s) := by
    have hcont : ContOn (Set.Icc c z) (g s) := by
      intro y hy
      have hyfull : y ∈ Set.Icc c d := ⟨hy.1, le_trans hy.2 hz.2⟩
      have hpoint := hsections.1 s hs y hyfull
      intro ε hε
      obtain ⟨δ, hδ, hnear⟩ := hpoint ε hε
      refine ⟨δ, hδ, ?_⟩
      intro w hw hdist
      have hwfull : w ∈ Set.Icc c d := ⟨hw.1, le_trans hw.2 hz.2⟩
      exact hnear w hwfull hdist
    exact t6_1_9 c z hz.1 (g s) hcont
  -- A moving endpoint gives a continuous integral from the fixed endpoint.
  have endpoint :
      ∀ θ : ℝ → ℝ,
        (∀ z ∈ Set.Icc a b, c ≤ θ z ∧ θ z ≤ d) →
        ContOn (Set.Icc a b) θ →
        ContOn (Set.Icc a b) (fun z => integral c (θ z) (g z)) := by
    intro θ hθbounds hθ
    intro x₀ hx₀
    -- The chosen endpoint lies in the vertical interval.
    have hxθ := hθbounds x₀ hx₀
    -- Restricting the rectangle gives continuity up to this fixed endpoint.
    have hfixed : CtsRect a b c (θ x₀) g := by
      intro u hu v hv ε hε
      have hv' : v ∈ Set.Icc c d := ⟨hv.1, le_trans hv.2 hxθ.2⟩
      obtain ⟨δ, hδ, hnear⟩ := hg u hu v hv' ε hε
      refine ⟨δ, hδ, ?_⟩
      intro u' hu' v' hv' hdu hdv
      exact hnear u' hu' v' ⟨hv'.1, le_trans hv'.2 hxθ.2⟩ hdu hdv
    -- The fixed-endpoint integral is continuous in the first variable.
    have hfixedcont := tIII_1_6a a b c (θ x₀) hxθ.1 g hfixed
    -- Continuity of the moving endpoint provides a suitable radius.
    intro ε hε
    obtain ⟨δθ, hδθ, hθnear⟩ :=
      hθ x₀ hx₀ (ε / (2 * (K + 1))) (by positivity)
    -- Continuity of the fixed-endpoint integral provides another radius.
    obtain ⟨δf, hδf, hfixednear⟩ :=
      hfixedcont x₀ hx₀ (ε / 2) (by positivity)
    -- Use the smaller of the two radii.
    refine ⟨min δθ δf, lt_min hδθ hδf, ?_⟩
    intro s hs hdist
    -- The distance is below both radii.
    have hdistθ : |s - x₀| < δθ :=
      lt_of_lt_of_le hdist (min_le_left _ _)
    have hdistf : |s - x₀| < δf :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    -- Both continuity estimates now apply.
    have hθsmall := hθnear s hs hdistθ
    have hfixedsmall := hfixednear s hs hdistf
    -- Changing the endpoint costs at most the bound times its motion.
    have hchange := tIII_5_2b c d (g s) (sectionIntegrableFull s hs)
      (θ x₀) (θ s) 0 K
      ⟨hxθ.1, hxθ.2⟩ ⟨(hθbounds s hs).1, (hθbounds s hs).2⟩
      hKnonneg (by
        intro y hym hymx
        have hlow : c ≤ min (θ x₀) (θ s) :=
          le_min hxθ.1 (hθbounds s hs).1
        have hupp : max (θ x₀) (θ s) ≤ d :=
          max_le hxθ.2 (hθbounds s hs).2
        have hyrect : y ∈ Set.Icc c d := ⟨le_trans hlow hym, le_trans hymx hupp⟩
        simpa using hK s hs y hyrect)
    -- Put the endpoint-change estimate in the needed orientation.
    have hchange' :
        |integral c (θ s) (g s) - integral c (θ x₀) (g s)| ≤
          K * |θ s - θ x₀| := by
      simpa [zero_mul] using hchange
    -- The endpoint movement makes the change smaller than half the tolerance.
    have hmul : |θ s - θ x₀| * (2 * (K + 1)) < ε :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp hθsmall
    have hprod : K * |θ s - θ x₀| < ε / 2 := by
      nlinarith [mul_nonneg hKnonneg (abs_nonneg (θ s - θ x₀))]
    -- Combining the two changes proves continuity.
    calc
      |integral c (θ s) (g s) - integral c (θ x₀) (g x₀)| ≤
          |integral c (θ s) (g s) - integral c (θ x₀) (g s)| +
            |integral c (θ x₀) (g s) - integral c (θ x₀) (g x₀)| :=
        abs_sub_le _ _ _
      _ < ε := by linarith
  -- The integrals with either moving endpoint are continuous.
  have hφcont : ContOn (Set.Icc a b) (fun x => integral c (φ x) (g x)) :=
    endpoint φ (by
      intro x hx
      exact ⟨(hφ x hx).1, le_trans (hφ x hx).2.1 (hφ x hx).2.2⟩) h₁
  have hψcont : ContOn (Set.Icc a b) (fun x => integral c (ψ x) (g x)) :=
    endpoint ψ (by
      intro x hx
      exact ⟨le_trans (hφ x hx).1 (hφ x hx).2.1, (hφ x hx).2.2⟩) h₂
  -- The integral between the two graphs is the difference of these integrals.
  intro x₀ hx₀
  intro ε hε
  obtain ⟨δφ, hδφ, hφnear⟩ :=
    hφcont x₀ hx₀ (ε / 2) (by positivity)
  obtain ⟨δψ, hδψ, hψnear⟩ :=
    hψcont x₀ hx₀ (ε / 2) (by positivity)
  -- Both endpoint-integral estimates hold inside the smaller radius.
  refine ⟨min δφ δψ, lt_min hδφ hδψ, ?_⟩
  intro s hs hdist
  have hdistφ : |s - x₀| < δφ :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistψ : |s - x₀| < δψ :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  have hφsmall := hφnear s hs hdistφ
  have hψsmall := hψnear s hs hdistψ
  -- Identify the two integrals between graphs with differences from c.
  have hidentity (z : ℝ) (hz : z ∈ Set.Icc a b) :
      integral (φ z) (ψ z) (g z) =
        integral c (ψ z) (g z) - integral c (φ z) (g z) := by
    have hp := hφ z hz
    have hspl := t6_4_5d c (ψ z) (g z)
      (sectionIntegrable z hz (ψ z)
        ⟨le_trans hp.1 hp.2.1, hp.2.2⟩)
      (φ z) (ψ z) hp.1 hp.2.1 le_rfl
    linarith [hspl.2]
  -- The difference of endpoint integrals is bounded by their two changes.
  have htriangle :
      |(integral c (ψ s) (g s) - integral c (φ s) (g s)) -
        (integral c (ψ x₀) (g x₀) - integral c (φ x₀) (g x₀))| ≤
        |integral c (ψ s) (g s) - integral c (ψ x₀) (g x₀)| +
        |integral c (φ s) (g s) - integral c (φ x₀) (g x₀)| := by
    have habs : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v => by
      simpa [sub_eq_add_neg] using abs_add_le u (-v)
    have hre : (integral c (ψ s) (g s) - integral c (φ s) (g s)) -
        (integral c (ψ x₀) (g x₀) - integral c (φ x₀) (g x₀)) =
        (integral c (ψ s) (g s) - integral c (ψ x₀) (g x₀)) -
        (integral c (φ s) (g s) - integral c (φ x₀) (g x₀)) := by ring
    rw [hre]
    exact habs _ _
  -- The two endpoint estimates together are smaller than the tolerance.
  have hsum :
      |integral c (ψ s) (g s) - integral c (ψ x₀) (g x₀)| +
        |integral c (φ s) (g s) - integral c (φ x₀) (g x₀)| < ε := by
    linarith
  -- Replacing the endpoint differences gives the desired continuity estimate.
  change |integral (φ s) (ψ s) (g s) -
    integral (φ x₀) (ψ x₀) (g x₀)| < ε
  rw [hidentity s hs, hidentity x₀ hx₀]
  exact lt_of_le_of_lt htriangle hsum
end P_tIII_5_2e
alias tIII_5_2e := P_tIII_5_2e.tIII_5_2e

/- III.5.2: Green's theorem for a region between two graphs -/
namespace P_tIII_5_2
theorem tIII_5_2 (a b c d : ℝ) (hab : a < b) (hcd : c < d) (P Q Py Qx : ℝ → ℝ → ℝ) (hP : CtsRect a b c d P) (hQ : CtsRect a b c d Q) (hPy : CtsRect a b c d Py) (hQx : CtsRect a b c d Qx) (h₁ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc c d) (fun t => P x t) y (Py x y)) (h₂ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => Q s y) x (Qx x y)) (φ ψ φ' ψ' : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d ∧ HasDer (Set.Icc a b) φ x (φ' x) ∧ HasDer (Set.Icc a b) ψ x (ψ' x)) (hφ' : ContOn (Set.Icc a b) φ') (hψ' : ContOn (Set.Icc a b) ψ') : integral a b (fun x => integral (φ x) (ψ x) (fun y => Qx x y - Py x y)) = integral a b (fun x => P x (φ x) + Q x (φ x) * φ' x) + integral (φ b) (ψ b) (Q b) - integral a b (fun x => P x (ψ x) + Q x (ψ x) * ψ' x) - integral (φ a) (ψ a) (Q a) := by
  have cφ : ContOn (Set.Icc a b) φ := fun x hx => t4_1_2 _ _ _ _ (hφ x hx).2.2.2.1
  have cψ : ContOn (Set.Icc a b) ψ := fun x hx => t4_1_2 _ _ _ _ (hφ x hx).2.2.2.2
  have hb : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d :=
    fun x hx => ⟨(hφ x hx).1, (hφ x hx).2.1, (hφ x hx).2.2.1⟩
  -- A continuous function is continuous along a graph.
  have along : ∀ F : ℝ → ℝ → ℝ, CtsRect a b c d F → ∀ θ : ℝ → ℝ, ContOn (Set.Icc a b) θ →
      (∀ x ∈ Set.Icc a b, θ x ∈ Set.Icc c d) → ContinuousOn (fun x => F x (θ x)) (Set.Icc a b) := by
    intro F hF θ hθ hθ'
    exact ((tIII_0_0a _ _ _ _ F).mp hF).comp (f := fun x : ℝ => (x, θ x))
      (continuousOn_id.prodMk ((tIII_0_0d _ _).mp hθ)) (fun x hx => ⟨hx, hθ' x hx⟩)
  have mφ : ∀ x ∈ Set.Icc a b, φ x ∈ Set.Icc c d :=
    fun x hx => ⟨(hb x hx).1, (hb x hx).2.1.trans (hb x hx).2.2⟩
  have mψ : ∀ x ∈ Set.Icc a b, ψ x ∈ Set.Icc c d :=
    fun x hx => ⟨(hb x hx).1.trans (hb x hx).2.1, (hb x hx).2.2⟩
  -- The integral of Q over the vertical section is differentiable.
  have hd := tIII_5_2d a b c d hab hcd Q Qx hQ hQx h₂ φ ψ φ' ψ' hφ
  have cφ' := (tIII_0_0d _ _).mp hφ'
  have cψ' := (tIII_0_0d _ _).mp hψ'
  have cI := (tIII_0_0d _ _).mp (tIII_5_2e a b c d hab.le hcd.le Qx hQx φ ψ hb cφ cψ)
  have ig : Integrable a b (fun x => integral (φ x) (ψ x) (Qx x) + Q x (ψ x) * ψ' x -
      Q x (φ x) * φ' x) := t6_1_9 a b hab.le _ ((tIII_0_0d _ _).mpr
    ((cI.add ((along Q hQ ψ cψ mψ).mul cψ')).sub ((along Q hQ φ cφ mφ).mul cφ')))
  have ftc := t6_5_1 a b hab _ (fun x => integral (φ x) (ψ x) (Q x)) ig
    (fun x hx => t4_1_2 _ _ _ _ (hd x hx)) (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  -- The boundary integrands are integrable.
  have iA : Integrable a b (fun x => P x (φ x) + Q x (φ x) * φ' x) := t6_1_9 a b hab.le _
    ((tIII_0_0d _ _).mpr ((along P hP φ cφ mφ).add ((along Q hQ φ cφ mφ).mul cφ')))
  have iB : Integrable a b (fun x => P x (ψ x) + Q x (ψ x) * ψ' x) := t6_1_9 a b hab.le _
    ((tIII_0_0d _ _).mpr ((along P hP ψ cψ mψ).add ((along Q hQ ψ cψ mψ).mul cψ')))
  -- The inner integral on the left.
  have inner : ∀ x ∈ Set.Icc a b, integral (φ x) (ψ x) (fun y => Qx x y - Py x y) =
      (integral (φ x) (ψ x) (Qx x) + Q x (ψ x) * ψ' x - Q x (φ x) * φ' x +
        (P x (φ x) + Q x (φ x) * φ' x)) - (P x (ψ x) + Q x (ψ x) * ψ' x) := by
    intro x hx
    obtain ⟨b1, b2, b3⟩ := hb x hx
    have hsub : Set.Icc (φ x) (ψ x) ⊆ Set.Icc c d := Set.Icc_subset_Icc b1 b3
    have sec : ∀ F : ℝ → ℝ → ℝ, CtsRect a b c d F → ContOn (Set.Icc (φ x) (ψ x)) (F x) := by
      intro F hF y hy
      exact (t4_1_0m _ _ hsub (F x) y 0).1 ((tIII_0_3 a b c d F F 0 hF hF).1 x hx y (hsub hy))
    have j1 := t6_1_9 _ _ b2 _ (sec Qx hQx)
    have j2 := t6_1_9 _ _ b2 _ (sec Py hPy)
    have e1 := (tIII_1_0b (φ x) (ψ x) b2 (Qx x) (Py x) j1 j2).2
    have e2 : integral (φ x) (ψ x) (Py x) = P x (ψ x) - P x (φ x) := by
      rcases b2.eq_or_lt with e | hlt
      · rw [← e, (t6_4_5e (φ x) (Py x)).2, sub_self]
      · exact t6_5_1 (φ x) (ψ x) hlt (Py x) (P x) j2 (sec P hP) (fun y hy =>
          (t4_1_0m _ _ hsub (P x) y (Py x y)).2
            (h₁ x hx y (hsub (Set.Ioo_subset_Icc_self hy))))
    rw [e1, e2]
    ring
  -- Integrate over x and use the fundamental theorem.
  have s1 := t6_4_1a a b hab.le _ _ ig iA
  have s2 := tIII_1_0b a b hab.le _ _ s1.1 iB
  rw [(tIII_1_0a a b _ _ inner).2, s2.2, s1.2, ftc]
  ring
end P_tIII_5_2
alias tIII_5_2 := P_tIII_5_2.tIII_5_2

/- III.5.3b: The boundary terms of the substitution, differentiated -/
namespace P_tIII_5_3b
theorem tIII_5_3b (U V : Set (ℝ × ℝ)) (hU : Open2 U) (hV : Open2 V) (G Gx Gy X Y Xu Xv Yu Yv Yuv Yvu : ℝ → ℝ → ℝ) (hG : C1On U G Gx Gy) (hT : ∀ u v, (u, v) ∈ V → (X u v, Y u v) ∈ U) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hYu : ∀ u v, (u, v) ∈ V → HasDer Set.univ (fun t => Yu u t) v (Yuv u v) ∧ Cts2 Yuv u v) (hYv : ∀ u v, (u, v) ∈ V → HasDer Set.univ (fun s => Yv s v) u (Yvu u v) ∧ Cts2 Yvu u v) (u v : ℝ) (h : (u, v) ∈ V) : HasDer Set.univ (fun t => G (X u t) (Y u t) * Yu u t) v ((Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) ∧ HasDer Set.univ (fun s => G (X s v) (Y s v) * Yv s v) u ((Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) ∧ Cts2 (fun u v => (Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) u v ∧ Cts2 (fun u v => (Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) u v ∧ Cts2 (fun u v => G (X u v) (Y u v) * Yu u v) u v ∧ Cts2 (fun u v => G (X u v) (Y u v) * Yv u v) u v := by
  -- The substitution G(X, Y) is C1 on V, with partial derivatives given by the chain rule.
  have hcomp : C1On V (fun u v => G (X u v) (Y u v))
      (fun u v => Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v)
      (fun u v => Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) :=
    tIII_4_0c U V hU hV G Gx Gy X Y Xu Xv Yu Yv hG hX hY hT

  -- The first-variable derivative of t ↦ G(X u t, Y u t) Yu(u,t) at v is a product-rule expression.
  have hd1 : HasDer Set.univ (fun t => G (X u t) (Y u t) * Yu u t) v
      ((Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) :=
    t4_1_4b Set.univ (fun t => G (X u t) (Y u t)) (fun t => Yu u t) v
      (Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) (Yuv u v)
      (hcomp u v h).2.1 (hYu u v h).1

  -- The first-variable derivative of s ↦ G(X s v, Y s v) Yv(s,v) at u is a product-rule expression.
  have hd2 : HasDer Set.univ (fun s => G (X s v) (Y s v) * Yv s v) u
      ((Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) :=
    t4_1_4b Set.univ (fun s => G (X s v) (Y s v)) (fun s => Yv s v) u
      (Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) (Yvu u v)
      (hcomp u v h).1 (hYv u v h).1

  -- Continuity of the substituted function G(X, Y) at (u, v).
  have hFC : ContinuousAt (fun p : ℝ × ℝ => G (X p.1 p.2) (Y p.1 p.2)) (u, v) :=
    (tIII_0_0c.1 (fun a b => G (X a b) (Y a b)) u v).mp (tIII_0_4a V hV _ _ _ hcomp u v h)

  -- Continuity of the second-variable chain-rule coefficient at (u, v).
  have hsumV : ContinuousAt (fun p : ℝ × ℝ => Gx (X p.1 p.2) (Y p.1 p.2) * Xv p.1 p.2 + Gy (X p.1 p.2) (Y p.1 p.2) * Yv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 (fun a b => Gx (X a b) (Y a b) * Xv a b + Gy (X a b) (Y a b) * Yv a b) u v).mp (hcomp u v h).2.2.2

  -- Continuity of the first-variable chain-rule coefficient at (u, v).
  have hsumU : ContinuousAt (fun p : ℝ × ℝ => Gx (X p.1 p.2) (Y p.1 p.2) * Xu p.1 p.2 + Gy (X p.1 p.2) (Y p.1 p.2) * Yu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 (fun a b => Gx (X a b) (Y a b) * Xu a b + Gy (X a b) (Y a b) * Yu a b) u v).mp (hcomp u v h).2.2.1

  -- Continuity of the partial derivatives of Y and of the mixed derivatives at (u, v).
  have hYuc : ContinuousAt (fun p : ℝ × ℝ => Yu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yu u v).mp (hY u v h).2.2.1
  have hYvc : ContinuousAt (fun p : ℝ × ℝ => Yv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yv u v).mp (hY u v h).2.2.2
  have hYuvc : ContinuousAt (fun p : ℝ × ℝ => Yuv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yuv u v).mp (hYu u v h).2
  have hYvuc : ContinuousAt (fun p : ℝ × ℝ => Yvu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yvu u v).mp (hYv u v h).2

  -- The third component is continuous, by the product and sum rules for continuity.
  have k3 : Cts2 (fun u v => (Gx (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) u v :=
    (tIII_0_0c.1 (fun a b => (Gx (X a b) (Y a b) * Xv a b + Gy (X a b) (Y a b) * Yv a b) * Yu a b + G (X a b) (Y a b) * Yuv a b) u v).mpr
      ((hsumV.mul hYuc).add (hFC.mul hYuvc))

  -- The fourth component is continuous, by the same argument.
  have k4 : Cts2 (fun u v => (Gx (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) u v :=
    (tIII_0_0c.1 (fun a b => (Gx (X a b) (Y a b) * Xu a b + Gy (X a b) (Y a b) * Yu a b) * Yv a b + G (X a b) (Y a b) * Yvu a b) u v).mpr
      ((hsumU.mul hYvc).add (hFC.mul hYvuc))

  -- The fifth component G(X, Y) * Yu is continuous as a product of continuous functions.
  have k5 : Cts2 (fun u v => G (X u v) (Y u v) * Yu u v) u v :=
    (tIII_0_0c.1 (fun a b => G (X a b) (Y a b) * Yu a b) u v).mpr (hFC.mul hYuc)

  -- The sixth component G(X, Y) * Yv is continuous as a product of continuous functions.
  have k6 : Cts2 (fun u v => G (X u v) (Y u v) * Yv u v) u v :=
    (tIII_0_0c.1 (fun a b => G (X a b) (Y a b) * Yv a b) u v).mpr (hFC.mul hYvc)

  -- Combine the six parts into the required conjunction.
  exact ⟨hd1, hd2, k3, k4, k5, k6⟩
end P_tIII_5_3b
alias tIII_5_3b := P_tIII_5_3b.tIII_5_3b

/- III.5.3: Change of variables as Green's theorem in the parameters -/
namespace P_tIII_5_3
theorem tIII_5_3 (U : Set (ℝ × ℝ)) (hU : Open2 U) (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f G Gy X Y Xu Xv Yu Yv Yuv Yvu : ℝ → ℝ → ℝ) (hG : C1On U G f Gy) (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (hT : ∀ u v, (u, v) ∈ V → (X u v, Y u v) ∈ U) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hYu : ∀ u v, (u, v) ∈ V → HasDer Set.univ (fun t => Yu u t) v (Yuv u v) ∧ Cts2 Yuv u v) (hYv : ∀ u v, (u, v) ∈ V → HasDer Set.univ (fun s => Yv s v) u (Yvu u v) ∧ Cts2 Yvu u v) : integral2 a b c d (fun u v => f (X u v) (Y u v) * (Xu u v * Yv u v - Xv u v * Yu u v)) = integral a b (fun u => G (X u c) (Y u c) * Yu u c) + integral c d (fun v => G (X b v) (Y b v) * Yv b v) - integral a b (fun u => G (X u d) (Y u d) * Yu u d) - integral c d (fun v => G (X a v) (Y a v) * Yv a v) := by
  -- Step 0: the mixed partials of Y agree on V (symmetry of second derivatives, tII_6_11)
  have hsym : ∀ u v, (u, v) ∈ V → Yuv u v = Yvu u v := by
    intro u v huv
    obtain ⟨r, hr, hball⟩ := hV u v huv
    have hb : ∀ x y, |x - u| < r → |y - v| < r → HasDer Set.univ (fun s => Y s y) x (Yu x y) ∧ HasDer Set.univ (fun t => Y x t) y (Yv x y) ∧ HasDer Set.univ (fun t => Yu x t) y (Yuv x y) ∧ HasDer Set.univ (fun s => Yv s y) x (Yvu x y) := by
      intro x y hx hy
      have hxy : (x, y) ∈ V := hball x y hx hy
      obtain ⟨h1, h2, _, _⟩ := hY x y hxy
      exact ⟨h1, h2, (hYu x y hxy).1, (hYv x y hxy).1⟩
    exact tII_6_11 Y Yu Yv Yuv Yvu u v r hr hb (hYu u v huv).2 (hYv u v huv).2
  -- Step 1: pointwise identity of the integrands on the rectangle
  have hpt : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f (X x y) (Y x y) * (Xu x y * Yv x y - Xv x y * Yu x y) = ((f (X x y) (Y x y) * Xu x y + Gy (X x y) (Y x y) * Yu x y) * Yv x y + G (X x y) (Y x y) * Yvu x y) - ((f (X x y) (Y x y) * Xv x y + Gy (X x y) (Y x y) * Yv x y) * Yu x y + G (X x y) (Y x y) * Yuv x y) := by
    intro x hx y hy
    have hxy := hR x hx y hy
    rw [hsym x y hxy]
    ring
  -- Step 2: replace the integrand by the difference of the mixed derivatives (tIII_1_0)
  have hint2 := (tIII_1_0 a b c d (fun u v => f (X u v) (Y u v) * (Xu u v * Yv u v - Xv u v * Yu u v)) (fun u v => ((f (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) - ((f (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v)) hpt).2
  -- Step 3: the derivative hypotheses of tIII_5_1 (from tIII_5_3b, restricted to the intervals by t4_1_0m)
  have h1 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc c d) (fun t => (fun u v => G (X u v) (Y u v) * Yu u v) x t) y ((f (X x y) (Y x y) * Xv x y + Gy (X x y) (Y x y) * Yv x y) * Yu x y + G (X x y) (Y x y) * Yuv x y) := by
    intro x hx y hy
    have hxy := hR x hx y hy
    exact (t4_1_0m Set.univ (Set.Icc c d) (Set.subset_univ _) (fun t => G (X x t) (Y x t) * Yu x t) y _).2 (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y hxy).1
  have h2 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDer (Set.Icc a b) (fun s => (fun u v => G (X u v) (Y u v) * Yv u v) s y) x ((f (X x y) (Y x y) * Xu x y + Gy (X x y) (Y x y) * Yu x y) * Yv x y + G (X x y) (Y x y) * Yvu x y) := by
    intro x hx y hy
    have hxy := hR x hx y hy
    exact (t4_1_0m Set.univ (Set.Icc a b) (Set.subset_univ _) (fun s => G (X s y) (Y s y) * Yv s y) x _).2 (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y hxy).2.1
  -- Step 4: continuity of the four functions on the rectangle (tIII_5_3a with tIII_5_3b)
  have hPcts : CtsRect a b c d (fun u v => G (X u v) (Y u v) * Yu u v) :=
    tIII_5_3a a b c d (fun u v => G (X u v) (Y u v) * Yu u v) (fun x hx y hy => (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y (hR x hx y hy)).2.2.2.2.1)
  have hQcts : CtsRect a b c d (fun u v => G (X u v) (Y u v) * Yv u v) :=
    tIII_5_3a a b c d (fun u v => G (X u v) (Y u v) * Yv u v) (fun x hx y hy => (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y (hR x hx y hy)).2.2.2.2.2)
  have hPycts : CtsRect a b c d (fun u v => (f (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) :=
    tIII_5_3a a b c d (fun u v => (f (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) (fun x hx y hy => (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y (hR x hx y hy)).2.2.1)
  have hQxcts : CtsRect a b c d (fun u v => (f (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) :=
    tIII_5_3a a b c d (fun u v => (f (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) (fun x hx y hy => (tIII_5_3b U V hU hV G f Gy X Y Xu Xv Yu Yv Yuv Yvu hG hT hX hY hYu hYv x y (hR x hx y hy)).2.2.2.1)
  -- Step 5: Green's theorem in the parameters (tIII_5_1) applied to P = G·Yu, Q = G·Yv
  have h51 := tIII_5_1 a b c d hab hcd (fun u v => G (X u v) (Y u v) * Yu u v) (fun u v => G (X u v) (Y u v) * Yv u v) (fun u v => (f (X u v) (Y u v) * Xv u v + Gy (X u v) (Y u v) * Yv u v) * Yu u v + G (X u v) (Y u v) * Yuv u v) (fun u v => (f (X u v) (Y u v) * Xu u v + Gy (X u v) (Y u v) * Yu u v) * Yv u v + G (X u v) (Y u v) * Yvu u v) hPcts hQcts hPycts hQxcts h1 h2
  -- Step 6: combine the integrand identity with the conclusion of tIII_5_1
  exact hint2.trans h51
end P_tIII_5_3
alias tIII_5_3 := P_tIII_5_3.tIII_5_3

/- III.5.4: Area as a line integral -/
namespace P_tIII_5_4
theorem tIII_5_4 (a b c d : ℝ) (hab : a < b) (hcd : c < d) (φ ψ φ' ψ' : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc a b, c ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ d ∧ HasDer (Set.Icc a b) φ x (φ' x) ∧ HasDer (Set.Icc a b) ψ x (ψ' x)) (hφ' : ContOn (Set.Icc a b) φ') (hψ' : ContOn (Set.Icc a b) ψ') : integral a b (fun x => ψ x - φ x) = integral a b (fun x => -(φ x) / 2 + x / 2 * φ' x) + b / 2 * (ψ b - φ b) - integral a b (fun x => -(ψ x) / 2 + x / 2 * ψ' x) - a / 2 * (ψ a - φ a) := by
  -- Green's theorem for P = -y/2 and Q = x/2.
  have h1 := tIII_5_2 a b c d hab hcd (fun _ y => -y / 2) (fun x _ => x / 2)
    (fun _ _ => -1 / 2) (fun _ _ => 1 / 2)
    ((tIII_0_0a _ _ _ _ _).mpr (by fun_prop)) ((tIII_0_0a _ _ _ _ _).mpr (by fun_prop))
    ((tIII_0_0a _ _ _ _ _).mpr (by fun_prop)) ((tIII_0_0a _ _ _ _ _).mpr (by fun_prop))
    (fun x _ y _ => (t4_1_0w _ _ _ _).mpr ((hasDerivAt_id' y).neg.div_const 2).hasDerivWithinAt)
    (fun x _ y _ => (t4_1_0w _ _ _ _).mpr ((hasDerivAt_id' x).div_const 2).hasDerivWithinAt)
    φ ψ φ' ψ' hφ hφ' hψ'
  have ha := (hφ a ⟨le_rfl, hab.le⟩).2.1
  have hb := (hφ b ⟨hab.le, le_rfl⟩).2.1
  have e1 := (t6_4_6a (φ b) (ψ b) (b / 2) hb).2
  have e2 := (t6_4_6a (φ a) (ψ a) (a / 2) ha).2
  -- The integral of Qx - Py = 1 over a vertical section is its length.
  have e3 := (tIII_1_0a a b (fun x => ψ x - φ x)
    (fun x => integral (φ x) (ψ x) (fun _ => (1 : ℝ) / 2 - -1 / 2)) (fun x hx => by
      have h2 := (t6_4_6a (φ x) (ψ x) ((1 : ℝ) / 2 - -1 / 2) (hφ x hx).2.1).2
      rw [h2]
      ring)).2
  rw [← e1, ← e2, e3]
  exact h1
end P_tIII_5_4
alias tIII_5_4 := P_tIII_5_4.tIII_5_4

/- III.4.7: Line integrals of gradients along curves made of smooth pieces -/
namespace P_tIII_4_7
theorem tIII_4_7 (U : Set (ℝ × ℝ)) (hU : Open2 U) (f fx fy : ℝ → ℝ → ℝ) (hf : C1On U f fx fy) (n : ℕ) (α β : ℕ → ℝ) (X Y X' Y' : ℕ → ℝ → ℝ) (hαβ : ∀ i ≤ n, α i < β i) (hγ : ∀ i ≤ n, Curve2 U (α i) (β i) (X i) (Y i) (X' i) (Y' i)) (hj : ∀ i < n, X (i + 1) (α (i + 1)) = X i (β i) ∧ Y (i + 1) (α (i + 1)) = Y i (β i)) : ∑ i ∈ Finset.range (n + 1), lineInt (α i) (β i) fx fy (X i) (Y i) (X' i) (Y' i) = f (X n (β n)) (Y n (β n)) - f (X 0 (α 0)) (Y 0 (α 0)) := by
  induction n with
  | zero =>
      -- The single-piece integral is the difference of the endpoint values.
      have hpiece :
          lineInt (α 0) (β 0) fx fy (X 0) (Y 0) (X' 0) (Y' 0) =
            f (X 0 (β 0)) (Y 0 (β 0)) - f (X 0 (α 0)) (Y 0 (α 0)) :=
        tIII_4_2 U hU f fx fy hf (α 0) (β 0) (hαβ 0 le_rfl)
          (X 0) (Y 0) (X' 0) (Y' 0) (hγ 0 le_rfl)
      simpa [Finset.sum_range_succ] using hpiece
  | succ n ih =>
      -- The previous pieces satisfy the induction hypothesis.
      have hprev :
          ∑ i ∈ Finset.range (n + 1), lineInt (α i) (β i) fx fy (X i) (Y i) (X' i) (Y' i) =
            f (X n (β n)) (Y n (β n)) - f (X 0 (α 0)) (Y 0 (α 0)) :=
        ih
          (fun i hi => hαβ i (Nat.le_trans hi (Nat.le_succ n)))
          (fun i hi => hγ i (Nat.le_trans hi (Nat.le_succ n)))
          (fun i hi => hj i (Nat.lt_succ_of_lt hi))
      -- The final piece contributes the difference of its endpoint values.
      have hlast :
          lineInt (α (n + 1)) (β (n + 1)) fx fy (X (n + 1)) (Y (n + 1))
              (X' (n + 1)) (Y' (n + 1)) =
            f (X (n + 1) (β (n + 1))) (Y (n + 1) (β (n + 1))) -
              f (X (n + 1) (α (n + 1))) (Y (n + 1) (α (n + 1))) :=
        tIII_4_2 U hU f fx fy hf (α (n + 1)) (β (n + 1))
          (hαβ (n + 1) le_rfl) (X (n + 1)) (Y (n + 1))
          (X' (n + 1)) (Y' (n + 1)) (hγ (n + 1) le_rfl)
      -- The adjacent pieces meet at the same point.
      have hjoin := hj n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ]
      rw [hprev, hlast]
      rw [hjoin.1, hjoin.2]
      ring
end P_tIII_4_7
alias tIII_4_7 := P_tIII_4_7.tIII_4_7

