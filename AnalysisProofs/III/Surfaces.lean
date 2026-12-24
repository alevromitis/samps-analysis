import AnalysisProofs.III.Definitions
import AnalysisProofs.II.Differentiation
import AnalysisProofs.III.Integrals
import AnalysisProofs.III.LineIntegrals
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

/-! # Surface integrals and Stokes's theorem -/

open Course
set_option linter.all false

/- III.6.1: Length of the normal vector of a surface -/
namespace P_tIII_6_1
theorem tIII_6_1 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) : (a₂ * b₃ - a₃ * b₂) ^ 2 + (a₃ * b₁ - a₁ * b₃) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 = (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) - (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 := by
  ring
end P_tIII_6_1
alias tIII_6_1 := P_tIII_6_1.tIII_6_1

/- III.6.2: Surface integrals over a graph -/
namespace P_tIII_6_2
theorem tIII_6_2 (a b c d : ℝ) (f A B C : ℝ → ℝ → ℝ → ℝ) (g gx gy : ℝ → ℝ → ℝ) : surfInt a b c d f (fun x _ => x) (fun _ y => y) g (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) gx gy = integral2 a b c d (fun x y => f x y (g x y) * Real.sqrt (1 + gx x y ^ 2 + gy x y ^ 2)) ∧ fluxInt a b c d A B C (fun x _ => x) (fun _ y => y) g (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) gx gy = integral2 a b c d (fun x y => C x y (g x y) - A x y (g x y) * gx x y - B x y (g x y) * gy x y) := by
  -- The graph's area element has the stated square-root form.
  have harea (x y : ℝ) :
      areaEl 1 0 0 1 (gx x y) (gy x y) =
        Real.sqrt (1 + gx x y ^ 2 + gy x y ^ 2) := by
    unfold areaEl
    congr 1
    simp
    ring
  -- The surface-integral integrands agree pointwise.
  have hsurf :
      (fun x y => f x y (g x y) * areaEl 1 0 0 1 (gx x y) (gy x y)) =
        (fun x y => f x y (g x y) * Real.sqrt (1 + gx x y ^ 2 + gy x y ^ 2)) := by
    funext x y
    rw [harea x y]
  -- The flux determinant simplifies to the stated integrand.
  have hdet (x y : ℝ) :
      det3 (A x y (g x y)) (B x y (g x y)) (C x y (g x y))
        1 0 (gx x y) 0 1 (gy x y) =
        C x y (g x y) - A x y (g x y) * gx x y - B x y (g x y) * gy x y := by
    unfold det3
    simp
    ring
  -- The flux integrands agree pointwise.
  have hflux :
      (fun x y =>
          det3 (A x y (g x y)) (B x y (g x y)) (C x y (g x y))
            1 0 (gx x y) 0 1 (gy x y)) =
        (fun x y =>
          C x y (g x y) - A x y (g x y) * gx x y - B x y (g x y) * gy x y) := by
    funext x y
    exact hdet x y
  -- Equal integrands have equal double integrals.
  have hsurfInt :
      integral2 a b c d
          (fun x y => f x y (g x y) * areaEl 1 0 0 1 (gx x y) (gy x y)) =
        integral2 a b c d
          (fun x y => f x y (g x y) * Real.sqrt (1 + gx x y ^ 2 + gy x y ^ 2)) := by
    have h := tIII_1_0 a b c d
      (fun x y => f x y (g x y) * areaEl 1 0 0 1 (gx x y) (gy x y))
      (fun x y => f x y (g x y) * Real.sqrt (1 + gx x y ^ 2 + gy x y ^ 2))
      (by
        intro x hx y hy
        exact congrFun (congrFun hsurf x) y)
    exact h.2
  -- Equal flux integrands have equal double integrals.
  have hfluxInt :
      integral2 a b c d
          (fun x y =>
            det3 (A x y (g x y)) (B x y (g x y)) (C x y (g x y))
              1 0 (gx x y) 0 1 (gy x y)) =
        integral2 a b c d
          (fun x y =>
            C x y (g x y) - A x y (g x y) * gx x y - B x y (g x y) * gy x y) := by
    have h := tIII_1_0 a b c d
      (fun x y =>
        det3 (A x y (g x y)) (B x y (g x y)) (C x y (g x y))
          1 0 (gx x y) 0 1 (gy x y))
      (fun x y =>
        C x y (g x y) - A x y (g x y) * gx x y - B x y (g x y) * gy x y)
      (by
        intro x hx y hy
        exact congrFun (congrFun hflux x) y)
    exact h.2
  -- Unfolding the surface and flux integrals reduces the goal to these equalities.
  unfold surfInt fluxInt
  exact ⟨hsurfInt, hfluxInt⟩
end P_tIII_6_2
alias tIII_6_2 := P_tIII_6_2.tIII_6_2

/- III.6.3: The flux is the surface integral of the normal component -/
namespace P_tIII_6_3
theorem tIII_6_3 (a b c d : ℝ) (A B C : ℝ → ℝ → ℝ → ℝ) (X Y Z Xu Xv Yu Yv Zu Zv N₁ N₂ N₃ N : ℝ → ℝ → ℝ) (hN : N = fun u v => areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v)) (h₁ : ∀ u v, N₁ u v * N u v = Yu u v * Zv u v - Zu u v * Yv u v) (h₂ : ∀ u v, N₂ u v * N u v = Zu u v * Xv u v - Xu u v * Zv u v) (h₃ : ∀ u v, N₃ u v * N u v = Xu u v * Yv u v - Yu u v * Xv u v) : fluxInt a b c d A B C X Y Z Xu Xv Yu Yv Zu Zv = integral2 a b c d (fun u v => (A (X u v) (Y u v) (Z u v) * N₁ u v + B (X u v) (Y u v) (Z u v) * N₂ u v + C (X u v) (Y u v) (Z u v) * N₃ u v) * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v)) := by
  unfold fluxInt
  apply congrArg (integral2 a b c d)
  funext u v
  -- Express the normal scale as the area element.
  have hn : N u v = areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v) := by
    simpa using congrFun (congrFun hN u) v
  -- Rewrite the first cross-product component.
  have hc1 : N₁ u v * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v) =
      Yu u v * Zv u v - Zu u v * Yv u v := by
    rw [← hn]
    exact h₁ u v
  -- Rewrite the second cross-product component.
  have hc2 : N₂ u v * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v) =
      Zu u v * Xv u v - Xu u v * Zv u v := by
    rw [← hn]
    exact h₂ u v
  -- Rewrite the third cross-product component.
  have hc3 : N₃ u v * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v) =
      Xu u v * Yv u v - Yu u v * Xv u v := by
    rw [← hn]
    exact h₃ u v
  -- Expand the determinant and collect the area factors.
  unfold det3
  rw [← hc1, ← hc2, ← hc3]
  ring
end P_tIII_6_3
alias tIII_6_3 := P_tIII_6_3.tIII_6_3

/- III.6.4: The normal vector after a change of parameters -/
namespace P_tIII_6_4
theorem tIII_6_4 (Xu Xv Yu Yv Zu Zv ps pt qs qt A B C : ℝ) : det3 A B C (Xu * ps + Xv * qs) (Yu * ps + Yv * qs) (Zu * ps + Zv * qs) (Xu * pt + Xv * qt) (Yu * pt + Yv * qt) (Zu * pt + Zv * qt) = det3 A B C Xu Yu Zu Xv Yv Zv * (ps * qt - pt * qs) ∧ areaEl (Xu * ps + Xv * qs) (Xu * pt + Xv * qt) (Yu * ps + Yv * qs) (Yu * pt + Yv * qt) (Zu * ps + Zv * qs) (Zu * pt + Zv * qt) = areaEl Xu Xv Yu Yv Zu Zv * |ps * qt - pt * qs| := by
  constructor
  · unfold det3
    ring
  · unfold areaEl
    -- The transformed squared normal length factors by the squared parameter determinant.
    have hrad :
        ( (Yu * ps + Yv * qs) * (Zu * pt + Zv * qt) -
            (Zu * ps + Zv * qs) * (Yu * pt + Yv * qt)) ^ 2 +
        ((Zu * ps + Zv * qs) * (Xu * pt + Xv * qt) -
            (Xu * ps + Xv * qs) * (Zu * pt + Zv * qt)) ^ 2 +
        ((Xu * ps + Xv * qs) * (Yu * pt + Yv * qt) -
            (Yu * ps + Yv * qs) * (Xu * pt + Xv * qt)) ^ 2 =
        ((Yu * Zv - Zu * Yv) ^ 2 + (Zu * Xv - Xu * Zv) ^ 2 +
            (Xu * Yv - Yu * Xv) ^ 2) * (ps * qt - pt * qs) ^ 2 := by
      ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
end P_tIII_6_4
alias tIII_6_4 := P_tIII_6_4.tIII_6_4

/- III.7.0: Chain rule for functions of three variables along a curve -/
namespace P_tIII_7_0
theorem tIII_7_0 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (I : Set ℝ) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (X Y Z : ℝ → ℝ) (t p q r : ℝ) (ht : t ∈ I) (hz : (X t, Y t, Z t) ∈ U) (hX : HasDer I X t p) (hY : HasDer I Y t q) (hZ : HasDer I Z t r) : HasDer I (fun s => f (X s) (Y s) (Z s)) t (fx (X t) (Y t) (Z t) * p + fy (X t) (Y t) (Z t) * q + fz (X t) (Y t) (Z t) * r) := by
  apply (tIII_4_0a I (fun s => f (X s) (Y s) (Z s)) t
    (fx (X t) (Y t) (Z t) * p +
      fy (X t) (Y t) (Z t) * q +
      fz (X t) (Y t) (Z t) * r)).2
  intro ε hε
  let A := fx (X t) (Y t) (Z t)
  let B := fy (X t) (Y t) (Z t)
  let C := fz (X t) (Y t) (Z t)
  let M := |p| + |q| + |r| + 3
  let D := 2 * M + |A| + |B| + |C| + 1
  let η := min 1 (ε / D)

  -- The chosen error tolerance is positive and at most one.
  have hD : 0 < D := by
    dsimp [D, M]
    positivity
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηone : η ≤ 1 := by
    dsimp [η]
    exact min_le_left _ _
  have hηD : η * D ≤ ε := by
    dsimp [η]
    calc
      min 1 (ε / D) * D ≤ (ε / D) * D :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD)
      _ = ε := by field_simp

  -- Each curve has a first-order error bounded by η.
  have hXe := (tIII_4_0a I X t p).mp hX η hη
  have hYe := (tIII_4_0a I Y t q).mp hY η hη
  have hZe := (tIII_4_0a I Z t r).mp hZ η hη
  obtain ⟨δx, hδx, hXest⟩ := hXe
  obtain ⟨δy, hδy, hYest⟩ := hYe
  obtain ⟨δz, hδz, hZest⟩ := hZe

  -- The function has a first-order spatial error bounded by η.
  have hfe := tIII_0_10 U hU f fx fy fz hf
    (X t) (Y t) (Z t) hz η hη
  obtain ⟨δf, hδf, hferr⟩ := hfe

  -- A common neighborhood works for all four estimates.
  refine ⟨min (δf / (|p| + |q| + |r| + 1)) (min δx (min δy δz)), ?_, ?_⟩
  · positivity
  · intro s hsI hsδ
    change |s - t| < min (δf / (|p| + |q| + |r| + 1)) (min δx (min δy δz)) at hsδ
    have hsδf : |s - t| < δf / (|p| + |q| + |r| + 1) :=
      lt_of_lt_of_le hsδ (min_le_left _ _)
    have hsδx : |s - t| < δx :=
      lt_of_lt_of_le hsδ
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsδy : |s - t| < δy :=
      lt_of_lt_of_le hsδ
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hsδz : |s - t| < δz :=
      lt_of_lt_of_le hsδ
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _)))

    -- Write the parameter displacement as a nonnegative distance.
    let d := |s - t|
    have hd : 0 ≤ d := by
      dsimp [d]
      positivity

    -- The three coordinate displacements are controlled by the parameter distance.
    have hdx : |X s - X t| ≤ (|p| + 1) * d := by
      have h := hXest s hsI hsδx
      dsimp [d] at h ⊢
      calc
        |X s - X t| = |(X s - X t - p * (s - t)) + p * (s - t)| := by
          congr 1 <;> ring
        _ ≤ |X s - X t - p * (s - t)| + |p * (s - t)| :=
          abs_add_le _ _
        _ ≤ η * |s - t| + |p| * |s - t| := by
          rw [abs_mul]
          exact add_le_add h le_rfl
        _ ≤ (|p| + 1) * |s - t| := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hηone) (abs_nonneg (s - t))]
    have hdy : |Y s - Y t| ≤ (|q| + 1) * d := by
      have h := hYest s hsI hsδy
      dsimp [d] at h ⊢
      calc
        |Y s - Y t| = |(Y s - Y t - q * (s - t)) + q * (s - t)| := by
          congr 1 <;> ring
        _ ≤ |Y s - Y t - q * (s - t)| + |q * (s - t)| :=
          abs_add_le _ _
        _ ≤ η * |s - t| + |q| * |s - t| := by
          rw [abs_mul]
          exact add_le_add h le_rfl
        _ ≤ (|q| + 1) * |s - t| := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hηone) (abs_nonneg (s - t))]
    have hdz : |Z s - Z t| ≤ (|r| + 1) * d := by
      have h := hZest s hsI hsδz
      dsimp [d] at h ⊢
      calc
        |Z s - Z t| = |(Z s - Z t - r * (s - t)) + r * (s - t)| := by
          congr 1 <;> ring
        _ ≤ |Z s - Z t - r * (s - t)| + |r * (s - t)| :=
          abs_add_le _ _
        _ ≤ η * |s - t| + |r| * |s - t| := by
          rw [abs_mul]
          exact add_le_add h le_rfl
        _ ≤ (|r| + 1) * |s - t| := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hηone) (abs_nonneg (s - t))]

    -- Each displacement is smaller than the radius of the spatial estimate.
    have hKd : (|p| + |q| + |r| + 1) * d < δf := by
      have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < |p| + |q| + |r| + 1)).1 hsδf
      have h' : (|p| + |q| + |r| + 1) * d = |s - t| * (|p| + |q| + |r| + 1) := mul_comm _ _
      rw [h']
      exact h
    have hdx' : |X s - X t| < δf :=
      lt_of_le_of_lt (le_trans hdx (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg q, abs_nonneg r]) hd)) hKd
    have hdy' : |Y s - Y t| < δf :=
      lt_of_le_of_lt (le_trans hdy (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p, abs_nonneg r]) hd)) hKd
    have hdz' : |Z s - Z t| < δf :=
      lt_of_le_of_lt (le_trans hdz (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p, abs_nonneg q]) hd)) hKd

    -- Their sum is bounded by M times the parameter distance.
    have hcoords :
        |X s - X t| + |Y s - Y t| + |Z s - Z t| ≤ M * d := by
      dsimp [M]
      nlinarith [hdx, hdy, hdz, hd]

    -- The spatial Taylor remainder is bounded by η M times the distance.
    let E := f (X s) (Y s) (Z s) - f (X t) (Y t) (Z t) -
      A * (X s - X t) - B * (Y s - Y t) - C * (Z s - Z t)
    have hE : |E| ≤ η * M * d := by
      have h := hferr (X s) (Y s) (Z s) hdx' hdy' hdz'
      dsimp [E, A, B, C] at h ⊢
      calc
        |f (X s) (Y s) (Z s) - f (X t) (Y t) (Z t) -
            fx (X t) (Y t) (Z t) * (X s - X t) -
            fy (X t) (Y t) (Z t) * (Y s - Y t) -
            fz (X t) (Y t) (Z t) * (Z s - Z t)| ≤
            η * (|X s - X t| + |Y s - Y t| + |Z s - Z t|) := h
        _ ≤ η * (M * d) :=
          mul_le_mul_of_nonneg_left hcoords (le_of_lt hη)
        _ = η * M * d := by ring

    -- The three curve remainders are also bounded by η times the distance.
    let EX := X s - X t - p * (s - t)
    let EY := Y s - Y t - q * (s - t)
    let EZ := Z s - Z t - r * (s - t)
    have hAX : |A * EX| ≤ |A| * η * d := by
      have h := hXest s hsI hsδx
      dsimp [EX, d] at h ⊢
      calc
        |A * (X s - X t - p * (s - t))| =
            |A| * |X s - X t - p * (s - t)| := abs_mul _ _
        _ ≤ |A| * (η * |s - t|) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg A)
        _ = |A| * η * |s - t| := by ring
    have hBY : |B * EY| ≤ |B| * η * d := by
      have h := hYest s hsI hsδy
      dsimp [EY, d] at h ⊢
      calc
        |B * (Y s - Y t - q * (s - t))| =
            |B| * |Y s - Y t - q * (s - t)| := abs_mul _ _
        _ ≤ |B| * (η * |s - t|) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg B)
        _ = |B| * η * |s - t| := by ring
    have hCZ : |C * EZ| ≤ |C| * η * d := by
      have h := hZest s hsI hsδz
      dsimp [EZ, d] at h ⊢
      calc
        |C * (Z s - Z t - r * (s - t))| =
            |C| * |Z s - Z t - r * (s - t)| := abs_mul _ _
        _ ≤ |C| * (η * |s - t|) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg C)
        _ = |C| * η * |s - t| := by ring

    -- The desired remainder is the sum of these four errors.
    have hidentity :
        f (X s) (Y s) (Z s) - f (X t) (Y t) (Z t) -
            (A * p + B * q + C * r) * (s - t) =
          E + A * EX + B * EY + C * EZ := by
      dsimp [E, EX, EY, EZ]
      ring
    have htri :
        |E + A * EX + B * EY + C * EZ| ≤
          |E| + |A * EX| + |B * EY| + |C * EZ| := by
      calc
        |E + A * EX + B * EY + C * EZ| ≤
            |E + A * EX + B * EY| + |C * EZ| := abs_add_le _ _
        _ ≤ |E| + |A * EX| + |B * EY| + |C * EZ| := by
          have h₁ := abs_add_le E (A * EX)
          have h₂ := abs_add_le (E + A * EX) (B * EY)
          nlinarith

    -- Combining the four bounds gives an error no larger than ε times the distance.
    have hcoeff : M + |A| + |B| + |C| ≤ D := by
      dsimp [D, M]
      linarith [abs_nonneg p, abs_nonneg q, abs_nonneg r]
    have hsum :
        |E| + |A * EX| + |B * EY| + |C * EZ| ≤
          η * (M + |A| + |B| + |C|) * d := by
      nlinarith [hE, hAX, hBY, hCZ, hd]
    calc
      |f (X s) (Y s) (Z s) - f (X t) (Y t) (Z t) -
          (A * p + B * q + C * r) * (s - t)| ≤
          |E| + |A * EX| + |B * EY| + |C * EZ| := by
            rw [hidentity]
            exact htri
      _ ≤ η * (M + |A| + |B| + |C|) * d := hsum
      _ ≤ η * D * d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff (le_of_lt hη)) hd
      _ ≤ ε * d := by
        calc
          η * D * d ≤ ε * d :=
            mul_le_mul_of_nonneg_right hηD hd
          _ = ε * |s - t| := by rfl
end P_tIII_7_0
alias tIII_7_0 := P_tIII_7_0.tIII_7_0

/- III.7.0a: Substituting a surface into a function on space -/
namespace P_tIII_7_0a
theorem cts2_of_cont (g : ℝ → ℝ → ℝ) (a b : ℝ)
    (h : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (a, b)) : Cts2 g a b :=
  (tIII_0_0c.1 g a b).mpr h

theorem comp_cont3 (g : ℝ × ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ)
    (hg : ContinuousAt g (F p)) (hF : ContinuousAt F p) :
    ContinuousAt (fun q => g (F q)) p :=
  hg.comp hF

theorem tIII_7_0a (U : Set (ℝ × ℝ × ℝ)) (V : Set (ℝ × ℝ)) (hU : Open3 U) (hV : Open2 V) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hZ : C1On V Z Zu Zv) (hT : ∀ u v, (u, v) ∈ V → (X u v, Y u v, Z u v) ∈ U) : C1On V (fun u v => f (X u v) (Y u v) (Z u v)) (fun u v => fx (X u v) (Y u v) (Z u v) * Xu u v + fy (X u v) (Y u v) (Z u v) * Yu u v + fz (X u v) (Y u v) (Z u v) * Zu u v) (fun u v => fx (X u v) (Y u v) (Z u v) * Xv u v + fy (X u v) (Y u v) (Z u v) * Yv u v + fz (X u v) (Y u v) (Z u v) * Zv u v) := by
  intro u v huv
  -- Unpack the partial derivatives and continuity data of X, Y, Z at (u, v).
  rcases hX u v huv with ⟨hXu, hXv, hXuC, hXvC⟩
  rcases hY u v huv with ⟨hYu, hYv, hYuC, hYvC⟩
  rcases hZ u v huv with ⟨hZu, hZv, hZuC, hZvC⟩
  -- The point (X u v, Y u v, Z u v) lies in U.
  have hpoint : (X u v, Y u v, Z u v) ∈ U := hT u v huv
  -- Unpack the partial derivatives and continuity data of f at that point.
  rcases hf (X u v) (Y u v) (Z u v) hpoint with
    ⟨_, _, _, hfxC, hfyC, hfzC⟩

  -- First partial derivative of the composite in u: chain rule with v fixed.
  have hfirst : HasDer Set.univ
      (fun s => f (X s v) (Y s v) (Z s v))
      u
      (fx (X u v) (Y u v) (Z u v) * Xu u v +
        fy (X u v) (Y u v) (Z u v) * Yu u v +
        fz (X u v) (Y u v) (Z u v) * Zu u v) := by
    exact tIII_7_0 U hU Set.univ f fx fy fz hf
      (fun s => X s v) (fun s => Y s v) (fun s => Z s v)
      u (Xu u v) (Yu u v) (Zu u v)
      (Set.mem_univ u) hpoint hXu hYu hZu

  -- Second partial derivative of the composite in v: chain rule with u fixed.
  have hsecond : HasDer Set.univ
      (fun s => f (X u s) (Y u s) (Z u s))
      v
      (fx (X u v) (Y u v) (Z u v) * Xv u v +
        fy (X u v) (Y u v) (Z u v) * Yv u v +
        fz (X u v) (Y u v) (Z u v) * Zv u v) := by
    exact tIII_7_0 U hU Set.univ f fx fy fz hf
      (fun s => X u s) (fun s => Y u s) (fun s => Z u s)
      v (Xv u v) (Yv u v) (Zv u v)
      (Set.mem_univ v) hpoint hXv hYv hZv

  -- X, Y, Z are continuous on the plane at (u, v).
  have hXc : ContinuousAt (fun p : ℝ × ℝ => X p.1 p.2) (u, v) :=
    (tIII_0_0c.1 X u v).mp (tIII_0_4a V hV X Xu Xv hX u v huv)
  have hYc : ContinuousAt (fun p : ℝ × ℝ => Y p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Y u v).mp (tIII_0_4a V hV Y Yu Yv hY u v huv)
  have hZc : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Z u v).mp (tIII_0_4a V hV Z Zu Zv hZ u v huv)

  -- The partial derivatives of X, Y, Z are continuous on the plane at (u, v).
  have hXuc : ContinuousAt (fun p : ℝ × ℝ => Xu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Xu u v).mp hXuC
  have hXvc : ContinuousAt (fun p : ℝ × ℝ => Xv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Xv u v).mp hXvC
  have hYuc : ContinuousAt (fun p : ℝ × ℝ => Yu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yu u v).mp hYuC
  have hYvc : ContinuousAt (fun p : ℝ × ℝ => Yv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Yv u v).mp hYvC
  have hZuc : ContinuousAt (fun p : ℝ × ℝ => Zu p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Zu u v).mp hZuC
  have hZvc : ContinuousAt (fun p : ℝ × ℝ => Zv p.1 p.2) (u, v) :=
    (tIII_0_0c.1 Zv u v).mp hZvC

  -- The triple (X, Y, Z) is continuous as a map from the plane.
  have htuple : ContinuousAt
      (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2, Z p.1 p.2)) (u, v) :=
    hXc.prodMk (hYc.prodMk hZc)

  -- Partial derivatives of f, composed with (X, Y, Z), are continuous in (u, v).
  have hfxAt : ContinuousAt
      (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) (u, v) := by
    have h : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2)
        (X u v, Y u v, Z u v) :=
      (tIII_0_0c.2 fx (X u v) (Y u v) (Z u v)).mp hfxC
    exact comp_cont3 (fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2)
      (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2, Z p.1 p.2)) (u, v) h htuple
  have hfyAt : ContinuousAt
      (fun p : ℝ × ℝ => fy (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) (u, v) := by
    have h : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fy p.1 p.2.1 p.2.2)
        (X u v, Y u v, Z u v) :=
      (tIII_0_0c.2 fy (X u v) (Y u v) (Z u v)).mp hfyC
    exact comp_cont3 (fun p : ℝ × ℝ × ℝ => fy p.1 p.2.1 p.2.2)
      (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2, Z p.1 p.2)) (u, v) h htuple
  have hfzAt : ContinuousAt
      (fun p : ℝ × ℝ => fz (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)) (u, v) := by
    have h : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fz p.1 p.2.1 p.2.2)
        (X u v, Y u v, Z u v) :=
      (tIII_0_0c.2 fz (X u v) (Y u v) (Z u v)).mp hfzC
    exact comp_cont3 (fun p : ℝ × ℝ × ℝ => fz p.1 p.2.1 p.2.2)
      (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2, Z p.1 p.2)) (u, v) h htuple

  -- The first derivative expression is continuous in (u, v) at (u, v).
  have hFu : ContinuousAt
      (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Xu p.1 p.2 +
        fy (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Yu p.1 p.2 +
        fz (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Zu p.1 p.2) (u, v) :=
    ((hfxAt.mul hXuc).add (hfyAt.mul hYuc)).add (hfzAt.mul hZuc)

  -- The second partial derivative expression is continuous in (u, v) at (u, v).
  have hFv : ContinuousAt
      (fun p : ℝ × ℝ => fx (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Xv p.1 p.2 +
        fy (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Yv p.1 p.2 +
        fz (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) * Zv p.1 p.2) (u, v) :=
    ((hfxAt.mul hXvc).add (hfyAt.mul hYvc)).add (hfzAt.mul hZvc)

  -- Assemble the four parts of C1On at (u, v).
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hfirst
  · exact hsecond
  · exact cts2_of_cont
      (fun u v => fx (X u v) (Y u v) (Z u v) * Xu u v +
        fy (X u v) (Y u v) (Z u v) * Yu u v +
        fz (X u v) (Y u v) (Z u v) * Zu u v) u v hFu
  · exact cts2_of_cont
      (fun u v => fx (X u v) (Y u v) (Z u v) * Xv u v +
        fy (X u v) (Y u v) (Z u v) * Yv u v +
        fz (X u v) (Y u v) (Z u v) * Zv u v) u v hFv
end P_tIII_7_0a
alias tIII_7_0a := P_tIII_7_0a.tIII_7_0a

/- III.7.0b: Substituting a map of space into a function -/
namespace P_tIII_7_0b
theorem aux_comp3 (X Y Z g : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ)
    (hX : Cts3 X u v w) (hY : Cts3 Y u v w) (hZ : Cts3 Z u v w)
    (hg : Cts3 g (X u v w) (Y u v w) (Z u v w)) :
    Cts3 (fun a b c => g (X a b c) (Y a b c) (Z a b c)) u v w := by
  -- Translate the three component maps into ContinuousAt form.
  have hXC := (tIII_0_0c.2 X u v w).mp hX
  have hYC := (tIII_0_0c.2 Y u v w).mp hY
  have hZC := (tIII_0_0c.2 Z u v w).mp hZ
  -- Translate the outer map into ContinuousAt form at the image point.
  have hgC := (tIII_0_0c.2 g (X u v w) (Y u v w) (Z u v w)).mp hg
  -- The map sending a point to its image point is continuous.
  have hMap : ContinuousAt
      (fun p : ℝ × ℝ × ℝ => (X p.1 p.2.1 p.2.2, Y p.1 p.2.1 p.2.2, Z p.1 p.2.1 p.2.2))
      (u, v, w) :=
    hXC.prodMk (hYC.prodMk hZC)
  -- Compose the outer continuity with the image map.
  apply (tIII_0_0c.2 _ u v w).mpr
  exact hgC.comp_of_eq hMap rfl

theorem aux_sum3 (A B C D E F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ)
    (hA : Cts3 A x y z) (hB : Cts3 B x y z) (hC : Cts3 C x y z)
    (hD : Cts3 D x y z) (hE : Cts3 E x y z) (hF : Cts3 F x y z) :
    Cts3 (fun a b c => A a b c * B a b c + C a b c * D a b c + E a b c * F a b c) x y z := by
  apply (tIII_0_0c.2 _ x y z).mpr
  -- Translate each factor into ContinuousAt form.
  have hA' := (tIII_0_0c.2 A x y z).mp hA
  have hB' := (tIII_0_0c.2 B x y z).mp hB
  have hC' := (tIII_0_0c.2 C x y z).mp hC
  have hD' := (tIII_0_0c.2 D x y z).mp hD
  have hE' := (tIII_0_0c.2 E x y z).mp hE
  have hF' := (tIII_0_0c.2 F x y z).mp hF
  -- Products and sums of continuous functions are continuous.
  exact ((hA'.mul hB').add (hC'.mul hD')).add (hE'.mul hF')

theorem tIII_7_0b (U W : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hW : Open3 W) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (hT : ∀ u v w, (u, v, w) ∈ W → (X u v w, Y u v w, Z u v w) ∈ U) : C1On3 W (fun u v w => f (X u v w) (Y u v w) (Z u v w)) (fun u v w => fx (X u v w) (Y u v w) (Z u v w) * Xu u v w + fy (X u v w) (Y u v w) (Z u v w) * Yu u v w + fz (X u v w) (Y u v w) (Z u v w) * Zu u v w) (fun u v w => fx (X u v w) (Y u v w) (Z u v w) * Xv u v w + fy (X u v w) (Y u v w) (Z u v w) * Yv u v w + fz (X u v w) (Y u v w) (Z u v w) * Zv u v w) (fun u v w => fx (X u v w) (Y u v w) (Z u v w) * Xw u v w + fy (X u v w) (Y u v w) (Z u v w) * Yw u v w + fz (X u v w) (Y u v w) (Z u v w) * Zw u v w) := by
  intro u v w huw
  -- Partial derivatives of the three inner maps at the point.
  obtain ⟨hXu, hXv, hXw, _, _, _⟩ := hX u v w huw
  obtain ⟨hYu, hYv, hYw, _, _, _⟩ := hY u v w huw
  obtain ⟨hZu, hZv, hZw, _, _, _⟩ := hZ u v w huw
  -- The image point lies in U.
  have hImg : (X u v w, Y u v w, Z u v w) ∈ U := hT u v w huw
  -- Continuity of the outer partial derivatives at the image point.
  obtain ⟨_, _, _, hfxC, hfyC, hfzC⟩ := hf (X u v w) (Y u v w) (Z u v w) hImg
  -- The inner maps are continuous at (u, v, w).
  have hXc : Cts3 X u v w := tIII_0_5a W hW X Xu Xv Xw hX u v w huw
  have hYc : Cts3 Y u v w := tIII_0_5a W hW Y Yu Yv Yw hY u v w huw
  have hZc : Cts3 Z u v w := tIII_0_5a W hW Z Zu Zv Zw hZ u v w huw
  -- The inner partial derivatives are continuous at (u, v, w).
  obtain ⟨_, _, _, hXuC, hXvC, hXwC⟩ := hX u v w huw
  obtain ⟨_, _, _, hYuC, hYvC, hYwC⟩ := hY u v w huw
  obtain ⟨_, _, _, hZuC, hZvC, hZwC⟩ := hZ u v w huw
  -- First partial derivative: one-variable chain rule in the first slot.
  have hDu : HasDer Set.univ (fun s => f (X s v w) (Y s v w) (Z s v w)) u
      (fx (X u v w) (Y u v w) (Z u v w) * Xu u v w +
       fy (X u v w) (Y u v w) (Z u v w) * Yu u v w +
       fz (X u v w) (Y u v w) (Z u v w) * Zu u v w) :=
    tIII_7_0 U hU Set.univ f fx fy fz hf (fun s => X s v w) (fun s => Y s v w) (fun s => Z s v w)
      u (Xu u v w) (Yu u v w) (Zu u v w) (Set.mem_univ u) hImg hXu hYu hZu
  -- Second partial derivative: one-variable chain rule in the second slot.
  have hDv : HasDer Set.univ (fun t => f (X u t w) (Y u t w) (Z u t w)) v
      (fx (X u v w) (Y u v w) (Z u v w) * Xv u v w +
       fy (X u v w) (Y u v w) (Z u v w) * Yv u v w +
       fz (X u v w) (Y u v w) (Z u v w) * Zv u v w) :=
    tIII_7_0 U hU Set.univ f fx fy fz hf (fun t => X u t w) (fun t => Y u t w) (fun t => Z u t w)
      v (Xv u v w) (Yv u v w) (Zv u v w) (Set.mem_univ v) hImg hXv hYv hZv
  -- Third partial derivative: one-variable chain rule in the third slot.
  have hDw : HasDer Set.univ (fun r => f (X u v r) (Y u v r) (Z u v r)) w
      (fx (X u v w) (Y u v w) (Z u v w) * Xw u v w +
       fy (X u v w) (Y u v w) (Z u v w) * Yw u v w +
       fz (X u v w) (Y u v w) (Z u v w) * Zw u v w) :=
    tIII_7_0 U hU Set.univ f fx fy fz hf (fun r => X u v r) (fun r => Y u v r) (fun r => Z u v r)
      w (Xw u v w) (Yw u v w) (Zw u v w) (Set.mem_univ w) hImg hXw hYw hZw
  -- Continuity of the first partial derivative: a sum of products of continuous maps.
  have hCu : Cts3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c) * Xu a b c +
      fy (X a b c) (Y a b c) (Z a b c) * Yu a b c +
      fz (X a b c) (Y a b c) (Z a b c) * Zu a b c) u v w :=
    aux_sum3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c)) Xu
      (fun a b c => fy (X a b c) (Y a b c) (Z a b c)) Yu
      (fun a b c => fz (X a b c) (Y a b c) (Z a b c)) Zu u v w
      (aux_comp3 X Y Z fx u v w hXc hYc hZc hfxC) hXuC
      (aux_comp3 X Y Z fy u v w hXc hYc hZc hfyC) hYuC
      (aux_comp3 X Y Z fz u v w hXc hYc hZc hfzC) hZuC
  -- Continuity of the second partial derivative.
  have hCv : Cts3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c) * Xv a b c +
      fy (X a b c) (Y a b c) (Z a b c) * Yv a b c +
      fz (X a b c) (Y a b c) (Z a b c) * Zv a b c) u v w :=
    aux_sum3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c)) Xv
      (fun a b c => fy (X a b c) (Y a b c) (Z a b c)) Yv
      (fun a b c => fz (X a b c) (Y a b c) (Z a b c)) Zv u v w
      (aux_comp3 X Y Z fx u v w hXc hYc hZc hfxC) hXvC
      (aux_comp3 X Y Z fy u v w hXc hYc hZc hfyC) hYvC
      (aux_comp3 X Y Z fz u v w hXc hYc hZc hfzC) hZvC
  -- Continuity of the third partial derivative.
  have hCw : Cts3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c) * Xw a b c +
      fy (X a b c) (Y a b c) (Z a b c) * Yw a b c +
      fz (X a b c) (Y a b c) (Z a b c) * Zw a b c) u v w :=
    aux_sum3 (fun a b c => fx (X a b c) (Y a b c) (Z a b c)) Xw
      (fun a b c => fy (X a b c) (Y a b c) (Z a b c)) Yw
      (fun a b c => fz (X a b c) (Y a b c) (Z a b c)) Zw u v w
      (aux_comp3 X Y Z fx u v w hXc hYc hZc hfxC) hXwC
      (aux_comp3 X Y Z fy u v w hXc hYc hZc hfyC) hYwC
      (aux_comp3 X Y Z fz u v w hXc hYc hZc hfzC) hZwC
  -- Assemble the three derivatives and the three continuity facts.
  exact ⟨hDu, hDv, hDw, hCu, hCv, hCw⟩
end P_tIII_7_0b
alias tIII_7_0b := P_tIII_7_0b.tIII_7_0b

/- III.7.1: Stokes's integrand -/
namespace P_tIII_7_1
theorem tIII_7_1 (A B C Ax Ay Az Bx By Bz Cx Cy Cz Xu Xv Yu Yv Zu Zv Xuv Yuv Zuv : ℝ) : ((Ax * Xu + Ay * Yu + Az * Zu) * Xv + A * Xuv + (Bx * Xu + By * Yu + Bz * Zu) * Yv + B * Yuv + (Cx * Xu + Cy * Yu + Cz * Zu) * Zv + C * Zuv) - ((Ax * Xv + Ay * Yv + Az * Zv) * Xu + A * Xuv + (Bx * Xv + By * Yv + Bz * Zv) * Yu + B * Yuv + (Cx * Xv + Cy * Yv + Cz * Zv) * Zu + C * Zuv) = (Cy - Bz) * (Yu * Zv - Zu * Yv) + (Az - Cx) * (Zu * Xv - Xu * Zv) + (Bx - Ay) * (Xu * Yv - Yu * Xv) := by
  ring
end P_tIII_7_1
alias tIII_7_1 := P_tIII_7_1.tIII_7_1

/- III.7.2a: The three products in Stokes's theorem -/
namespace P_tIII_7_2a
theorem tIII_7_2a (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (A Ax Ay Az B Bx By Bz C Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Y Z Xu Xv Yu Yv Zu Zv L L₁ L₂ M M₁ M₂ N N₁ N₂ : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hZ : C1On V Z Zu Zv) (hL : C1On V L L₁ L₂) (hM : C1On V M M₁ M₂) (hN : C1On V N N₁ N₂) (hS : ∀ u v, (u, v) ∈ V → (X u v, Y u v, Z u v) ∈ U) : C1On V (fun u v => A (X u v) (Y u v) (Z u v) * L u v + B (X u v) (Y u v) (Z u v) * M u v + C (X u v) (Y u v) (Z u v) * N u v) (fun u v => (Ax (X u v) (Y u v) (Z u v) * Xu u v + Ay (X u v) (Y u v) (Z u v) * Yu u v + Az (X u v) (Y u v) (Z u v) * Zu u v) * L u v + A (X u v) (Y u v) (Z u v) * L₁ u v + ((Bx (X u v) (Y u v) (Z u v) * Xu u v + By (X u v) (Y u v) (Z u v) * Yu u v + Bz (X u v) (Y u v) (Z u v) * Zu u v) * M u v + B (X u v) (Y u v) (Z u v) * M₁ u v) + ((Cx (X u v) (Y u v) (Z u v) * Xu u v + Cy (X u v) (Y u v) (Z u v) * Yu u v + Cz (X u v) (Y u v) (Z u v) * Zu u v) * N u v + C (X u v) (Y u v) (Z u v) * N₁ u v)) (fun u v => (Ax (X u v) (Y u v) (Z u v) * Xv u v + Ay (X u v) (Y u v) (Z u v) * Yv u v + Az (X u v) (Y u v) (Z u v) * Zv u v) * L u v + A (X u v) (Y u v) (Z u v) * L₂ u v + ((Bx (X u v) (Y u v) (Z u v) * Xv u v + By (X u v) (Y u v) (Z u v) * Yv u v + Bz (X u v) (Y u v) (Z u v) * Zv u v) * M u v + B (X u v) (Y u v) (Z u v) * M₂ u v) + ((Cx (X u v) (Y u v) (Z u v) * Xv u v + Cy (X u v) (Y u v) (Z u v) * Yv u v + Cz (X u v) (Y u v) (Z u v) * Zv u v) * N u v + C (X u v) (Y u v) (Z u v) * N₂ u v)) := by
  -- Compose each component with the parametrized surface.
  have a := tIII_7_0a U V hU hV A Ax Ay Az hA X Y Z Xu Xv Yu Yv Zu Zv hX hY hZ hS
  have b := tIII_7_0a U V hU hV B Bx By Bz hB X Y Z Xu Xv Yu Yv Zu Zv hX hY hZ hS
  have c := tIII_7_0a U V hU hV C Cx Cy Cz hC X Y Z Xu Xv Yu Yv Zu Zv hX hY hZ hS
  -- Form the three products.
  have pA := (tIII_0_11 V hV _ _ _ _ _ _ a hL).2
  have pB := (tIII_0_11 V hV _ _ _ _ _ _ b hM).2
  have pC := (tIII_0_11 V hV _ _ _ _ _ _ c hN).2
  -- Add the first two products, then add the third.
  have pAB := (tIII_0_11 V hV _ _ _ _ _ _ pA pB).1
  have pABC := (tIII_0_11 V hV _ _ _ _ _ _ pAB pC).1
  exact pABC
end P_tIII_7_2a
alias tIII_7_2a := P_tIII_7_2a.tIII_7_2a

/- III.7.2b: Mixed derivatives of a coordinate agree -/
namespace P_tIII_7_2b
theorem tIII_7_2b (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Xu Xv Xuu Xuv Xvu Xvv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hXu : C1On V Xu Xuu Xuv) (hXv : C1On V Xv Xvu Xvv) (u v : ℝ) (h : (u, v) ∈ V) : Xuv u v = Xvu u v := by
  -- Choose a rectangle around the point that lies in V.
  obtain ⟨r, hr, hrect⟩ := hV u v h
  -- The required derivatives hold at every point of that rectangle.
  have hderiv : ∀ x y, |x - u| < r → |y - v| < r →
      HasDer Set.univ (fun s => X s y) x (Xu x y) ∧
      HasDer Set.univ (fun t => X x t) y (Xv x y) ∧
      HasDer Set.univ (fun t => Xu x t) y (Xuv x y) ∧
      HasDer Set.univ (fun s => Xv s y) x (Xvu x y) := by
    intro x y hx hy
    -- The rectangle condition places the point in V.
    have hmem : (x, y) ∈ V := hrect x y hx hy
    exact ⟨(hX x y hmem).1, (hX x y hmem).2.1,
      (hXu x y hmem).2.1, (hXv x y hmem).1⟩
  -- The mixed derivatives are continuous at the chosen point.
  have hcts₁ : Cts2 Xuv u v := (hXu u v h).2.2.2
  have hcts₂ : Cts2 Xvu u v := (hXv u v h).2.2.1
  -- Apply the equality theorem for mixed derivatives.
  exact tII_6_11 X Xu Xv Xuv Xvu u v r hr hderiv hcts₁ hcts₂
end P_tIII_7_2b
alias tIII_7_2b := P_tIII_7_2b.tIII_7_2b

/- III.7.2: Stokes's theorem for a parametrised surface -/
namespace P_tIII_7_2
theorem tIII_7_2 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Y Z Xu Xv Yu Yv Zu Zv Xuu Xuv Xvu Xvv Yuu Yuv Yvu Yvv Zuu Zuv Zvu Zvv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hZ : C1On V Z Zu Zv) (hXu : C1On V Xu Xuu Xuv) (hXv : C1On V Xv Xvu Xvv) (hYu : C1On V Yu Yuu Yuv) (hYv : C1On V Yv Yvu Yvv) (hZu : C1On V Zu Zuu Zuv) (hZv : C1On V Zv Zvu Zvv) (a b c d : ℝ) (hab : a < b) (hcd : c < d) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (hS : ∀ u v, (u, v) ∈ V → (X u v, Y u v, Z u v) ∈ U) (p q : ℝ → ℝ → ℝ) (hp : p = fun u v => A (X u v) (Y u v) (Z u v) * Xu u v + B (X u v) (Y u v) (Z u v) * Yu u v + C (X u v) (Y u v) (Z u v) * Zu u v) (hq : q = fun u v => A (X u v) (Y u v) (Z u v) * Xv u v + B (X u v) (Y u v) (Z u v) * Yv u v + C (X u v) (Y u v) (Z u v) * Zv u v) : integral2 a b c d (fun u v => (Cy (X u v) (Y u v) (Z u v) - Bz (X u v) (Y u v) (Z u v)) * (Yu u v * Zv u v - Zu u v * Yv u v) + (Az (X u v) (Y u v) (Z u v) - Cx (X u v) (Y u v) (Z u v)) * (Zu u v * Xv u v - Xu u v * Zv u v) + (Bx (X u v) (Y u v) (Z u v) - Ay (X u v) (Y u v) (Z u v)) * (Xu u v * Yv u v - Yu u v * Xv u v)) = integral a b (fun u => p u c) + integral c d (fun v => q b v) - integral a b (fun u => p u d) - integral c d (fun v => q a v) := by
  subst p
  subst q
  let p₁ : ℝ → ℝ → ℝ := fun u v =>
    (Ax (X u v) (Y u v) (Z u v) * Xu u v +
      Ay (X u v) (Y u v) (Z u v) * Yu u v +
      Az (X u v) (Y u v) (Z u v) * Zu u v) * Xu u v +
    A (X u v) (Y u v) (Z u v) * Xuu u v +
    ((Bx (X u v) (Y u v) (Z u v) * Xu u v +
      By (X u v) (Y u v) (Z u v) * Yu u v +
      Bz (X u v) (Y u v) (Z u v) * Zu u v) * Yu u v +
      B (X u v) (Y u v) (Z u v) * Yuu u v) +
    ((Cx (X u v) (Y u v) (Z u v) * Xu u v +
      Cy (X u v) (Y u v) (Z u v) * Yu u v +
      Cz (X u v) (Y u v) (Z u v) * Zu u v) * Zu u v +
      C (X u v) (Y u v) (Z u v) * Zuu u v)
  let p₂ : ℝ → ℝ → ℝ := fun u v =>
    (Ax (X u v) (Y u v) (Z u v) * Xv u v +
      Ay (X u v) (Y u v) (Z u v) * Yv u v +
      Az (X u v) (Y u v) (Z u v) * Zv u v) * Xu u v +
    A (X u v) (Y u v) (Z u v) * Xuv u v +
    ((Bx (X u v) (Y u v) (Z u v) * Xv u v +
      By (X u v) (Y u v) (Z u v) * Yv u v +
      Bz (X u v) (Y u v) (Z u v) * Zv u v) * Yu u v +
      B (X u v) (Y u v) (Z u v) * Yuv u v) +
    ((Cx (X u v) (Y u v) (Z u v) * Xv u v +
      Cy (X u v) (Y u v) (Z u v) * Yv u v +
      Cz (X u v) (Y u v) (Z u v) * Zv u v) * Zu u v +
      C (X u v) (Y u v) (Z u v) * Zuv u v)
  let q₁ : ℝ → ℝ → ℝ := fun u v =>
    (Ax (X u v) (Y u v) (Z u v) * Xu u v +
      Ay (X u v) (Y u v) (Z u v) * Yu u v +
      Az (X u v) (Y u v) (Z u v) * Zu u v) * Xv u v +
    A (X u v) (Y u v) (Z u v) * Xvu u v +
    ((Bx (X u v) (Y u v) (Z u v) * Xu u v +
      By (X u v) (Y u v) (Z u v) * Yu u v +
      Bz (X u v) (Y u v) (Z u v) * Zu u v) * Yv u v +
      B (X u v) (Y u v) (Z u v) * Yvu u v) +
    ((Cx (X u v) (Y u v) (Z u v) * Xu u v +
      Cy (X u v) (Y u v) (Z u v) * Yu u v +
      Cz (X u v) (Y u v) (Z u v) * Zu u v) * Zv u v +
      C (X u v) (Y u v) (Z u v) * Zvu u v)
  let q₂ : ℝ → ℝ → ℝ := fun u v =>
    (Ax (X u v) (Y u v) (Z u v) * Xv u v +
      Ay (X u v) (Y u v) (Z u v) * Yv u v +
      Az (X u v) (Y u v) (Z u v) * Zv u v) * Xv u v +
    A (X u v) (Y u v) (Z u v) * Xvv u v +
    ((Bx (X u v) (Y u v) (Z u v) * Xv u v +
      By (X u v) (Y u v) (Z u v) * Yv u v +
      Bz (X u v) (Y u v) (Z u v) * Zv u v) * Yv u v +
      B (X u v) (Y u v) (Z u v) * Yvv u v) +
    ((Cx (X u v) (Y u v) (Z u v) * Xv u v +
      Cy (X u v) (Y u v) (Z u v) * Yv u v +
      Cz (X u v) (Y u v) (Z u v) * Zv u v) * Zv u v +
      C (X u v) (Y u v) (Z u v) * Zvv u v)
  -- The pulled-back fields have the required continuous partial derivatives.
  have hpC : C1On V
      (fun u v => A (X u v) (Y u v) (Z u v) * Xu u v +
        B (X u v) (Y u v) (Z u v) * Yu u v +
        C (X u v) (Y u v) (Z u v) * Zu u v) p₁ p₂ := by
    exact tIII_7_2a U hU A Ax Ay Az B Bx By Bz C Cx Cy Cz hA hB hC
      V hV X Y Z Xu Xv Yu Yv Zu Zv Xu Xuu Xuv Yu Yuu Yuv Zu Zuu Zuv
      hX hY hZ hXu hYu hZu hS
  have hqC : C1On V
      (fun u v => A (X u v) (Y u v) (Z u v) * Xv u v +
        B (X u v) (Y u v) (Z u v) * Yv u v +
        C (X u v) (Y u v) (Z u v) * Zv u v) q₁ q₂ := by
    exact tIII_7_2a U hU A Ax Ay Az B Bx By Bz C Cx Cy Cz hA hB hC
      V hV X Y Z Xu Xv Yu Yv Zu Zv Xv Xvu Xvv Yv Yvu Yvv Zv Zvu Zvv
      hX hY hZ hXv hYv hZv hS
  -- Green's theorem identifies the boundary expression with the integral of q₁ - p₂.
  have hgreen := tIII_5_1c V hV
    (fun u v => A (X u v) (Y u v) (Z u v) * Xu u v +
      B (X u v) (Y u v) (Z u v) * Yu u v +
      C (X u v) (Y u v) (Z u v) * Zu u v) p₁ p₂
    (fun u v => A (X u v) (Y u v) (Z u v) * Xv u v +
      B (X u v) (Y u v) (Z u v) * Yv u v +
      C (X u v) (Y u v) (Z u v) * Zv u v) q₁ q₂ hpC hqC
    a b c d hab hcd hR
  -- The mixed partials agree, so q₁ - p₂ is the pulled-back curl.
  have hpoint : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      (Cy (X u v) (Y u v) (Z u v) - Bz (X u v) (Y u v) (Z u v)) *
          (Yu u v * Zv u v - Zu u v * Yv u v) +
        (Az (X u v) (Y u v) (Z u v) - Cx (X u v) (Y u v) (Z u v)) *
          (Zu u v * Xv u v - Xu u v * Zv u v) +
        (Bx (X u v) (Y u v) (Z u v) - Ay (X u v) (Y u v) (Z u v)) *
          (Xu u v * Yv u v - Yu u v * Xv u v) = q₁ u v - p₂ u v := by
    intro u hu v hv
    have hXuXv := tIII_7_2b V hV X Xu Xv Xuu Xuv Xvu Xvv
      hX hXu hXv u v (hR u hu v hv)
    have hYuYv := tIII_7_2b V hV Y Yu Yv Yuu Yuv Yvu Yvv
      hY hYu hYv u v (hR u hu v hv)
    have hZuZv := tIII_7_2b V hV Z Zu Zv Zuu Zuv Zvu Zvv
      hZ hZu hZv u v (hR u hu v hv)
    have hid := tIII_7_1
      (A (X u v) (Y u v) (Z u v))
      (Ax (X u v) (Y u v) (Z u v))
      (Ay (X u v) (Y u v) (Z u v))
      (Az (X u v) (Y u v) (Z u v))
      (B (X u v) (Y u v) (Z u v))
      (Bx (X u v) (Y u v) (Z u v))
      (By (X u v) (Y u v) (Z u v))
      (Bz (X u v) (Y u v) (Z u v))
      (C (X u v) (Y u v) (Z u v))
      (Cx (X u v) (Y u v) (Z u v))
      (Cy (X u v) (Y u v) (Z u v))
      (Cz (X u v) (Y u v) (Z u v))
      (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v)
      (Xuv u v) (Yuv u v) (Zuv u v)
    dsimp [q₁, p₂]
    rw [← hXuXv, ← hYuYv, ← hZuZv]
    linear_combination hid
  -- Replace the integrand by q₁ - p₂ on the rectangle.
  calc
    integral2 a b c d
        (fun u v =>
          (Cy (X u v) (Y u v) (Z u v) - Bz (X u v) (Y u v) (Z u v)) *
              (Yu u v * Zv u v - Zu u v * Yv u v) +
            (Az (X u v) (Y u v) (Z u v) - Cx (X u v) (Y u v) (Z u v)) *
              (Zu u v * Xv u v - Xu u v * Zv u v) +
            (Bx (X u v) (Y u v) (Z u v) - Ay (X u v) (Y u v) (Z u v)) *
              (Xu u v * Yv u v - Yu u v * Xv u v)) =
      integral2 a b c d (fun u v => q₁ u v - p₂ u v) := by
        exact (tIII_1_0 a b c d
          (fun u v =>
            (Cy (X u v) (Y u v) (Z u v) - Bz (X u v) (Y u v) (Z u v)) *
                (Yu u v * Zv u v - Zu u v * Yv u v) +
              (Az (X u v) (Y u v) (Z u v) - Cx (X u v) (Y u v) (Z u v)) *
                (Zu u v * Xv u v - Xu u v * Zv u v) +
              (Bx (X u v) (Y u v) (Z u v) - Ay (X u v) (Y u v) (Z u v)) *
                (Xu u v * Yv u v - Yu u v * Xv u v))
          (fun u v => q₁ u v - p₂ u v) hpoint).2
    _ = integral a b (fun u => (fun u v =>
          A (X u v) (Y u v) (Z u v) * Xu u v +
          B (X u v) (Y u v) (Z u v) * Yu u v +
          C (X u v) (Y u v) (Z u v) * Zu u v) u c) +
        integral c d (fun v => (fun u v =>
          A (X u v) (Y u v) (Z u v) * Xv u v +
          B (X u v) (Y u v) (Z u v) * Yv u v +
          C (X u v) (Y u v) (Z u v) * Zv u v) b v) -
        integral a b (fun u => (fun u v =>
          A (X u v) (Y u v) (Z u v) * Xu u v +
          B (X u v) (Y u v) (Z u v) * Yu u v +
          C (X u v) (Y u v) (Z u v) * Zu u v) u d) -
        integral c d (fun v => (fun u v =>
          A (X u v) (Y u v) (Z u v) * Xv u v +
          B (X u v) (Y u v) (Z u v) * Yv u v +
          C (X u v) (Y u v) (Z u v) * Zv u v) a v) := hgreen
end P_tIII_7_2
alias tIII_7_2 := P_tIII_7_2.tIII_7_2

/- III.7.3a: A plane function as a function on space -/
namespace P_tIII_7_3a
lemma hasDer_const (I : Set ℝ) (a c : ℝ) :
    HasDer I (fun _ : ℝ => c) a 0 := by
  unfold HasDer FunLim
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x hx hne hdist
  simpa using hε

lemma cts2_const (a b c : ℝ) :
    Cts2 (fun _ _ : ℝ => c) a b := by
  unfold Cts2
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x y hx hy
  simpa using hε

lemma cts3_const (a b d c : ℝ) :
    Cts3 (fun _ _ _ : ℝ => c) a b d := by
  unfold Cts3
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x y z hx hy hz
  simpa using hε

lemma cts3_lift_left (g : ℝ → ℝ → ℝ) (a b c : ℝ)
    (hg : Cts2 g a b) : Cts3 (fun x y _ => g x y) a b c := by
  unfold Cts3
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y z hx hy hz
  exact hclose x y hx hy

theorem tIII_7_3a (U : Set (ℝ × ℝ)) (hU : Open2 U) (P Px Py : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) : Open3 {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U} ∧ C1On3 {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U} (fun x y _ => P x y) (fun x y _ => Px x y) (fun x y _ => Py x y) (fun _ _ _ => 0) ∧ C1On3 {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U} (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) ∧ C1On U (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  constructor
  · intro x y z hp
    have hxy : (x, y) ∈ U := by
      simpa using hp
    obtain ⟨r, hr, hball⟩ := hU x y hxy
    refine ⟨r, hr, ?_⟩
    intro u v w hu hv hw
    exact hball u v hu hv
  constructor
  · intro x y z hp
    have hxy : (x, y) ∈ U := by
      simpa using hp
    obtain ⟨hDx, hDy, hCx, hCy⟩ := hP x y hxy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hDx
    · simpa using hDy
    · simpa using (hasDer_const Set.univ z (P x y))
    · exact cts3_lift_left Px x y z hCx
    · exact cts3_lift_left Py x y z hCy
    · exact cts3_const x y z 0
  constructor
  · intro x y z hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hasDer_const Set.univ x 0)
    · simpa using (hasDer_const Set.univ y 0)
    · simpa using (hasDer_const Set.univ z 0)
    · exact cts3_const x y z 0
    · exact cts3_const x y z 0
    · exact cts3_const x y z 0
  · intro x y hxy
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (hasDer_const Set.univ x 0)
    · simpa using (hasDer_const Set.univ y 0)
    · exact cts2_const x y 0
    · exact cts2_const x y 0
end P_tIII_7_3a
alias tIII_7_3a := P_tIII_7_3a.tIII_7_3a

/- III.7.3: Green's theorem for a parametrised region -/
namespace P_tIII_7_3
-- Step 1: Lift P and Q to the 3D open set U3 = {p | (p.1, p.2.1) ∈ U}, with the third variable ignored.
-- The lemma tIII_7_3a supplies openness of U3 and the C¹ conditions for the lifted fields.
-- Step 2: The zero field on V is C¹, using the last part of tIII_7_3a applied to X.
-- Step 3: Apply tIII_7_2 with third component Z = 0 and third-component partials 0.

theorem tIII_7_3 (U : Set (ℝ × ℝ)) (hU : Open2 U) (P Q Px Py Qx Qy : ℝ → ℝ → ℝ) (hP : C1On U P Px Py) (hQ : C1On U Q Qx Qy) (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Y Xu Xv Yu Yv Xuu Xuv Xvu Xvv Yuu Yuv Yvu Yvv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (hXu : C1On V Xu Xuu Xuv) (hXv : C1On V Xv Xvu Xvv) (hYu : C1On V Yu Yuu Yuv) (hYv : C1On V Yv Yvu Yvv) (a b c d : ℝ) (hab : a < b) (hcd : c < d) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (hS : ∀ u v, (u, v) ∈ V → (X u v, Y u v) ∈ U) (p q : ℝ → ℝ → ℝ) (hp : p = fun u v => P (X u v) (Y u v) * Xu u v + Q (X u v) (Y u v) * Yu u v) (hq : q = fun u v => P (X u v) (Y u v) * Xv u v + Q (X u v) (Y u v) * Yv u v) : integral2 a b c d (fun u v => (Qx (X u v) (Y u v) - Py (X u v) (Y u v)) * (Xu u v * Yv u v - Xv u v * Yu u v)) = integral a b (fun u => p u c) + integral c d (fun v => q b v) - integral a b (fun u => p u d) - integral c d (fun v => q a v) := by
  -- Lift P to the 3D set: its C¹ data and the openness of the lifted set.
  obtain ⟨hU3, hA, hC, _⟩ := tIII_7_3a U hU P Px Py hP
  -- Lift Q to the same 3D set.
  obtain ⟨_, hB, _, _⟩ := tIII_7_3a U hU Q Qx Qy hQ
  -- The zero field on V is C¹ with zero partial derivatives.
  have hz : C1On V (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
    (tIII_7_3a V hV X Xu Xv hX).2.2.2
  -- Apply the 3D Green-type identity (tIII_7_2) with third component zero.
  -- The substitution hypotheses hold because the extra terms are 0 * 0.
  have key := tIII_7_2 {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ U} hU3
    (fun x y _ => P x y) (fun x y _ => Q x y) (fun _ _ _ => 0)
    (fun x y _ => Px x y) (fun x y _ => Py x y) (fun _ _ _ => 0)
    (fun x y _ => Qx x y) (fun x y _ => Qy x y) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    hA hB hC V hV X Y (fun _ _ => 0) Xu Xv Yu Yv (fun _ _ => 0) (fun _ _ => 0)
    Xuu Xuv Xvu Xvv Yuu Yuv Yvu Yvv (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    hX hY hz hXu hXv hYu hYv hz hz a b c d hab hcd hR
    (fun u v h => hS u v h) p q
    (by rw [hp]; funext u v; simp) (by rw [hq]; funext u v; simp)
  -- Rewrite the right-hand side with the identity from tIII_7_2.
  rw [← key]
  -- Reduce to equality of the two integrands on the grid.
  congr 1
  funext u v
  -- Beta-reduce the zero-field terms, then compare the integrands pointwise.
  try dsimp only
  -- The integrand is (Qx - Py) times the Jacobian-type determinant, up to ordering.
  ring
end P_tIII_7_3
alias tIII_7_3 := P_tIII_7_3.tIII_7_3

