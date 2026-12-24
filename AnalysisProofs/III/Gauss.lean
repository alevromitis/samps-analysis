import AnalysisProofs.III.Definitions
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.III.Integrals
import AnalysisProofs.III.Surfaces
import AnalysisProofs.III.Fields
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

/-! # Gauss's theorem -/

open Course
set_option linter.all false

/- III.8.1a: Exchanged coordinates on a box -/
namespace P_tIII_8_1a
theorem tIII_8_1a (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : CtsBox a₁ b₁ a₃ b₃ a₂ b₂ (fun x z y => f x y z) ∧ CtsBox a₂ b₂ a₃ b₃ a₁ b₁ (fun y z x => f x y z) ∧ CtsBox a₂ b₂ a₁ b₁ a₃ b₃ (fun y x z => f x y z) := by
  unfold CtsBox at hf ⊢
  constructor
  · intro x hx z hz y hy ε hε
    -- Use the original continuity bound at the correspondingly ordered point.
    obtain ⟨δ, hδ, hclose⟩ := hf x hx y hy z hz ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv w hw huδ hvδ hwδ
    exact hclose u hu w hw v hv huδ hwδ hvδ
  constructor
  · intro y hy z hz x hx ε hε
    -- Use the original continuity bound after moving the first coordinate last.
    obtain ⟨δ, hδ, hclose⟩ := hf x hx y hy z hz ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv w hw huδ hvδ hwδ
    exact hclose w hw u hu v hv hwδ huδ hvδ
  · intro y hy x hx z hz ε hε
    -- Use the original continuity bound after exchanging the first two coordinates.
    obtain ⟨δ, hδ, hclose⟩ := hf x hx y hy z hz ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv w hw huδ hvδ hwδ
    exact hclose v hv u hu w hw hvδ huδ hwδ
end P_tIII_8_1a
alias tIII_8_1a := P_tIII_8_1a.tIII_8_1a

/- III.8.1b: Sums under an iterated triple integral -/
namespace P_tIII_8_1b
theorem tIII_8_1b (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f g : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) : integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + g x y z))) = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) + integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) := by
  -- For each fixed x and y, the sections f x y and g x y are continuous in z, hence integrable in z.
  have hsecF : ∀ x ∈ Set.Icc a₁ b₁, CtsRect a₂ b₂ a₃ b₃ (f x) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f f hf hf).2.2.1
  have hsecG : ∀ x ∈ Set.Icc a₁ b₁, CtsRect a₂ b₂ a₃ b₃ (g x) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ g g hg hg).2.2.1
  -- z ↦ f x y z is continuous on [a₃, b₃], hence Darboux integrable.
  have hIntF : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, Integrable a₃ b₃ (f x y) := by
    intro x hx y hy
    have hcont : ContOn (Set.Icc a₃ b₃) (f x y) :=
      (tIII_0_3 a₂ b₂ a₃ b₃ (f x) (f x) 0 (hsecF x hx) (hsecF x hx)).1 y hy
    exact t6_1_9 a₃ b₃ h₃ (f x y) hcont
  -- The same for g.
  have hIntG : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, Integrable a₃ b₃ (g x y) := by
    intro x hx y hy
    have hcont : ContOn (Set.Icc a₃ b₃) (g x y) :=
      (tIII_0_3 a₂ b₂ a₃ b₃ (g x) (g x) 0 (hsecG x hx) (hsecG x hx)).1 y hy
    exact t6_1_9 a₃ b₃ h₃ (g x y) hcont
  -- The function (x, y) ↦ ∫ f x y dz is continuous on the first rectangle.
  have hrectF : CtsRect a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (f x y)) :=
    tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ f hf
  -- The same for g.
  have hrectG : CtsRect a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (g x y)) :=
    tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ g hg
  -- For fixed x, y ↦ ∫ f x y dz is continuous on [a₂, b₂].
  have hcontFY : ∀ x ∈ Set.Icc a₁ b₁, ContOn (Set.Icc a₂ b₂) (fun y => integral a₃ b₃ (f x y)) := by
    intro x hx
    exact (tIII_0_3 a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (f x y)) (fun x y => integral a₃ b₃ (f x y)) 0 hrectF hrectF).1 x hx
  -- The same for g.
  have hcontGY : ∀ x ∈ Set.Icc a₁ b₁, ContOn (Set.Icc a₂ b₂) (fun y => integral a₃ b₃ (g x y)) := by
    intro x hx
    exact (tIII_0_3 a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (g x y)) (fun x y => integral a₃ b₃ (g x y)) 0 hrectG hrectG).1 x hx
  -- Hence y ↦ ∫ f x y dz is integrable on [a₂, b₂].
  have hIntFY : ∀ x ∈ Set.Icc a₁ b₁, Integrable a₂ b₂ (fun y => integral a₃ b₃ (f x y)) := by
    intro x hx
    exact t6_1_9 a₂ b₂ h₂ (fun y => integral a₃ b₃ (f x y)) (hcontFY x hx)
  -- The same for g.
  have hIntGY : ∀ x ∈ Set.Icc a₁ b₁, Integrable a₂ b₂ (fun y => integral a₃ b₃ (g x y)) := by
    intro x hx
    exact t6_1_9 a₂ b₂ h₂ (fun y => integral a₃ b₃ (g x y)) (hcontGY x hx)
  -- Pointwise in x: the iterated integral splits as a sum (linearity in z, then in y).
  have hpt : ∀ x ∈ Set.Icc a₁ b₁,
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + g x y z))
        = integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)) + integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)) := by
    intro x hx
    -- For each y, the inner integral of the sum is the sum of the inner integrals.
    have hmid : ∀ y ∈ Set.Icc a₂ b₂,
        integral a₃ b₃ (fun z => f x y z + g x y z) = integral a₃ b₃ (f x y) + integral a₃ b₃ (g x y) := by
      intro y hy
      exact (t6_4_1a a₃ b₃ h₃ (f x y) (g x y) (hIntF x hx y hy) (hIntG x hx y hy)).2
    -- Replace the integrand in y using the pointwise equality on [a₂, b₂].
    have hA := (tIII_1_0a a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + g x y z))
      (fun y => integral a₃ b₃ (f x y) + integral a₃ b₃ (g x y)) hmid).2
    -- Integrate the sum in y.
    have hB := (t6_4_1a a₂ b₂ h₂ (fun y => integral a₃ b₃ (f x y)) (fun y => integral a₃ b₃ (g x y))
      (hIntFY x hx) (hIntGY x hx)).2
    exact hA.trans hB
  -- The outer integrands are continuous in x on [a₁, b₁].
  have hcontOuterF : ContOn (Set.Icc a₁ b₁) (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => integral a₃ b₃ (f x y)) hrectF
  -- The same for g.
  have hcontOuterG : ContOn (Set.Icc a₁ b₁) (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => integral a₃ b₃ (g x y)) hrectG
  -- Hence the outer integrands are integrable on [a₁, b₁].
  have hIntOuterF : Integrable a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    t6_1_9 a₁ b₁ h₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) hcontOuterF
  -- The same for g.
  have hIntOuterG : Integrable a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) :=
    t6_1_9 a₁ b₁ h₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) hcontOuterG
  -- Replace the outer integrand using the pointwise identity on [a₁, b₁].
  have houter := (tIII_1_0a a₁ b₁
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + g x y z)))
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)) + integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)))
    hpt).2
  -- Integrate the sum in the outer variable x; this gives the claimed identity.
  exact houter.trans (t6_4_1a a₁ b₁ h₁
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)))
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)))
    hIntOuterF hIntOuterG).2
end P_tIII_8_1b
alias tIII_8_1b := P_tIII_8_1b.tIII_8_1b

/- III.8.1c: Gauss's theorem on a box, third component -/
namespace P_tIII_8_1c
theorem ctsBox_contOn_aux (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ F) (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁)
    (y : ℝ) (hy : y ∈ Set.Icc a₂ b₂) :
    ContOn (Set.Icc a₃ b₃) (fun z => F x y z) := by
  intro z hz ε hε
  obtain ⟨δ, hδ, hbnd⟩ := hF x hx y hy z hz ε hε
  refine ⟨δ, hδ, ?_⟩
  intro w hw hdist
  exact hbnd x hx y hy w hw (by simpa using hδ) (by simpa using hδ) hdist

theorem tIII_8_1c (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ < b₃) (C Cz : ℝ → ℝ → ℝ → ℝ) (hC : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ C) (hCz : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Cz) (hd : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, HasDer (Set.Icc a₃ b₃) (fun s => C x y s) z (Cz x y z)) : integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (Cz x y))) = integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃) - integral2 a₁ b₁ a₂ b₂ (fun x y => C x y a₃) := by
  -- The third interval is ordered.
  have hle3 : a₃ ≤ b₃ := le_of_lt h₃
  -- For each (x, y), the integrand in z is integrable and the fundamental theorem gives the inner integral as an endpoint difference.
  have hinner : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      integral a₃ b₃ (Cz x y) = C x y b₃ - C x y a₃ := by
    intro x hx y hy
    -- Cz is continuous in z, hence integrable on [a₃, b₃].
    have hint : Integrable a₃ b₃ (Cz x y) :=
      t6_1_9 a₃ b₃ hle3 (Cz x y) (ctsBox_contOn_aux a₁ b₁ a₂ b₂ a₃ b₃ Cz hCz x hx y hy)
    -- C is an antiderivative in z of Cz, so the integral is C at b₃ minus C at a₃.
    exact t6_5_1 a₃ b₃ h₃ (Cz x y) (fun s => C x y s) hint
      (ctsBox_contOn_aux a₁ b₁ a₂ b₂ a₃ b₃ C hC x hx y hy)
      (fun z hz => hd x hx y hy z (Set.Ioo_subset_Icc_self hz))
  -- The inner integrals form a continuous function on the rectangle.
  have hG : CtsRect a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (Cz x y)) :=
    tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ hle3 Cz hCz
  -- The iterated integral equals the double integral of the inner integrals.
  have hL : integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (Cz x y)))
      = integral2 a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (Cz x y)) :=
    ((tIII_1_6 a₁ b₁ a₂ b₂ h₁ h₂ (fun x y => integral a₃ b₃ (Cz x y)) hG).2).symm
  -- Replace the inner integrals by the endpoint differences.
  have hpt : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      integral a₃ b₃ (Cz x y) = C x y b₃ + (-1) * C x y a₃ := by
    intro x hx y hy
    rw [hinner x hx y hy]
    ring
  have hsame : integral2 a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (Cz x y))
      = integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃ + (-1) * C x y a₃) :=
    (tIII_1_0 a₁ b₁ a₂ b₂ (fun x y => integral a₃ b₃ (Cz x y))
      (fun x y => C x y b₃ + (-1) * C x y a₃) hpt).2
  -- The sections of C at b₃ and a₃ are continuous on the rectangle.
  have hCb : CtsRect a₁ b₁ a₂ b₂ (fun x y => C x y b₃) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ C Cz hC hCz).2.2.2.2 b₃ ⟨hle3, le_rfl⟩
  have hCa : CtsRect a₁ b₁ a₂ b₂ (fun x y => C x y a₃) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ C Cz hC hCz).2.2.2.2 a₃ ⟨le_rfl, hle3⟩
  -- Integrating the difference of the two sections splits into the two double integrals.
  have hsplit : integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃ + (-1) * C x y a₃)
      = integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃) + (-1) * integral2 a₁ b₁ a₂ b₂ (fun x y => C x y a₃) :=
    (tIII_1_9 a₁ b₁ a₂ b₂ (-1) h₁ h₂ (fun x y => C x y b₃) (fun x y => C x y a₃) hCb hCa).1
  -- Combine the reductions: the iterated integral equals the difference of the two double integrals.
  rw [hL, hsame, hsplit]
  ring
end P_tIII_8_1c
alias tIII_8_1c := P_tIII_8_1c.tIII_8_1c

/- III.8.1: Gauss's theorem on a box -/
namespace P_tIII_8_1
theorem tIII_8_1 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (A B C Ax By Cz : ℝ → ℝ → ℝ → ℝ) (hA : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ A) (hB : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ B) (hC : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ C) (hAx : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Ax) (hBy : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ By) (hCz : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Cz) (hd : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, HasDer (Set.Icc a₁ b₁) (fun s => A s y z) x (Ax x y z) ∧ HasDer (Set.Icc a₂ b₂) (fun s => B x s z) y (By x y z) ∧ HasDer (Set.Icc a₃ b₃) (fun s => C x y s) z (Cz x y z)) : integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => Ax x y z + By x y z + Cz x y z))) = (integral2 a₂ b₂ a₃ b₃ (A b₁) - integral2 a₂ b₂ a₃ b₃ (A a₁)) + (integral2 a₁ b₁ a₃ b₃ (fun x z => B x b₂ z) - integral2 a₁ b₁ a₃ b₃ (fun x z => B x a₂ z)) + (integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃) - integral2 a₁ b₁ a₂ b₂ (fun x y => C x y a₃)) := by
  let J : (ℝ → ℝ → ℝ → ℝ) → ℝ :=
    fun f => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z)))
  let RA : ℝ := integral2 a₂ b₂ a₃ b₃ (A b₁) - integral2 a₂ b₂ a₃ b₃ (A a₁)
  let RB : ℝ := integral2 a₁ b₁ a₃ b₃ (fun x z => B x b₂ z) -
    integral2 a₁ b₁ a₃ b₃ (fun x z => B x a₂ z)
  let RC : ℝ := integral2 a₁ b₁ a₂ b₂ (fun x y => C x y b₃) -
    integral2 a₁ b₁ a₂ b₂ (fun x y => C x y a₃)

  -- The intervals have nonnegative lengths.
  have h₁le : a₁ ≤ b₁ := le_of_lt h₁
  have h₂le : a₂ ≤ b₂ := le_of_lt h₂
  have h₃le : a₃ ≤ b₃ := le_of_lt h₃

  -- The sum of the first two fields is continuous on the box.
  have hsum : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => Ax x y z + By x y z) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ Ax By hAx hBy).1

  -- Splitting off the derivative in the third coordinate gives its boundary term.
  have hCfull : J Cz = RC := by
    have h := tIII_8_1c a₁ b₁ a₂ b₂ a₃ b₃ h₁le h₂le h₃
      C Cz hC hCz (by
        intro x hx y hy z hz
        exact (hd x hx y hy z hz).2.2)
    simpa [J, RC] using h

  -- For each fixed first coordinate, exchanging the second and third integrals is valid.
  have hswap : ∀ x ∈ Set.Icc a₁ b₁,
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => By x y z)) =
        integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => By x y z)) := by
    intro x hx
    have hrect : CtsRect a₂ b₂ a₃ b₃ (By x) :=
      (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ By By hBy hBy).2.2.1 x hx
    exact tIII_1_7 a₂ b₂ a₃ b₃ h₂le h₃le (By x) hrect

  -- The pointwise exchange gives the corresponding equality after integrating in the first coordinate.
  have houter : J By =
      integral a₁ b₁ (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => By x y z))) := by
    have h := tIII_1_0a a₁ b₁
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => By x y z)))
      (fun x => integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => By x y z)))
      (by
        intro x hx
        exact hswap x hx)
    simpa [J] using h.2

  -- Permuting the box gives continuity of the field and derivative in the exchanged order.
  have hBperm := tIII_8_1a a₁ b₁ a₂ b₂ a₃ b₃ B hB
  have hByperm := tIII_8_1a a₁ b₁ a₂ b₂ a₃ b₃ By hBy

  -- Applying the third-coordinate theorem in the permuted order gives the boundary term for By.
  have hByGauss :
      integral a₁ b₁ (fun x => integral a₃ b₃ (fun z =>
        integral a₂ b₂ (fun y => By x y z))) = RB := by
    have h := tIII_8_1c a₁ b₁ a₃ b₃ a₂ b₂ h₁le h₃le h₂
      (fun x z y => B x y z) (fun x z y => By x y z)
      hBperm.1 hByperm.1 (by
        intro x hx z hz y hy
        exact (hd x hx y hy z hz).2.1)
    simpa [RB] using h

  -- Combining the exchange and the boundary calculation proves the By contribution.
  have hByfull : J By = RB := houter.trans hByGauss

  -- Reordering the box also supplies the continuity needed for the Ax contribution.
  have hAperm := tIII_8_1a a₁ b₁ a₂ b₂ a₃ b₃ A hA
  have hAxperm := tIII_8_1a a₁ b₁ a₂ b₂ a₃ b₃ Ax hAx

  -- The three-integral exchange puts the first-coordinate derivative last.
  have hAxOrder :
      J Ax = integral a₂ b₂ (fun y => integral a₃ b₃ (fun z =>
        integral a₁ b₁ (fun x => Ax x y z))) := by
    have h := tIII_2_5 a₂ b₂ a₃ b₃ a₁ b₁ h₂le h₃le h₁le
      (fun y z x => Ax x y z) hAxperm.2.1 hAxperm.2.2
    exact h

  -- Applying the third-coordinate theorem with the first coordinate last gives the Ax boundary term.
  have hAxGauss :
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun z =>
        integral a₁ b₁ (fun x => Ax x y z))) = RA := by
    have h := tIII_8_1c a₂ b₂ a₃ b₃ a₁ b₁ h₂le h₃le h₁
      (fun y z x => A x y z) (fun y z x => Ax x y z)
      hAperm.2.1 hAxperm.2.1 (by
        intro y hy z hz x hx
        exact (hd x hx y hy z hz).1)
    simpa [RA] using h

  -- Thus the first-coordinate derivative contributes its two boundary faces.
  have hAxfull : J Ax = RA := hAxOrder.trans hAxGauss

  -- Splitting the original sum twice reduces it to the three boundary contributions.
  have hsplit1 := tIII_8_1b a₁ b₁ a₂ b₂ a₃ b₃ h₁le h₂le h₃le
    (fun x y z => Ax x y z + By x y z) (fun x y z => Cz x y z) hsum hCz
  have hsplit2 := tIII_8_1b a₁ b₁ a₂ b₂ a₃ b₃ h₁le h₂le h₃le
    Ax By hAx hBy

  change J (fun x y z => Ax x y z + By x y z + Cz x y z) = RA + RB + RC
  calc
    J (fun x y z => Ax x y z + By x y z + Cz x y z) =
        J (fun x y z => Ax x y z + By x y z) + J (fun x y z => Cz x y z) := by
          simpa [J] using hsplit1
    _ = (J Ax + J By) + J Cz := by
          simpa [J] using congrArg (fun t : ℝ => t + J Cz) hsplit2
    _ = RA + RB + RC := by rw [hAxfull, hByfull, hCfull]
end P_tIII_8_1
alias tIII_8_1 := P_tIII_8_1.tIII_8_1

/- III.8.2: Gauss's theorem for a region between two graphs, third component -/
namespace P_tIII_8_2
theorem tIII_8_2 (a₃ b₃ : ℝ) (D : Set (ℝ × ℝ)) (φ ψ : ℝ → ℝ → ℝ) (C Cz : ℝ → ℝ → ℝ → ℝ) (h : ∀ x y, (x, y) ∈ D → a₃ ≤ φ x y ∧ φ x y < ψ x y ∧ ψ x y ≤ b₃) (hc : ∀ x y, (x, y) ∈ D → ContOn (Set.Icc a₃ b₃) (Cz x y)) (hd : ∀ x y, (x, y) ∈ D → ∀ z ∈ Set.Icc a₃ b₃, HasDer (Set.Icc a₃ b₃) (C x y) z (Cz x y z)) : ∀ x y, (x, y) ∈ D → integral (φ x y) (ψ x y) (Cz x y) = C x y (ψ x y) - C x y (φ x y) := by
  intro x y hxy
  -- The two graph values are ordered and lie in the given larger interval.
  rcases h x y hxy with ⟨haφ, hφψ, hψb⟩
  -- The interval between the graphs is contained in the larger interval.
  have hsub : Set.Icc (φ x y) (ψ x y) ⊆ Set.Icc a₃ b₃ := by
    intro z hz
    exact ⟨le_trans haφ hz.1, le_trans hz.2 hψb⟩
  -- The derivative function is continuous on the interval between the graphs.
  have hcont : ContOn (Set.Icc (φ x y) (ψ x y)) (Cz x y) := by
    intro z hz
    have hcontBig : ContAt (Set.Icc a₃ b₃) (Cz x y) z :=
      hc x y hxy z (hsub hz)
    exact (t4_1_0m (Set.Icc a₃ b₃) (Set.Icc (φ x y) (ψ x y)) hsub
      (Cz x y) z 0).1 hcontBig
  -- The primitive has the stated derivative at each point of the interval between the graphs.
  have hder : ∀ z ∈ Set.Icc (φ x y) (ψ x y),
      HasDer (Set.Icc (φ x y) (ψ x y)) (C x y) z (Cz x y z) := by
    intro z hz
    have hderBig : HasDer (Set.Icc a₃ b₃) (C x y) z (Cz x y z) :=
      hd x y hxy z (hsub hz)
    exact (t4_1_0m (Set.Icc a₃ b₃) (Set.Icc (φ x y) (ψ x y)) hsub
      (C x y) z (Cz x y z)).2 hderBig
  -- The derivative holds in particular at the interior points of the interval.
  have hderIoo : ∀ z ∈ Set.Ioo (φ x y) (ψ x y),
      HasDer (Set.Icc (φ x y) (ψ x y)) (C x y) z (Cz x y z) := by
    intro z hz
    exact hder z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  -- The primitive is continuous on the interval between the graphs.
  have hF : ContOn (Set.Icc (φ x y) (ψ x y)) (C x y) := by
    intro z hz
    exact t4_1_2 (Set.Icc (φ x y) (ψ x y)) (C x y) z (Cz x y z) (hder z hz)
  -- The derivative function is integrable on the interval between the graphs.
  have hf : Integrable (φ x y) (ψ x y) (Cz x y) :=
    t6_1_9 (φ x y) (ψ x y) (le_of_lt hφψ) (Cz x y) hcont
  -- The fundamental theorem gives the integral as the difference of primitive values.
  exact t6_5_1 (φ x y) (ψ x y) hφψ (Cz x y) (C x y) hf hF hderIoo
end P_tIII_8_2
alias tIII_8_2 := P_tIII_8_2.tIII_8_2

/- III.8.3a: The integrand of Gauss's theorem in parameters -/
namespace P_tIII_8_3a
theorem tIII_8_3a (A B C Ax Ay Az Bx By Bz Cx Cy Cz Xu Xv Xw Yu Yv Yw Zu Zv Zw Xuv Xuw Xvw Yuv Yuw Yvw Zuv Zuw Zvw : ℝ) : (det3 (Ax * Xu + Ay * Yu + Az * Zu) (Bx * Xu + By * Yu + Bz * Zu) (Cx * Xu + Cy * Yu + Cz * Zu) Xv Yv Zv Xw Yw Zw + det3 A B C Xuv Yuv Zuv Xw Yw Zw + det3 A B C Xv Yv Zv Xuw Yuw Zuw) + (det3 (Ax * Xv + Ay * Yv + Az * Zv) (Bx * Xv + By * Yv + Bz * Zv) (Cx * Xv + Cy * Yv + Cz * Zv) Xw Yw Zw Xu Yu Zu + det3 A B C Xvw Yvw Zvw Xu Yu Zu + det3 A B C Xw Yw Zw Xuv Yuv Zuv) + (det3 (Ax * Xw + Ay * Yw + Az * Zw) (Bx * Xw + By * Yw + Bz * Zw) (Cx * Xw + Cy * Yw + Cz * Zw) Xu Yu Zu Xv Yv Zv + det3 A B C Xuw Yuw Zuw Xv Yv Zv + det3 A B C Xu Yu Zu Xvw Yvw Zvw) = (Ax + By + Cz) * det3 Xu Yu Zu Xv Yv Zv Xw Yw Zw := by
  unfold det3
  ring
end P_tIII_8_3a
alias tIII_8_3a := P_tIII_8_3a.tIII_8_3a

/- III.8.3b: Derivative of one face term -/
namespace P_tIII_8_3b
theorem det3_hasDerivWithinAt
    (I : Set ℝ) (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ℝ → ℝ)
    (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ t : ℝ)
    (h₁ : HasDerivWithinAt f₁ d₁ I t)
    (h₂ : HasDerivWithinAt f₂ d₂ I t)
    (h₃ : HasDerivWithinAt f₃ d₃ I t)
    (h₄ : HasDerivWithinAt f₄ d₄ I t)
    (h₅ : HasDerivWithinAt f₅ d₅ I t)
    (h₆ : HasDerivWithinAt f₆ d₆ I t)
    (h₇ : HasDerivWithinAt f₇ d₇ I t)
    (h₈ : HasDerivWithinAt f₈ d₈ I t)
    (h₉ : HasDerivWithinAt f₉ d₉ I t) :
    HasDerivWithinAt (fun s => det3 (f₁ s) (f₂ s) (f₃ s) (f₄ s) (f₅ s)
      (f₆ s) (f₇ s) (f₈ s) (f₉ s))
      (det3 d₁ d₂ d₃ (f₄ t) (f₅ t) (f₆ t) (f₇ t) (f₈ t) (f₉ t) +
        det3 (f₁ t) (f₂ t) (f₃ t) d₄ d₅ d₆ (f₇ t) (f₈ t) (f₉ t) +
        det3 (f₁ t) (f₂ t) (f₃ t) (f₄ t) (f₅ t) (f₆ t) d₇ d₈ d₉) I t := by
  -- Differentiate the first product in the determinant expansion.
  have hleft := h₁.mul ((h₅.mul h₉).sub (h₆.mul h₈))
  -- Differentiate the second product in the determinant expansion.
  have hmid := h₂.mul ((h₆.mul h₇).sub (h₄.mul h₉))
  -- Differentiate the third product in the determinant expansion.
  have hright := h₃.mul ((h₄.mul h₈).sub (h₅.mul h₇))
  -- Add the three differentiated products.
  have hsum := (hleft.add hmid).add hright
  -- Expand the determinant and rearrange the resulting algebra.
  unfold det3
  convert hsum using 1 <;> simp [det3] <;> ring

theorem tIII_8_3b (U W : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hW : Open3 W) (I : Set ℝ) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (t : ℝ) (ht : t ∈ I) (x y z p₁ p₂ p₃ q₁ q₂ q₃ : ℝ → ℝ) (x' y' z' p₁' p₂' p₃' q₁' q₂' q₃' : ℝ) (hz : (x t, y t, z t) ∈ U) (hx : HasDer I x t x') (hy : HasDer I y t y') (hz' : HasDer I z t z') (hp₁ : HasDer I p₁ t p₁') (hp₂ : HasDer I p₂ t p₂') (hp₃ : HasDer I p₃ t p₃') (hq₁ : HasDer I q₁ t q₁') (hq₂ : HasDer I q₂ t q₂') (hq₃ : HasDer I q₃ t q₃') : HasDer I (fun s => det3 (A (x s) (y s) (z s)) (B (x s) (y s) (z s)) (C (x s) (y s) (z s)) (p₁ s) (p₂ s) (p₃ s) (q₁ s) (q₂ s) (q₃ s)) t (det3 (Ax (x t) (y t) (z t) * x' + Ay (x t) (y t) (z t) * y' + Az (x t) (y t) (z t) * z') (Bx (x t) (y t) (z t) * x' + By (x t) (y t) (z t) * y' + Bz (x t) (y t) (z t) * z') (Cx (x t) (y t) (z t) * x' + Cy (x t) (y t) (z t) * y' + Cz (x t) (y t) (z t) * z') (p₁ t) (p₂ t) (p₃ t) (q₁ t) (q₂ t) (q₃ t) + det3 (A (x t) (y t) (z t)) (B (x t) (y t) (z t)) (C (x t) (y t) (z t)) p₁' p₂' p₃' (q₁ t) (q₂ t) (q₃ t) + det3 (A (x t) (y t) (z t)) (B (x t) (y t) (z t)) (C (x t) (y t) (z t)) (p₁ t) (p₂ t) (p₃ t) q₁' q₂' q₃') := by
  -- Differentiate each coefficient along the given curve.
  have hAc : HasDer I (fun s => A (x s) (y s) (z s))
      t (Ax (x t) (y t) (z t) * x' + Ay (x t) (y t) (z t) * y' +
        Az (x t) (y t) (z t) * z') :=
    tIII_7_0 U hU I A Ax Ay Az hA x y z t x' y' z' ht hz hx hy hz'
  -- Differentiate the second coefficient along the curve.
  have hBc : HasDer I (fun s => B (x s) (y s) (z s))
      t (Bx (x t) (y t) (z t) * x' + By (x t) (y t) (z t) * y' +
        Bz (x t) (y t) (z t) * z') :=
    tIII_7_0 U hU I B Bx By Bz hB x y z t x' y' z' ht hz hx hy hz'
  -- Differentiate the third coefficient along the curve.
  have hCc : HasDer I (fun s => C (x s) (y s) (z s))
      t (Cx (x t) (y t) (z t) * x' + Cy (x t) (y t) (z t) * y' +
        Cz (x t) (y t) (z t) * z') :=
    tIII_7_0 U hU I C Cx Cy Cz hC x y z t x' y' z' ht hz hx hy hz'
  -- Express the first three derivatives as within-derivatives.
  have hA' : HasDerivWithinAt (fun s => A (x s) (y s) (z s))
      (Ax (x t) (y t) (z t) * x' + Ay (x t) (y t) (z t) * y' +
        Az (x t) (y t) (z t) * z') I t :=
    (t4_1_0w I (fun s => A (x s) (y s) (z s)) t _).mp hAc
  -- Convert the second coefficient derivative.
  have hB' : HasDerivWithinAt (fun s => B (x s) (y s) (z s))
      (Bx (x t) (y t) (z t) * x' + By (x t) (y t) (z t) * y' +
        Bz (x t) (y t) (z t) * z') I t :=
    (t4_1_0w I (fun s => B (x s) (y s) (z s)) t _).mp hBc
  -- Convert the third coefficient derivative.
  have hC' : HasDerivWithinAt (fun s => C (x s) (y s) (z s))
      (Cx (x t) (y t) (z t) * x' + Cy (x t) (y t) (z t) * y' +
        Cz (x t) (y t) (z t) * z') I t :=
    (t4_1_0w I (fun s => C (x s) (y s) (z s)) t _).mp hCc
  -- Convert the derivatives of the remaining six coordinate functions.
  have hp₁' : HasDerivWithinAt p₁ p₁' I t := (t4_1_0w I p₁ t p₁').mp hp₁
  have hp₂' : HasDerivWithinAt p₂ p₂' I t := (t4_1_0w I p₂ t p₂').mp hp₂
  have hp₃' : HasDerivWithinAt p₃ p₃' I t := (t4_1_0w I p₃ t p₃').mp hp₃
  have hq₁' : HasDerivWithinAt q₁ q₁' I t := (t4_1_0w I q₁ t q₁').mp hq₁
  have hq₂' : HasDerivWithinAt q₂ q₂' I t := (t4_1_0w I q₂ t q₂').mp hq₂
  have hq₃' : HasDerivWithinAt q₃ q₃' I t := (t4_1_0w I q₃ t q₃').mp hq₃
  -- Apply the determinant product rule to all nine entries.
  have hdet := det3_hasDerivWithinAt I
    (fun s => A (x s) (y s) (z s))
    (fun s => B (x s) (y s) (z s))
    (fun s => C (x s) (y s) (z s))
    p₁ p₂ p₃ q₁ q₂ q₃
    (Ax (x t) (y t) (z t) * x' + Ay (x t) (y t) (z t) * y' +
      Az (x t) (y t) (z t) * z')
    (Bx (x t) (y t) (z t) * x' + By (x t) (y t) (z t) * y' +
      Bz (x t) (y t) (z t) * z')
    (Cx (x t) (y t) (z t) * x' + Cy (x t) (y t) (z t) * y' +
      Cz (x t) (y t) (z t) * z')
    p₁' p₂' p₃' q₁' q₂' q₃' t hA' hB' hC' hp₁' hp₂' hp₃' hq₁' hq₂' hq₃'
  -- Return to the definition of derivative used in the theorem.
  exact (t4_1_0w I
    (fun s => det3 (A (x s) (y s) (z s)) (B (x s) (y s) (z s))
      (C (x s) (y s) (z s)) (p₁ s) (p₂ s) (p₃ s) (q₁ s) (q₂ s) (q₃ s))
    t _).mpr hdet
end P_tIII_8_3b
alias tIII_8_3b := P_tIII_8_3b.tIII_8_3b

/- III.8.3k: Product of functions with continuous partial derivatives in space -/
namespace P_tIII_8_3k
theorem tIII_8_3k (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 W f f₁ f₂ f₃) (hg : C1On3 W g g₁ g₂ g₃) : C1On3 W (fun x y z => f x y z * g x y z) (fun x y z => f₁ x y z * g x y z + f x y z * g₁ x y z) (fun x y z => f₂ x y z * g x y z + f x y z * g₂ x y z) (fun x y z => f₃ x y z * g x y z + f x y z * g₃ x y z) := by
  intro x y z h
  rcases hf x y z h with ⟨hfx, hfy, hfz, hcf₁, hcf₂, hcf₃⟩
  rcases hg x y z h with ⟨hg₁, hg₂, hg₃, hcg₁, hcg₂, hcg₃⟩

  -- The first partial derivative of the product follows from the product rule.
  have hd₁ : HasDer Set.univ (fun s => f s y z * g s y z) x
      (f₁ x y z * g x y z + f x y z * g₁ x y z) := by
    have hfd : HasDerivAt (fun s => f s y z) (f₁ x y z) x :=
      (t4_1_0 (fun s => f s y z) x (f₁ x y z)).1 hfx
    have hgd : HasDerivAt (fun s => g s y z) (g₁ x y z) x :=
      (t4_1_0 (fun s => g s y z) x (g₁ x y z)).1 hg₁
    apply (t4_1_0 (fun s => f s y z * g s y z) x
      (f₁ x y z * g x y z + f x y z * g₁ x y z)).2
    exact HasDerivAt.congr_deriv (hfd.mul hgd) (by ring)

  -- The second partial derivative of the product follows from the product rule.
  have hd₂ : HasDer Set.univ (fun t => f x t z * g x t z) y
      (f₂ x y z * g x y z + f x y z * g₂ x y z) := by
    have hfd : HasDerivAt (fun t => f x t z) (f₂ x y z) y :=
      (t4_1_0 (fun t => f x t z) y (f₂ x y z)).1 hfy
    have hgd : HasDerivAt (fun t => g x t z) (g₂ x y z) y :=
      (t4_1_0 (fun t => g x t z) y (g₂ x y z)).1 hg₂
    apply (t4_1_0 (fun t => f x t z * g x t z) y
      (f₂ x y z * g x y z + f x y z * g₂ x y z)).2
    exact HasDerivAt.congr_deriv (hfd.mul hgd) (by ring)

  -- The third partial derivative of the product follows from the product rule.
  have hd₃ : HasDer Set.univ (fun r => f x y r * g x y r) z
      (f₃ x y z * g x y z + f x y z * g₃ x y z) := by
    have hfd : HasDerivAt (fun r => f x y r) (f₃ x y z) z :=
      (t4_1_0 (fun r => f x y r) z (f₃ x y z)).1 hfz
    have hgd : HasDerivAt (fun r => g x y r) (g₃ x y z) z :=
      (t4_1_0 (fun r => g x y r) z (g₃ x y z)).1 hg₃
    apply (t4_1_0 (fun r => f x y r * g x y r) z
      (f₃ x y z * g x y z + f x y z * g₃ x y z)).2
    exact HasDerivAt.congr_deriv (hfd.mul hgd) (by ring)

  -- Passing from Cts3 to ContinuousAt on the triple for f and g.
  have hcf' : ContinuousAt (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f x y z).1 (tIII_0_5a W hW f f₁ f₂ f₃ hf x y z h)
  have hcg' : ContinuousAt (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g x y z).1 (tIII_0_5a W hW g g₁ g₂ g₃ hg x y z h)

  -- Passing from Cts3 to ContinuousAt for the partial derivatives.
  have hcf₁' : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₁ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₁ x y z).1 hcf₁
  have hcf₂' : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₂ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₂ x y z).1 hcf₂
  have hcf₃' : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₃ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₃ x y z).1 hcf₃
  have hcg₁' : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₁ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₁ x y z).1 hcg₁
  have hcg₂' : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₂ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₂ x y z).1 hcg₂
  have hcg₃' : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₃ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₃ x y z).1 hcg₃

  -- The first new partial derivative is continuous at the point.
  have hc₁ : Cts3 (fun a b c => f₁ a b c * g a b c + f a b c * g₁ a b c) x y z := by
    apply ((tIII_0_0c).2
      (fun a b c => f₁ a b c * g a b c + f a b c * g₁ a b c) x y z).2
    exact (hcf₁'.mul hcg').add (hcf'.mul hcg₁')

  -- The second new partial derivative is continuous at the point.
  have hc₂ : Cts3 (fun a b c => f₂ a b c * g a b c + f a b c * g₂ a b c) x y z := by
    apply ((tIII_0_0c).2
      (fun a b c => f₂ a b c * g a b c + f a b c * g₂ a b c) x y z).2
    exact (hcf₂'.mul hcg').add (hcf'.mul hcg₂')

  -- The third new partial derivative is continuous at the point.
  have hc₃ : Cts3 (fun a b c => f₃ a b c * g a b c + f a b c * g₃ a b c) x y z := by
    apply ((tIII_0_0c).2
      (fun a b c => f₃ a b c * g a b c + f a b c * g₃ a b c) x y z).2
    exact (hcf₃'.mul hcg').add (hcf'.mul hcg₃')

  -- Collect the three product-rule derivatives and their continuity.
  exact ⟨hd₁, hd₂, hd₃, hc₁, hc₂, hc₃⟩
end P_tIII_8_3k
alias tIII_8_3k := P_tIII_8_3k.tIII_8_3k

/- III.8.3l: Difference of functions with continuous partial derivatives in space -/
namespace P_tIII_8_3l
theorem tIII_8_3l (W : Set (ℝ × ℝ × ℝ)) (f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 W f f₁ f₂ f₃) (hg : C1On3 W g g₁ g₂ g₃) : C1On3 W (fun x y z => f x y z - g x y z) (fun x y z => f₁ x y z - g₁ x y z) (fun x y z => f₂ x y z - g₂ x y z) (fun x y z => f₃ x y z - g₃ x y z) := by
  intro x y z hw
  rcases hf x y z hw with ⟨hfx, hfy, hfz, hcfx, hcfy, hcfz⟩
  rcases hg x y z hw with ⟨hgx, hgy, hgz, hcgx, hcgy, hcgz⟩
  -- Convert the first partial derivatives to derivative-at statements.
  have hdfx : HasDerivAt (fun s => f s y z) (f₁ x y z) x :=
    (t4_1_0 (fun s => f s y z) x (f₁ x y z)).mp hfx
  -- Convert the first partial derivative of g.
  have hdgx : HasDerivAt (fun s => g s y z) (g₁ x y z) x :=
    (t4_1_0 (fun s => g s y z) x (g₁ x y z)).mp hgx
  -- Convert the second partial derivatives to derivative-at statements.
  have hdfy : HasDerivAt (fun t => f x t z) (f₂ x y z) y :=
    (t4_1_0 (fun t => f x t z) y (f₂ x y z)).mp hfy
  -- Convert the second partial derivative of g.
  have hdgy : HasDerivAt (fun t => g x t z) (g₂ x y z) y :=
    (t4_1_0 (fun t => g x t z) y (g₂ x y z)).mp hgy
  -- Convert the third partial derivatives to derivative-at statements.
  have hdfz : HasDerivAt (fun r => f x y r) (f₃ x y z) z :=
    (t4_1_0 (fun r => f x y r) z (f₃ x y z)).mp hfz
  -- Convert the third partial derivative of g.
  have hdgz : HasDerivAt (fun r => g x y r) (g₃ x y z) z :=
    (t4_1_0 (fun r => g x y r) z (g₃ x y z)).mp hgz
  -- Express continuity of the first partial derivatives as continuity at a point.
  have hcf : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₁ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₁ x y z).mp hcfx
  -- Do the same for the first partial derivatives of g.
  have hcg : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₁ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₁ x y z).mp hcgx
  -- Express continuity of the second partial derivatives as continuity at a point.
  have hcf₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₂ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₂ x y z).mp hcfy
  -- Do the same for the second partial derivatives of g.
  have hcg₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₂ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₂ x y z).mp hcgy
  -- Express continuity of the third partial derivatives as continuity at a point.
  have hcf₃ : ContinuousAt (fun p : ℝ × ℝ × ℝ => f₃ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 f₃ x y z).mp hcfz
  -- Do the same for the third partial derivatives of g.
  have hcg₃ : ContinuousAt (fun p : ℝ × ℝ × ℝ => g₃ p.1 p.2.1 p.2.2) (x, y, z) :=
    ((tIII_0_0c).2 g₃ x y z).mp hcgz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (t4_1_0 (fun s => f s y z - g s y z) x (f₁ x y z - g₁ x y z)).mpr
    exact HasDerivAt.sub hdfx hdgx
  · apply (t4_1_0 (fun t => f x t z - g x t z) y (f₂ x y z - g₂ x y z)).mpr
    exact HasDerivAt.sub hdfy hdgy
  · apply (t4_1_0 (fun r => f x y r - g x y r) z (f₃ x y z - g₃ x y z)).mpr
    exact HasDerivAt.sub hdfz hdgz
  · apply (tIII_0_0c).2 (fun a b c => f₁ a b c - g₁ a b c) x y z |>.mpr
    exact ContinuousAt.sub hcf hcg
  · apply (tIII_0_0c).2 (fun a b c => f₂ a b c - g₂ a b c) x y z |>.mpr
    exact ContinuousAt.sub hcf₂ hcg₂
  · apply (tIII_0_0c).2 (fun a b c => f₃ a b c - g₃ a b c) x y z |>.mpr
    exact ContinuousAt.sub hcf₃ hcg₃
end P_tIII_8_3l
alias tIII_8_3l := P_tIII_8_3l.tIII_8_3l

/- III.8.3c: One face term as a function with continuous partial derivatives -/
namespace P_tIII_8_3c
theorem tIII_8_3c (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (a a₁ a₂ a₃ b b₁ b₂ b₃ : ℝ → ℝ → ℝ → ℝ) (ha : C1On3 W a a₁ a₂ a₃) (hb : C1On3 W b b₁ b₂ b₃) (c c₁ c₂ c₃ d d₁ d₂ d₃ e e₁ e₂ e₃ : ℝ → ℝ → ℝ → ℝ) (hc : C1On3 W c c₁ c₂ c₃) (hd : C1On3 W d d₁ d₂ d₃) (he : C1On3 W e e₁ e₂ e₃) : C1On3 W (fun u v w => e u v w * (a u v w * b u v w - c u v w * d u v w)) (fun u v w => e₁ u v w * (a u v w * b u v w - c u v w * d u v w) + e u v w * (a₁ u v w * b u v w + a u v w * b₁ u v w - c₁ u v w * d u v w - c u v w * d₁ u v w)) (fun u v w => e₂ u v w * (a u v w * b u v w - c u v w * d u v w) + e u v w * (a₂ u v w * b u v w + a u v w * b₂ u v w - c₂ u v w * d u v w - c u v w * d₂ u v w)) (fun u v w => e₃ u v w * (a u v w * b u v w - c u v w * d u v w) + e u v w * (a₃ u v w * b u v w + a u v w * b₃ u v w - c₃ u v w * d u v w - c u v w * d₃ u v w)) := by
  -- The product of a and b has continuous partial derivatives.
  have h₁ := tIII_8_3k W hW a a₁ a₂ a₃ b b₁ b₂ b₃ ha hb
  -- The product of c and d has continuous partial derivatives.
  have h₂ := tIII_8_3k W hW c c₁ c₂ c₃ d d₁ d₂ d₃ hc hd
  -- The difference of those products has continuous partial derivatives.
  have h₃ := tIII_8_3l W
    (fun u v w => a u v w * b u v w)
    (fun u v w => a₁ u v w * b u v w + a u v w * b₁ u v w)
    (fun u v w => a₂ u v w * b u v w + a u v w * b₂ u v w)
    (fun u v w => a₃ u v w * b u v w + a u v w * b₃ u v w)
    (fun u v w => c u v w * d u v w)
    (fun u v w => c₁ u v w * d u v w + c u v w * d₁ u v w)
    (fun u v w => c₂ u v w * d u v w + c u v w * d₂ u v w)
    (fun u v w => c₃ u v w * d u v w + c u v w * d₃ u v w)
    h₁ h₂
  -- Multiplying that difference by e preserves continuous partial derivatives.
  have h₄ := tIII_8_3k W hW e e₁ e₂ e₃
    (fun u v w => a u v w * b u v w - c u v w * d u v w)
    (fun u v w => (a₁ u v w * b u v w + a u v w * b₁ u v w) -
      (c₁ u v w * d u v w + c u v w * d₁ u v w))
    (fun u v w => (a₂ u v w * b u v w + a u v w * b₂ u v w) -
      (c₂ u v w * d u v w + c u v w * d₂ u v w))
    (fun u v w => (a₃ u v w * b u v w + a u v w * b₃ u v w) -
      (c₃ u v w * d u v w + c u v w * d₃ u v w))
    he h₃
  -- The first partial derivative has the required expanded form.
  have heq₁ :
      (fun u v w => e₁ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * ((a₁ u v w * b u v w + a u v w * b₁ u v w) -
          (c₁ u v w * d u v w + c u v w * d₁ u v w))) =
      (fun u v w => e₁ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * (a₁ u v w * b u v w + a u v w * b₁ u v w -
          c₁ u v w * d u v w - c u v w * d₁ u v w)) := by
    funext u v w
    ring
  -- The second partial derivative has the required expanded form.
  have heq₂ :
      (fun u v w => e₂ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * ((a₂ u v w * b u v w + a u v w * b₂ u v w) -
          (c₂ u v w * d u v w + c u v w * d₂ u v w))) =
      (fun u v w => e₂ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * (a₂ u v w * b u v w + a u v w * b₂ u v w -
          c₂ u v w * d u v w - c u v w * d₂ u v w)) := by
    funext u v w
    ring
  -- The third partial derivative has the required expanded form.
  have heq₃ :
      (fun u v w => e₃ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * ((a₃ u v w * b u v w + a u v w * b₃ u v w) -
          (c₃ u v w * d u v w + c u v w * d₃ u v w))) =
      (fun u v w => e₃ u v w * (a u v w * b u v w - c u v w * d u v w) +
        e u v w * (a₃ u v w * b u v w + a u v w * b₃ u v w -
          c₃ u v w * d u v w - c u v w * d₃ u v w)) := by
    funext u v w
    ring
  rw [heq₁, heq₂, heq₃] at h₄
  exact h₄
end P_tIII_8_3c
alias tIII_8_3c := P_tIII_8_3c.tIII_8_3c

/- III.8.3d: The flux function of a pair of coordinate directions -/
namespace P_tIII_8_3d
theorem tIII_8_3d (U W : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hW : Open3 W) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (X Xu Xv Xw Y Yu Yv Yw Z Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (hS : ∀ u v w, (u, v, w) ∈ W → (X u v w, Y u v w, Z u v w) ∈ U) (p₁ p₁u p₁v p₁w p₂ p₂u p₂v p₂w p₃ p₃u p₃v p₃w q₁ q₁u q₁v q₁w q₂ q₂u q₂v q₂w q₃ q₃u q₃v q₃w : ℝ → ℝ → ℝ → ℝ) (hp₁ : C1On3 W p₁ p₁u p₁v p₁w) (hp₂ : C1On3 W p₂ p₂u p₂v p₂w) (hp₃ : C1On3 W p₃ p₃u p₃v p₃w) (hq₁ : C1On3 W q₁ q₁u q₁v q₁w) (hq₂ : C1On3 W q₂ q₂u q₂v q₂w) (hq₃ : C1On3 W q₃ q₃u q₃v q₃w) : ∃ Du Dv Dw : ℝ → ℝ → ℝ → ℝ, C1On3 W (fun u v w => det3 (A (X u v w) (Y u v w) (Z u v w)) (B (X u v w) (Y u v w) (Z u v w)) (C (X u v w) (Y u v w) (Z u v w)) (p₁ u v w) (p₂ u v w) (p₃ u v w) (q₁ u v w) (q₂ u v w) (q₃ u v w)) Du Dv Dw := by
  -- The coefficient functions A, B, C composed with (X, Y, Z) are continuously differentiable on W.
  have hA0 := tIII_7_0b U W hU hW A Ax Ay Az hA X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw hX hY hZ hS
  have hB0 := tIII_7_0b U W hU hW B Bx By Bz hB X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw hX hY hZ hS
  have hC0 := tIII_7_0b U W hU hW C Cx Cy Cz hC X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw hX hY hZ hS
  -- The first term A0 * (p₂ * q₃ - p₃ * q₂) is C1 on W.
  have h1 := tIII_8_3c W hW p₂ p₂u p₂v p₂w q₃ q₃u q₃v q₃w hp₂ hq₃ p₃ p₃u p₃v p₃w q₂ q₂u q₂v q₂w _ _ _ _ hp₃ hq₂ hA0
  -- The second term B0 * (p₃ * q₁ - p₁ * q₃) is C1 on W.
  have h2 := tIII_8_3c W hW p₃ p₃u p₃v p₃w q₁ q₁u q₁v q₁w hp₃ hq₁ p₁ p₁u p₁v p₁w q₃ q₃u q₃v q₃w _ _ _ _ hp₁ hq₃ hB0
  -- The third term C0 * (p₁ * q₂ - p₂ * q₁) is C1 on W.
  have h3 := tIII_8_3c W hW p₁ p₁u p₁v p₁w q₂ q₂u q₂v q₂w hp₁ hq₂ p₂ p₂u p₂v p₂w q₁ q₁u q₁v q₁w _ _ _ _ hp₂ hq₁ hC0
  -- The sum of the first two terms is C1 on W.
  have h12 := (tIII_0_12 W hW _ _ _ _ _ _ _ _ h1 h2).1
  -- Adding the third term gives the whole determinant, which is C1 on W.
  have h123 := (tIII_0_12 W hW _ _ _ _ _ _ _ _ h12 h3).1
  -- The determinant function equals this sum by unfolding det3, so the derivatives come from h123.
  exact ⟨_, _, _, h123⟩
end P_tIII_8_3d
alias tIII_8_3d := P_tIII_8_3d.tIII_8_3d

/- III.8.3e: Mixed derivatives in space agree -/
namespace P_tIII_8_3e
theorem tIII_8_3e (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww : ℝ → ℝ → ℝ → ℝ) (hX : C2On3 W X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww) (u v w : ℝ) (h : (u, v, w) ∈ W) : Xuv u v w = Xvu u v w ∧ Xuw u v w = Xwu u v w ∧ Xvw u v w = Xwv u v w := by
  -- Separate the first-derivative facts for the function and its partials.
  rcases hX with ⟨hX0, hXu0, hXv0, hXw0⟩

  -- Restrict X to the plane with third coordinate w fixed.
  -- The result is (Open2 ∧ C1On) ∧ (Open2 ∧ C1On) ∧ (Open2 ∧ C1On), so the first piece is .1.
  have hsliceX := tIII_9_1a W hW X Xu Xv Xw hX0 w
  have hV1 : Open2 {p : ℝ × ℝ | (p.1, p.2, w) ∈ W} := hsliceX.1.1
  have hXs1 : C1On {p : ℝ × ℝ | (p.1, p.2, w) ∈ W}
      (fun x y => X x y w) (fun x y => Xu x y w) (fun x y => Xv x y w) := hsliceX.1.2

  -- Restrict Xu to the same plane.
  have hsliceXu := tIII_9_1a W hW Xu Xuu Xuv Xuw hXu0 w
  have hXus1 : C1On {p : ℝ × ℝ | (p.1, p.2, w) ∈ W}
      (fun x y => Xu x y w) (fun x y => Xuu x y w) (fun x y => Xuv x y w) :=
    hsliceXu.1.2

  -- Restrict Xv to the same plane.
  have hsliceXv := tIII_9_1a W hW Xv Xvu Xvv Xvw hXv0 w
  have hXvs1 : C1On {p : ℝ × ℝ | (p.1, p.2, w) ∈ W}
      (fun x y => Xv x y w) (fun x y => Xvu x y w) (fun x y => Xvv x y w) :=
    hsliceXv.1.2

  -- (u, v) lies in the plane, since (u, v, w) is in W.
  have hmem1 : (u, v) ∈ {p : ℝ × ℝ | (p.1, p.2, w) ∈ W} := h

  -- In this plane, the mixed derivatives of X agree at (u, v).
  have heq1 := tIII_7_2b {p : ℝ × ℝ | (p.1, p.2, w) ∈ W} hV1
    (fun x y => X x y w) (fun x y => Xu x y w) (fun x y => Xv x y w)
    (fun x y => Xuu x y w) (fun x y => Xuv x y w) (fun x y => Xvu x y w)
    (fun x y => Xvv x y w) hXs1 hXus1 hXvs1 u v hmem1

  -- Restrict X to the plane with second coordinate v fixed.
  have hsliceX2 := tIII_9_1a W hW X Xu Xv Xw hX0 v
  have hV2 : Open2 {p : ℝ × ℝ | (p.1, v, p.2) ∈ W} := hsliceX2.2.1.1
  have hXs2 : C1On {p : ℝ × ℝ | (p.1, v, p.2) ∈ W}
      (fun x z => X x v z) (fun x z => Xu x v z) (fun x z => Xw x v z) :=
    hsliceX2.2.1.2

  -- Restrict Xu to this plane.
  have hsliceXu2 := tIII_9_1a W hW Xu Xuu Xuv Xuw hXu0 v
  have hXus2 : C1On {p : ℝ × ℝ | (p.1, v, p.2) ∈ W}
      (fun x z => Xu x v z) (fun x z => Xuu x v z) (fun x z => Xuw x v z) :=
    hsliceXu2.2.1.2

  -- Restrict Xw to this plane.
  have hsliceXw2 := tIII_9_1a W hW Xw Xwu Xwv Xww hXw0 v
  have hXws2 : C1On {p : ℝ × ℝ | (p.1, v, p.2) ∈ W}
      (fun x z => Xw x v z) (fun x z => Xwu x v z) (fun x z => Xww x v z) :=
    hsliceXw2.2.1.2

  -- (u, w) lies in this plane, since (u, v, w) is in W.
  have hmem2 : (u, w) ∈ {p : ℝ × ℝ | (p.1, v, p.2) ∈ W} := h

  -- In this plane, the mixed derivatives of X agree at (u, w).
  have heq2 := tIII_7_2b {p : ℝ × ℝ | (p.1, v, p.2) ∈ W} hV2
    (fun x z => X x v z) (fun x z => Xu x v z) (fun x z => Xw x v z)
    (fun x z => Xuu x v z) (fun x z => Xuw x v z) (fun x z => Xwu x v z)
    (fun x z => Xww x v z) hXs2 hXus2 hXws2 u w hmem2

  -- Restrict X to the plane with first coordinate u fixed.
  have hsliceX3 := tIII_9_1a W hW X Xu Xv Xw hX0 u
  have hV3 : Open2 {p : ℝ × ℝ | (u, p.1, p.2) ∈ W} := hsliceX3.2.2.1
  have hXs3 : C1On {p : ℝ × ℝ | (u, p.1, p.2) ∈ W}
      (fun y z => X u y z) (fun y z => Xv u y z) (fun y z => Xw u y z) :=
    hsliceX3.2.2.2

  -- Restrict Xv to this plane.
  have hsliceXv3 := tIII_9_1a W hW Xv Xvu Xvv Xvw hXv0 u
  have hXvs3 : C1On {p : ℝ × ℝ | (u, p.1, p.2) ∈ W}
      (fun y z => Xv u y z) (fun y z => Xvv u y z) (fun y z => Xvw u y z) :=
    hsliceXv3.2.2.2

  -- Restrict Xw to this plane.
  have hsliceXw3 := tIII_9_1a W hW Xw Xwu Xwv Xww hXw0 u
  have hXws3 : C1On {p : ℝ × ℝ | (u, p.1, p.2) ∈ W}
      (fun y z => Xw u y z) (fun y z => Xwv u y z) (fun y z => Xww u y z) :=
    hsliceXw3.2.2.2

  -- (v, w) lies in this plane, since (u, v, w) is in W.
  have hmem3 : (v, w) ∈ {p : ℝ × ℝ | (u, p.1, p.2) ∈ W} := h

  -- In this plane, the mixed derivatives of X agree at (v, w).
  have heq3 := tIII_7_2b {p : ℝ × ℝ | (u, p.1, p.2) ∈ W} hV3
    (fun y z => X u y z) (fun y z => Xv u y z) (fun y z => Xw u y z)
    (fun y z => Xvv u y z) (fun y z => Xvw u y z) (fun y z => Xwv u y z)
    (fun y z => Xww u y z) hXs3 hXvs3 hXws3 v w hmem3

  -- Combine the three equalities.
  exact ⟨heq1, ⟨heq2, heq3⟩⟩
end P_tIII_8_3e
alias tIII_8_3e := P_tIII_8_3e.tIII_8_3e

/- III.8.3f: The three flux terms add up to the divergence -/
namespace P_tIII_8_3f
theorem tIII_8_3f (U W : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hW : Open3 W) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw Ywu Ywv Yww Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww : ℝ → ℝ → ℝ → ℝ) (hX : C2On3 W X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww) (hY : C2On3 W Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw Ywu Ywv Yww) (hZ : C2On3 W Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww) (hS : ∀ u v w, (u, v, w) ∈ W → (X u v w, Y u v w, Z u v w) ∈ U) (u v w : ℝ) (h : (u, v, w) ∈ W) : ∃ p q r : ℝ, HasDer Set.univ (fun s => det3 (A (X s v w) (Y s v w) (Z s v w)) (B (X s v w) (Y s v w) (Z s v w)) (C (X s v w) (Y s v w) (Z s v w)) (Xv s v w) (Yv s v w) (Zv s v w) (Xw s v w) (Yw s v w) (Zw s v w)) u p ∧ HasDer Set.univ (fun s => det3 (A (X u s w) (Y u s w) (Z u s w)) (B (X u s w) (Y u s w) (Z u s w)) (C (X u s w) (Y u s w) (Z u s w)) (Xw u s w) (Yw u s w) (Zw u s w) (Xu u s w) (Yu u s w) (Zu u s w)) v q ∧ HasDer Set.univ (fun s => det3 (A (X u v s) (Y u v s) (Z u v s)) (B (X u v s) (Y u v s) (Z u v s)) (C (X u v s) (Y u v s) (Z u v s)) (Xu u v s) (Yu u v s) (Zu u v s) (Xv u v s) (Yv u v s) (Zv u v s)) w r ∧ p + q + r = (Ax (X u v w) (Y u v w) (Z u v w) + By (X u v w) (Y u v w) (Z u v w) + Cz (X u v w) (Y u v w) (Z u v w)) * det3 (Xu u v w) (Yu u v w) (Zu u v w) (Xv u v w) (Yv u v w) (Zv u v w) (Xw u v w) (Yw u v w) (Zw u v w) := by
  -- Split each second-derivative hypothesis into its four first-derivative facts.
  rcases id hX with ⟨hX0, hX1, hX2, hX3⟩
  rcases id hY with ⟨hY0, hY1, hY2, hY3⟩
  rcases id hZ with ⟨hZ0, hZ1, hZ2, hZ3⟩
  -- Identify the image point in the vector field's domain.
  have hbase : (X u v w, Y u v w, Z u v w) ∈ U := hS u v w h
  -- Record equality of the mixed partial derivatives at the point.
  rcases tIII_8_3e W hW X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww hX u v w h with
    ⟨hXuv, hXuw, hXvw⟩
  rcases tIII_8_3e W hW Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw Ywu Ywv Yww hY u v w h with
    ⟨hYuv, hYuw, hYvw⟩
  rcases tIII_8_3e W hW Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww hZ u v w h with
    ⟨hZuv, hZuw, hZvw⟩
  -- Choose the three derivative values supplied by the chain rule.
  let p : ℝ :=
    det3
      (Ax (X u v w) (Y u v w) (Z u v w) * Xu u v w +
        Ay (X u v w) (Y u v w) (Z u v w) * Yu u v w +
        Az (X u v w) (Y u v w) (Z u v w) * Zu u v w)
      (Bx (X u v w) (Y u v w) (Z u v w) * Xu u v w +
        By (X u v w) (Y u v w) (Z u v w) * Yu u v w +
        Bz (X u v w) (Y u v w) (Z u v w) * Zu u v w)
      (Cx (X u v w) (Y u v w) (Z u v w) * Xu u v w +
        Cy (X u v w) (Y u v w) (Z u v w) * Yu u v w +
        Cz (X u v w) (Y u v w) (Z u v w) * Zu u v w)
      (Xv u v w) (Yv u v w) (Zv u v w) (Xw u v w) (Yw u v w) (Zw u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xvu u v w) (Yvu u v w) (Zvu u v w)
      (Xw u v w) (Yw u v w) (Zw u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xv u v w) (Yv u v w) (Zv u v w)
      (Xwu u v w) (Ywu u v w) (Zwu u v w)
  let q : ℝ :=
    det3
      (Ax (X u v w) (Y u v w) (Z u v w) * Xv u v w +
        Ay (X u v w) (Y u v w) (Z u v w) * Yv u v w +
        Az (X u v w) (Y u v w) (Z u v w) * Zv u v w)
      (Bx (X u v w) (Y u v w) (Z u v w) * Xv u v w +
        By (X u v w) (Y u v w) (Z u v w) * Yv u v w +
        Bz (X u v w) (Y u v w) (Z u v w) * Zv u v w)
      (Cx (X u v w) (Y u v w) (Z u v w) * Xv u v w +
        Cy (X u v w) (Y u v w) (Z u v w) * Yv u v w +
        Cz (X u v w) (Y u v w) (Z u v w) * Zv u v w)
      (Xw u v w) (Yw u v w) (Zw u v w) (Xu u v w) (Yu u v w) (Zu u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xwv u v w) (Ywv u v w) (Zwv u v w)
      (Xu u v w) (Yu u v w) (Zu u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xw u v w) (Yw u v w) (Zw u v w)
      (Xuv u v w) (Yuv u v w) (Zuv u v w)
  let r : ℝ :=
    det3
      (Ax (X u v w) (Y u v w) (Z u v w) * Xw u v w +
        Ay (X u v w) (Y u v w) (Z u v w) * Yw u v w +
        Az (X u v w) (Y u v w) (Z u v w) * Zw u v w)
      (Bx (X u v w) (Y u v w) (Z u v w) * Xw u v w +
        By (X u v w) (Y u v w) (Z u v w) * Yw u v w +
        Bz (X u v w) (Y u v w) (Z u v w) * Zw u v w)
      (Cx (X u v w) (Y u v w) (Z u v w) * Xw u v w +
        Cy (X u v w) (Y u v w) (Z u v w) * Yw u v w +
        Cz (X u v w) (Y u v w) (Z u v w) * Zw u v w)
      (Xu u v w) (Yu u v w) (Zu u v w) (Xv u v w) (Yv u v w) (Zv u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xuw u v w) (Yuw u v w) (Zuw u v w)
      (Xv u v w) (Yv u v w) (Zv u v w) +
    det3 (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Xu u v w) (Yu u v w) (Zu u v w)
      (Xvw u v w) (Yvw u v w) (Zvw u v w)
  -- Apply the determinant chain rule to the first parameter.
  have hp : HasDer Set.univ
      (fun s => det3 (A (X s v w) (Y s v w) (Z s v w))
        (B (X s v w) (Y s v w) (Z s v w))
        (C (X s v w) (Y s v w) (Z s v w))
        (Xv s v w) (Yv s v w) (Zv s v w)
        (Xw s v w) (Yw s v w) (Zw s v w)) u p := by
    simpa [p] using
      (tIII_8_3b U W hU hW Set.univ A B C Ax Ay Az Bx By Bz Cx Cy Cz
        hA hB hC u (by simp)
        (fun s => X s v w) (fun s => Y s v w) (fun s => Z s v w)
        (fun s => Xv s v w) (fun s => Yv s v w) (fun s => Zv s v w)
        (fun s => Xw s v w) (fun s => Yw s v w) (fun s => Zw s v w)
        (Xu u v w) (Yu u v w) (Zu u v w)
        (Xvu u v w) (Yvu u v w) (Zvu u v w)
        (Xwu u v w) (Ywu u v w) (Zwu u v w)
        (hS u v w h)
        (hX0 u v w h).1 (hY0 u v w h).1 (hZ0 u v w h).1
        (hX2 u v w h).1 (hY2 u v w h).1 (hZ2 u v w h).1
        (hX3 u v w h).1 (hY3 u v w h).1 (hZ3 u v w h).1)
  -- Apply the determinant chain rule to the second parameter.
  have hq : HasDer Set.univ
      (fun s => det3 (A (X u s w) (Y u s w) (Z u s w))
        (B (X u s w) (Y u s w) (Z u s w))
        (C (X u s w) (Y u s w) (Z u s w))
        (Xw u s w) (Yw u s w) (Zw u s w)
        (Xu u s w) (Yu u s w) (Zu u s w)) v q := by
    simpa [q] using
      (tIII_8_3b U W hU hW Set.univ A B C Ax Ay Az Bx By Bz Cx Cy Cz
        hA hB hC v (by simp)
        (fun s => X u s w) (fun s => Y u s w) (fun s => Z u s w)
        (fun s => Xw u s w) (fun s => Yw u s w) (fun s => Zw u s w)
        (fun s => Xu u s w) (fun s => Yu u s w) (fun s => Zu u s w)
        (Xv u v w) (Yv u v w) (Zv u v w)
        (Xwv u v w) (Ywv u v w) (Zwv u v w)
        (Xuv u v w) (Yuv u v w) (Zuv u v w)
        (hS u v w h)
        (hX0 u v w h).2.1 (hY0 u v w h).2.1 (hZ0 u v w h).2.1
        (hX3 u v w h).2.1 (hY3 u v w h).2.1 (hZ3 u v w h).2.1
        (hX1 u v w h).2.1 (hY1 u v w h).2.1 (hZ1 u v w h).2.1)
  -- Apply the determinant chain rule to the third parameter.
  have hr : HasDer Set.univ
      (fun s => det3 (A (X u v s) (Y u v s) (Z u v s))
        (B (X u v s) (Y u v s) (Z u v s))
        (C (X u v s) (Y u v s) (Z u v s))
        (Xu u v s) (Yu u v s) (Zu u v s)
        (Xv u v s) (Yv u v s) (Zv u v s)) w r := by
    simpa [r] using
      (tIII_8_3b U W hU hW Set.univ A B C Ax Ay Az Bx By Bz Cx Cy Cz
        hA hB hC w (by simp)
        (fun s => X u v s) (fun s => Y u v s) (fun s => Z u v s)
        (fun s => Xu u v s) (fun s => Yu u v s) (fun s => Zu u v s)
        (fun s => Xv u v s) (fun s => Yv u v s) (fun s => Zv u v s)
        (Xw u v w) (Yw u v w) (Zw u v w)
        (Xuw u v w) (Yuw u v w) (Zuw u v w)
        (Xvw u v w) (Yvw u v w) (Zvw u v w)
        (hS u v w h)
        (hX0 u v w h).2.2.1 (hY0 u v w h).2.2.1 (hZ0 u v w h).2.2.1
        (hX1 u v w h).2.2.1 (hY1 u v w h).2.2.1 (hZ1 u v w h).2.2.1
        (hX2 u v w h).2.2.1 (hY2 u v w h).2.2.1 (hZ2 u v w h).2.2.1)
  -- Combine the three chain-rule expressions by the determinant identity.
  refine ⟨p, q, r, hp, hq, hr, ?_⟩
  simpa [p, q, r, hXuv, hXuw, hXvw, hYuv, hYuw, hYvw, hZuv, hZuw, hZvw] using
    (tIII_8_3a
      (A (X u v w) (Y u v w) (Z u v w))
      (B (X u v w) (Y u v w) (Z u v w))
      (C (X u v w) (Y u v w) (Z u v w))
      (Ax (X u v w) (Y u v w) (Z u v w))
      (Ay (X u v w) (Y u v w) (Z u v w))
      (Az (X u v w) (Y u v w) (Z u v w))
      (Bx (X u v w) (Y u v w) (Z u v w))
      (By (X u v w) (Y u v w) (Z u v w))
      (Bz (X u v w) (Y u v w) (Z u v w))
      (Cx (X u v w) (Y u v w) (Z u v w))
      (Cy (X u v w) (Y u v w) (Z u v w))
      (Cz (X u v w) (Y u v w) (Z u v w))
      (Xu u v w) (Xv u v w) (Xw u v w)
      (Yu u v w) (Yv u v w) (Yw u v w)
      (Zu u v w) (Zv u v w) (Zw u v w)
      (Xuv u v w) (Xuw u v w) (Xvw u v w)
      (Yuv u v w) (Yuw u v w) (Yvw u v w)
      (Zuv u v w) (Zuw u v w) (Zvw u v w))
end P_tIII_8_3f
alias tIII_8_3f := P_tIII_8_3f.tIII_8_3f

/- III.8.3g: Continuity on a box from continuity at its points -/
namespace P_tIII_8_3g
theorem tIII_8_3g (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, Cts3 f x y z) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f := by
  intro x hx y hy z hz ε hε
  -- Continuity at this point supplies a common radius.
  rcases h x hx y hy z hz ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv w hw hux hvy hwz
  -- The local continuity bound applies to these three coordinates.
  exact hclose u v w hux hvy hwz
end P_tIII_8_3g
alias tIII_8_3g := P_tIII_8_3g.tIII_8_3g

/- III.8.3h: Equal derivatives -/
namespace P_tIII_8_3h
theorem tIII_8_3h (f : ℝ → ℝ) (x d e : ℝ) (h₁ : HasDer Set.univ f x d) (h₂ : HasDer Set.univ f x e) : d = e := by
  -- Convert the first derivative statement to `HasDerivAt`.
  have hfd : HasDerivAt f d x := (t4_1_0 f x d).mp h₁
  -- Convert the second derivative statement to `HasDerivAt`.
  have hfe : HasDerivAt f e x := (t4_1_0 f x e).mp h₂
  -- Uniqueness of the derivative gives equality.
  exact hfd.unique hfe
end P_tIII_8_3h
alias tIII_8_3h := P_tIII_8_3h.tIII_8_3h

/- III.8.3i: Gauss's theorem on a box for functions with continuous partial derivatives -/
namespace P_tIII_8_3i
theorem ctsBox_of_C1On3 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U)
    (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hbox : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      ∀ z ∈ Set.Icc a₃ b₃, (x, y, z) ∈ U) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f ∧
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fx ∧
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fy ∧
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fz := by
  -- Continuity of the function on the box follows from its pointwise continuity.
  have hbf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f := by
    apply tIII_8_3g
    intro x hx y hy z hz
    exact tIII_0_5a U hU f fx fy fz hf x y z (hbox x hx y hy z hz)
  -- Continuity of the first partial derivative follows from C1On3.
  have hbfx : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fx := by
    apply tIII_8_3g
    intro x hx y hy z hz
    exact (hf x y z (hbox x hx y hy z hz)).2.2.2.1
  -- Continuity of the second partial derivative follows from C1On3.
  have hbfy : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fy := by
    apply tIII_8_3g
    intro x hx y hy z hz
    exact (hf x y z (hbox x hx y hy z hz)).2.2.2.2.1
  -- Continuity of the third partial derivative follows from C1On3.
  have hbfz : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ fz := by
    apply tIII_8_3g
    intro x hx y hy z hz
    exact (hf x y z (hbox x hx y hy z hz)).2.2.2.2.2
  exact ⟨hbf, hbfx, hbfy, hbfz⟩

theorem tIII_8_3i (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (P P₁ P₂ P₃ Q Q₁ Q₂ Q₃ R R₁ R₂ R₃ : ℝ → ℝ → ℝ → ℝ) (hP : C1On3 W P P₁ P₂ P₃) (hQ : C1On3 W Q Q₁ Q₂ Q₃) (hR : C1On3 W R R₁ R₂ R₃) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (h : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) : integral a₁ b₁ (fun u => integral a₂ b₂ (fun v => integral a₃ b₃ (fun w => P₁ u v w + Q₂ u v w + R₃ u v w))) = (integral2 a₂ b₂ a₃ b₃ (P b₁) - integral2 a₂ b₂ a₃ b₃ (P a₁)) + (integral2 a₁ b₁ a₃ b₃ (fun u w => Q u b₂ w) - integral2 a₁ b₁ a₃ b₃ (fun u w => Q u a₂ w)) + (integral2 a₁ b₁ a₂ b₂ (fun u v => R u v b₃) - integral2 a₁ b₁ a₂ b₂ (fun u v => R u v a₃)) := by
  -- The three C1 hypotheses give continuity of each field and its partial derivatives on the box.
  have hboxP := ctsBox_of_C1On3 W hW P P₁ P₂ P₃ hP a₁ b₁ a₂ b₂ a₃ b₃ h
  have hboxQ := ctsBox_of_C1On3 W hW Q Q₁ Q₂ Q₃ hQ a₁ b₁ a₂ b₂ a₃ b₃ h
  have hboxR := ctsBox_of_C1On3 W hW R R₁ R₂ R₃ hR a₁ b₁ a₂ b₂ a₃ b₃ h
  -- Restrict the three whole-line partial derivatives to the corresponding intervals.
  have hder :
      ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃,
        HasDer (Set.Icc a₁ b₁) (fun s => P s v w) u (P₁ u v w) ∧
        HasDer (Set.Icc a₂ b₂) (fun s => Q u s w) v (Q₂ u v w) ∧
        HasDer (Set.Icc a₃ b₃) (fun s => R u v s) w (R₃ u v w) := by
    intro u hu v hv w hw
    have hpu := hP u v w (h u hu v hv w hw)
    have hqu := hQ u v w (h u hu v hv w hw)
    have hru := hR u v w (h u hu v hv w hw)
    refine ⟨?_, ?_, ?_⟩
    · exact (t4_1_0m Set.univ (Set.Icc a₁ b₁) (Set.subset_univ _) (fun s => P s v w) u (P₁ u v w)).2 hpu.1
    · exact (t4_1_0m Set.univ (Set.Icc a₂ b₂) (Set.subset_univ _) (fun s => Q u s w) v (Q₂ u v w)).2 hqu.2.1
    · exact (t4_1_0m Set.univ (Set.Icc a₃ b₃) (Set.subset_univ _) (fun s => R u v s) w (R₃ u v w)).2 hru.2.2.1
  -- Apply the box version of the divergence theorem.
  exact tIII_8_1 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ P Q R P₁ Q₂ R₃
    hboxP.1 hboxQ.1 hboxR.1 hboxP.2.1 hboxQ.2.2.1 hboxR.2.2.2 hder
end P_tIII_8_3i
alias tIII_8_3i := P_tIII_8_3i.tIII_8_3i

/- III.8.3j: The integrand of a triple integral may be replaced -/
namespace P_tIII_8_3j
theorem tIII_8_3j (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (h : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, f x y z = g x y z) : integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z))) = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => g x y z))) := by
  -- The innermost integrals agree for each pair of points in the first two intervals.
  have hz (x y : ℝ) (hx : x ∈ Set.Icc a₁ b₁) (hy : y ∈ Set.Icc a₂ b₂) :
      integral a₃ b₃ (fun z => f x y z) = integral a₃ b₃ (fun z => g x y z) := by
    have h1 := tIII_1_0a a₃ b₃ (fun z => f x y z) (fun z => g x y z)
      (by
        intro z hz
        exact h x hx y hy z hz)
    exact h1.2
  -- The middle integrals agree for every point in the first interval.
  have hy (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁) :
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z)) =
        integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => g x y z)) := by
    have h2 := tIII_1_0a a₂ b₂
      (fun y => integral a₃ b₃ (fun z => f x y z))
      (fun y => integral a₃ b₃ (fun z => g x y z))
      (by
        intro y hy
        exact hz x y hx hy)
    exact h2.2
  -- Replacing the middle integrals pointwise makes the outer integrals equal.
  have h3 := tIII_1_0a a₁ b₁
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z)))
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => g x y z)))
    (by
      intro x hx
      exact hy x hx)
  exact h3.2
end P_tIII_8_3j
alias tIII_8_3j := P_tIII_8_3j.tIII_8_3j

/- III.8.3: Gauss's theorem for a parametrised region -/
namespace P_tIII_8_3
theorem tIII_8_3 (U W : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hW : Open3 W) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw Ywu Ywv Yww Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww : ℝ → ℝ → ℝ → ℝ) (hX : C2On3 W X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww) (hY : C2On3 W Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw Ywu Ywv Yww) (hZ : C2On3 W Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) (hS : ∀ u v w, (u, v, w) ∈ W → (X u v w, Y u v w, Z u v w) ∈ U) (P Q R : ℝ → ℝ → ℝ → ℝ) (hP : P = fun u v w => det3 (A (X u v w) (Y u v w) (Z u v w)) (B (X u v w) (Y u v w) (Z u v w)) (C (X u v w) (Y u v w) (Z u v w)) (Xv u v w) (Yv u v w) (Zv u v w) (Xw u v w) (Yw u v w) (Zw u v w)) (hQ : Q = fun u v w => det3 (A (X u v w) (Y u v w) (Z u v w)) (B (X u v w) (Y u v w) (Z u v w)) (C (X u v w) (Y u v w) (Z u v w)) (Xw u v w) (Yw u v w) (Zw u v w) (Xu u v w) (Yu u v w) (Zu u v w)) (hR' : R = fun u v w => det3 (A (X u v w) (Y u v w) (Z u v w)) (B (X u v w) (Y u v w) (Z u v w)) (C (X u v w) (Y u v w) (Z u v w)) (Xu u v w) (Yu u v w) (Zu u v w) (Xv u v w) (Yv u v w) (Zv u v w)) : integral a₁ b₁ (fun u => integral a₂ b₂ (fun v => integral a₃ b₃ (fun w => (Ax (X u v w) (Y u v w) (Z u v w) + By (X u v w) (Y u v w) (Z u v w) + Cz (X u v w) (Y u v w) (Z u v w)) * det3 (Xu u v w) (Yu u v w) (Zu u v w) (Xv u v w) (Yv u v w) (Zv u v w) (Xw u v w) (Yw u v w) (Zw u v w)))) = (integral2 a₂ b₂ a₃ b₃ (P b₁) - integral2 a₂ b₂ a₃ b₃ (P a₁)) + (integral2 a₁ b₁ a₃ b₃ (fun u w => Q u b₂ w) - integral2 a₁ b₁ a₃ b₃ (fun u w => Q u a₂ w)) + (integral2 a₁ b₁ a₂ b₂ (fun u v => R u v b₃) - integral2 a₁ b₁ a₂ b₂ (fun u v => R u v a₃)) := by
  obtain ⟨hX0, hX1, hX2, hX3⟩ := id hX
  obtain ⟨hY0, hY1, hY2, hY3⟩ := id hY
  obtain ⟨hZ0, hZ1, hZ2, hZ3⟩ := id hZ
  -- The three flux functions are continuously differentiable.
  obtain ⟨P₁, P₂, P₃, hP'⟩ := tIII_8_3d U W hU hW A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC
    X Xu Xv Xw Y Yu Yv Yw Z Zu Zv Zw hX0 hY0 hZ0 hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hX2 hY2 hZ2 hX3 hY3 hZ3
  obtain ⟨Q₁, Q₂, Q₃, hQ'⟩ := tIII_8_3d U W hU hW A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC
    X Xu Xv Xw Y Yu Yv Yw Z Zu Zv Zw hX0 hY0 hZ0 hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hX3 hY3 hZ3 hX1 hY1 hZ1
  obtain ⟨R₁, R₂, R₃, hR''⟩ := tIII_8_3d U W hU hW A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC
    X Xu Xv Xw Y Yu Yv Yw Z Zu Zv Zw hX0 hY0 hZ0 hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hX1 hY1 hZ1 hX2 hY2 hZ2
  have cP : C1On3 W P P₁ P₂ P₃ := by
    rw [hP]
    exact hP'
  have cQ : C1On3 W Q Q₁ Q₂ Q₃ := by
    rw [hQ]
    exact hQ'
  have cR : C1On3 W R R₁ R₂ R₃ := by
    rw [hR']
    exact hR''
  -- The theorem on the box turns the right side into the integral of the divergence of (P, Q, R).
  rw [← tIII_8_3i W hW P P₁ P₂ P₃ Q Q₁ Q₂ Q₃ R R₁ R₂ R₃ cP cQ cR a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ hR]
  refine tIII_8_3j a₁ b₁ a₂ b₂ a₃ b₃ _ (fun u v w => P₁ u v w + Q₂ u v w + R₃ u v w) ?_
  intro u hu v hv w hw
  have hm := hR u hu v hv w hw
  obtain ⟨p, q, r, hp, hq, hr, hs⟩ := tIII_8_3f U W hU hW A B C Ax Ay Az Bx By Bz Cx Cy Cz
    hA hB hC X Xu Xv Xw Xuu Xuv Xuw Xvu Xvv Xvw Xwu Xwv Xww Y Yu Yv Yw Yuu Yuv Yuw Yvu Yvv Yvw
    Ywu Ywv Yww Z Zu Zv Zw Zuu Zuv Zuw Zvu Zvv Zvw Zwu Zwv Zww hX hY hZ hS u v w hm
  -- Derivatives are unique.
  have e1 : p = P₁ u v w := tIII_8_3h _ u _ _ hp (hP' u v w hm).1
  have e2 : q = Q₂ u v w := tIII_8_3h _ v _ _ hq (hQ' u v w hm).2.1
  have e3 : r = R₃ u v w := tIII_8_3h _ w _ _ hr (hR'' u v w hm).2.2.1
  show _ = P₁ u v w + Q₂ u v w + R₃ u v w
  rw [← e1, ← e2, ← e3]
  exact hs.symm
end P_tIII_8_3
alias tIII_8_3 := P_tIII_8_3.tIII_8_3

