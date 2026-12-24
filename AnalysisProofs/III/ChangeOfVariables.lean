import AnalysisProofs.III.Definitions
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.II.FunctionSeries
import AnalysisProofs.II.Differentiation
import AnalysisProofs.III.Integrals
import AnalysisProofs.III.Surfaces
import AnalysisProofs.III.Gauss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Bound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Tauto

/-! # Change of variables -/

open Course
set_option linter.all false

/- III.3.0a: Splitting an integral along a partition -/
namespace P_tIII_3_0a
theorem tIII_3_0a {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (a b : ℝ) (P : Partition a b) (u : α → ℝ) (hu : Measurable u) (S : Set α) (hS : MeasurableSet S) (h : α → ℝ) (hh : MeasureTheory.IntegrableOn h {p | p ∈ S ∧ a < u p ∧ u p ≤ b} μ) : ∑ x ∈ P.points.erase b, ∫ p in {p | p ∈ S ∧ x < u p ∧ u p ≤ P.next x}, h p ∂μ = ∫ p in {p | p ∈ S ∧ a < u p ∧ u p ≤ b}, h p ∂μ := by
  let A : ℝ → Set α := fun s => {p | p ∈ S ∧ a < u p ∧ u p ≤ s}
  let C : ℝ → Set α := fun x => {p | p ∈ S ∧ x < u p ∧ u p ≤ P.next x}
  let G : ℝ → ℝ := fun s => ∫ p in A s, h p ∂μ

  -- The integral over the initial interval is zero, since its set is empty.
  have hGa : G a = 0 := by
    have hEmpty : A a = ∅ := by
      ext p
      constructor
      · intro hp
        rcases hp with ⟨_, hlt, hle⟩
        exact (not_lt_of_ge hle) hlt
      · intro hp
        cases hp
    simp [G, hEmpty]

  -- The integral at the endpoint is the integral in the conclusion.
  have hGb : G b = ∫ p in {p | p ∈ S ∧ a < u p ∧ u p ≤ b}, h p ∂μ := by
    rfl

  -- Each partition interval contributes the corresponding difference of G.
  have hstep (x : ℝ) (hx : x ∈ P.points.erase b) :
      ∫ p in C x, h p ∂μ = G (P.next x) - G x := by
    have hxmem : x ∈ P.points := Finset.mem_of_mem_erase hx
    have hxrange := P.subset x hxmem
    rcases hxrange with ⟨hax, hxb⟩
    rcases t6_0_1 a b P x hx with ⟨_, hxnext, hnextb, _⟩

    -- The set for the next point splits into the set for x and the piece C x.
    have hdecomp : A (P.next x) = A x ∪ C x := by
      ext p
      simp only [A, C, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hpS, hpa, hup⟩
        by_cases hux : u p ≤ x
        · exact Or.inl ⟨hpS, hpa, hux⟩
        · exact Or.inr ⟨hpS, lt_of_not_ge hux, hup⟩
      · rintro (⟨hpS, hpa, hup⟩ | ⟨hpS, hxp, hup⟩)
        · exact ⟨hpS, hpa, le_trans hup hxnext.le⟩
        · exact ⟨hpS, lt_of_le_of_lt hax hxp, hup⟩

    -- The two pieces are disjoint.
    have hdisj : Disjoint (A x) (C x) := by
      rw [Set.disjoint_left]
      intro p hpA hpC
      rcases hpA with ⟨_, _, hup⟩
      rcases hpC with ⟨_, hxp, _⟩
      exact (not_lt_of_ge hup) hxp

    -- Both pieces are measurable.
    have hAx : MeasurableSet (A x) := by
      dsimp [A]
      measurability
    have hCx : MeasurableSet (C x) := by
      dsimp [C]
      measurability

    -- Both pieces lie in the region where h is integrable.
    have hsubA : A x ⊆ {p | p ∈ S ∧ a < u p ∧ u p ≤ b} := by
      intro p hp
      rcases hp with ⟨hpS, hpa, hup⟩
      exact ⟨hpS, hpa, le_trans hup hxb⟩
    have hsubC : C x ⊆ {p | p ∈ S ∧ a < u p ∧ u p ≤ b} := by
      intro p hp
      rcases hp with ⟨hpS, hxp, hup⟩
      exact ⟨hpS, lt_of_le_of_lt hax hxp, le_trans hup hnextb⟩
    have hIntA : MeasureTheory.IntegrableOn h (A x) μ :=
      hh.mono_set hsubA
    have hIntC : MeasureTheory.IntegrableOn h (C x) μ :=
      hh.mono_set hsubC

    -- Additivity over the disjoint pieces gives the difference formula.
    have hadd : G (P.next x) = G x + ∫ p in C x, h p ∂μ := by
      show ∫ p in A (P.next x), h p ∂μ = (∫ p in A x, h p ∂μ) + ∫ p in C x, h p ∂μ
      rw [hdecomp, MeasureTheory.setIntegral_union hdisj hCx hIntA hIntC]
    linarith

  -- Sum the interval differences using the telescoping identity.
  calc
    ∑ x ∈ P.points.erase b, ∫ p in {p | p ∈ S ∧ x < u p ∧ u p ≤ P.next x}, h p ∂μ
        = ∑ x ∈ P.points.erase b, (G (P.next x) - G x) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hstep x hx
    _ = G b - G a := t6_0_2 a b P G
    _ = ∫ p in {p | p ∈ S ∧ a < u p ∧ u p ≤ b}, h p ∂μ := by
          rw [hGa, sub_zero]
end P_tIII_3_0a
alias tIII_3_0a := P_tIII_3_0a.tIII_3_0a

/- III.3.0e: Splitting a double integral along a grid -/
namespace P_tIII_3_0e
theorem tIII_3_0e (a b c d : ℝ) (P : Partition a b) (Q : Partition c d) (h : ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Icc a b ×ˢ Set.Icc c d)) : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d, ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), h p = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h p := by
  let Sx : ℝ → Set (ℝ × ℝ) := fun x => {p | x < p.1 ∧ p.1 ≤ P.next x}
  let Sy : Set (ℝ × ℝ) := {p | c < p.2 ∧ p.2 ≤ d}
  let T (x : ℝ) : Set (ℝ × ℝ) := {p | p ∈ Sx x ∧ c < p.2 ∧ p.2 ≤ d}
  let U (x : ℝ) : Set (ℝ × ℝ) := {p | p ∈ Sy ∧ x < p.1 ∧ p.1 ≤ P.next x}

  -- Each first-coordinate strip is measurable.
  have hSx (x : ℝ) : MeasurableSet (Sx x) := by
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)

  -- The second-coordinate strip is measurable.
  have hSy : MeasurableSet Sy := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)

  -- The two descriptions of a grid cell agree.
  have hTU (x : ℝ) : T x = U x := by
    ext p
    simp only [T, U, Sx, Sy, Set.mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

  -- Each cell strip is contained in the full rectangle.
  have hstrip (x : ℝ) (hx : x ∈ P.points.erase b) :
      T x ⊆ Set.Icc a b ×ˢ Set.Icc c d := by
    intro p hp
    rcases p with ⟨u, v⟩
    change (x < u ∧ u ≤ P.next x) ∧ c < v ∧ v ≤ d at hp
    have hxP : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hpart := P.subset x hxP
    obtain ⟨_, _, hnext, _⟩ := t6_0_1 a b P x hx
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_trans hpart.1 (le_of_lt hp.1.1), le_trans hp.1.2 hnext⟩,
      ⟨le_of_lt hp.2.1, hp.2.2⟩⟩

  -- The outer strip is contained in the full rectangle.
  have hstripY :
      {p : ℝ × ℝ | p ∈ Sy ∧ a < p.1 ∧ p.1 ≤ b}
        ⊆ Set.Icc a b ×ˢ Set.Icc c d := by
    intro p hp
    rcases p with ⟨u, v⟩
    change (c < v ∧ v ≤ d) ∧ a < u ∧ u ≤ b at hp
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_of_lt hp.2.1, hp.2.2⟩,
      ⟨le_of_lt hp.1.1, hp.1.2⟩⟩

  -- The integrand is integrable on each cell strip.
  have hIntx (x : ℝ) (hx : x ∈ P.points.erase b) :
      MeasureTheory.IntegrableOn h (T x) MeasureTheory.volume :=
    hh.mono_set (hstrip x hx)

  -- The integrand is integrable on the outer strip.
  have hIntY : MeasureTheory.IntegrableOn h
      {p : ℝ × ℝ | p ∈ Sy ∧ a < p.1 ∧ p.1 ≤ b} MeasureTheory.volume :=
    hh.mono_set hstripY

  -- Summing over the second partition gives the integral on one cell strip.
  have hinner (x : ℝ) (hx : x ∈ P.points.erase b) :
      (∑ y ∈ Q.points.erase d,
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), h p) =
      ∫ p in T x, h p := by
    have ht := tIII_3_0a MeasureTheory.volume c d Q Prod.snd measurable_snd
      (Sx x) (hSx x) h (hIntx x hx)
    have hcell (y : ℝ) :
        {p : ℝ × ℝ | p ∈ Sx x ∧ y < p.2 ∧ p.2 ≤ Q.next y} =
          Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) := by
      ext p
      rcases p with ⟨u, v⟩
      simp only [Sx, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioc, and_assoc]
    have hsum :
        (∑ y ∈ Q.points.erase d,
          ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), h p) =
        ∑ y ∈ Q.points.erase d,
          ∫ p in {p : ℝ × ℝ | p ∈ Sx x ∧
            y < p.2 ∧ p.2 ≤ Q.next y}, h p := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hcell y]
    rw [hsum]
    simpa [T] using ht

  -- The outer partition sums the integrals over the first-coordinate strips.
  have houter := tIII_3_0a MeasureTheory.volume a b P Prod.fst measurable_fst
    Sy hSy h hIntY

  -- The outer strip is the half-open rectangle.
  have hrect :
      {p : ℝ × ℝ | p ∈ Sy ∧ a < p.1 ∧ p.1 ≤ b} =
        Set.Ioc a b ×ˢ Set.Ioc c d := by
    ext p
    rcases p with ⟨u, v⟩
    simp only [Sy, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

  calc
    _ = ∑ x ∈ P.points.erase b, ∫ p in T x, h p := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hinner x hx
    _ = ∑ x ∈ P.points.erase b, ∫ p in U x, h p := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hTU x]
    _ = ∫ p in Set.Ioc a b ×ˢ Set.Ioc c d, h p := by
      rw [hrect] at houter
      exact houter
    _ = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h p := by
      exact MeasureTheory.setIntegral_congr_set
        (MeasureTheory.Measure.set_prod_ae_eq
          MeasureTheory.Ioc_ae_eq_Icc MeasureTheory.Ioc_ae_eq_Icc)
end P_tIII_3_0e
alias tIII_3_0e := P_tIII_3_0e.tIII_3_0e

/- III.3.0f: Bounds for the integral over a small rectangle -/
namespace P_tIII_3_0f
theorem tIII_3_0f (x x' y y' m M : ℝ) (hx : x ≤ x') (hy : y ≤ y') (h : ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Ioc x x' ×ˢ Set.Ioc y y')) (hb : ∀ p ∈ Set.Ioc x x' ×ˢ Set.Ioc y y', m ≤ h p ∧ h p ≤ M) : m * ((x' - x) * (y' - y)) ≤ ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', h p ∧ ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', h p ≤ M * ((x' - x) * (y' - y)) := by
  -- The rectangle's volume is the product of its side lengths.
  have hvol : MeasureTheory.volume (Set.Ioc x x' ×ˢ Set.Ioc y y') =
      ENNReal.ofReal (x' - x) * ENNReal.ofReal (y' - y) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc]
  -- The real-valued volume equals the product of the side lengths.
  have hvolr : (MeasureTheory.volume (Set.Ioc x x' ×ˢ Set.Ioc y y')).toReal =
      (x' - x) * (y' - y) := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]
  -- The rectangle has finite volume.
  have hfin : MeasureTheory.volume (Set.Ioc x x' ×ˢ Set.Ioc y y') ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- The rectangle is measurable.
  have hmeas : MeasurableSet (Set.Ioc x x' ×ˢ Set.Ioc y y') := by
    exact measurableSet_Ioc.prod measurableSet_Ioc
  -- The lower constant is integrable on the rectangle.
  have hm : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ => m)
      (Set.Ioc x x' ×ˢ Set.Ioc y y') := by
    first
    | exact MeasureTheory.integrableOn_const hfin
    | exact MeasureTheory.integrableOn_const (Or.inl hfin)
    | exact (MeasureTheory.integrableOn_const_iff).2 (Or.inr (lt_top_iff_ne_top.2 hfin))
  -- The upper constant is integrable on the rectangle.
  have hM : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ => M)
      (Set.Ioc x x' ×ˢ Set.Ioc y y') := by
    first
    | exact MeasureTheory.integrableOn_const hfin
    | exact MeasureTheory.integrableOn_const (Or.inl hfin)
    | exact (MeasureTheory.integrableOn_const_iff).2 (Or.inr (lt_top_iff_ne_top.2 hfin))
  -- Integrating the lower constant bounds the integral of h from below.
  have hlo : (∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', m) ≤
      ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', h p :=
    MeasureTheory.setIntegral_mono_on hm hh hmeas (fun p hp => (hb p hp).1)
  -- The integral of h is bounded above by the integral of the upper constant.
  have hhi : (∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', h p) ≤
      ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', M :=
    MeasureTheory.setIntegral_mono_on hh hM hmeas (fun p hp => (hb p hp).2)
  -- The lower constant's integral is its value times the rectangle's area.
  have hconstm : (∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', m) =
      m * ((x' - x) * (y' - y)) := by
    first
    | (rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, hvolr]; ring)
    | (simp [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, hvolr]; ring)
    | simp [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, hvolr, mul_comm]
  -- The upper constant's integral is its value times the rectangle's area.
  have hconstM : (∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y', M) =
      M * ((x' - x) * (y' - y)) := by
    first
    | (rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, hvolr]; ring)
    | (simp [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, hvolr]; ring)
    | simp [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, hvolr, mul_comm]
  -- Combine the bounds with the constant integrals.
  constructor
  · rw [← hconstm]
    exact hlo
  · rw [← hconstM]
    exact hhi
end P_tIII_3_0f
alias tIII_3_0f := P_tIII_3_0f.tIII_3_0f

/- III.3.0g: Bounded measurable functions are integrable on a rectangle -/
namespace P_tIII_3_0g
theorem tIII_3_0g (a b c d : ℝ) (g : ℝ → ℝ → ℝ) (hb : Bdd2 a b c d g) (hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d))) : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
  obtain ⟨K, hK⟩ := hb
  -- The rectangle has finite volume because it is compact.
  have hfinite : MeasureTheory.volume (Set.Icc a b ×ˢ Set.Icc c d) < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  -- The restricted measure on the rectangle is finite, since its total mass is the volume of the rectangle.
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact hfinite
  -- The norm is bounded almost everywhere on the restricted rectangle.
  have hbound :
      ∀ᵐ p ∂MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d),
        ‖g p.1 p.2‖ ≤ K := by
    exact MeasureTheory.ae_restrict_of_forall_mem
      (isCompact_Icc.prod isCompact_Icc).measurableSet
      (fun p hp => by
        have hp' : p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d := by
          change p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d
          exact hp
        simpa [Real.norm_eq_abs] using hK p.1 hp'.1 p.2 hp'.2)
  -- The constant bound K is integrable on the finite-measure rectangle.
  have hint : MeasureTheory.Integrable (fun _ : ℝ × ℝ => K)
      (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d)) :=
    MeasureTheory.integrable_const K
  -- A function dominated a.e. by an integrable function, and a.e. strongly measurable, is integrable.
  exact MeasureTheory.Integrable.mono' hint hm hbound
end P_tIII_3_0g
alias tIII_3_0g := P_tIII_3_0g.tIII_3_0g

/- III.3.0b: Darboux sums bound the Lebesgue integral over a rectangle -/
namespace P_tIII_3_0b
theorem tIII_3_0b (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (g : ℝ → ℝ → ℝ) (hb : Bdd2 a b c d g) (hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d))) (P : Partition a b) (Q : Partition c d) : lowerSum2 g P Q ≤ ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2 ∧ ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2 ≤ upperSum2 g P Q := by
  -- The function is integrable on the whole rectangle.
  have hint : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    tIII_3_0g a b c d g hb hm
  -- The sum of the cell integrals equals the integral over the rectangle.
  have hdecomp : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
      (∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), g p.1 p.2)
      = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2 :=
    tIII_3_0e a b c d P Q (fun p : ℝ × ℝ => g p.1 p.2) hint
  -- Extract the uniform bound K on the rectangle.
  obtain ⟨K, hK⟩ := hb
  -- Each cell integral lies between the cell's inf and sup times the cell area.
  have cellEst (x y : ℝ) (hx : x ∈ P.points.erase b) (hy : y ∈ Q.points.erase d) :
      sInf (vals2 g x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y))
        ≤ (∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), g p.1 p.2)
      ∧ (∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), g p.1 p.2)
        ≤ sSup (vals2 g x (P.next x) y (Q.next y)) * ((P.next x - x) * (Q.next y - y)) := by
    -- The successor points give the cell's endpoints and their order.
    have hxnext := t6_0_1 a b P x hx
    have hynext := t6_0_1 c d Q y hy
    -- The current partition points lie in their intervals.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    have hxrange := P.subset x hxmem
    have hyrange := Q.subset y hymem
    -- The cell lies inside the original rectangle.
    have hsubset : Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ⊆
        Set.Icc a b ×ˢ Set.Icc c d := by
      intro p hp
      rcases hp with ⟨hp₁, hp₂⟩
      exact ⟨⟨le_trans hxrange.1 (le_of_lt hp₁.1),
        le_trans hp₁.2 hxnext.2.2.1⟩,
        ⟨le_trans hyrange.1 (le_of_lt hp₂.1),
          le_trans hp₂.2 hynext.2.2.1⟩⟩
    -- Integrability on the rectangle restricts to the cell.
    have hcellint : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2)
        (Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y)) :=
      hint.mono_set hsubset
    -- Values of g on the cell are bounded by K.
    have hvalbound (z : ℝ) (hz : z ∈ vals2 g x (P.next x) y (Q.next y)) :
        -K ≤ z ∧ z ≤ K := by
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      have huRect : u ∈ Set.Icc a b :=
        ⟨le_trans hxrange.1 hu.1, le_trans hu.2 hxnext.2.2.1⟩
      have hvRect : v ∈ Set.Icc c d :=
        ⟨le_trans hyrange.1 hv.1, le_trans hv.2 hynext.2.2.1⟩
      exact abs_le.mp (hK u huRect v hvRect)
    -- Each value of g on the cell belongs to the set of cell values.
    have hpointmem (p : ℝ × ℝ)
        (hp : p ∈ Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y)) :
        g p.1 p.2 ∈ vals2 g x (P.next x) y (Q.next y) := by
      rcases hp with ⟨hp₁, hp₂⟩
      exact ⟨p.1, ⟨le_of_lt hp₁.1, hp₁.2⟩,
        p.2, ⟨le_of_lt hp₂.1, hp₂.2⟩, rfl⟩
    -- The infimum and supremum bound each value on the cell.
    have hcellbounds (p : ℝ × ℝ)
        (hp : p ∈ Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y)) :
        sInf (vals2 g x (P.next x) y (Q.next y)) ≤ g p.1 p.2 ∧
        g p.1 p.2 ≤ sSup (vals2 g x (P.next x) y (Q.next y)) := by
      have hmem := hpointmem p hp
      have hbelow : BddBelow (vals2 g x (P.next x) y (Q.next y)) :=
        ⟨-K, fun z hz => (hvalbound z hz).1⟩
      have habove : BddAbove (vals2 g x (P.next x) y (Q.next y)) :=
        ⟨K, fun z hz => (hvalbound z hz).2⟩
      exact ⟨csInf_le hbelow hmem, le_csSup habove hmem⟩
    -- The cell endpoints are in the right order.
    have hxle : x ≤ P.next x := le_of_lt hxnext.2.1
    have hyle : y ≤ Q.next y := le_of_lt hynext.2.1
    -- The cell estimate from the integral bound on a rectangle.
    exact tIII_3_0f x (P.next x) y (Q.next y)
      (sInf (vals2 g x (P.next x) y (Q.next y)))
      (sSup (vals2 g x (P.next x) y (Q.next y)))
      hxle hyle (fun p : ℝ × ℝ => g p.1 p.2) hcellint
      (fun p hp => hcellbounds p hp)
  -- The lower Darboux sum is at most the sum of cell integrals.
  have hlower : lowerSum2 g P Q ≤ ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
      (∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), g p.1 p.2) := by
    unfold lowerSum2
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    exact (cellEst x y hx hy).1
  -- The sum of cell integrals is at most the upper Darboux sum.
  have hupper : ∑ x ∈ P.points.erase b, ∑ y ∈ Q.points.erase d,
      (∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y), g p.1 p.2) ≤ upperSum2 g P Q := by
    unfold upperSum2
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    exact (cellEst x y hx hy).2
  -- Replace the rectangle integral by the sum of cell integrals and conclude.
  rw [← hdecomp]
  exact ⟨hlower, hupper⟩
end P_tIII_3_0b
alias tIII_3_0b := P_tIII_3_0b.tIII_3_0b

/- III.3.0c: The double integral is the Lebesgue integral -/
namespace P_tIII_3_0c
theorem tIII_3_0c (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (g : ℝ → ℝ → ℝ) (hg : Integrable2 a b c d g) (hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d))) : integral2 a b c d g = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2 := by
  change lowerInt2 a b c d g = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2
  -- A two-point partition exists in each coordinate.
  let P : Partition a b := {
    points := {a, b}
    left_mem := by simp
    right_mem := by simp
    subset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> constructor <;> linarith
  }
  let Q : Partition c d := {
    points := {c, d}
    left_mem := by simp
    right_mem := by simp
    subset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> constructor <;> linarith
  }
  -- The set of partition pairs is nonempty.
  letI : Nonempty (Partition a b × Partition c d) := ⟨(P, Q)⟩
  -- Every lower sum is bounded above by the Lebesgue integral.
  have hlow : lowerInt2 a b c d g ≤ ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2 := by
    unfold lowerInt2
    apply ciSup_le
    intro p
    exact (tIII_3_0b a b c d hab hcd g hg.1 hm p.1 p.2).1
  -- The Lebesgue integral is bounded above by every upper sum.
  have hup : (∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2) ≤ upperInt2 a b c d g := by
    unfold upperInt2
    apply le_ciInf
    intro p
    exact (tIII_3_0b a b c d hab hcd g hg.1 hm p.1 p.2).2
  -- Equality of the lower and upper integrals gives the reverse bound.
  have hrev : (∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2) ≤ lowerInt2 a b c d g := by
    calc
      (∫ p in Set.Icc a b ×ˢ Set.Icc c d, g p.1 p.2) ≤ upperInt2 a b c d g := hup
      _ = lowerInt2 a b c d g := hg.2.symm
  exact le_antisymm hlow hrev
end P_tIII_3_0c
alias tIII_3_0c := P_tIII_3_0c.tIII_3_0c

/- III.3.0k: Splitting a box in the third direction -/
namespace P_tIII_3_0k
theorem tIII_3_0k (x x' y y' a₃ b₃ : ℝ) (R : Partition a₃ b₃) (h : ℝ × ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc a₃ b₃)) : ∑ z ∈ R.points.erase b₃, ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z (R.next z), h p = ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc a₃ b₃, h p := by
  -- The set of points in the slab between z and z' is the box with third side (z, z'].
  have hs : ∀ z z' : ℝ, {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ (Set.univ : Set ℝ) ∧ z < p.2.2 ∧ p.2.2 ≤ z'} =
      Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z' := by
    intro z z'
    ext p
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_univ, Set.mem_setOf_eq]
    tauto
  -- The integrability hypothesis is stated on the box (a₃, b₃], which is the slab set for a₃ and b₃.
  have hh' : MeasureTheory.IntegrableOn h
      {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ (Set.univ : Set ℝ) ∧
        a₃ < p.2.2 ∧ p.2.2 ≤ b₃} := by
    simpa only [hs a₃ b₃] using hh
  -- The base set S = (x, x'] × (y, y'] × ℝ is measurable.
  have hS : MeasurableSet (Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ)
  -- Apply the one-dimensional partition identity along the third coordinate.
  have hsplit := tIII_3_0a MeasureTheory.volume a₃ b₃ R
    (fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop)
    (Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ (Set.univ : Set ℝ)) hS h hh'
  -- Rewrite each slab set in the partition identity as a box and conclude.
  simpa only [hs] using hsplit
end P_tIII_3_0k
alias tIII_3_0k := P_tIII_3_0k.tIII_3_0k

/- III.3.0l: Splitting a box in the second direction -/
namespace P_tIII_3_0l
theorem tIII_3_0l (x x' a₂ b₂ a₃ b₃ : ℝ) (Q : Partition a₂ b₂) (h : ℝ × ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Ioc x x' ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃)) : ∑ y ∈ Q.points.erase b₂, ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc a₃ b₃, h p = ∫ p in Set.Ioc x x' ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p := by
  -- The strip condition on the second coordinate describes the corresponding box.
  have hs : ∀ z z' : ℝ, {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃ ∧ z < p.2.1 ∧ p.2.1 ≤ z'} = Set.Ioc x x' ×ˢ Set.Ioc z z' ×ˢ Set.Ioc a₃ b₃ := by
    intro z z'
    ext p
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_univ, Set.mem_setOf_eq, true_and]
    tauto
  -- The slicing set is measurable.
  have hS : MeasurableSet (Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃) := by
    exact measurableSet_Ioc.prod ((MeasurableSet.univ).prod measurableSet_Ioc)
  -- Integrability on the strip {a₂ < p.2.1 ≤ b₂} follows from integrability on the box.
  have hhh : MeasureTheory.IntegrableOn h {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃ ∧ a₂ < p.2.1 ∧ p.2.1 ≤ b₂} MeasureTheory.volume := by
    rw [hs a₂ b₂]
    exact hh
  -- Slice the integral along the second coordinate (the earlier slicing theorem).
  have hsplit : ∑ y ∈ Q.points.erase b₂, ∫ p in {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃ ∧ y < p.2.1 ∧ p.2.1 ≤ Q.next y}, h p ∂MeasureTheory.volume = ∫ p in {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃ ∧ a₂ < p.2.1 ∧ p.2.1 ≤ b₂}, h p ∂MeasureTheory.volume :=
    tIII_3_0a MeasureTheory.volume a₂ b₂ Q (fun p : ℝ × ℝ × ℝ => p.2.1) (by fun_prop)
      (Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃) hS h hhh
  -- Replace each slice set by the corresponding box, term by term in the sum.
  have hsum : ∑ y ∈ Q.points.erase b₂, ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc a₃ b₃, h p ∂MeasureTheory.volume = ∑ y ∈ Q.points.erase b₂, ∫ p in {p : ℝ × ℝ × ℝ | p ∈ Set.Ioc x x' ×ˢ (Set.univ : Set ℝ) ×ˢ Set.Ioc a₃ b₃ ∧ y < p.2.1 ∧ p.2.1 ≤ Q.next y}, h p ∂MeasureTheory.volume :=
    Finset.sum_congr rfl (fun y _ => by rw [← hs y (Q.next y)])
  -- Combine the slicing identity with the box identity for the full range.
  rw [hsum, hsplit, hs a₂ b₂]
end P_tIII_3_0l
alias tIII_3_0l := P_tIII_3_0l.tIII_3_0l

/- III.3.0m: Splitting a box in the first direction -/
namespace P_tIII_3_0m
theorem tIII_3_0m (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (P : Partition a₁ b₁) (h : ℝ × ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃)) : ∑ x ∈ P.points.erase b₁, ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p = ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p := by
  let S : Set (ℝ × ℝ × ℝ) :=
    Set.univ ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃
  -- The auxiliary sets describe the box after restricting its first coordinate.
  have hs (z z' : ℝ) :
      {p : ℝ × ℝ × ℝ | p ∈ S ∧ z < p.1 ∧ p.1 ≤ z'} =
        Set.Ioc z z' ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃ := by
    ext p
    simp only [S, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, Set.mem_setOf_eq]
    tauto
  -- The auxiliary set is measurable.
  have hS : MeasurableSet S := by
    dsimp [S]
    measurability
  -- The given integrability hypothesis is the integrability required on the full box.
  have hh' :
      MeasureTheory.IntegrableOn h
        {p : ℝ × ℝ × ℝ | p ∈ S ∧ a₁ < p.1 ∧ p.1 ≤ b₁} := by
    simpa only [hs a₁ b₁] using hh
  -- Apply the one-dimensional splitting theorem to the first coordinate.
  have hmain :=
    tIII_3_0a MeasureTheory.volume a₁ b₁ P
      (fun p : ℝ × ℝ × ℝ => p.1) (by fun_prop) S hS h hh'
  simpa only [hs] using hmain
end P_tIII_3_0m
alias tIII_3_0m := P_tIII_3_0m.tIII_3_0m

/- III.3.0n: The integral over a closed box -/
namespace P_tIII_3_0n
theorem tIII_3_0n (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h : ℝ × ℝ × ℝ → ℝ) : ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, h p = ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p := by
  -- Each closed interval agrees with the matching half-open interval up to a null set, since ℝ has no atoms.
  have hI : ∀ c d : ℝ, Set.Icc c d =ᵐ[MeasureTheory.volume] Set.Ioc c d :=
    fun c d => MeasureTheory.Ioc_ae_eq_Icc.symm
  -- Write the volume on ℝ × ℝ × ℝ as the iterated product measure.
  simp only [MeasureTheory.Measure.volume_eq_prod]
  -- Reduce the integral equality to equality of the two sets up to a null set.
  apply MeasureTheory.setIntegral_congr_set
  -- The product of almost-everywhere equal factors is almost-everywhere equal, applied twice.
  exact MeasureTheory.Measure.set_prod_ae_eq (hI a₁ b₁)
    (MeasureTheory.Measure.set_prod_ae_eq (hI a₂ b₂) (hI a₃ b₃))
end P_tIII_3_0n
alias tIII_3_0n := P_tIII_3_0n.tIII_3_0n

/- III.3.0h: Splitting a triple integral along a grid -/
namespace P_tIII_3_0h
theorem tIII_3_0h (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) (h : ℝ × ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) : ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃, ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z), h p = ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, h p := by
  -- Replace the closed-box integral by the integral over the half-open box.
  rw [tIII_3_0n]
  calc
    _ = ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂,
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc a₃ b₃, h p := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      -- For fixed x, y, the inner sum over z collapses to the integral over the full third interval.
      have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
      have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
      -- The small intervals (x, next x] and (y, next y] lie in [a₁, b₁] and [a₂, b₂].
      have hxnext := t6_0_1 a₁ b₁ P x hx
      have hynext := t6_0_1 a₂ b₂ Q y hy
      have hix : Set.Ioc x (P.next x) ⊆ Set.Icc a₁ b₁ := by
        intro t ht
        exact ⟨le_trans (P.subset x hxmem).1 (le_of_lt ht.1),
          le_trans ht.2 hxnext.2.2.1⟩
      have hiy : Set.Ioc y (Q.next y) ⊆ Set.Icc a₂ b₂ := by
        intro t ht
        exact ⟨le_trans (Q.subset y hymem).1 (le_of_lt ht.1),
          le_trans ht.2 hynext.2.2.1⟩
      exact tIII_3_0k x (P.next x) y (Q.next y) a₃ b₃ R h
        (hh.mono_set (Set.prod_mono hix
          (Set.prod_mono hiy Set.Ioc_subset_Icc_self)))
    _ = ∑ x ∈ P.points.erase b₁,
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p := by
      apply Finset.sum_congr rfl
      intro x hx
      -- For fixed x, the sum over y collapses to the integral over the full second interval.
      have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
      have hxnext := t6_0_1 a₁ b₁ P x hx
      have hix : Set.Ioc x (P.next x) ⊆ Set.Icc a₁ b₁ := by
        intro t ht
        exact ⟨le_trans (P.subset x hxmem).1 (le_of_lt ht.1),
          le_trans ht.2 hxnext.2.2.1⟩
      exact tIII_3_0l x (P.next x) a₂ b₂ a₃ b₃ Q h
        (hh.mono_set (Set.prod_mono hix
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
    _ = ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₃ b₃, h p := by
      -- The outer sum collapses to the integral over the full half-open box.
      exact tIII_3_0m a₁ b₁ a₂ b₂ a₃ b₃ P h
        (hh.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
end P_tIII_3_0h
alias tIII_3_0h := P_tIII_3_0h.tIII_3_0h

/- III.3.0i: Bounds for the integral over a small box -/
namespace P_tIII_3_0i
theorem tIII_3_0i (x x' y y' z z' m M : ℝ) (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (h : ℝ × ℝ × ℝ → ℝ) (hh : MeasureTheory.IntegrableOn h (Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z')) (hb : ∀ p ∈ Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z', m ≤ h p ∧ h p ≤ M) : m * ((x' - x) * (y' - y) * (z' - z)) ≤ ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z', h p ∧ ∫ p in Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z', h p ≤ M * ((x' - x) * (y' - y) * (z' - z)) := by
  let s : Set (ℝ × ℝ × ℝ) :=
    Set.Ioc x x' ×ˢ Set.Ioc y y' ×ˢ Set.Ioc z z'
  let V : ℝ := (x' - x) * (y' - y) * (z' - z)
  -- The volume of the box is the product of its side lengths (as an extended real).
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) s =
      ENNReal.ofReal V := by
    simp only [s, V, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_prod, Real.volume_Ioc]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hy), ← ENNReal.ofReal_mul (sub_nonneg.mpr hx)]
    congr 1
    ring
  -- The product of the side lengths is nonnegative.
  have hV : 0 ≤ V := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (sub_nonneg.mpr hz)
  -- The real-valued volume of the box is the product of its side lengths.
  have hreal :
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).real s = V := by
    rw [MeasureTheory.Measure.real, hvol, ENNReal.toReal_ofReal hV]
  -- The box has finite volume.
  have hfinite : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) s < ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_lt_top
  -- The lower constant function is integrable on the box.
  have hmInt : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ × ℝ => m) s := by
    exact MeasureTheory.integrableOn_const (ne_of_lt hfinite)
  -- The upper constant function is integrable on the box.
  have hMInt : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ × ℝ => M) s := by
    exact MeasureTheory.integrableOn_const (ne_of_lt hfinite)
  -- The integral of the lower constant is its value times the box volume.
  have hmconst :
      ∫ p in s, (fun _ : ℝ × ℝ × ℝ => m) p = V * m := by
    show ∫ p in s, m = V * m
    rw [MeasureTheory.setIntegral_const, hreal, smul_eq_mul]
  -- The integral of the upper constant is its value times the box volume.
  have hMconst :
      ∫ p in s, (fun _ : ℝ × ℝ × ℝ => M) p = V * M := by
    show ∫ p in s, M = V * M
    rw [MeasureTheory.setIntegral_const, hreal, smul_eq_mul]
  -- The lower constant function is bounded by the given function on the box.
  have hlow :
      (∫ p in s, (fun _ : ℝ × ℝ × ℝ => m) p) ≤ ∫ p in s, h p := by
    apply MeasureTheory.setIntegral_mono_on hmInt hh
      (MeasurableSet.prod measurableSet_Ioc
        (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc))
    intro p hp
    exact (hb p hp).1
  -- The given function is bounded by the upper constant function on the box.
  have hupp :
      (∫ p in s, h p) ≤ ∫ p in s, (fun _ : ℝ × ℝ × ℝ => M) p := by
    apply MeasureTheory.setIntegral_mono_on hh hMInt
      (MeasurableSet.prod measurableSet_Ioc
        (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc))
    intro p hp
    exact (hb p hp).2
  constructor
  · -- The lower bound: m times the volume is at most the integral.
    calc
      m * V = ∫ p in s, (fun _ : ℝ × ℝ × ℝ => m) p := by
        rw [hmconst]
        ring
      _ ≤ ∫ p in s, h p := hlow
  · -- The upper bound: the integral is at most M times the volume.
    calc
      ∫ p in s, h p ≤ ∫ p in s, (fun _ : ℝ × ℝ × ℝ => M) p := hupp
      _ = M * V := by
        rw [hMconst]
        ring
end P_tIII_3_0i
alias tIII_3_0i := P_tIII_3_0i.tIII_3_0i

/- III.3.0j: Triple Darboux sums bound the Lebesgue integral -/
namespace P_tIII_3_0j
theorem tIII_3_0j (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (hb : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |g x y z| ≤ K) (hh : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : lowerSum3 g P Q R ≤ ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g p.1 p.2.1 p.2.2 ∧ ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g p.1 p.2.1 p.2.2 ≤ upperSum3 g P Q R := by
  -- Unpack the uniform bound K on the box.
  obtain ⟨K, hK⟩ := hb
  -- Each cell integral lies between its lower and upper Darboux terms.
  have cell : ∀ x y z : ℝ, x ∈ P.points.erase b₁ → y ∈ Q.points.erase b₂ →
      z ∈ R.points.erase b₃ →
      sInf (vals3 g x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ≤
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z), g p.1 p.2.1 p.2.2 ∧
      ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z), g p.1 p.2.1 p.2.2 ≤
        sSup (vals3 g x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    intro x y z hx hy hz
    -- Basic facts about the grid points and their successors.
    obtain ⟨_, hxlt, hxub, _⟩ := t6_0_1 a₁ b₁ P x hx
    obtain ⟨_, hylt, hyub, _⟩ := t6_0_1 a₂ b₂ Q y hy
    obtain ⟨_, hzlt, hzub, _⟩ := t6_0_1 a₃ b₃ R z hz
    have hxa : a₁ ≤ x := (P.subset x (Finset.mem_erase.mp hx).2).1
    have hya : a₂ ≤ y := (Q.subset y (Finset.mem_erase.mp hy).2).1
    have hza : a₃ ≤ z := (R.subset z (Finset.mem_erase.mp hz).2).1
    -- The closed cell lies inside the big box.
    have hsubx : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a₁ b₁ :=
      fun u hu => ⟨le_trans hxa hu.1, le_trans hu.2 hxub⟩
    have hsuby : ∀ v ∈ Set.Icc y (Q.next y), v ∈ Set.Icc a₂ b₂ :=
      fun v hv => ⟨le_trans hya hv.1, le_trans hv.2 hyub⟩
    have hsubz : ∀ w ∈ Set.Icc z (R.next z), w ∈ Set.Icc a₃ b₃ :=
      fun w hw => ⟨le_trans hza hw.1, le_trans hw.2 hzub⟩
    -- The half-open cell is contained in the big box.
    have hcellsub : Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z) ⊆
        Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃ := by
      intro p hp
      simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Icc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hp
      exact ⟨⟨le_trans hxa h1.le, le_trans h2 hxub⟩,
        ⟨le_trans hya h3.le, le_trans h4 hyub⟩,
        ⟨le_trans hza h5.le, le_trans h6 hzub⟩⟩
    -- The integrand is integrable on the cell.
    have hcellInt : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
        (Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z)) :=
      hh.mono_set hcellsub
    -- Every value of g on the closed cell is bounded by K.
    have hvals : ∀ r ∈ vals3 g x (P.next x) y (Q.next y) z (R.next z), -K ≤ r ∧ r ≤ K := by
      intro r hr
      obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := hr
      exact abs_le.mp (hK u (hsubx u hu) v (hsuby v hv) w (hsubz w hw))
    -- The value set is bounded below and above.
    have hbdd_below : BddBelow (vals3 g x (P.next x) y (Q.next y) z (R.next z)) :=
      ⟨-K, fun r hr => (hvals r hr).1⟩
    have habove : BddAbove (vals3 g x (P.next x) y (Q.next y) z (R.next z)) :=
      ⟨K, fun r hr => (hvals r hr).2⟩
    -- The value set is nonempty, since the corner point gives a value.
    have hnon : (vals3 g x (P.next x) y (Q.next y) z (R.next z)).Nonempty :=
      ⟨g x y z, x, ⟨le_refl x, hxlt.le⟩, y, ⟨le_refl y, hylt.le⟩,
        z, ⟨le_refl z, hzlt.le⟩, rfl⟩
    -- Each point of the cell has its value between the infimum and supremum.
    have hpt : ∀ p ∈ Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z),
        sInf (vals3 g x (P.next x) y (Q.next y) z (R.next z)) ≤ g p.1 p.2.1 p.2.2 ∧
        g p.1 p.2.1 p.2.2 ≤ sSup (vals3 g x (P.next x) y (Q.next y) z (R.next z)) := by
      intro p hp
      simp only [Set.mem_prod, Set.mem_Ioc] at hp
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hp
      have hmem : g p.1 p.2.1 p.2.2 ∈ vals3 g x (P.next x) y (Q.next y) z (R.next z) :=
        ⟨p.1, ⟨h1.le, h2⟩, p.2.1, ⟨h3.le, h4⟩, p.2.2, ⟨h5.le, h6⟩, rfl⟩
      exact ⟨csInf_le hbdd_below hmem, le_csSup habove hmem⟩
    -- Apply the one-cell bound with the infimum and supremum as m and M.
    exact tIII_3_0i x (P.next x) y (Q.next y) z (R.next z)
      (sInf (vals3 g x (P.next x) y (Q.next y) z (R.next z)))
      (sSup (vals3 g x (P.next x) y (Q.next y) z (R.next z)))
      hxlt.le hylt.le hzlt.le (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) hcellInt hpt
  -- The lower Darboux sum is at most the sum of the cell integrals.
  have hlow : lowerSum3 g P Q R ≤
      ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z), g p.1 p.2.1 p.2.2 := by
    unfold lowerSum3
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cell x y z hx hy hz).1
  -- The sum of the cell integrals is at most the upper Darboux sum.
  have hup :
      ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
        ∫ p in Set.Ioc x (P.next x) ×ˢ Set.Ioc y (Q.next y) ×ˢ Set.Ioc z (R.next z), g p.1 p.2.1 p.2.2 ≤
      upperSum3 g P Q R := by
    unfold upperSum3
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cell x y z hx hy hz).2
  -- The cell integrals add up to the integral over the whole box.
  have key := tIII_3_0h a₁ b₁ a₂ b₂ a₃ b₃ P Q R
    (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) hh
  exact ⟨le_trans hlow (le_of_eq key), le_trans (le_of_eq key.symm) hup⟩
end P_tIII_3_0j
alias tIII_3_0j := P_tIII_3_0j.tIII_3_0j

/- III.3.0d: The triple integral is the Lebesgue integral -/
namespace P_tIII_3_0d
theorem tIII_3_0d (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (g : ℝ → ℝ → ℝ → ℝ) (hb : ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |g x y z| ≤ K) (hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃))) (I : ℝ) (hI : HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ g I) : I = ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g p.1 p.2.1 p.2.2 := by
  classical
  obtain ⟨K, hK⟩ := hb
  -- The rectangular box is compact, so it has finite volume.
  have hcompact : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hfinite : MeasureTheory.volume (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) ≠ ⊤ :=
    ne_of_lt hcompact.measure_lt_top
  -- The box is a measurable set.
  have hmeas : MeasurableSet (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  -- The integrand is bounded by max K 0 almost everywhere on the box.
  have hbounded : ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)),
      ‖g p.1 p.2.1 p.2.2‖ ≤ max K 0 := by
    rw [MeasureTheory.ae_restrict_iff' hmeas]
    filter_upwards with p hp
    obtain ⟨x, y, z⟩ := p
    simp only [Set.mem_prod] at hp
    obtain ⟨hx, hy, hz⟩ := hp
    show ‖g x y z‖ ≤ max K 0
    rw [Real.norm_eq_abs]
    exact le_trans (hK x hx y hy z hz) (le_max_left K 0)
  -- The restricted measure is finite, and the integrand is bounded and measurable,
  -- so it is integrable on the box.
  have hh : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr hfinite⟩
    show MeasureTheory.Integrable _ _
    first
    | exact ⟨hm, MeasureTheory.hasFiniteIntegral_of_bounded hbounded⟩
    | exact MeasureTheory.Integrable.of_bound hm (max K 0) hbounded
    | exact ⟨hm, MeasureTheory.hasFiniteIntegral_of_bounded (C := max K 0) hbounded⟩
  -- The Lebesgue integral J lies between every lower and every upper sum.
  set J : ℝ := ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g p.1 p.2.1 p.2.2 with hJdef
  have hlow : ∀ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃),
      lowerSum3 g P Q R ≤ J ∧ J ≤ upperSum3 g P Q R :=
    fun P Q R => tIII_3_0j a₁ b₁ a₂ b₂ a₃ b₃ g ⟨K, hK⟩ hh P Q R
  -- Suppose I ≠ J; then their distance is positive.
  by_contra hne
  have hpos : 0 < |I - J| := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Choose a grid whose upper and lower sums are closer than that distance.
  obtain ⟨P, Q, R, hgap⟩ := hI.2 |I - J| hpos
  -- Both I and J lie between the same lower and upper sums.
  obtain ⟨hL1, hU1⟩ := hI.1 P Q R
  obtain ⟨hL2, hU2⟩ := hlow P Q R
  -- So the distance |I - J| is at most the gap between the sums.
  have key : |I - J| ≤ upperSum3 g P Q R - lowerSum3 g P Q R := by
    rw [abs_le]
    constructor <;> linarith
  -- This contradicts the choice of the grid.
  linarith
end P_tIII_3_0d
alias tIII_3_0d := P_tIII_3_0d.tIII_3_0d

/- III.3.1g: Linear approximation with continuous partial derivatives -/
namespace P_tIII_3_1g
theorem tIII_3_1g (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Xu Xv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (u v : ℝ) (h : (u, v) ∈ V) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ s t, |s - u| < δ → |t - v| < δ → |X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v)| ≤ ε * (|s - u| + |t - v|) := by
  -- A point between two endpoints stays within their distance.
  have hbetween (a b z : ℝ) (hz₁ : min a b ≤ z) (hz₂ : z ≤ max a b) :
      |z - a| ≤ |b - a| := by
    rcases le_total a b with hab | hba
    · have hm : min a b = a := min_eq_left hab
      have hM : max a b = b := max_eq_right hab
      rw [hm] at hz₁
      rw [hM] at hz₂
      rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
      constructor <;> linarith
    · have hm : min a b = b := min_eq_right hba
      have hM : max a b = a := max_eq_left hba
      rw [hm] at hz₁
      rw [hM] at hz₂
      rw [abs_of_nonpos (sub_nonpos.mpr hba), abs_le]
      constructor <;> linarith
  -- Take the open-set radius and the two continuity radii.
  obtain ⟨r, hr, hopen⟩ := hV u v h
  obtain ⟨dXu, hdXu, hcontXu⟩ := (hX u v h).2.2.1 ε hε
  obtain ⟨dXv, hdXv, hcontXv⟩ := (hX u v h).2.2.2 ε hε
  -- Choose one radius δ below all three radii.
  obtain ⟨δ, hδpos, hδr, hδXu, hδXv⟩ :
      ∃ δ > 0, δ ≤ r ∧ δ ≤ dXu ∧ δ ≤ dXv :=
    ⟨min r (min dXu dXv), lt_min hr (lt_min hdXu hdXv), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  refine ⟨δ, hδpos, ?_⟩
  intro s t hs ht
  -- First mean value step: move from u to s in the first variable.
  obtain ⟨ξ, hξ₁, hξ₂, hmean₁⟩ :=
    tII_6_0m (fun z => X z t) (fun z => Xu z t) u s (by
      intro q hq₁ hq₂
      have hqdist : |q - u| ≤ |s - u| := hbetween u s q hq₁ hq₂
      have hqclose : |q - u| < r :=
        lt_of_le_of_lt hqdist (lt_of_lt_of_le hs hδr)
      have htclose : |t - v| < r := lt_of_lt_of_le ht hδr
      have hqmem : (q, t) ∈ V := hopen q t hqclose htclose
      exact (hX q t hqmem).1)
  -- Second mean value step: move from v to t in the second variable.
  obtain ⟨ζ, hζ₁, hζ₂, hmean₂⟩ :=
    tII_6_0m (fun z => X u z) (fun z => Xv u z) v t (by
      intro q hq₁ hq₂
      have hqdist : |q - v| ≤ |t - v| := hbetween v t q hq₁ hq₂
      have hqclose : |q - v| < r :=
        lt_of_le_of_lt hqdist (lt_of_lt_of_le ht hδr)
      have huclose : |u - u| < r := by simpa using hr
      have hqmem : (u, q) ∈ V := hopen u q huclose hqclose
      exact (hX u q hqmem).2.1)
  -- Restate both mean value identities in beta-reduced form.
  have e1 : X s t - X u t = Xu ξ t * (s - u) := hmean₁
  have e2 : X u t - X u v = Xv u ζ * (t - v) := hmean₂
  -- The intermediate points lie within the continuity radii.
  have hξclose : |ξ - u| < dXu :=
    lt_of_le_of_lt (hbetween u s ξ hξ₁ hξ₂) (lt_of_lt_of_le hs hδXu)
  have htXuclose : |t - v| < dXu := lt_of_lt_of_le ht hδXu
  have hζclose : |ζ - v| < dXv :=
    lt_of_le_of_lt (hbetween v t ζ hζ₁ hζ₂) (lt_of_lt_of_le ht hδXv)
  have huXvclose : |u - u| < dXv := by simpa using hdXv
  -- The partial derivatives are within ε at the intermediate points.
  have hXuclose : |Xu ξ t - Xu u v| < ε := hcontXu ξ t hξclose htXuclose
  have hXvclose : |Xv u ζ - Xv u v| < ε := hcontXv u ζ huXvclose hζclose
  -- Algebraic identity: the error is a sum of the two mean value remainders.
  have hdecomp :
      X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v) =
        (Xu ξ t - Xu u v) * (s - u) + (Xv u ζ - Xv u v) * (t - v) := by
    linear_combination e1 + e2
  -- Bound the error term by ε times the coordinate distances.
  calc
    |X s t - X u v - Xu u v * (s - u) - Xv u v * (t - v)| =
        |(Xu ξ t - Xu u v) * (s - u) + (Xv u ζ - Xv u v) * (t - v)| :=
      congrArg abs hdecomp
    _ ≤ |(Xu ξ t - Xu u v) * (s - u)| + |(Xv u ζ - Xv u v) * (t - v)| :=
      abs_add_le _ _
    _ = |Xu ξ t - Xu u v| * |s - u| + |Xv u ζ - Xv u v| * |t - v| := by
      rw [abs_mul, abs_mul]
    _ ≤ ε * |s - u| + ε * |t - v| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_of_lt hXuclose) (abs_nonneg (s - u)))
        (mul_le_mul_of_nonneg_right (le_of_lt hXvclose) (abs_nonneg (t - v)))
    _ = ε * (|s - u| + |t - v|) := by ring
end P_tIII_3_1g
alias tIII_3_1g := P_tIII_3_1g.tIII_3_1g

/- III.3.1a: A map with continuous partial derivatives is differentiable -/
namespace P_tIII_3_1a
theorem tIII_3_1a (V : Set (ℝ × ℝ)) (hV : Open2 V) (X Xu Xv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (u v : ℝ) (h : (u, v) ∈ V) : HasFDerivAt (fun p : ℝ × ℝ => X p.1 p.2) (Xu u v • ContinuousLinearMap.fst ℝ ℝ ℝ + Xv u v • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
  -- Reduce differentiability to a little-o statement at the origin of the displacement.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Take the uniform remainder bound from the earlier theorem with constant c/2.
  obtain ⟨δ, hδ, hrem⟩ :=
    tIII_3_1g V hV X Xu Xv hX u v h (c / 2) (by linarith)
  -- Work with all displacements k of norm less than δ.
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with k hk
  have hknorm : ‖k‖ < δ := by simpa using hk
  -- Each coordinate of the displacement is bounded by its norm.
  have hk1 : |k.1| ≤ ‖k‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le k
  have hk2 : |k.2| ≤ ‖k‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_snd_le k
  -- The remainder at (u,v)+k equals the expression in the earlier theorem's form.
  have key : ∀ (k : ℝ × ℝ),
      X ((u, v) + k).1 ((u, v) + k).2 - X (u, v).1 (u, v).2 -
        (Xu u v • ContinuousLinearMap.fst ℝ ℝ ℝ + Xv u v • ContinuousLinearMap.snd ℝ ℝ ℝ) k
        = X (u + k.1) (v + k.2) - X u v - Xu u v * k.1 - Xv u v * k.2 := by
    intro k
    simp <;> ring
  try dsimp only
  rw [key k]
  -- The two coordinates of the point (u+k.1, v+k.2) lie within δ of (u,v).
  have h1 : |(u + k.1) - u| < δ := by
    rw [show u + k.1 - u = k.1 by ring]
    exact lt_of_le_of_lt hk1 hknorm
  have h2 : |(v + k.2) - v| < δ := by
    rw [show v + k.2 - v = k.2 by ring]
    exact lt_of_le_of_lt hk2 hknorm
  have hrem' := hrem (u + k.1) (v + k.2) h1 h2
  rw [show u + k.1 - u = k.1 by ring, show v + k.2 - v = k.2 by ring] at hrem'
  -- The sum of the coordinate sizes is at most twice the norm of k.
  have hsum : |k.1| + |k.2| ≤ 2 * ‖k‖ := by linarith
  have hmul : c / 2 * (|k.1| + |k.2|) ≤ c / 2 * (2 * ‖k‖) :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have heq : c / 2 * (2 * ‖k‖) = c * ‖k‖ := by ring
  simp only [Real.norm_eq_abs]
  linarith
end P_tIII_3_1a
alias tIII_3_1a := P_tIII_3_1a.tIII_3_1a

/- III.3.1h: Linear approximation in three variables -/
namespace P_tIII_3_1h
lemma interval_abs_bound (a b x : ℝ) (h₁ : min a b ≤ x) (h₂ : x ≤ max a b) :
    |x - a| ≤ |b - a| := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab] at h₁
    rw [max_eq_right hab] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    apply abs_le.mpr
    constructor <;> linarith
  · have hba : b ≤ a := le_of_not_ge hab
    rw [min_eq_right hba] at h₁
    rw [max_eq_left hba] at h₂
    rw [abs_of_nonpos (sub_nonpos.mpr hba)]
    apply abs_le.mpr
    constructor <;> linarith

theorem tIII_3_1h (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (X Xu Xv Xw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (u v w : ℝ) (h : (u, v, w) ∈ W) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ r s t, |r - u| < δ → |s - v| < δ → |t - w| < δ → |X r s t - X u v w - Xu u v w * (r - u) - Xv u v w * (s - v) - Xw u v w * (t - w)| ≤ ε * (|r - u| + |s - v| + |t - w|) := by
  -- The open set supplies a radius around the point.
  obtain ⟨ro, hro, hWnear⟩ := hW u v w h
  -- Continuity of each partial derivative supplies its radius.
  obtain ⟨d₁, hd₁, hc₁⟩ := (hX u v w h).2.2.2.1 ε hε
  obtain ⟨d₂, hd₂, hc₂⟩ := (hX u v w h).2.2.2.2.1 ε hε
  obtain ⟨d₃, hd₃, hc₃⟩ := (hX u v w h).2.2.2.2.2 ε hε
  -- Choose a radius small enough for all four conditions.
  let δ := min ro (min d₁ (min d₂ d₃))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδro : δ ≤ ro := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ₁ : δ ≤ d₁ := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₂ : δ ≤ d₂ := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₃ : δ ≤ d₃ := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨δ, hδ, ?_⟩
  intro r s t hr hs ht
  -- The coordinate segments stay inside the open set.
  have hmem₁ : ∀ q, min u r ≤ q → q ≤ max u r → (q, s, t) ∈ W := by
    intro q hq₁ hq₂
    apply hWnear q s t
    · exact lt_of_le_of_lt (interval_abs_bound u r q hq₁ hq₂) (lt_of_lt_of_le hr hδro)
    · exact lt_of_lt_of_le hs hδro
    · exact lt_of_lt_of_le ht hδro
  have hmem₂ : ∀ q, min v s ≤ q → q ≤ max v s → (u, q, t) ∈ W := by
    intro q hq₁ hq₂
    apply hWnear u q t
    · simpa using hro
    · exact lt_of_le_of_lt (interval_abs_bound v s q hq₁ hq₂) (lt_of_lt_of_le hs hδro)
    · exact lt_of_lt_of_le ht hδro
  have hmem₃ : ∀ q, min w t ≤ q → q ≤ max w t → (u, v, q) ∈ W := by
    intro q hq₁ hq₂
    apply hWnear u v q
    · simpa using hro
    · simpa using hro
    · exact lt_of_le_of_lt (interval_abs_bound w t q hq₁ hq₂) (lt_of_lt_of_le ht hδro)
  -- Apply the mean value theorem to each coordinate segment.
  have hm₁ := tII_6_0m (fun q => X q s t) (fun q => Xu q s t) u r (by
    intro q hq₁ hq₂
    exact (hX q s t (hmem₁ q hq₁ hq₂)).1)
  have hm₂ := tII_6_0m (fun q => X u q t) (fun q => Xv u q t) v s (by
    intro q hq₁ hq₂
    exact (hX u q t (hmem₂ q hq₁ hq₂)).2.1)
  have hm₃ := tII_6_0m (fun q => X u v q) (fun q => Xw u v q) w t (by
    intro q hq₁ hq₂
    exact (hX u v q (hmem₃ q hq₁ hq₂)).2.2.1)
  rcases hm₁ with ⟨ξ, hξ₁, hξ₂, heq₁⟩
  rcases hm₂ with ⟨η, hη₁, hη₂, heq₂⟩
  rcases hm₃ with ⟨ζ, hζ₁, hζ₂, heq₃⟩
  -- Continuity bounds the changes in the partial derivatives.
  have hdev₁ : |Xu ξ s t - Xu u v w| < ε := by
    apply hc₁
    · exact lt_of_le_of_lt (interval_abs_bound u r ξ hξ₁ hξ₂) (lt_of_lt_of_le hr hδ₁)
    · exact lt_of_lt_of_le hs hδ₁
    · exact lt_of_lt_of_le ht hδ₁
  have hdev₂ : |Xv u η t - Xv u v w| < ε := by
    apply hc₂
    · simpa using hd₂
    · exact lt_of_le_of_lt (interval_abs_bound v s η hη₁ hη₂) (lt_of_lt_of_le hs hδ₂)
    · exact lt_of_lt_of_le ht hδ₂
  have hdev₃ : |Xw u v ζ - Xw u v w| < ε := by
    apply hc₃
    · simpa using hd₃
    · simpa using hd₃
    · exact lt_of_le_of_lt (interval_abs_bound w t ζ hζ₁ hζ₂) (lt_of_lt_of_le ht hδ₃)
  -- The three mean-value identities telescope into one identity.
  have htel : X r s t - X u v w =
      Xu ξ s t * (r - u) + Xv u η t * (s - v) + Xw u v ζ * (t - w) := by
    calc
      X r s t - X u v w =
          (X r s t - X u s t) + (X u s t - X u v t) + (X u v t - X u v w) := by ring
      _ = Xu ξ s t * (r - u) + Xv u η t * (s - v) + Xw u v ζ * (t - w) := by
        rw [heq₁, heq₂, heq₃]
  -- Rewrite the requested remainder using the derivative errors.
  have hform :
      X r s t - X u v w - Xu u v w * (r - u) - Xv u v w * (s - v) - Xw u v w * (t - w) =
      (Xu ξ s t - Xu u v w) * (r - u) +
        (Xv u η t - Xv u v w) * (s - v) +
        (Xw u v ζ - Xw u v w) * (t - w) := by
    rw [htel]
    ring
  -- Each derivative error times its increment is bounded.
  have hbound₁ : |(Xu ξ s t - Xu u v w) * (r - u)| ≤ ε * |r - u| := by
    rw [abs_mul]
    have hmul := mul_nonneg (sub_nonneg.mpr (le_of_lt hdev₁)) (abs_nonneg (r - u))
    nlinarith
  have hbound₂ : |(Xv u η t - Xv u v w) * (s - v)| ≤ ε * |s - v| := by
    rw [abs_mul]
    have hmul := mul_nonneg (sub_nonneg.mpr (le_of_lt hdev₂)) (abs_nonneg (s - v))
    nlinarith
  have hbound₃ : |(Xw u v ζ - Xw u v w) * (t - w)| ≤ ε * |t - w| := by
    rw [abs_mul]
    have hmul := mul_nonneg (sub_nonneg.mpr (le_of_lt hdev₃)) (abs_nonneg (t - w))
    nlinarith
  -- Bound the absolute value of the sum by the sum of the three bounds.
  calc
    |X r s t - X u v w - Xu u v w * (r - u) - Xv u v w * (s - v) - Xw u v w * (t - w)| =
        |(Xu ξ s t - Xu u v w) * (r - u) +
          (Xv u η t - Xv u v w) * (s - v) +
          (Xw u v ζ - Xw u v w) * (t - w)| := by rw [hform]
    _ ≤ |(Xu ξ s t - Xu u v w) * (r - u)| +
        |(Xv u η t - Xv u v w) * (s - v)| +
        |(Xw u v ζ - Xw u v w) * (t - w)| := by
          have hfirst := abs_add_le
            ((Xu ξ s t - Xu u v w) * (r - u))
            ((Xv u η t - Xv u v w) * (s - v))
          have hsecond := abs_add_le
            ((Xu ξ s t - Xu u v w) * (r - u) +
              (Xv u η t - Xv u v w) * (s - v))
            ((Xw u v ζ - Xw u v w) * (t - w))
          linarith
    _ ≤ ε * (|r - u| + |s - v| + |t - w|) := by
          nlinarith [hbound₁, hbound₂, hbound₃]
end P_tIII_3_1h
alias tIII_3_1h := P_tIII_3_1h.tIII_3_1h

/- III.3.1b: The same in three variables -/
namespace P_tIII_3_1b
theorem tIII_3_1b (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (X Xu Xv Xw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (u v w : ℝ) (h : (u, v, w) ∈ W) : HasFDerivAt (fun p : ℝ × ℝ × ℝ => X p.1 p.2.1 p.2.2) (Xu u v w • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + Xv u v w • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) + Xw u v w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (u, v, w) := by
  let D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    Xu u v w • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      Xv u v w • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      Xw u v w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  change HasFDerivAt (fun p : ℝ × ℝ × ℝ => X p.1 p.2.1 p.2.2) D (u, v, w)
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hbound := tIII_3_1h W hW X Xu Xv Xw hX u v w h (c / 3) (by positivity)
  obtain ⟨δ, hδ, hδbound⟩ := hbound
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
  intro p hp
  have hp' : ‖p - (u, v, w)‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hn1 : |p.1 - u| ≤ ‖p - (u, v, w)‖ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le (p - (u, v, w)))
  have hn2 : |p.2.1 - v| ≤ ‖p - (u, v, w)‖ := by
    calc
      |p.2.1 - v| = ‖(p - (u, v, w)).2.1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(p - (u, v, w)).2‖ := norm_fst_le _
      _ ≤ ‖p - (u, v, w)‖ := norm_snd_le _
  have hn3 : |p.2.2 - w| ≤ ‖p - (u, v, w)‖ := by
    calc
      |p.2.2 - w| = ‖(p - (u, v, w)).2.2‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(p - (u, v, w)).2‖ := norm_snd_le _
      _ ≤ ‖p - (u, v, w)‖ := norm_snd_le _
  have hp1 : |p.1 - u| < δ := lt_of_le_of_lt hn1 hp'
  have hp2 : |p.2.1 - v| < δ := lt_of_le_of_lt hn2 hp'
  have hp3 : |p.2.2 - w| < δ := lt_of_le_of_lt hn3 hp'
  have hD : D (p - (u, v, w)) =
      Xu u v w * (p.1 - u) + Xv u v w * (p.2.1 - v) +
        Xw u v w * (p.2.2 - w) := by
    simp [D]
  have hrem :
      |(X p.1 p.2.1 p.2.2 - X u v w) - D (p - (u, v, w))| ≤
        (c / 3) * (|p.1 - u| + |p.2.1 - v| + |p.2.2 - w|) := by
    rw [hD]
    calc
      |(X p.1 p.2.1 p.2.2 - X u v w) -
          (Xu u v w * (p.1 - u) + Xv u v w * (p.2.1 - v) +
            Xw u v w * (p.2.2 - w))| =
          |X p.1 p.2.1 p.2.2 - X u v w -
            Xu u v w * (p.1 - u) - Xv u v w * (p.2.1 - v) -
            Xw u v w * (p.2.2 - w)| := by congr 1 <;> ring
      _ ≤ (c / 3) * (|p.1 - u| + |p.2.1 - v| + |p.2.2 - w|) :=
        hδbound p.1 p.2.1 p.2.2 hp1 hp2 hp3
  have hsum : |p.1 - u| + |p.2.1 - v| + |p.2.2 - w| ≤
      3 * ‖p - (u, v, w)‖ := by
    nlinarith
  have hfinal :
      |(X p.1 p.2.1 p.2.2 - X u v w) - D (p - (u, v, w))| ≤
        c * ‖p - (u, v, w)‖ := by
    calc
      |(X p.1 p.2.1 p.2.2 - X u v w) - D (p - (u, v, w))| ≤
          (c / 3) * (3 * ‖p - (u, v, w)‖) :=
        le_trans hrem (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = c * ‖p - (u, v, w)‖ := by ring
  simpa [Real.norm_eq_abs] using hfinal
end P_tIII_3_1b
alias tIII_3_1b := P_tIII_3_1b.tIII_3_1b

/- III.3.1c: Determinant of a linear map of the plane -/
namespace P_tIII_3_1c
theorem tIII_3_1c (p q r s : ℝ) : ((p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = p * s - q * r := by
  -- The continuous determinant is the determinant of the underlying linear map.
  have key : ∀ f : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      f.det = LinearMap.det (f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := fun f => rfl
  rw [key]
  -- Pass to the matrix of the linear map in the standard basis of the product.
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  -- Expand the 2×2 determinant.
  rw [Matrix.det_fin_two]
  -- Evaluate the matrix entries on the basis vectors (1,0) and (0,1).
  first
  | simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd]
  | simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  | simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd]
  | (simp [LinearMap.toMatrix_apply]; ring)
end P_tIII_3_1c
alias tIII_3_1c := P_tIII_3_1c.tIII_3_1c

/- III.3.1d: Determinant of a linear map of space -/
namespace P_tIII_3_1d
theorem tIII_3_1d (p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ : ℝ) (e₁ e₂ e₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ) (h₁ : ∀ x, e₁ x = x.1) (h₂ : ∀ x, e₂ x = x.2.1) (h₃ : ∀ x, e₃ x = x.2.2) : ((p₁ • e₁ + p₂ • e₂ + p₃ • e₃).prod ((q₁ • e₁ + q₂ • e₂ + q₃ • e₃).prod (r₁ • e₁ + r₂ • e₂ + r₃ • e₃))).det = det3 p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ := by
  -- Step 1: name the continuous linear map L and record its coordinate formula
  set L := (p₁ • e₁ + p₂ • e₂ + p₃ • e₃).prod
    ((q₁ • e₁ + q₂ • e₂ + q₃ • e₃).prod (r₁ • e₁ + r₂ • e₂ + r₃ • e₃)) with hLdef
  have hLx : ∀ x : ℝ × ℝ × ℝ, L x = (p₁ * x.1 + p₂ * x.2.1 + p₃ * x.2.2,
      q₁ * x.1 + q₂ * x.2.1 + q₃ * x.2.2, r₁ * x.1 + r₂ * x.2.1 + r₃ * x.2.2) := by
    intro x
    simp [hLdef, ContinuousLinearMap.prod_apply, h₁, h₂, h₃]

  -- Step 2: the coordinate isomorphism E between ℝ × ℝ × ℝ and Fin 3 → ℝ
  let E : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2]
      invFun := fun v => (v 0, v 1, v 2)
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        funext i
        fin_cases i <;> simp
      left_inv := by
        intro x
        simp
      right_inv := by
        intro v
        funext i
        fin_cases i <;> simp }
  have hE : ∀ x, E x = ![x.1, x.2.1, x.2.2] := fun x => rfl
  have hEs : ∀ v, E.symm v = (v 0, v 1, v 2) := fun v => rfl

  -- Step 3: conjugating L by E gives the matrix A acting on Fin 3 → ℝ
  have hconj : E.toLinearMap ∘ₗ L.toLinearMap ∘ₗ E.symm.toLinearMap =
      Matrix.toLin' !![p₁, p₂, p₃; q₁, q₂, q₃; r₁, r₂, r₃] := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    show E (L (E.symm v)) = Matrix.toLin' _ v
    rw [hEs v, hLx, hE, Matrix.toLin'_apply]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

  -- Step 4: the determinant is invariant under conjugation, so it equals the matrix determinant
  have hdet : LinearMap.det L.toLinearMap = (!![p₁, p₂, p₃; q₁, q₂, q₃; r₁, r₂, r₃]).det := by
    rw [← LinearMap.det_conj L.toLinearMap E, hconj, LinearMap.det_toLin']

  -- Step 5: expand the 3 × 3 determinant to get det3
  have key : LinearMap.det L.toLinearMap = det3 p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ := by
    rw [hdet, Matrix.det_fin_three]
    simp [det3] <;> ring

  -- Step 6: the continuous determinant is the determinant of the underlying linear map
  exact key
end P_tIII_3_1d
alias tIII_3_1d := P_tIII_3_1d.tIII_3_1d

/- III.3.1e: The image of the boundary is a null set -/
namespace P_tIII_3_1e
theorem tIII_3_1e (a b c d : ℝ) (T : ℝ × ℝ → ℝ × ℝ) (hT : DifferentiableOn ℝ T (Set.Icc a b ×ˢ Set.Icc c d)) : MeasureTheory.volume (T '' ((Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d))) = 0 := by
  -- The boundary is contained in the union of the four edges.
  have hsub :
      (Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d) ⊆
        ({a, b} ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ {c, d}) := by
    intro z hz
    rcases z with ⟨x, y⟩
    rcases hz with ⟨hzbox, hznot⟩
    simp only [Set.mem_prod, Set.mem_Icc] at hzbox
    rcases hzbox with ⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩
    by_cases hx : x = a ∨ x = b
    · left
      exact ⟨by rcases hx with h | h <;> simp [h], Set.mem_univ _⟩
    · by_cases hy : y = c ∨ y = d
      · right
        exact ⟨Set.mem_univ _, by rcases hy with h | h <;> simp [h]⟩
      · exfalso
        apply hznot
        exact ⟨⟨lt_of_le_of_ne hax (fun h => hx (Or.inl h.symm)),
                lt_of_le_of_ne hxb (fun h => hx (Or.inr h))⟩,
               ⟨lt_of_le_of_ne hcy (fun h => hy (Or.inl h.symm)),
                lt_of_le_of_ne hyd (fun h => hy (Or.inr h))⟩⟩

  -- Singletons have zero volume.
  have hsingle (x : ℝ) : MeasureTheory.volume ({x} : Set ℝ) = 0 := by
    simp

  -- The two-point set {a, b} has zero volume.
  have hab : MeasureTheory.volume ({a, b} : Set ℝ) = 0 := by
    apply le_antisymm
    · calc
        MeasureTheory.volume ({a, b} : Set ℝ) ≤
            MeasureTheory.volume (({a} : Set ℝ) ∪ {b}) :=
          MeasureTheory.measure_mono (by
            intro x hx
            rcases hx with h | h
            · rw [h]
              simp
            · rw [h]
              simp)
        _ ≤ MeasureTheory.volume ({a} : Set ℝ) + MeasureTheory.volume ({b} : Set ℝ) :=
          MeasureTheory.measure_union_le _ _
        _ = 0 := by rw [hsingle, hsingle]; simp
    · exact bot_le

  -- The two-point set {c, d} has zero volume.
  have hcd : MeasureTheory.volume ({c, d} : Set ℝ) = 0 := by
    apply le_antisymm
    · calc
        MeasureTheory.volume ({c, d} : Set ℝ) ≤
            MeasureTheory.volume (({c} : Set ℝ) ∪ {d}) :=
          MeasureTheory.measure_mono (by
            intro x hx
            rcases hx with h | h
            · rw [h]
              simp
            · rw [h]
              simp)
        _ ≤ MeasureTheory.volume ({c} : Set ℝ) + MeasureTheory.volume ({d} : Set ℝ) :=
          MeasureTheory.measure_union_le _ _
        _ = 0 := by rw [hsingle, hsingle]; simp
    · exact bot_le

  -- The left edge strip {a, b} × ℝ has zero volume (product measure of a null set times anything).
  have hleft :
      MeasureTheory.volume (({a, b} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod, hab, zero_mul]

  -- The bottom/top edge strip ℝ × {c, d} has zero volume.
  have hright :
      MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ ({c, d} : Set ℝ)) = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod, hcd, mul_zero]

  -- The union of the two edge strips has zero volume.
  have hunion :
      MeasureTheory.volume
          ((({a, b} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
            ((Set.univ : Set ℝ) ×ˢ ({c, d} : Set ℝ))) = 0 := by
    apply le_antisymm
    · calc
        _ ≤ MeasureTheory.volume (({a, b} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) +
            MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ ({c, d} : Set ℝ)) :=
          MeasureTheory.measure_union_le _ _
        _ = 0 := by rw [hleft, hright, add_zero]
    · exact bot_le

  -- The boundary of the box has zero volume.
  have hboundary :
      MeasureTheory.volume
          ((Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d)) = 0 := by
    apply le_antisymm
    · calc
        _ ≤ MeasureTheory.volume
            ((({a, b} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
              ((Set.univ : Set ℝ) ×ˢ ({c, d} : Set ℝ))) :=
          MeasureTheory.measure_mono hsub
        _ = 0 := hunion
    · exact bot_le

  -- Differentiability restricts to the boundary subset of the box.
  have hdiff :
      DifferentiableOn ℝ T
        ((Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d)) :=
    hT.mono (fun _ hz => hz.1)

  -- A differentiable map sends this null set to a null set. The measure must be
  -- given its type explicitly so that instance search for IsAddHaarMeasure succeeds.
  haveI hvol : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    infer_instance
  exact
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) hdiff hboundary
end P_tIII_3_1e
alias tIII_3_1e := P_tIII_3_1e.tIII_3_1e

/- III.3.1f: The image of the boundary of a box is a null set -/
namespace P_tIII_3_1f
theorem tIII_3_1f (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hT : DifferentiableOn ℝ T (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) : MeasureTheory.volume (T '' ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃))) = 0 := by
  classical
  -- The volume on the two-coordinate product is an additive Haar measure.
  letI : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  -- The volume on the three-coordinate product is an additive Haar measure.
  letI : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    infer_instance
  -- A two-point subset of ℝ has zero volume.
  have pair_null (a b : ℝ) : MeasureTheory.volume ({a, b} : Set ℝ) = 0 := by
    have h : ({a, b} : Set ℝ) = ({a} : Set ℝ) ∪ ({b} : Set ℝ) := Set.insert_eq a {b}
    rw [h]
    exact MeasureTheory.measure_union_null (by simp) (by simp)
  -- A point of a closed interval is an endpoint or lies in the open interval.
  have cases3 : ∀ (x a b : ℝ), x ∈ Set.Icc a b → x = a ∨ x = b ∨ x ∈ Set.Ioo a b := by
    intro x a b hx
    obtain ⟨h1, h2⟩ := hx
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le h2 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  -- The first face has zero volume.
  have hF₁ : MeasureTheory.volume (({a₁, b₁} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) = 0 := by
    simp [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, pair_null]
  -- The second face has zero volume.
  have hF₂ : MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ (({a₂, b₂} : Set ℝ) ×ˢ (Set.univ : Set ℝ))) = 0 := by
    simp [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, pair_null]
  -- The third face has zero volume.
  have hF₃ : MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({a₃, b₃} : Set ℝ))) = 0 := by
    simp [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, pair_null]
  -- The union of the three faces has zero volume.
  have hfaces : MeasureTheory.volume (({a₁, b₁} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ)) ∪
      ((Set.univ : Set ℝ) ×ˢ (({a₂, b₂} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
        (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({a₃, b₃} : Set ℝ)))) = 0 :=
    MeasureTheory.measure_union_null hF₁ (MeasureTheory.measure_union_null hF₂ hF₃)
  -- Every point of the boundary lies in one of the three faces.
  have hsub : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) ⊆
      ({a₁, b₁} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ)) ∪
        ((Set.univ : Set ℝ) ×ˢ (({a₂, b₂} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
          (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({a₃, b₃} : Set ℝ))) := by
    rintro ⟨x₁, x₂, x₃⟩ ⟨hB, hnI⟩
    obtain ⟨h₁, h₂, h₃⟩ := hB
    -- Each coordinate is an endpoint or interior to its interval.
    have e₁ := cases3 x₁ a₁ b₁ h₁
    have e₂ := cases3 x₂ a₂ b₂ h₂
    have e₃ := cases3 x₃ a₃ b₃ h₃
    -- Failure to be interior forces at least one coordinate to be an endpoint.
    have key : x₁ = a₁ ∨ x₁ = b₁ ∨ x₂ = a₂ ∨ x₂ = b₂ ∨ x₃ = a₃ ∨ x₃ = b₃ := by
      rcases e₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases e₂ with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · rcases e₃ with h'' | h'' | h''
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h''))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h''))))
          · exact (hnI ⟨h, h', h''⟩).elim
    rcases key with h | h | h | h | h | h <;> simp [h]
  -- The boundary set is null.
  have hnull : MeasureTheory.volume ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
      (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) = 0 :=
    MeasureTheory.measure_mono_null hsub hfaces
  -- Differentiability on the box restricts to differentiability on its boundary.
  have hdiff : DifferentiableOn ℝ T ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
      (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) :=
    hT.mono Set.diff_subset
  -- A differentiable map sends a null set to a null set.
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume hdiff hnull
end P_tIII_3_1f
alias tIII_3_1f := P_tIII_3_1f.tIII_3_1f

/- III.3.2d: Change of variables for the Lebesgue integral on an open rectangle -/
namespace P_tIII_3_2d
theorem tIII_3_2d (a b c d : ℝ) (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (X Y Xu Xv Yu Yv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (T : ℝ × ℝ → ℝ × ℝ) (hT : T = fun p => (X p.1 p.2, Y p.1 p.2)) (hinj : Set.InjOn T (Set.Ioo a b ×ˢ Set.Ioo c d)) (g : ℝ × ℝ → ℝ) : ∫ p in T '' (Set.Ioo a b ×ˢ Set.Ioo c d), g p = ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| := by
  let s : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo c d
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (X p.1 p.2, Y p.1 p.2)
  let D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    (Xu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Xv p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Yu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Yv p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  -- The volume measure on the plane is an additive Haar measure.
  letI : MeasureTheory.volume.IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  -- Points in the rectangle lie in the domain of both functions.
  have hderiv : ∀ p ∈ s, HasFDerivWithinAt F (D p) s p := by
    intro p hp
    have hu : p.1 ∈ Set.Icc a b :=
      ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩
    have hv : p.2 ∈ Set.Icc c d :=
      ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have hpV : (p.1, p.2) ∈ V := hR p.1 hu p.2 hv
    have hFX : HasFDerivAt (fun q : ℝ × ℝ => X q.1 q.2)
        (Xu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Xv p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      tIII_3_1a V hV X Xu Xv hX p.1 p.2 hpV
    have hFY : HasFDerivAt (fun q : ℝ × ℝ => Y q.1 q.2)
        (Yu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Yv p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      tIII_3_1a V hV Y Yu Yv hY p.1 p.2 hpV
    have hF : HasFDerivAt F (D p) p := by
      simpa [F, D] using hFX.prodMk hFY
    exact hF.hasFDerivWithinAt
  -- The derivative map is injective on the rectangle.
  have hinjF : Set.InjOn F s := by
    intro x hx y hy hxy
    apply hinj hx hy
    simpa [F, hT] using hxy
  -- The determinant gives the stated Jacobian factor.
  have hpoint : ∀ p,
      |(D p).det| • g (F p) =
        g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 -
          Xv p.1 p.2 * Yu p.1 p.2| := by
    intro p
    rw [smul_eq_mul, hT]
    simp only [F, D, tIII_3_1c]
    ring
  -- The maps have equal images of the rectangle.
  have himage : T '' s = F '' s := by
    simpa [F, hT]
  -- Apply the change-of-variables theorem to the rectangle.
  have hchange :
      ∫ z in F '' s, g z =
        ∫ p in s, |(D p).det| • g (F p) :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := MeasureTheory.volume)
      (hs := measurableSet_Ioo.prod measurableSet_Ioo)
      hderiv hinjF g
  calc
    ∫ p in T '' (Set.Ioo a b ×ˢ Set.Ioo c d), g p =
        ∫ z in F '' s, g z := by
          simpa [s] using congrArg (fun A : Set (ℝ × ℝ) => ∫ z in A, g z) himage
    _ = ∫ p in s, |(D p).det| • g (F p) := hchange
    _ = ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d,
          g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 -
            Xv p.1 p.2 * Yu p.1 p.2| := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with p
          simpa [s] using hpoint p
end P_tIII_3_2d
alias tIII_3_2d := P_tIII_3_2d.tIII_3_2d

/- III.3.2a: Change of variables for the Lebesgue integral on a rectangle -/
namespace P_tIII_3_2a
theorem tIII_3_2a (a b c d : ℝ) (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (X Y Xu Xv Yu Yv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (T : ℝ × ℝ → ℝ × ℝ) (hT : T = fun p => (X p.1 p.2, Y p.1 p.2)) (hinj : Set.InjOn T (Set.Ioo a b ×ˢ Set.Ioo c d)) (g : ℝ × ℝ → ℝ) : ∫ p in T '' (Set.Icc a b ×ˢ Set.Icc c d), g p = ∫ p in Set.Icc a b ×ˢ Set.Icc c d, g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| := by
  -- The open rectangle lies inside the closed rectangle.
  have hopen : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ Set.Icc a b ×ˢ Set.Icc c d := by
    intro p hp
    simp only [Set.mem_prod] at hp ⊢
    exact ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  -- The map is differentiable (within the closed rectangle) at each of its points.
  have hdiff : DifferentiableOn ℝ T (Set.Icc a b ×ˢ Set.Icc c d) := by
    intro p hp
    have hpV : (p.1, p.2) ∈ V := hR p.1 hp.1 p.2 hp.2
    have hx := tIII_3_1a V hV X Xu Xv hX p.1 p.2 hpV
    have hy := tIII_3_1a V hV Y Yu Yv hY p.1 p.2 hpV
    rw [hT]
    exact ((hx.prodMk hy).differentiableAt).differentiableWithinAt
  -- The image of the closed rectangle's boundary is null.
  have hbd : MeasureTheory.volume (T '' ((Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d))) = 0 :=
    tIII_3_1e a b c d T hdiff
  -- The part of the closed image outside the open image lies in the boundary image.
  have hsub1 :
      (T '' (Set.Icc a b ×ˢ Set.Icc c d)) \ (T '' (Set.Ioo a b ×ˢ Set.Ioo c d)) ⊆
        T '' ((Set.Icc a b ×ˢ Set.Icc c d) \ (Set.Ioo a b ×ˢ Set.Ioo c d)) := by
    intro z hz
    rcases hz.1 with ⟨p, hp, rfl⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    intro hpo
    exact hz.2 ⟨p, hpo, rfl⟩
  -- The open image is contained in the closed image, so the difference is empty.
  have hsub2 :
      (T '' (Set.Ioo a b ×ˢ Set.Ioo c d)) \ (T '' (Set.Icc a b ×ˢ Set.Icc c d)) ⊆ ∅ := by
    intro z hz
    rcases hz.1 with ⟨p, hp, rfl⟩
    exact False.elim (hz.2 ⟨p, hopen hp, rfl⟩)
  -- The two image rectangles agree almost everywhere.
  have hleft : T '' (Set.Icc a b ×ˢ Set.Icc c d) =ᵐ[MeasureTheory.volume]
      T '' (Set.Ioo a b ×ˢ Set.Ioo c d) := by
    apply (MeasureTheory.ae_eq_set).2
    constructor
    · exact MeasureTheory.measure_mono_null hsub1 hbd
    · exact MeasureTheory.measure_mono_null hsub2 (by simp)
  -- The parameter rectangles agree almost everywhere.
  have hrect : Set.Ioo a b ×ˢ Set.Ioo c d =ᵐ[MeasureTheory.volume]
      Set.Icc a b ×ˢ Set.Icc c d := by
    exact MeasureTheory.Measure.set_prod_ae_eq MeasureTheory.Ioo_ae_eq_Icc MeasureTheory.Ioo_ae_eq_Icc
  -- Replace the closed image integral with the open image integral.
  have hleftint : ∫ p in T '' (Set.Icc a b ×ˢ Set.Icc c d), g p =
      ∫ p in T '' (Set.Ioo a b ×ˢ Set.Ioo c d), g p := by
    exact MeasureTheory.setIntegral_congr_set hleft
  -- Replace the closed parameter integral with the open parameter integral.
  have hrightint : ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d,
      g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d,
      g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| := by
    exact MeasureTheory.setIntegral_congr_set hrect
  calc
    ∫ p in T '' (Set.Icc a b ×ˢ Set.Icc c d), g p =
        ∫ p in T '' (Set.Ioo a b ×ˢ Set.Ioo c d), g p := hleftint
    _ = ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d,
        g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| :=
      tIII_3_2d a b c d V hV hR X Y Xu Xv Yu Yv hX hY T hT hinj g
    _ = ∫ p in Set.Icc a b ×ˢ Set.Icc c d,
        g (T p) * |Xu p.1 p.2 * Yv p.1 p.2 - Xv p.1 p.2 * Yu p.1 p.2| := hrightint
end P_tIII_3_2a
alias tIII_3_2a := P_tIII_3_2a.tIII_3_2a

/- III.3.2f: Continuous functions on a rectangle are measurable -/
namespace P_tIII_3_2f
theorem tIII_3_2f (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) ∧ MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d)) := by
  constructor
  · rw [Metric.continuousOn_iff]
    intro p hp ε hε
    rcases hp with ⟨hp₁, hp₂⟩
    obtain ⟨δ, hδ, hδf⟩ := hf p.1 hp₁ p.2 hp₂ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hq hdist
    rcases hq with ⟨hq₁, hq₂⟩
    have hdist' : max |q.1 - p.1| |q.2 - p.2| < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    have h₁ : |q.1 - p.1| < δ := (max_lt_iff.mp hdist').1
    have h₂ : |q.2 - p.2| < δ := (max_lt_iff.mp hdist').2
    exact hδf q.1 hq₁ q.2 hq₂ h₁ h₂
  · exact
      (show ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) from
        (by
          rw [Metric.continuousOn_iff]
          intro p hp ε hε
          rcases hp with ⟨hp₁, hp₂⟩
          obtain ⟨δ, hδ, hδf⟩ := hf p.1 hp₁ p.2 hp₂ ε hε
          refine ⟨δ, hδ, ?_⟩
          intro q hq hdist
          rcases hq with ⟨hq₁, hq₂⟩
          have hdist' : max |q.1 - p.1| |q.2 - p.2| < δ := by
            simpa [Prod.dist_eq, Real.dist_eq] using hdist
          have h₁ : |q.1 - p.1| < δ := (max_lt_iff.mp hdist').1
          have h₂ : |q.2 - p.2| < δ := (max_lt_iff.mp hdist').2
          exact hδf q.1 hq₁ q.2 hq₂ h₁ h₂)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Icc)
end P_tIII_3_2f
alias tIII_3_2f := P_tIII_3_2f.tIII_3_2f

/- III.3.2g: The integral of a function cut off to a set -/
namespace P_tIII_3_2g
theorem tIII_3_2g (a b c d : ℝ) (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) (hB : D ⊆ Set.Icc a b ×ˢ Set.Icc c d) (f : ℝ → ℝ → ℝ) (hf : CtsRect a b c d f) : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => cut2 D f p.1 p.2) (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d)) ∧ ∫ p in Set.Icc a b ×ˢ Set.Icc c d, cut2 D f p.1 p.2 = ∫ p in D, f p.1 p.2 := by
  constructor
  · -- The cutoff is the indicator of D applied to f.
    change MeasureTheory.AEStronglyMeasurable
      (D.indicator (fun p : ℝ × ℝ => f p.1 p.2))
      (MeasureTheory.volume.restrict (Set.Icc a b ×ˢ Set.Icc c d))
    exact (tIII_3_2f a b c d f hf).2.indicator hD
  · -- Integrating the indicator restricts the integral to D intersected with the rectangle.
    change ∫ p in Set.Icc a b ×ˢ Set.Icc c d,
        D.indicator (fun p : ℝ × ℝ => f p.1 p.2) p =
      ∫ p in D, f p.1 p.2
    rw [MeasureTheory.setIntegral_indicator hD]
    rw [Set.inter_eq_right.mpr hB]
end P_tIII_3_2g
alias tIII_3_2g := P_tIII_3_2g.tIII_3_2g

/- III.3.2h: Composition of continuous functions on rectangles -/
namespace P_tIII_3_2h
theorem tIII_3_2h (a b c d a' b' c' d' : ℝ) (X Y : ℝ → ℝ → ℝ) (hX : CtsRect a b c d X) (hY : CtsRect a b c d Y) (himg : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, X u v ∈ Set.Icc a' b' ∧ Y u v ∈ Set.Icc c' d') (f : ℝ → ℝ → ℝ) (hf : CtsRect a' b' c' d' f) : CtsRect a b c d (fun u v => f (X u v) (Y u v)) ∧ CtsRect a b c d (fun u v => |X u v|) := by
  constructor
  · intro x hx y hy ε hε
    -- Continuity of the outer function gives a tolerance for its inputs.
    obtain ⟨δ₁, hδ₁, hfδ⟩ :=
      hf (X x y) (himg x hx y hy).1 (Y x y) (himg x hx y hy).2 ε hε
    -- Continuity of X gives a neighborhood controlling both coordinates.
    obtain ⟨δX, hδX, hXδ⟩ := hX x hx y hy δ₁ hδ₁
    -- Continuity of Y gives a neighborhood controlling both coordinates.
    obtain ⟨δY, hδY, hYδ⟩ := hY x hx y hy δ₁ hδ₁
    -- The smaller neighborhood works for both inputs.
    have hδ : 0 < min δX δY := by positivity
    refine ⟨min δX δY, hδ, ?_⟩
    intro u hu v hv huv hvv
    -- The first coordinate is within both continuity radii.
    have huX : |u - x| < δX := lt_of_lt_of_le huv (min_le_left _ _)
    have huY : |u - x| < δY := lt_of_lt_of_le huv (min_le_right _ _)
    -- The second coordinate is within both continuity radii.
    have hvX : |v - y| < δX := lt_of_lt_of_le hvv (min_le_left _ _)
    have hvY : |v - y| < δY := lt_of_lt_of_le hvv (min_le_right _ _)
    -- X stays within the tolerance required by the outer function.
    have hXu : |X u v - X x y| < δ₁ := hXδ u hu v hv huX hvX
    -- Y stays within the tolerance required by the outer function.
    have hYv : |Y u v - Y x y| < δ₁ := hYδ u hu v hv huY hvY
    -- The outer function's continuity gives the desired bound.
    exact hfδ (X u v) (himg u hu v hv).1 (Y u v) (himg u hu v hv).2 hXu hYv
  · intro x hx y hy ε hε
    -- Continuity of X controls the change in its values.
    obtain ⟨δ, hδ, hXδ⟩ := hX x hx y hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv huv hvv
    -- Taking absolute values changes the difference by at most this amount.
    exact lt_of_le_of_lt (abs_abs_sub_abs_le (X u v) (X x y))
      (hXδ u hu v hv huv hvv)
end P_tIII_3_2h
alias tIII_3_2h := P_tIII_3_2h.tIII_3_2h

/- III.3.2i: The integrand after a change of variables is continuous -/
namespace P_tIII_3_2i
lemma my_abs_abs_sub_le (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  -- The triangle inequality gives |x| ≤ |x - y| + |y|.
  have h1 : |x| ≤ |x - y| + |y| := by
    have h := abs_add_le (x - y) y
    have e : x - y + y = x := by ring
    rw [e] at h
    exact h
  -- The triangle inequality gives |y| ≤ |y - x| + |x|, and |y - x| = |x - y|.
  have h2 : |y| ≤ |x - y| + |x| := by
    have h := abs_add_le (y - x) x
    have e : y - x + x = y := by ring
    have hc : |y - x| = |x - y| := abs_sub_comm y x
    rw [e, hc] at h
    exact h
  -- Both sides of the two-sided bound follow from h1 and h2.
  rw [abs_le]
  constructor <;> linarith

theorem tIII_3_2i (a b c d a' b' c' d' : ℝ) (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (X Y Xu Xv Yu Yv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (himg : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, X u v ∈ Set.Icc a' b' ∧ Y u v ∈ Set.Icc c' d') (f : ℝ → ℝ → ℝ) (hf : CtsRect a' b' c' d' f) : CtsRect a b c d (fun u v => f (X u v) (Y u v) * |Xu u v * Yv u v - Xv u v * Yu u v|) := by
  -- X, its partial derivatives Xu and Xv are continuous on the rectangle.
  have hXrect := tIII_0_4 V hV X Xu Xv hX a b c d hR
  -- Y, its partial derivatives Yu and Yv are continuous on the rectangle.
  have hYrect := tIII_0_4 V hV Y Yu Yv hY a b c d hR
  -- The product Xu * Yv is continuous.
  have hA : CtsRect a b c d (fun u v => Xu u v * Yv u v) :=
    (tIII_0_3 a b c d Xu Yv 1 hXrect.2.1 hYrect.2.2).2.2.2.2.2
  -- The product Xv * Yu is continuous.
  have hB : CtsRect a b c d (fun u v => Xv u v * Yu u v) :=
    (tIII_0_3 a b c d Xv Yu 1 hXrect.2.2 hYrect.2.1).2.2.2.2.2
  -- Multiplying the second product by -1 keeps it continuous.
  have hnegB : CtsRect a b c d (fun u v => (-1 : ℝ) * (Xv u v * Yu u v)) :=
    (tIII_0_3 a b c d (fun u v => Xv u v * Yu u v)
      (fun u v => Xv u v * Yu u v) (-1) hB hB).2.2.2.2.1
  -- The determinant written as a sum is continuous.
  have hsum : CtsRect a b c d
      (fun u v => Xu u v * Yv u v + (-1 : ℝ) * (Xv u v * Yu u v)) :=
    (tIII_0_3 a b c d (fun u v => Xu u v * Yv u v)
      (fun u v => (-1 : ℝ) * (Xv u v * Yu u v)) 1 hA hnegB).2.2.2.1
  -- The determinant in difference form is the same function, so it is continuous.
  have hdet : CtsRect a b c d (fun u v => Xu u v * Yv u v - Xv u v * Yu u v) := by
    have hfun : (fun u v => Xu u v * Yv u v - Xv u v * Yu u v)
        = (fun u v => Xu u v * Yv u v + (-1 : ℝ) * (Xv u v * Yu u v)) := by
      funext u v
      ring
    rw [hfun]
    exact hsum
  -- The composition f (X u v) (Y u v) is continuous.
  have hcomp := (tIII_3_2h a b c d a' b' c' d' X Y
    hXrect.1 hYrect.1 himg f hf).1
  -- The absolute value of the determinant is continuous.
  have habs : CtsRect a b c d
      (fun u v => |Xu u v * Yv u v - Xv u v * Yu u v|) := by
    intro x hx y hy ε hε
    obtain ⟨δ, hδ, hclose⟩ := hdet x hx y hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv hxu hyv
    have hbound := my_abs_abs_sub_le
      (Xu u v * Yv u v - Xv u v * Yu u v)
      (Xu x y * Yv x y - Xv x y * Yu x y)
    exact lt_of_le_of_lt hbound (hclose u hu v hv hxu hyv)
  -- The product of the composition and the absolute determinant is continuous.
  exact (tIII_0_3 a b c d
    (fun u v => f (X u v) (Y u v))
    (fun u v => |Xu u v * Yv u v - Xv u v * Yu u v|)
    1 hcomp habs).2.2.2.2.2
end P_tIII_3_2i
alias tIII_3_2i := P_tIII_3_2i.tIII_3_2i

/- III.3.2: Change of variables in double integrals -/
namespace P_tIII_3_2
theorem tIII_3_2 (a b c d a' b' c' d' : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d') (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (u, v) ∈ V) (X Y Xu Xv Yu Yv : ℝ → ℝ → ℝ) (hX : C1On V X Xu Xv) (hY : C1On V Y Yu Yv) (T : ℝ × ℝ → ℝ × ℝ) (hT : T = fun p => (X p.1 p.2, Y p.1 p.2)) (hinj : Set.InjOn T (Set.Ioo a b ×ˢ Set.Ioo c d)) (D : Set (ℝ × ℝ)) (hD : D = T '' (Set.Icc a b ×ˢ Set.Icc c d)) (hB : D ⊆ Set.Icc a' b' ×ˢ Set.Icc c' d') (f : ℝ → ℝ → ℝ) (hf : CtsRect a' b' c' d' f) (hi : Integrable2 a' b' c' d' (cut2 D f)) : integral2 a' b' c' d' (cut2 D f) = integral2 a b c d (fun u v => f (X u v) (Y u v) * |Xu u v * Yv u v - Xv u v * Yu u v|) := by
  -- Replace T by its explicit formula so that all terms reduce definitionally.
  subst hT
  -- The rectangle is compact.
  have hS : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  -- X and Y are continuous at every point of the rectangle (they are differentiable there).
  have hcX : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, ContinuousAt (fun p : ℝ × ℝ => X p.1 p.2) (u, v) :=
    fun u hu v hv => (tIII_3_1a V hV X Xu Xv hX u v (hR u hu v hv)).continuousAt
  have hcY : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, ContinuousAt (fun p : ℝ × ℝ => Y p.1 p.2) (u, v) :=
    fun u hu v hv => (tIII_3_1a V hV Y Yu Yv hY u v (hR u hu v hv)).continuousAt
  -- The map p ↦ (X p, Y p) is continuous on the rectangle.
  have hTc : ContinuousOn (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2)) (Set.Icc a b ×ˢ Set.Icc c d) := by
    intro p hp
    rcases p with ⟨u, v⟩
    have hp' := Set.mem_prod.mp hp
    exact (ContinuousAt.prodMk (hcX u hp'.1 v hp'.2) (hcY u hp'.1 v hp'.2)).continuousWithinAt
  -- D is the image of a compact set under a continuous map, so it is compact and measurable.
  have hDc : IsCompact D := by
    rw [hD]
    exact hS.image_of_continuousOn hTc
  have hDm : MeasurableSet D := hDc.measurableSet
  -- Every point (X u v, Y u v) with (u, v) in the rectangle lies in the target rectangle.
  have hmem : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, (X u v, Y u v) ∈ Set.Icc a' b' ×ˢ Set.Icc c' d' := by
    intro u hu v hv
    apply hB
    rw [hD]
    exact ⟨(u, v), Set.mk_mem_prod hu hv, rfl⟩
  -- Hence X and Y map the rectangle into the target intervals.
  have himg : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, X u v ∈ Set.Icc a' b' ∧ Y u v ∈ Set.Icc c' d' :=
    fun u hu v hv => Set.mem_prod.mp (hmem u hu v hv)
  -- The integrand k is continuous on the rectangle.
  have hkC : CtsRect a b c d (fun u v => f (X u v) (Y u v) * |Xu u v * Yv u v - Xv u v * Yu u v|) :=
    tIII_3_2i a b c d a' b' c' d' V hV hR X Y Xu Xv Yu Yv hX hY himg f hf
  -- The integrand k is integrable and measurable on the rectangle.
  have hkI := (tIII_1_6 a b c d hab hcd _ hkC).1
  have hkM := (tIII_3_2f a b c d _ hkC).2
  -- Left side: the double integral is the integral of the cut function over the target rectangle, which equals the integral of f over D.
  refine (tIII_3_0c a' b' c' d' hab' hcd' (cut2 D f) hi (tIII_3_2g a' b' c' d' D hDm hB f hf).1).trans ?_
  refine ((tIII_3_2g a' b' c' d' D hDm hB f hf).2).trans ?_
  -- Right side: rewrite the double integral as a rectangle integral.
  rw [tIII_3_0c a b c d hab hcd _ hkI hkM]
  -- Change of variables on the image of the rectangle.
  rw [hD]
  exact tIII_3_2a a b c d V hV hR X Y Xu Xv Yu Yv hX hY (fun p => (X p.1 p.2, Y p.1 p.2)) rfl hinj (fun p => f p.1 p.2)
end P_tIII_3_2
alias tIII_3_2 := P_tIII_3_2.tIII_3_2

/- III.3.2e: Change of variables for the Lebesgue integral on an open box -/
namespace P_tIII_3_2e
theorem tIII_3_2e (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) (X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hT : T = fun p => (X p.1 p.2.1 p.2.2, Y p.1 p.2.1 p.2.2, Z p.1 p.2.1 p.2.2)) (hinj : Set.InjOn T (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) (J : ℝ → ℝ → ℝ → ℝ) (hJ : J = fun u v w => det3 (Xu u v w) (Xv u v w) (Xw u v w) (Yu u v w) (Yv u v w) (Yw u v w) (Zu u v w) (Zv u v w) (Zw u v w)) (g : ℝ × ℝ × ℝ → ℝ) : ∫ p in T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃), g p = ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃, g (T p) * |J p.1 p.2.1 p.2.2| := by
  -- The parameter box is measurable.
  have hS : MeasurableSet (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  -- The three coordinate maps on the parameter space.
  let e₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let e₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let e₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  -- The derivative rows of the three component functions.
  let A (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    Xu p.1 p.2.1 p.2.2 • e₁ + Xv p.1 p.2.1 p.2.2 • e₂ + Xw p.1 p.2.1 p.2.2 • e₃
  let B (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    Yu p.1 p.2.1 p.2.2 • e₁ + Yv p.1 p.2.1 p.2.2 • e₂ + Yw p.1 p.2.1 p.2.2 • e₃
  let C (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    Zu p.1 p.2.1 p.2.2 • e₁ + Zv p.1 p.2.1 p.2.2 • e₂ + Zw p.1 p.2.1 p.2.2 • e₃
  -- The derivative of the full map is assembled from its three rows.
  let D (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (A p).prod ((B p).prod (C p))
  -- The full map has derivative D throughout the box.
  have hderiv : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃,
      HasFDerivWithinAt T (D p) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) p := by
    intro p hp
    rw [hT]
    obtain ⟨hu, hv, hw⟩ := hp
    have hW' : (p.1, p.2.1, p.2.2) ∈ W :=
      hR p.1 (Set.Ioo_subset_Icc_self hu) p.2.1 (Set.Ioo_subset_Icc_self hv)
        p.2.2 (Set.Ioo_subset_Icc_self hw)
    have hx := tIII_3_1b W hW X Xu Xv Xw hX p.1 p.2.1 p.2.2 hW'
    have hy := tIII_3_1b W hW Y Yu Yv Yw hY p.1 p.2.1 p.2.2 hW'
    have hz := tIII_3_1b W hW Z Zu Zv Zw hZ p.1 p.2.1 p.2.2 hW'
    have hx' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => X q.1 q.2.1 q.2.2) (A p) p := hx
    have hy' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Y q.1 q.2.1 q.2.2) (B p) p := hy
    have hz' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Z q.1 q.2.1 q.2.2) (C p) p := hz
    exact (hx'.prodMk (hy'.prodMk hz')).hasFDerivWithinAt
  -- The determinant of D is the stated Jacobian determinant.
  have hdet (p : ℝ × ℝ × ℝ) :
      (D p).det =
        det3 (Xu p.1 p.2.1 p.2.2) (Xv p.1 p.2.1 p.2.2) (Xw p.1 p.2.1 p.2.2)
          (Yu p.1 p.2.1 p.2.2) (Yv p.1 p.2.1 p.2.2) (Yw p.1 p.2.1 p.2.2)
          (Zu p.1 p.2.1 p.2.2) (Zv p.1 p.2.1 p.2.2) (Zw p.1 p.2.1 p.2.2) := by
    change ((A p).prod ((B p).prod (C p))).det = _
    exact tIII_3_1d
      (Xu p.1 p.2.1 p.2.2) (Xv p.1 p.2.1 p.2.2) (Xw p.1 p.2.1 p.2.2)
      (Yu p.1 p.2.1 p.2.2) (Yv p.1 p.2.1 p.2.2) (Yw p.1 p.2.1 p.2.2)
      (Zu p.1 p.2.1 p.2.2) (Zv p.1 p.2.1 p.2.2) (Zw p.1 p.2.1 p.2.2)
      e₁ e₂ e₃
      (fun x => by simp [e₁])
      (fun x => by simp [e₂])
      (fun x => by simp [e₃])
  haveI hvol2 : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    infer_instance
  haveI hvol : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    infer_instance
  -- Change of variables for the Lebesgue integral on the image of the box.
  have hchange :
      ∫ p in T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃), g p =
        ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃,
          |(D p).det| • g (T p) :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)))
      (f' := D) hS hderiv hinj g
  -- The integrand |det D| * g(T p) equals g(T p) * |J p| pointwise on the box.
  have hJeq : ∀ p : ℝ × ℝ × ℝ,
      |(D p).det| • g (T p) = g (T p) * |J p.1 p.2.1 p.2.2| := by
    intro p
    rw [hdet p, hJ, smul_eq_mul, mul_comm]
  -- Rewrite the left side by the change of variables and match the integrands.
  rw [hchange]
  congr 1
  funext p
  exact hJeq p
end P_tIII_3_2e
alias tIII_3_2e := P_tIII_3_2e.tIII_3_2e

/- III.3.2b: Change of variables for the Lebesgue integral on a box -/
namespace P_tIII_3_2b
theorem tIII_3_2b (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) (X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hT : T = fun p => (X p.1 p.2.1 p.2.2, Y p.1 p.2.1 p.2.2, Z p.1 p.2.1 p.2.2)) (hinj : Set.InjOn T (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) (J : ℝ → ℝ → ℝ → ℝ) (hJ : J = fun u v w => det3 (Xu u v w) (Xv u v w) (Xw u v w) (Yu u v w) (Yv u v w) (Yw u v w) (Zu u v w) (Zv u v w) (Zw u v w)) (g : ℝ × ℝ × ℝ → ℝ) : ∫ p in T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃), g p = ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g (T p) * |J p.1 p.2.1 p.2.2| := by
  -- The open box is contained in the closed box.
  have hbox : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃ ⊆
      Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃ :=
    Set.prod_mono Set.Ioo_subset_Icc_self
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  -- The change of variables map is differentiable on the closed box.
  have hdiff : DifferentiableOn ℝ T
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    rw [hT]
    intro p hp
    rcases Set.mem_prod.mp hp with ⟨hp₁, hp₂⟩
    rcases Set.mem_prod.mp hp₂ with ⟨hp₂', hp₃⟩
    have hW' : (p.1, p.2.1, p.2.2) ∈ W :=
      hR p.1 hp₁ p.2.1 hp₂' p.2.2 hp₃
    have hX' := tIII_3_1b W hW X Xu Xv Xw hX p.1 p.2.1 p.2.2 hW'
    have hY' := tIII_3_1b W hW Y Yu Yv Yw hY p.1 p.2.1 p.2.2 hW'
    have hZ' := tIII_3_1b W hW Z Zu Zv Zw hZ p.1 p.2.1 p.2.2 hW'
    exact (hX'.prodMk (hY'.prodMk hZ')).differentiableAt.differentiableWithinAt
  -- The image of the boundary of the box has measure zero.
  have hbnd : MeasureTheory.volume
      (T '' ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
        (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃))) = 0 :=
    tIII_3_1f a₁ b₁ a₂ b₂ a₃ b₃ T hdiff
  -- The closed-box image minus the open-box image lies in the image of the boundary.
  have hsub : T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
      T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) ⊆
      T '' ((Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
        (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) := by
    rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨p, ⟨hp, fun hpO => hq (Set.mem_image_of_mem T hpO)⟩, rfl⟩
  -- Hence the closed-minus-open image difference is null.
  have hdiff1 : MeasureTheory.volume
      (T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) \
        T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) = 0 :=
    MeasureTheory.measure_mono_null hsub hbnd
  -- The open-minus-closed image difference is empty, since the open box lies in the closed box.
  have h2 : T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) \
      T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) = ∅ := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact absurd (Set.mem_image_of_mem T (hbox hp)) hq
    · intro h
      simp at h
  -- So the two image sets agree almost everywhere.
  have hae : T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) =ᵐ[MeasureTheory.volume]
      T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) :=
    MeasureTheory.ae_eq_set.mpr ⟨hdiff1, by rw [h2, MeasureTheory.measure_empty]⟩
  -- The two source boxes agree almost everywhere.
  have hsrc : (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃) =ᵐ[MeasureTheory.volume]
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    have h1 : (Set.Ioo a₁ b₁ : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Icc a₁ b₁ :=
      MeasureTheory.Ioo_ae_eq_Icc
    have h2' : (Set.Ioo a₂ b₂ : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Icc a₂ b₂ :=
      MeasureTheory.Ioo_ae_eq_Icc
    have h3' : (Set.Ioo a₃ b₃ : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Icc a₃ b₃ :=
      MeasureTheory.Ioo_ae_eq_Icc
    have h23 : (Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃ : Set (ℝ × ℝ)) =ᵐ[MeasureTheory.volume]
        (Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      MeasureTheory.Measure.set_prod_ae_eq h2' h3'
    exact MeasureTheory.Measure.set_prod_ae_eq h1 h23
  -- Replace the closed image integral by the open image integral.
  have hleft :
      ∫ p in T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃), g p =
      ∫ p in T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃), g p :=
    MeasureTheory.setIntegral_congr_set hae
  -- Replace the closed-box integral by the open-box integral on the right side.
  have hright :
      ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃,
          g (T p) * |J p.1 p.2.1 p.2.2| =
      ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃,
          g (T p) * |J p.1 p.2.1 p.2.2| :=
    MeasureTheory.setIntegral_congr_set hsrc
  -- Apply the change of variables theorem on the open box, then conclude.
  calc
    ∫ p in T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃), g p
        = ∫ p in T '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃), g p := hleft
    _ = ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃, g (T p) * |J p.1 p.2.1 p.2.2| :=
        tIII_3_2e a₁ b₁ a₂ b₂ a₃ b₃ W hW hR X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw hX hY hZ T hT hinj J hJ g
    _ = ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, g (T p) * |J p.1 p.2.1 p.2.2| :=
        hright
end P_tIII_3_2b
alias tIII_3_2b := P_tIII_3_2b.tIII_3_2b

/- III.3.2j: Continuous functions on a box are bounded and measurable -/
namespace P_tIII_3_2j
theorem tIII_3_2j (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) ∧ MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) ∧ ∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |f x y z| ≤ K := by
  -- Step 1: the function is continuous on the box, using the box continuity hypothesis.
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨δ, hδ, hlocal⟩ := hf p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hq hdist
    -- Turn the product distance into three coordinate bounds.
    have hcoords : |q.1 - p.1| < δ ∧ |q.2.1 - p.2.1| < δ ∧ |q.2.2 - p.2.2| < δ := by
      simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
    show |f q.1 q.2.1 q.2.2 - f p.1 p.2.1 p.2.2| < ε
    exact hlocal q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2 hcoords.1 hcoords.2.1 hcoords.2.2
  -- Step 2: a continuous function on a box (a measurable set) is a.e. strongly measurable.
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) :=
    hcont.aestronglyMeasurable
      (MeasurableSet.prod measurableSet_Icc
        (MeasurableSet.prod measurableSet_Icc measurableSet_Icc))
  -- Step 3: the box is compact, since it is a product of compact intervals.
  have hcompact : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  -- Step 4: a continuous function on a compact set is bounded.
  obtain ⟨K, hbound⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨hcont, hmeas, K, ?_⟩
  -- Step 5: every value |f x y z| is at most K, since (x, y, z) lies in the box.
  intro x hx y hy z hz
  have hmem : (x, y, z) ∈ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    Set.mk_mem_prod hx (Set.mk_mem_prod hy hz)
  have h3 : |f x y z| ≤ K := by
    have h4 := hbound (x, y, z) hmem
    rw [Real.norm_eq_abs] at h4
    exact h4
  exact h3
end P_tIII_3_2j
alias tIII_3_2j := P_tIII_3_2j.tIII_3_2j

/- III.3.2k: The integral of a function cut off to a set in space -/
namespace P_tIII_3_2k
theorem tIII_3_2k (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (D : Set (ℝ × ℝ × ℝ)) (hD : MeasurableSet D) (hB : D ⊆ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => cut3 D f p.1 p.2.1 p.2.2) (MeasureTheory.volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) ∧ (∃ K : ℝ, ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |cut3 D f x y z| ≤ K) ∧ ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃, cut3 D f p.1 p.2.1 p.2.2 = ∫ p in D, f p.1 p.2.1 p.2.2 := by
  rcases tIII_3_2j a₁ b₁ a₂ b₂ a₃ b₃ f hf with ⟨_, hmeas, ⟨K, hK⟩⟩
  let B : Set (ℝ × ℝ × ℝ) :=
    Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃
  let F : ℝ × ℝ × ℝ → ℝ := fun p => f p.1 p.2.1 p.2.2
  -- Express the cut-off function as an indicator.
  have hfun :
      (fun p : ℝ × ℝ × ℝ => cut3 D f p.1 p.2.1 p.2.2) = D.indicator F := by
    funext p
    simp [F, cut3, Set.indicator]
  refine ⟨?_, ⟨⟨max K 0, ?_⟩, ?_⟩⟩
  · -- The indicator preserves almost-everywhere strong measurability.
    rw [hfun]
    exact hmeas.indicator hD
  · -- Bound the cut-off function using the original bound and zero.
    intro x hx y hy z hz
    by_cases h : (x, y, z) ∈ D
    · simpa [cut3, h] using
        (le_trans (hK x hx y hy z hz) (le_max_left K 0))
    · simpa [cut3, h] using (le_max_right K 0)
  · -- Integrating the indicator over the box restricts the integral to D.
    calc
      ∫ p in B, cut3 D f p.1 p.2.1 p.2.2
          = ∫ p in B, D.indicator F p := by
              rw [hfun]
      _ = ∫ p in B ∩ D, F p := MeasureTheory.setIntegral_indicator hD
      _ = ∫ p in D, F p := by
            rw [Set.inter_eq_right.mpr hB]
end P_tIII_3_2k
alias tIII_3_2k := P_tIII_3_2k.tIII_3_2k

/- III.3.2l: The integrand after a change of variables in space is continuous -/
namespace P_tIII_3_2l
lemma ctsBox_const (a₁ b₁ a₂ b₂ a₃ b₃ k : ℝ) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun _ _ _ => k) := by
  intro x hx y hy z hz ε hε
  refine ⟨1, by positivity, ?_⟩
  intro u hu v hv w hw hux hvy hwz
  simpa using hε

lemma ctsBox_add (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f)
    (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z + g x y z) :=
  (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f g hf hg).1

lemma ctsBox_mul (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f)
    (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z * g x y z) :=
  (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f g hf hg).2.1

lemma ctsBox_neg (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => -f x y z) := by
  have hc := ctsBox_const a₁ b₁ a₂ b₂ a₃ b₃ (-1)
  have hm := ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ (fun _ _ _ => -1) f hc hf
  simpa using hm

lemma ctsBox_sub (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f)
    (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z - g x y z) := by
  have hn := ctsBox_neg a₁ b₁ a₂ b₂ a₃ b₃ g hg
  have ha := ctsBox_add a₁ b₁ a₂ b₂ a₃ b₃ f (fun x y z => -g x y z) hf hn
  simpa [sub_eq_add_neg] using ha

lemma ctsBox_abs (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => |f x y z|) := by
  intro x hx y hy z hz ε hε
  obtain ⟨δ, hδ, hclose⟩ := hf x hx y hy z hz ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv w hw hux hvy hwz
  have hb := hclose u hu v hv w hw hux hvy hwz
  exact lt_of_le_of_lt (abs_abs_sub_abs_le (f u v w) (f x y z)) hb

lemma ctsBox_det3
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ : ℝ → ℝ → ℝ → ℝ)
    (hp₁ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ p₁)
    (hp₂ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ p₂)
    (hp₃ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ p₃)
    (hq₁ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ q₁)
    (hq₂ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ q₂)
    (hq₃ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ q₃)
    (hr₁ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ r₁)
    (hr₂ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ r₂)
    (hr₃ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ r₃) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃
      (fun x y z => det3 (p₁ x y z) (p₂ x y z) (p₃ x y z)
        (q₁ x y z) (q₂ x y z) (q₃ x y z)
        (r₁ x y z) (r₂ x y z) (r₃ x y z)) := by
  -- Each difference of products in the determinant is continuous.
  have hA := ctsBox_sub a₁ b₁ a₂ b₂ a₃ b₃
    (fun x y z => q₂ x y z * r₃ x y z)
    (fun x y z => q₃ x y z * r₂ x y z)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₂ r₃ hq₂ hr₃)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₃ r₂ hq₃ hr₂)
  have hB := ctsBox_sub a₁ b₁ a₂ b₂ a₃ b₃
    (fun x y z => q₃ x y z * r₁ x y z)
    (fun x y z => q₁ x y z * r₃ x y z)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₃ r₁ hq₃ hr₁)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₁ r₃ hq₁ hr₃)
  have hC := ctsBox_sub a₁ b₁ a₂ b₂ a₃ b₃
    (fun x y z => q₁ x y z * r₂ x y z)
    (fun x y z => q₂ x y z * r₁ x y z)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₁ r₂ hq₁ hr₂)
    (ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ q₂ r₁ hq₂ hr₁)
  -- Multiplying each minor by its corresponding entry preserves continuity.
  have hP := ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ p₁
    (fun x y z => q₂ x y z * r₃ x y z - q₃ x y z * r₂ x y z) hp₁ hA
  have hQ := ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ p₂
    (fun x y z => q₃ x y z * r₁ x y z - q₁ x y z * r₃ x y z) hp₂ hB
  have hR := ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ p₃
    (fun x y z => q₁ x y z * r₂ x y z - q₂ x y z * r₁ x y z) hp₃ hC
  -- Adding the three terms gives the full determinant.
  have hsum := ctsBox_add a₁ b₁ a₂ b₂ a₃ b₃
    (fun x y z => p₁ x y z *
      (q₂ x y z * r₃ x y z - q₃ x y z * r₂ x y z))
    (fun x y z => p₂ x y z *
      (q₃ x y z * r₁ x y z - q₁ x y z * r₃ x y z)) hP hQ
  have htotal := ctsBox_add a₁ b₁ a₂ b₂ a₃ b₃
    (fun x y z => p₁ x y z *
      (q₂ x y z * r₃ x y z - q₃ x y z * r₂ x y z) +
      p₂ x y z *
      (q₃ x y z * r₁ x y z - q₁ x y z * r₃ x y z))
    (fun x y z => p₃ x y z *
      (q₁ x y z * r₂ x y z - q₂ x y z * r₁ x y z)) hsum hR
  simpa [det3] using htotal

lemma ctsBox_comp (a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : ℝ)
    (X Y Z : ℝ → ℝ → ℝ → ℝ)
    (hXc : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ X)
    (hYc : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Y)
    (hZc : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ Z)
    (himg : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃,
      X u v w ∈ Set.Icc c₁ d₁ ∧ Y u v w ∈ Set.Icc c₂ d₂ ∧ Z u v w ∈ Set.Icc c₃ d₃)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf : CtsBox c₁ d₁ c₂ d₂ c₃ d₃ f) :
    CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun u v w => f (X u v w) (Y u v w) (Z u v w)) := by
  intro x hx y hy z hz ε hε
  -- The image point lies in the rectangle, so f is continuous there.
  have hI := himg x hx y hy z hz
  obtain ⟨δ₁, hδ₁, hf1⟩ := hf (X x y z) hI.1 (Y x y z) hI.2.1 (Z x y z) hI.2.2 ε hε
  -- X, Y, Z are continuous at (x, y, z) with accuracy δ₁.
  obtain ⟨δX, hδX, hXc'⟩ := hXc x hx y hy z hz δ₁ hδ₁
  obtain ⟨δY, hδY, hYc'⟩ := hYc x hx y hy z hz δ₁ hδ₁
  obtain ⟨δZ, hδZ, hZc'⟩ := hZc x hx y hy z hz δ₁ hδ₁
  -- A common radius that is below each of the three radii.
  have hδ0 : 0 < min δX (min δY δZ) := lt_min hδX (lt_min hδY hδZ)
  have hm1 : min δX (min δY δZ) ≤ δX := min_le_left _ _
  have hm2 : min δX (min δY δZ) ≤ δY := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : min δX (min δY δZ) ≤ δZ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨min δX (min δY δZ), hδ0, ?_⟩
  intro u hu v hv w hw hux hvy hwz
  -- All coordinate closeness conditions hold at the accuracy of each function.
  have hu1 : |u - x| < δX := lt_of_lt_of_le hux hm1
  have hv1 : |v - y| < δX := lt_of_lt_of_le hvy hm1
  have hw1 : |w - z| < δX := lt_of_lt_of_le hwz hm1
  have hu2 : |u - x| < δY := lt_of_lt_of_le hux hm2
  have hv2 : |v - y| < δY := lt_of_lt_of_le hvy hm2
  have hw2 : |w - z| < δY := lt_of_lt_of_le hwz hm2
  have hu3 : |u - x| < δZ := lt_of_lt_of_le hux hm3
  have hv3 : |v - y| < δZ := lt_of_lt_of_le hvy hm3
  have hw3 : |w - z| < δZ := lt_of_lt_of_le hwz hm3
  -- The inner points X, Y, Z stay within δ₁ of their values at (x, y, z).
  have eX : |X u v w - X x y z| < δ₁ := hXc' u hu v hv w hw hu1 hv1 hw1
  have eY : |Y u v w - Y x y z| < δ₁ := hYc' u hu v hv w hw hu2 hv2 hw2
  have eZ : |Z u v w - Z x y z| < δ₁ := hZc' u hu v hv w hw hu3 hv3 hw3
  -- Hence f at the image points is within ε.
  exact hf1 (X u v w) (himg u hu v hv w hw).1 (Y u v w) (himg u hu v hv w hw).2.1
    (Z u v w) (himg u hu v hv w hw).2.2 eX eY eZ

theorem tIII_3_2l (a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : ℝ) (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) (X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (J : ℝ → ℝ → ℝ → ℝ) (hJ : J = fun u v w => det3 (Xu u v w) (Xv u v w) (Xw u v w) (Yu u v w) (Yv u v w) (Yw u v w) (Zu u v w) (Zv u v w) (Zw u v w)) (himg : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, X u v w ∈ Set.Icc c₁ d₁ ∧ Y u v w ∈ Set.Icc c₂ d₂ ∧ Z u v w ∈ Set.Icc c₃ d₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox c₁ d₁ c₂ d₂ c₃ d₃ f) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun u v w => f (X u v w) (Y u v w) (Z u v w) * |J u v w|) := by
  -- Continuity of X, Y, Z and of their partial derivatives on the box, from the earlier theorem.
  obtain ⟨hXc, hXu, hXv, hXw⟩ := tIII_0_5 W hW X Xu Xv Xw hX a₁ b₁ a₂ b₂ a₃ b₃ hR
  obtain ⟨hYc, hYu, hYv, hYw⟩ := tIII_0_5 W hW Y Yu Yv Yw hY a₁ b₁ a₂ b₂ a₃ b₃ hR
  obtain ⟨hZc, hZu, hZv, hZw⟩ := tIII_0_5 W hW Z Zu Zv Zw hZ a₁ b₁ a₂ b₂ a₃ b₃ hR
  -- The Jacobian determinant J is continuous on the box, since it is a determinant of continuous entries.
  have hJc : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ J := by
    rw [hJ]
    exact ctsBox_det3 a₁ b₁ a₂ b₂ a₃ b₃ Xu Xv Xw Yu Yv Yw Zu Zv Zw hXu hXv hXw hYu hYv hYw hZu hZv hZw
  -- The absolute value of a continuous function is continuous, so |J| is continuous.
  have hAbsJ : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun u v w => |J u v w|) :=
    ctsBox_abs a₁ b₁ a₂ b₂ a₃ b₃ J hJc
  -- The composition u ↦ f(X, Y, Z) is continuous, because f is continuous on the image rectangle.
  have hComp := ctsBox_comp a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ X Y Z hXc hYc hZc himg f hf
  -- The integrand is a product of two continuous functions, hence continuous.
  exact ctsBox_mul a₁ b₁ a₂ b₂ a₃ b₃ (fun u v w => f (X u v w) (Y u v w) (Z u v w))
    (fun u v w => |J u v w|) hComp hAbsJ
end P_tIII_3_2l
alias tIII_3_2l := P_tIII_3_2l.tIII_3_2l

/- III.3.2c: Change of variables in triple integrals -/
namespace P_tIII_3_2c
theorem tIII_3_2c (a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (k₁ : c₁ ≤ d₁) (k₂ : c₂ ≤ d₂) (k₃ : c₃ ≤ d₃) (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (hR : ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, ∀ w ∈ Set.Icc a₃ b₃, (u, v, w) ∈ W) (X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw : ℝ → ℝ → ℝ → ℝ) (hX : C1On3 W X Xu Xv Xw) (hY : C1On3 W Y Yu Yv Yw) (hZ : C1On3 W Z Zu Zv Zw) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hT : T = fun p => (X p.1 p.2.1 p.2.2, Y p.1 p.2.1 p.2.2, Z p.1 p.2.1 p.2.2)) (hinj : Set.InjOn T (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ×ˢ Set.Ioo a₃ b₃)) (J : ℝ → ℝ → ℝ → ℝ) (hJ : J = fun u v w => det3 (Xu u v w) (Xv u v w) (Xw u v w) (Yu u v w) (Yv u v w) (Yw u v w) (Zu u v w) (Zv u v w) (Zw u v w)) (D : Set (ℝ × ℝ × ℝ)) (hD : D = T '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃)) (hB : D ⊆ Set.Icc c₁ d₁ ×ˢ Set.Icc c₂ d₂ ×ˢ Set.Icc c₃ d₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox c₁ d₁ c₂ d₂ c₃ d₃ f) (I : ℝ) (hI : HasInt3 c₁ d₁ c₂ d₂ c₃ d₃ (cut3 D f) I) : I = integral a₁ b₁ (fun u => integral a₂ b₂ (fun v => integral a₃ b₃ (fun w => f (X u v w) (Y u v w) (Z u v w) * |J u v w|))) := by
  subst hT hJ hD
  -- The coordinate map is continuous on the box.
  have hTc : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (X p.1 p.2.1 p.2.2, Y p.1 p.2.1 p.2.2, Z p.1 p.2.1 p.2.2))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    intro p hp
    have h := hR p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    exact ((tIII_3_1b W hW X Xu Xv Xw hX p.1 p.2.1 p.2.2 h).continuousAt.prodMk
      ((tIII_3_1b W hW Y Yu Yv Yw hY p.1 p.2.1 p.2.2 h).continuousAt.prodMk
        (tIII_3_1b W hW Z Zu Zv Zw hZ p.1 p.2.1 p.2.2 h).continuousAt)).continuousWithinAt
  -- The image of the box is compact, hence measurable.
  have hDm := ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    hTc).measurableSet
  -- The triple integral of the cut-off function is the integral over the image.
  have hcut := tIII_3_2k c₁ d₁ c₂ d₂ c₃ d₃ _ hDm hB f hf
  have e1 := tIII_3_0d c₁ d₁ c₂ d₂ c₃ d₃ k₁ k₂ k₃ _ hcut.2.1 hcut.1 I hI
  -- Change of variables.
  have e2 := tIII_3_2b a₁ b₁ a₂ b₂ a₃ b₃ W hW hR X Y Z Xu Xv Xw Yu Yv Yw Zu Zv Zw hX hY hZ
    _ rfl hinj _ rfl (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
  -- The new integrand is continuous, so its integral over the box is the iterated one.
  have hG := tIII_3_2l a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ W hW hR X Y Z Xu Xv Xw Yu Yv Yw
    Zu Zv Zw hX hY hZ _ rfl (fun u hu v hv w hw => by
      have h := hB (Set.mem_image_of_mem _
        (show (u, v, w) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃ from ⟨hu, hv, hw⟩))
      exact ⟨h.1, h.2.1, h.2.2⟩) f hf
  have hj := tIII_3_2j a₁ b₁ a₂ b₂ a₃ b₃ _ hG
  have e3 := tIII_3_0d a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ _ hj.2.2 hj.2.1 _
    (tIII_2_3 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ _ hG)
  exact ((e1.trans hcut.2.2).trans e2).trans e3.symm
end P_tIII_3_2c
alias tIII_3_2c := P_tIII_3_2c.tIII_3_2c

/- III.3.3b: Polar coordinates of a point -/
namespace P_tIII_3_3b
theorem tIII_3_3b (x y : ℝ) : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ ∧ y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ ∧ (0 ≤ y → θ ≤ Real.pi) := by
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  -- The square of the radius is the sum of the coordinate squares.
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity)]
  -- The radius is nonnegative.
  have hrnon : 0 ≤ r := by
    dsimp [r]
    exact Real.sqrt_nonneg _
  by_cases hz : r = 0
  · -- A zero radius forces both coordinates to vanish.
    have hx : x = 0 := by nlinarith [hr2, sq_nonneg y]
    have hy : y = 0 := by nlinarith [hr2, sq_nonneg x]
    refine ⟨0, le_rfl, ?_, ?_, ?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · simp [hx, hy]
    · simp [hx, hy]
    · intro _
      linarith [Real.pi_pos]
  · -- A nonzero radius is positive.
    have hrpos : 0 < r := by
      by_contra hn
      have hrle : r ≤ 0 := le_of_not_gt hn
      exact hz (le_antisymm hrle hrnon)
    -- The x-coordinate lies between minus the radius and the radius.
    have hxle : x ≤ r := by
      by_contra hn
      have hxr : r < x := lt_of_not_ge hn
      have hp : 0 < (x - r) * (x + r) :=
        mul_pos (sub_pos.mpr hxr) (by linarith)
      nlinarith [hr2, sq_nonneg y]
    have hxge : -r ≤ x := by
      by_contra hn
      have hxr : x < -r := lt_of_not_ge hn
      have hp : 0 < (-x - r) * (-x + r) :=
        mul_pos (sub_pos.mpr (by linarith)) (by linarith)
      nlinarith [hr2, sq_nonneg y]
    -- The normalized x-coordinate is in the domain of arccos.
    have huge : -1 ≤ x / r :=
      (le_div_iff₀ hrpos).2 (by linarith)
    have hule : x / r ≤ 1 :=
      (div_le_iff₀ hrpos).2 (by linarith)
    -- The square of the normalized absolute y-coordinate is the missing sine square.
    have hsq : 1 - (x / r) ^ 2 = (|y| / r) ^ 2 := by
      have habs : |y| ^ 2 = y ^ 2 := by simpa using (sq_abs y)
      field_simp [ne_of_gt hrpos]
      nlinarith [hr2, habs]
    -- The sine magnitude is nonnegative.
    have hradnon : 0 ≤ 1 - (x / r) ^ 2 := by
      rw [hsq]
      positivity
    -- Taking nonnegative square roots gives the normalized absolute y-coordinate.
    have hroot : Real.sqrt (1 - (x / r) ^ 2) = |y| / r := by
      have ha : 0 ≤ Real.sqrt (1 - (x / r) ^ 2) :=
        Real.sqrt_nonneg _
      have hb : 0 ≤ |y| / r :=
        div_nonneg (abs_nonneg y) hrnon
      have habsq :
          (Real.sqrt (1 - (x / r) ^ 2)) ^ 2 = (|y| / r) ^ 2 := by
        rw [Real.sq_sqrt hradnon]
        exact hsq
      rcases le_total (Real.sqrt (1 - (x / r) ^ 2)) (|y| / r) with hab | hba
      · by_contra hne
        have hlt : Real.sqrt (1 - (x / r) ^ 2) < |y| / r :=
          lt_of_le_of_ne hab hne
        have hp :
            0 < ((|y| / r) - Real.sqrt (1 - (x / r) ^ 2)) *
                ((|y| / r) + Real.sqrt (1 - (x / r) ^ 2)) :=
          mul_pos (sub_pos.mpr hlt) (by linarith [ha, hb])
        nlinarith [hab, habsq]
      · by_contra hne
        have hlt : |y| / r < Real.sqrt (1 - (x / r) ^ 2) :=
          lt_of_le_of_ne hba (Ne.symm hne)
        have hp :
            0 < (Real.sqrt (1 - (x / r) ^ 2) - (|y| / r)) *
                (Real.sqrt (1 - (x / r) ^ 2) + (|y| / r)) :=
          mul_pos (sub_pos.mpr hlt) (by linarith [ha, hb])
        nlinarith [hba, habsq]
    -- The cosine at the arccosine gives back the normalized x-coordinate.
    have hcos :
        r * Real.cos (Real.arccos (x / r)) = x := by
      rw [Real.cos_arccos huge hule]
      field_simp [ne_of_gt hrpos] <;> ring
    -- Multiplying the normalized absolute y-coordinate by the radius gives |y|.
    have hrabs : r * (|y| / r) = |y| := by
      field_simp [ne_of_gt hrpos] <;> ring
    -- The sine at the arccosine, times the radius, gives |y|.
    have hsin : r * Real.sin (Real.arccos (x / r)) = |y| := by
      rw [Real.sin_arccos, hroot, hrabs]
    by_cases hy : 0 ≤ y
    · -- For nonnegative y, arccos gives the required angle.
      have htheta0 : 0 ≤ Real.arccos (x / r) := Real.arccos_nonneg _
      have hthetaPi : Real.arccos (x / r) ≤ Real.pi :=
        Real.arccos_le_pi _
      refine ⟨Real.arccos (x / r), htheta0, ?_, ?_, ?_, ?_⟩
      · nlinarith [Real.pi_pos]
      · change x = r * Real.cos (Real.arccos (x / r))
        exact hcos.symm
      · change y = r * Real.sin (Real.arccos (x / r))
        rw [hsin, abs_of_nonneg hy]
      · intro _
        exact hthetaPi
    · -- For negative y, the angle 2π - arccos gives the required point.
      have hy' : y < 0 := lt_of_not_ge hy
      have htheta0 : 0 ≤ Real.arccos (x / r) := Real.arccos_nonneg _
      have hthetaPi : Real.arccos (x / r) ≤ Real.pi :=
        Real.arccos_le_pi _
      refine ⟨2 * Real.pi - Real.arccos (x / r), ?_, ?_, ?_, ?_, ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Real.arccos_nonneg (x / r)]
      · change x = r * Real.cos (2 * Real.pi - Real.arccos (x / r))
        rw [Real.cos_two_pi_sub]
        exact hcos.symm
      · change y = r * Real.sin (2 * Real.pi - Real.arccos (x / r))
        rw [Real.sin_two_pi_sub, mul_neg, hsin, abs_of_neg hy']
        ring
      · intro h
        exact absurd h (not_le.mpr hy')
end P_tIII_3_3b
alias tIII_3_3b := P_tIII_3_3b.tIII_3_3b

/- III.3.3c: Polar coordinates are unique -/
namespace P_tIII_3_3c
theorem tIII_3_3c (r r' θ θ' : ℝ) (hr : 0 < r) (hr' : 0 < r') (h : 0 < θ ∧ θ < 2 * Real.pi) (h' : 0 < θ' ∧ θ' < 2 * Real.pi) (h₁ : r * Real.cos θ = r' * Real.cos θ') (h₂ : r * Real.sin θ = r' * Real.sin θ') : r = r' ∧ θ = θ' := by
  -- Squaring the cosine terms preserves their equality.
  have hcos_sq : (r * Real.cos θ) ^ 2 = (r' * Real.cos θ') ^ 2 := by
    rw [h₁]
  -- Squaring the sine terms preserves their equality.
  have hsin_sq : (r * Real.sin θ) ^ 2 = (r' * Real.sin θ') ^ 2 := by
    rw [h₂]
  -- The squared coordinates sum to the squared radius.
  have hnorm : r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
    calc
      r ^ 2 = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        rw [Real.sin_sq_add_cos_sq]
        ring
      _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by ring
  -- The primed squared coordinates likewise sum to the squared radius.
  have hnorm' : r' ^ 2 = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by
    calc
      r' ^ 2 = r' ^ 2 * (Real.sin θ' ^ 2 + Real.cos θ' ^ 2) := by
        rw [Real.sin_sq_add_cos_sq]
        ring
      _ = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by ring
  -- Equality of the squared coordinates gives equality of squared radii.
  have hr_sq : r ^ 2 = r' ^ 2 := by
    calc
      r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := hnorm
      _ = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by rw [hcos_sq, hsin_sq]
      _ = r' ^ 2 := hnorm'.symm
  -- Since both radii are positive, equality of their squares gives equality.
  have hr_eq : r = r' := by nlinarith
  -- Equal radii allow cancellation in the cosine coordinate.
  have hcos_mul : r * Real.cos θ = r * Real.cos θ' := by
    simpa [hr_eq] using h₁
  -- Cancel the positive radius to equate the cosines.
  have hcos : Real.cos θ = Real.cos θ' :=
    mul_left_cancel₀ (ne_of_gt hr) hcos_mul
  -- Equal radii allow cancellation in the sine coordinate.
  have hsin_mul : r * Real.sin θ = r * Real.sin θ' := by
    simpa [hr_eq] using h₂
  -- Cancel the positive radius to equate the sines.
  have hsin : Real.sin θ = Real.sin θ' :=
    mul_left_cancel₀ (ne_of_gt hr) hsin_mul
  -- The cosine of the angle difference is one.
  have hcos_diff : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq θ']
  -- The angle difference lies strictly above negative two pi.
  have hlow : -(2 * Real.pi) < θ - θ' := by
    linarith [h.1, h'.2]
  -- The angle difference lies strictly below two pi.
  have hhigh : θ - θ' < 2 * Real.pi := by
    linarith [h.2, h'.1]
  -- In this interval, cosine equal to one forces the difference to vanish.
  have hzero : θ - θ' = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt hlow hhigh).mp hcos_diff
  -- The radii and angles are therefore equal.
  exact ⟨hr_eq, by linarith⟩
end P_tIII_3_3c
alias tIII_3_3c := P_tIII_3_3c.tIII_3_3c

/- III.3.3d: The disc as a region between two graphs -/
namespace P_tIII_3_3d
theorem tIII_3_3d (R : ℝ) (hR : 0 < R) (x y : ℝ) : x ^ 2 + y ^ 2 ≤ R ^ 2 ↔ x ∈ Set.Icc (-R) R ∧ -Real.sqrt (R ^ 2 - x ^ 2) ≤ y ∧ y ≤ Real.sqrt (R ^ 2 - x ^ 2) := by
  constructor
  · intro h
    -- The disk inequality bounds the square of the first coordinate.
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg y]
    -- The first coordinate is no greater than the radius.
    have hxhi : x ≤ R := by
      by_contra hn
      have hlt : R < x := lt_of_not_ge hn
      have hsum : 0 < x + R := by linarith
      have hprod : 0 < (x - R) * (x + R) :=
        mul_pos (by linarith) hsum
      nlinarith [hprod]
    -- The first coordinate is no less than the negative radius.
    have hxlo : -R ≤ x := by
      by_contra hn
      have hlt : x < -R := lt_of_not_ge hn
      have hprod : 0 < (-R - x) * (R - x) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hprod]
    -- The first coordinate belongs to the interval from negative to positive radius.
    have hxmem : x ∈ Set.Icc (-R) R := by
      exact ⟨hxlo, hxhi⟩
    -- The square of the second coordinate is bounded by the remaining radius squared.
    have hdiff : y ^ 2 ≤ R ^ 2 - x ^ 2 := by
      nlinarith
    -- The absolute value of the second coordinate is bounded by the square root.
    have hyabs : |y| ≤ Real.sqrt (R ^ 2 - x ^ 2) :=
      Real.abs_le_sqrt hdiff
    -- The absolute-value bound gives the lower bound on the second coordinate.
    have hyl : -Real.sqrt (R ^ 2 - x ^ 2) ≤ y :=
      (abs_le.mp hyabs).1
    -- The absolute-value bound gives the upper bound on the second coordinate.
    have hyu : y ≤ Real.sqrt (R ^ 2 - x ^ 2) :=
      (abs_le.mp hyabs).2
    exact ⟨hxmem, hyl, hyu⟩
  · rintro ⟨hx, hyl, hyu⟩
    -- The interval membership gives the lower bound on the first coordinate.
    have hxlo : -R ≤ x := hx.1
    -- The interval membership gives the upper bound on the first coordinate.
    have hxhi : x ≤ R := hx.2
    -- The difference of the radius and the first coordinate is nonnegative.
    have hleft : 0 ≤ R - x := by linarith
    -- The sum of the radius and the first coordinate is nonnegative.
    have hright : 0 ≤ R + x := by linarith
    -- The square of the first coordinate is bounded by the radius squared.
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      nlinarith [mul_nonneg hleft hright]
    -- The radicand is nonnegative.
    have hrad : 0 ≤ R ^ 2 - x ^ 2 := by linarith
    -- Squaring the square root recovers the radicand.
    have hsqrt : (Real.sqrt (R ^ 2 - x ^ 2)) ^ 2 = R ^ 2 - x ^ 2 :=
      Real.sq_sqrt hrad
    -- The coordinate bounds imply the relevant product is nonnegative.
    have hprod :
        0 ≤ (Real.sqrt (R ^ 2 - x ^ 2) - y) *
          (Real.sqrt (R ^ 2 - x ^ 2) + y) :=
      mul_nonneg (by linarith [hyu]) (by linarith [hyl])
    -- The product bound and the square-root identity give the disk inequality.
    nlinarith [hprod, hsqrt]
end P_tIII_3_3d
alias tIII_3_3d := P_tIII_3_3d.tIII_3_3d

/- III.3.3a: The disc as a region between graphs and in polar coordinates -/
namespace P_tIII_3_3a
theorem tIII_3_3a (R : ℝ) (hR : 0 < R) (T : ℝ × ℝ → ℝ × ℝ) (hT : T = fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) : T '' (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) = {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ∧ Set.InjOn T (Set.Ioo 0 R ×ˢ Set.Ioo 0 (2 * Real.pi)) ∧ ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ R ^ 2 ↔ x ∈ Set.Icc (-R) R ∧ -Real.sqrt (R ^ 2 - x ^ 2) ≤ y ∧ y ≤ Real.sqrt (R ^ 2 - x ^ 2) := by
  subst hT
  refine ⟨?_, ?_, ?_⟩
  · -- The image of the rectangle is exactly the closed disc.
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp, hpeq⟩ := hz
      have hp' : (0 ≤ p.1 ∧ p.1 ≤ R) ∧ (0 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi) := hp
      -- Read off the coordinates of z from the polar image of p.
      have h1 : z.1 = p.1 * Real.cos p.2 := congrArg Prod.fst hpeq.symm
      have h2 : z.2 = p.1 * Real.sin p.2 := congrArg Prod.snd hpeq.symm
      -- The trigonometric squares sum to one.
      have hsc : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := by
        linarith [Real.sin_sq_add_cos_sq p.2]
      -- The squared polar radius is p.1 squared.
      have key : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [hsc, mul_one]
      -- The radius is at most R, so its square is at most R squared.
      have hp1sq : p.1 ^ 2 ≤ R ^ 2 := by
        nlinarith [hp'.1.1, hp'.1.2]
      show z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2
      rw [h1, h2, key]
      exact hp1sq
    · intro hz
      have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := hz
      -- Polar coordinates represent the point z.
      obtain ⟨θ, hθ0, hθ2, hx, hy, _⟩ := tIII_3_3b z.1 z.2
      -- Name the radius.
      set r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2) with hr_def
      -- The radius squared is the sum of the squared coordinates.
      have hr2 : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      -- The disc condition forces r ≤ R.
      have hrR : r ≤ R := by
        nlinarith [hr2, hz', hr0, hR]
      refine ⟨(r, θ), Set.mk_mem_prod (Set.mem_Icc.mpr ⟨hr0, hrR⟩) (Set.mem_Icc.mpr ⟨hθ0, hθ2⟩), ?_⟩
      -- The polar point maps back to z.
      show (r * Real.cos θ, r * Real.sin θ) = z
      exact Prod.ext hx.symm hy.symm
  · -- The map is injective on the open rectangle.
    intro p hp q hq hpq
    have hp' : (0 < p.1 ∧ p.1 < R) ∧ (0 < p.2 ∧ p.2 < 2 * Real.pi) := hp
    have hq' : (0 < q.1 ∧ q.1 < R) ∧ (0 < q.2 ∧ q.2 < 2 * Real.pi) := hq
    -- Equal images give equal cosine and sine coordinates.
    have hcos : p.1 * Real.cos p.2 = q.1 * Real.cos q.2 := congrArg Prod.fst hpq
    have hsin : p.1 * Real.sin p.2 = q.1 * Real.sin q.2 := congrArg Prod.snd hpq
    -- Uniqueness of polar coordinates in the open rectangle.
    have huniq := tIII_3_3c p.1 q.1 p.2 q.2 hp'.1.1 hq'.1.1
      ⟨hp'.2.1, hp'.2.2⟩ ⟨hq'.2.1, hq'.2.2⟩ hcos hsin
    exact Prod.ext huniq.1 huniq.2
  · -- The disc description is the given axiom.
    exact fun x y => tIII_3_3d R hR x y
end P_tIII_3_3a
alias tIII_3_3a := P_tIII_3_3a.tIII_3_3a

/- III.3.3e: Polar coordinates have continuous partial derivatives -/
namespace P_tIII_3_3e
lemma cts2_of_continuous (g : ℝ → ℝ → ℝ) (a b : ℝ)
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) : Cts2 g a b := by
  rw [Metric.continuous_iff] at hg
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hg (a, b) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hxa hyb
  have hxy : dist (x, y) (a, b) < δ := by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hxa hyb
  simpa [Real.dist_eq] using hbound (x, y) hxy

theorem tIII_3_3e : C1On Set.univ (fun r θ => r * Real.cos θ) (fun _ θ => Real.cos θ) (fun r θ => -(r * Real.sin θ)) ∧ C1On Set.univ (fun r θ => r * Real.sin θ) (fun _ θ => Real.sin θ) (fun r θ => r * Real.cos θ) := by
  constructor
  · intro r θ hmem
    -- The radial partial derivative of r cos θ in r is cos θ.
    have hrad : HasDer Set.univ (fun s => s * Real.cos θ) r (Real.cos θ) := by
      rw [t4_1_0w]
      have h := ((hasDerivAt_id' r).mul_const (Real.cos θ)).hasDerivWithinAt (s := Set.univ)
      convert h using 1 <;> first | rfl | ring
    -- The angular partial derivative of r cos θ in θ is -(r sin θ).
    have htheta : HasDer Set.univ (fun t => r * Real.cos t) θ (-(r * Real.sin θ)) := by
      rw [t4_1_0w]
      have h := ((Real.hasDerivAt_cos θ).const_mul r).hasDerivWithinAt (s := Set.univ)
      convert h using 1 <;> first | rfl | ring
    -- The partial derivative cos θ is continuous.
    have hcos : Cts2 (fun _ θ => Real.cos θ) r θ :=
      cts2_of_continuous (fun _ θ => Real.cos θ) r θ (by continuity)
    -- The partial derivative -(r sin θ) is continuous.
    have hneg : Cts2 (fun r θ => -(r * Real.sin θ)) r θ :=
      cts2_of_continuous (fun r θ => -(r * Real.sin θ)) r θ (by continuity)
    exact ⟨hrad, htheta, hcos, hneg⟩
  · intro r θ hmem
    -- The radial partial derivative of r sin θ in r is sin θ.
    have hrad : HasDer Set.univ (fun s => s * Real.sin θ) r (Real.sin θ) := by
      rw [t4_1_0w]
      have h := ((hasDerivAt_id' r).mul_const (Real.sin θ)).hasDerivWithinAt (s := Set.univ)
      convert h using 1 <;> first | rfl | ring
    -- The angular partial derivative of r sin θ in θ is r cos θ.
    have htheta : HasDer Set.univ (fun t => r * Real.sin t) θ (r * Real.cos θ) := by
      rw [t4_1_0w]
      have h := ((Real.hasDerivAt_sin θ).const_mul r).hasDerivWithinAt (s := Set.univ)
      convert h using 1 <;> first | rfl | ring
    -- The partial derivative sin θ is continuous.
    have hsin : Cts2 (fun _ θ => Real.sin θ) r θ :=
      cts2_of_continuous (fun _ θ => Real.sin θ) r θ (by continuity)
    -- The partial derivative r cos θ is continuous.
    have hcos : Cts2 (fun r θ => r * Real.cos θ) r θ :=
      cts2_of_continuous (fun r θ => r * Real.cos θ) r θ (by continuity)
    exact ⟨hrad, htheta, hsin, hcos⟩
end P_tIII_3_3e
alias tIII_3_3e := P_tIII_3_3e.tIII_3_3e

/- III.3.3f: The half circle is a continuous graph -/
namespace P_tIII_3_3f
lemma contAt_of_continuous_aux (X : Set ℝ) (g : ℝ → ℝ) (hg : Continuous g) (x₀ : ℝ) :
    ContAt X g x₀ := by
  -- A continuous function is continuous at x₀ in the ε-δ sense, restricted to any set X.
  intro ε hε
  rcases Metric.continuous_iff.mp hg x₀ ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, ?_⟩
  intro x _ hx
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq]
    exact hx
  have hout := h x hdist
  rw [Real.dist_eq] at hout
  exact hout

theorem tIII_3_3f (R : ℝ) (hR : 0 < R) : ContOn (Set.Icc (-R) R) (fun x => Real.sqrt (R ^ 2 - x ^ 2)) ∧ ContOn (Set.Icc (-R) R) (fun x => -Real.sqrt (R ^ 2 - x ^ 2)) ∧ ∀ x ∈ Set.Icc (-R) R, -R ≤ -Real.sqrt (R ^ 2 - x ^ 2) ∧ -Real.sqrt (R ^ 2 - x ^ 2) ≤ Real.sqrt (R ^ 2 - x ^ 2) ∧ Real.sqrt (R ^ 2 - x ^ 2) ≤ R := by
  -- The polynomial R^2 - x^2 is continuous.
  have hpoly : Continuous (fun x : ℝ => R ^ 2 - x ^ 2) :=
    continuous_const.sub (continuous_pow 2)
  -- The upper half-circle function is continuous, as sqrt of a continuous function.
  have hplus : Continuous (fun x : ℝ => Real.sqrt (R ^ 2 - x ^ 2)) :=
    Real.continuous_sqrt.comp hpoly
  -- The lower half-circle function is the negative of the upper one, hence continuous.
  have hminus : Continuous (fun x : ℝ => -Real.sqrt (R ^ 2 - x ^ 2)) :=
    hplus.neg
  -- Continuity on the interval follows from global continuity.
  have hplus_on :
      ContOn (Set.Icc (-R) R) (fun x => Real.sqrt (R ^ 2 - x ^ 2)) := by
    intro x _
    exact contAt_of_continuous_aux _ _ hplus x
  -- Same for the lower half-circle.
  have hminus_on :
      ContOn (Set.Icc (-R) R) (fun x => -Real.sqrt (R ^ 2 - x ^ 2)) := by
    intro x _
    exact contAt_of_continuous_aux _ _ hminus x
  -- The bounds on the interval.
  have hbounds :
      ∀ x ∈ Set.Icc (-R) R,
        -R ≤ -Real.sqrt (R ^ 2 - x ^ 2) ∧
          -Real.sqrt (R ^ 2 - x ^ 2) ≤ Real.sqrt (R ^ 2 - x ^ 2) ∧
          Real.sqrt (R ^ 2 - x ^ 2) ≤ R := by
    intro x hx
    rcases hx with ⟨hlo, hhi⟩
    -- The product (R - x)(R + x) is nonnegative on the interval.
    have hprod : 0 ≤ (R - x) * (R + x) :=
      mul_nonneg (by linarith) (by linarith)
    -- Hence the radicand R^2 - x^2 is nonnegative.
    have hrad : 0 ≤ R ^ 2 - x ^ 2 := by
      nlinarith [hprod]
    -- The square root is nonnegative.
    have hsqrt : 0 ≤ Real.sqrt (R ^ 2 - x ^ 2) :=
      Real.sqrt_nonneg _
    -- Squaring the square root gives back the radicand.
    have hs2 : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 :=
      Real.sq_sqrt hrad
    -- So the square root is at most R, since its square is at most R^2.
    have hup : Real.sqrt (R ^ 2 - x ^ 2) ≤ R := by
      nlinarith [hs2, hsqrt, sq_nonneg x, hR]
    -- The lower bound -R ≤ -sqrt follows from the upper bound, and the middle inequality from nonnegativity.
    exact ⟨by linarith, by linarith, hup⟩
  exact ⟨hplus_on, hminus_on, hbounds⟩
end P_tIII_3_3f
alias tIII_3_3f := P_tIII_3_3f.tIII_3_3f

/- III.3.3: Polar coordinates -/
namespace P_tIII_3_3
theorem tIII_3_3 (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ → ℝ) (hf : CtsRect (-R) R (-R) R f) : integral (-R) R (fun x => integral (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2)) (f x)) = integral 0 R (fun r => integral 0 (2 * Real.pi) (fun θ => f (r * Real.cos θ) (r * Real.sin θ) * r)) := by
  obtain ⟨c1, c2, c3⟩ := tIII_3_3f R hR
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hRR : -R ≤ R := by linarith
  have hV : Open2 Set.univ := fun x y _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩
  -- The left side is the double integral over the region between the two half circles.
  obtain ⟨i1, i2⟩ := tIII_1_11 (-R) R (-R) R hRR hRR _ _ c2 c1 c3 f hf
  obtain ⟨t1, t2, t3⟩ := tIII_3_3a R hR _ rfl
  obtain ⟨hX, hY⟩ := tIII_3_3e
  -- On the square this region is the disc.
  have hcut : ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      onRegion (fun x => -Real.sqrt (R ^ 2 - x ^ 2)) (fun x => Real.sqrt (R ^ 2 - x ^ 2)) f x y =
        cut2 {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} f x y := by
    intro x hx y _
    unfold onRegion cut2
    by_cases hd : x ^ 2 + y ^ 2 ≤ R ^ 2
    · rw [if_pos ((t3 x y).mp hd).2,
        if_pos (show (x, y) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} from hd)]
    · rw [if_neg (fun h' => hd ((t3 x y).mpr ⟨hx, h'⟩)),
        if_neg (show (x, y) ∉ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} from hd)]
  obtain ⟨j1, j2⟩ := tIII_1_0 (-R) R (-R) R _ _ hcut
  have hB : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro p hp
    have h1 := (t3 p.1 p.2).mp hp
    have h2 := c3 p.1 h1.1
    exact ⟨h1.1, ⟨h2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩⟩
  -- Change of variables on [0, R] × [0, 2π].
  have hmain := tIII_3_2 0 R 0 (2 * Real.pi) (-R) R (-R) R hR.le hpi hRR hRR Set.univ hV
    (fun _ _ _ _ => trivial) _ _ _ _ _ _ hX hY _ rfl t2 _ t1.symm hB f hf (j1.mp i1)
  have hc := tIII_3_2i 0 R 0 (2 * Real.pi) (-R) R (-R) R Set.univ hV (fun _ _ _ _ => trivial)
    _ _ _ _ _ _ hX hY (fun r hr θ hθ => by
      have hm : (r * Real.cos θ, r * Real.sin θ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
        rw [← t1]
        exact ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
      exact ⟨(hB hm).1, (hB hm).2⟩) f hf
  refine i2.symm.trans (j2.trans (hmain.trans
    ((tIII_1_6 0 R 0 (2 * Real.pi) hR.le hpi _ hc).2.trans ?_)))
  refine (tIII_1_0a 0 R _ _ fun r hr => ?_).2
  refine (tIII_1_0a 0 (2 * Real.pi) _ _ fun θ _ => ?_).2
  -- The Jacobian determinant is r.
  have hdet : Real.cos θ * (r * Real.cos θ) - -(r * Real.sin θ) * Real.sin θ = r := by
    linear_combination r * Real.sin_sq_add_cos_sq θ
  beta_reduce
  rw [hdet, abs_of_nonneg hr.1]
end P_tIII_3_3
alias tIII_3_3 := P_tIII_3_3.tIII_3_3

/- III.3.4: Cylindrical coordinates -/
namespace P_tIII_3_4
theorem tIII_3_4 (R c d : ℝ) (hR : 0 < R) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox (-R) R (-R) R c d f) : integral (-R) R (fun x => integral (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2)) (fun y => integral c d (f x y))) = integral 0 R (fun r => integral 0 (2 * Real.pi) (fun θ => integral c d (fun z => r * f (r * Real.cos θ) (r * Real.sin θ) z))) := by
  -- Polar coordinates for the function (x, y) ↦ ∫ f(x, y, z) dz.
  refine (tIII_3_3 R hR (fun x y => integral c d (f x y))
    (tIII_2_4 (-R) R (-R) R c d hcd f hf)).trans ?_
  refine (tIII_1_0a 0 R _ _ fun r hr => ?_).2
  refine (tIII_1_0a 0 (2 * Real.pi) _ _ fun θ _ => ?_).2
  have hx : r * Real.cos θ ∈ Set.Icc (-R) R := by
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, hr.1, hr.2]
  have hy : r * Real.sin θ ∈ Set.Icc (-R) R := by
    constructor <;> nlinarith [Real.neg_one_le_sin θ, Real.sin_le_one θ, hr.1, hr.2]
  -- The factor r moves inside the integral over z.
  have h1 := (tIII_0_8 (-R) R (-R) R c d f f hf hf).2.2.1 _ hx
  have h2 := (tIII_0_3 (-R) R c d _ _ 0 h1 h1).1 _ hy
  have h3 := (t6_4_1b c d r hcd _ (t6_1_9 c d hcd _ h2)).2
  beta_reduce
  rw [h3]
  ring
end P_tIII_3_4
alias tIII_3_4 := P_tIII_3_4.tIII_3_4

/- III.3.5b: The half disc and its polar coordinates -/
namespace P_tIII_3_5b
theorem tIII_3_5b (R : ℝ) (hR : 0 < R) (T : ℝ × ℝ → ℝ × ℝ) (hT : T = fun p => (p.1 * Real.sin p.2, p.1 * Real.cos p.2)) : T '' (Set.Icc 0 R ×ˢ Set.Icc 0 Real.pi) = {p | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ∧ Set.InjOn T (Set.Ioo 0 R ×ˢ Set.Ioo 0 Real.pi) := by
  constructor
  · ext q
    constructor
    · intro hq
      rcases hq with ⟨p, hp, hpq⟩
      subst q
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      rw [hT]
      change 0 ≤ p.1 * Real.sin p.2 ∧
        (p.1 * Real.sin p.2) ^ 2 + (p.1 * Real.cos p.2) ^ 2 ≤ R ^ 2
      constructor
      · exact mul_nonneg hp.1.1
          (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
      · have hnorm :
            (p.1 * Real.sin p.2) ^ 2 + (p.1 * Real.cos p.2) ^ 2 = p.1 ^ 2 := by
          calc
            (p.1 * Real.sin p.2) ^ 2 + (p.1 * Real.cos p.2) ^ 2 =
                p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
            _ = p.1 ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
        nlinarith [hnorm]
    · intro hq
      change 0 ≤ q.1 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 at hq
      -- Represent the point with a polar radius and angle.
      obtain ⟨θ, hθ0, hθ2, hx, hy, hθpi⟩ := tIII_3_3b q.2 q.1
      have hsum : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
      let r : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
      have hr0 : 0 ≤ r := by
        dsimp [r]
        positivity
      have hrsq : r ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
        dsimp [r]
        exact Real.sq_sqrt hsum
      have hrR : r ≤ R := by
        nlinarith [hq.2, hrsq, hR]
      have hθR : θ ≤ Real.pi := hθpi hq.1
      have hrad : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) =
          Real.sqrt (q.2 ^ 2 + q.1 ^ 2) := by
        congr 1 <;> ring
      refine ⟨(r, θ), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨hr0, hrR⟩, ⟨hθ0, hθR⟩⟩
      · rw [hT]
        apply Prod.ext
        · change Real.sqrt (q.1 ^ 2 + q.2 ^ 2) * Real.sin θ = q.1
          rw [hrad]
          exact hy.symm
        · change Real.sqrt (q.1 ^ 2 + q.2 ^ 2) * Real.cos θ = q.2
          rw [hrad]
          exact hx.symm
  · intro a ha b hb hab
    simp only [Set.mem_prod, Set.mem_Ioo] at ha hb
    have hab' : (a.1 * Real.sin a.2, a.1 * Real.cos a.2) =
        (b.1 * Real.sin b.2, b.1 * Real.cos b.2) := by
      simpa [hT] using hab
    have hfirst : a.1 * Real.sin a.2 = b.1 * Real.sin b.2 :=
      congrArg Prod.fst hab'
    have hsecond : a.1 * Real.cos a.2 = b.1 * Real.cos b.2 :=
      congrArg Prod.snd hab'
    -- Shift the angles so the uniqueness theorem applies on its stated interval.
    have hx : a.1 * Real.cos (a.2 + Real.pi / 2) =
        b.1 * Real.cos (b.2 + Real.pi / 2) := by
      simp only [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      nlinarith [hfirst]
    have hy : a.1 * Real.sin (a.2 + Real.pi / 2) =
        b.1 * Real.sin (b.2 + Real.pi / 2) := by
      simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      nlinarith [hsecond]
    have hanglea : 0 < a.2 + Real.pi / 2 ∧ a.2 + Real.pi / 2 < 2 * Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, ha.2.1, ha.2.2]
    have hangleb : 0 < b.2 + Real.pi / 2 ∧ b.2 + Real.pi / 2 < 2 * Real.pi := by
      constructor <;> nlinarith [Real.pi_pos, hb.2.1, hb.2.2]
    obtain ⟨hr, hθ⟩ :=
      tIII_3_3c a.1 b.1 (a.2 + Real.pi / 2) (b.2 + Real.pi / 2)
        ha.1.1 hb.1.1 hanglea hangleb hx hy
    apply Prod.ext
    · exact hr
    · linarith
end P_tIII_3_5b
alias tIII_3_5b := P_tIII_3_5b.tIII_3_5b

/- III.3.5c: These coordinates have continuous partial derivatives -/
namespace P_tIII_3_5c
lemma cts2_of_continuous {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) (a b : ℝ) :
    Cts2 g a b := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.continuous_iff.mp hg) (a, b) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy
  have hxy : dist (x, y) (a, b) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hx, hy⟩
  have hval := hball (x, y) hxy
  simpa only [Real.dist_eq] using hval

theorem tIII_3_5c : C1On Set.univ (fun ρ φ => ρ * Real.sin φ) (fun _ φ => Real.sin φ) (fun ρ φ => ρ * Real.cos φ) ∧ C1On Set.univ (fun ρ φ => ρ * Real.cos φ) (fun _ φ => Real.cos φ) (fun ρ φ => -(ρ * Real.sin φ)) := by
  constructor
  · intro ρ φ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (t4_1_0w Set.univ (fun s : ℝ => s * Real.sin φ) ρ
        (Real.sin φ)).2
      convert ((hasDerivAt_id ρ).mul_const (Real.sin φ)).hasDerivWithinAt using 1 <;> simp
    · apply (t4_1_0w Set.univ (fun t : ℝ => ρ * Real.sin t) φ
        (ρ * Real.cos φ)).2
      convert ((Real.hasDerivAt_sin φ).const_mul ρ).hasDerivWithinAt using 1 <;> ring
    · exact cts2_of_continuous (by fun_prop) ρ φ
    · exact cts2_of_continuous (by fun_prop) ρ φ
  · intro ρ φ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (t4_1_0w Set.univ (fun s : ℝ => s * Real.cos φ) ρ
        (Real.cos φ)).2
      convert ((hasDerivAt_id ρ).mul_const (Real.cos φ)).hasDerivWithinAt using 1 <;> simp
    · apply (t4_1_0w Set.univ (fun t : ℝ => ρ * Real.cos t) φ
        (-(ρ * Real.sin φ))).2
      convert ((Real.hasDerivAt_cos φ).const_mul ρ).hasDerivWithinAt using 1 <;> ring
    · exact cts2_of_continuous (by fun_prop) ρ φ
    · exact cts2_of_continuous (by fun_prop) ρ φ
end P_tIII_3_5c
alias tIII_3_5c := P_tIII_3_5c.tIII_3_5c

/- III.3.5a: The half disc in polar coordinates -/
namespace P_tIII_3_5a
theorem tIII_3_5a (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ → ℝ) (hg : CtsRect 0 R (-R) R g) : integral 0 R (fun r => integral (-Real.sqrt (R ^ 2 - r ^ 2)) (Real.sqrt (R ^ 2 - r ^ 2)) (g r)) = integral 0 R (fun ρ => integral 0 Real.pi (fun φ => g (ρ * Real.sin φ) (ρ * Real.cos φ) * ρ)) := by
  obtain ⟨c1, c2, c3⟩ := tIII_3_3f R hR
  have hRR : -R ≤ R := by linarith
  have hsub : ∀ x ∈ Set.Icc 0 R, x ∈ Set.Icc (-R) R := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hV : Open2 Set.univ := fun x y _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩
  have restrict : ∀ s : ℝ → ℝ, ContOn (Set.Icc (-R) R) s → ContOn (Set.Icc 0 R) s := by
    intro s hs x hx ε hε
    obtain ⟨δ, hδ, h⟩ := hs x (hsub x hx) ε hε
    exact ⟨δ, hδ, fun u hu => h u (hsub u hu)⟩
  -- The left side is the double integral over the region between the two quarter circles.
  obtain ⟨i1, i2⟩ := tIII_1_11 0 R (-R) R hR.le hRR _ _ (restrict _ c2) (restrict _ c1)
    (fun x hx => c3 x (hsub x hx)) g hg
  obtain ⟨t1, t2⟩ := tIII_3_5b R hR _ rfl
  obtain ⟨hX, hY⟩ := tIII_3_5c
  -- On the rectangle this region is the half disc.
  have hcut : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc (-R) R,
      onRegion (fun x => -Real.sqrt (R ^ 2 - x ^ 2)) (fun x => Real.sqrt (R ^ 2 - x ^ 2)) g x y =
        cut2 {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} g x y := by
    intro x hx y _
    unfold onRegion cut2
    by_cases hd : x ^ 2 + y ^ 2 ≤ R ^ 2
    · rw [if_pos ((tIII_3_3d R hR x y).mp hd).2, if_pos (show (x, y) ∈
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} from ⟨hx.1, hd⟩)]
    · rw [if_neg (fun h' => hd ((tIII_3_3d R hR x y).mpr ⟨hsub x hx, h'⟩)),
        if_neg (show (x, y) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} from
          fun h' => hd h'.2)]
  obtain ⟨j1, j2⟩ := tIII_1_0 0 R (-R) R _ _ hcut
  have hB : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ⊆
      Set.Icc 0 R ×ˢ Set.Icc (-R) R := by
    intro p hp
    have h1 := (tIII_3_3d R hR p.1 p.2).mp hp.2
    have h2 := c3 p.1 h1.1
    exact ⟨⟨hp.1, h1.1.2⟩, ⟨h2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩⟩
  -- Change of variables on [0, R] × [0, π].
  have hmain := tIII_3_2 0 R 0 Real.pi 0 R (-R) R hR.le Real.pi_pos.le hR.le hRR Set.univ hV
    (fun _ _ _ _ => trivial) _ _ _ _ _ _ hX hY _ rfl t2 _ t1.symm hB g hg (j1.mp i1)
  have hc := tIII_3_2i 0 R 0 Real.pi 0 R (-R) R Set.univ hV (fun _ _ _ _ => trivial)
    _ _ _ _ _ _ hX hY (fun r hr θ hθ => by
      have hm : (r * Real.sin θ, r * Real.cos θ) ∈
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
        rw [← t1]
        exact ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
      exact ⟨(hB hm).1, (hB hm).2⟩) g hg
  refine i2.symm.trans (j2.trans (hmain.trans
    ((tIII_1_6 0 R 0 Real.pi hR.le Real.pi_pos.le _ hc).2.trans ?_)))
  refine (tIII_1_0a 0 R _ _ fun r hr => ?_).2
  refine (tIII_1_0a 0 Real.pi _ _ fun θ _ => ?_).2
  -- The Jacobian determinant is -r.
  have hdet : Real.sin θ * -(r * Real.sin θ) - r * Real.cos θ * Real.cos θ = -r := by
    linear_combination (-r) * Real.sin_sq_add_cos_sq θ
  beta_reduce
  rw [hdet, abs_neg, abs_of_nonneg hr.1]
end P_tIII_3_5a
alias tIII_3_5a := P_tIII_3_5a.tIII_3_5a

/- III.3.5d: Integrals with continuous limits and a continuous integrand -/
namespace P_tIII_3_5d
theorem tIII_3_5d (a b a' b' c d : ℝ) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a b a' b' c d f) (hfb : ∃ K : ℝ, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a' b', ∀ z ∈ Set.Icc c d, |f x y z| ≤ K) (ψ : ℝ → ℝ → ℝ) (hψ : CtsRect a b a' b' ψ) (hb : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a' b', ψ x y ∈ Set.Icc c d) : CtsRect a b a' b' (fun x y => integral c (ψ x y) (f x y)) := by
  -- Fix a point and a desired error.
  intro x hx y hy ε hε
  rcases hfb with ⟨K, hK⟩
  -- The bound K is nonnegative.
  have hK0 : 0 ≤ K := by
    have h := hK x hx y hy c ⟨le_rfl, hcd⟩
    exact le_trans (abs_nonneg _) h
  -- The interval length is nonnegative.
  have hlen : 0 ≤ d - c := sub_nonneg.mpr hcd
  -- Each fixed slice is integrable on the full interval.
  have hprod := tIII_0_8 a b a' b' c d f f hf hf
  have hslice : ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a' b',
      Integrable c d (fun z => f r s z) := by
    intro r hr s hs
    have hrect : CtsRect a' b' c d (fun q z => f r q z) := hprod.2.2.1 r hr
    have hct := tIII_0_3 a' b' c d (fun q z => f r q z)
      (fun q z => f r q z) 0 hrect hrect
    exact t6_1_9 c d hcd (fun z => f r s z) (hct.1 s hs)
  -- Choose a tolerance for changes in the integrand.
  let η : ℝ := ε / (2 * (d - c + 1))
  -- This tolerance is positive.
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  -- The integrand tolerance times the interval length is less than half the error.
  have hηsmall : η * (d - c) < ε / 2 := by
    dsimp [η]
    have hden : 0 < 2 * (d - c + 1) := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).2
    nlinarith [hε, hlen]
  -- Choose a tolerance for changes in the upper endpoint.
  let θ : ℝ := ε / (2 * (K + 1))
  -- This endpoint tolerance is positive.
  have hθpos : 0 < θ := by
    dsimp [θ]
    positivity
  -- Obtain continuity bounds for the endpoint and the integrand.
  obtain ⟨δψ, hδψ, hψnear⟩ := hψ x hx y hy θ hθpos
  obtain ⟨δf, hδf, hfuniform⟩ :=
    tIII_2_2a a b a' b' c d f hf η hηpos
  -- Use one neighborhood size for both bounds.
  let δ := min δψ δf
  -- The common neighborhood size is positive.
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  intro u hu v hv huclose hvclose
  -- The input points are within both continuity tolerances.
  have huψ : |u - x| < δψ :=
    lt_of_lt_of_le huclose (min_le_left _ _)
  have hvψ : |v - y| < δψ :=
    lt_of_lt_of_le hvclose (min_le_left _ _)
  have huf : |u - x| < δf :=
    lt_of_lt_of_le huclose (min_le_right _ _)
  have hvf : |v - y| < δf :=
    lt_of_lt_of_le hvclose (min_le_right _ _)
  -- Name the two upper endpoints and place them in the integration interval.
  let A := ψ u v
  let B := ψ x y
  have hA : A ∈ Set.Icc c d := hb u hu v hv
  have hB : B ∈ Set.Icc c d := hb x hx y hy
  have hAc : c ≤ A := hA.1
  have hAd : A ≤ d := hA.2
  have hBc : c ≤ B := hB.1
  have hBd : B ≤ d := hB.2
  -- Continuity of the endpoint controls the endpoint difference.
  have hψclose : |A - B| < θ := hψnear u hu v hv huψ hvψ
  -- The endpoint contribution is less than half the error.
  have hKplus : 0 < K + 1 := by linarith
  have hendsmall : K * |A - B| < ε / 2 := by
    calc
      K * |A - B| ≤ (K + 1) * |A - B| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K + 1) * θ := mul_lt_mul_of_pos_left hψclose hKplus
      _ = ε / 2 := by
        dsimp [θ]
        field_simp
  -- Uniform continuity controls the integrand difference pointwise.
  have hpoint : ∀ z ∈ Set.Icc c d, |f u v z - f x y z| < η := by
    intro z hz
    have hzz : |z - z| < δf := by simpa using hδf
    exact hfuniform x hx y hy z hz u hu v hv z hz huf hvf hzz
  -- The integral over the interval between the endpoints is bounded by K times its length.
  have hfirst : |integral c A (fun z => f u v z) -
      integral c B (fun z => f u v z)| ≤ K * |A - B| := by
    rcases le_total A B with hAB | hBA
    · -- In increasing order, the difference is the negative interval integral.
      have hsub := t6_4_5d c d (fun z => f u v z) (hslice u hu v hv)
        A B hAc hAB hBd
      have hbound := t6_4_6b A B (-K) K hAB (fun z => f u v z) hsub.1
        (by
          intro z hz
          have hzcd : z ∈ Set.Icc c d :=
            ⟨le_trans hAc hz.1, le_trans hz.2 hBd⟩
          have hzK := hK u hu v hv z hzcd
          exact abs_le.mp hzK)
      have hiden : integral c A (fun z => f u v z) -
          integral c B (fun z => f u v z) =
          -integral A B (fun z => f u v z) := by
        linarith [hsub.2]
      have hinterm : |integral A B (fun z => f u v z)| ≤ K * (B - A) := by
        apply abs_le.mpr
        constructor <;> nlinarith [hbound.1, hbound.2]
      calc
        |integral c A (fun z => f u v z) -
            integral c B (fun z => f u v z)| =
            |integral A B (fun z => f u v z)| := by rw [hiden]; simp
        _ ≤ K * (B - A) := hinterm
        _ = K * |A - B| := by rw [abs_of_nonpos (sub_nonpos.mpr hAB)]; ring
    · -- In decreasing order, the difference is the interval integral.
      have hsub := t6_4_5d c d (fun z => f u v z) (hslice u hu v hv)
        B A hBc hBA hAd
      have hbound := t6_4_6b B A (-K) K hBA (fun z => f u v z) hsub.1
        (by
          intro z hz
          have hzcd : z ∈ Set.Icc c d :=
            ⟨le_trans hBc hz.1, le_trans hz.2 hAd⟩
          have hzK := hK u hu v hv z hzcd
          exact abs_le.mp hzK)
      have hiden : integral c A (fun z => f u v z) -
          integral c B (fun z => f u v z) =
          integral B A (fun z => f u v z) := by
        linarith [hsub.2]
      have hinterm : |integral B A (fun z => f u v z)| ≤ K * (A - B) := by
        apply abs_le.mpr
        constructor <;> nlinarith [hbound.1, hbound.2]
      calc
        |integral c A (fun z => f u v z) -
            integral c B (fun z => f u v z)| =
            |integral B A (fun z => f u v z)| := by rw [hiden]
        _ ≤ K * (A - B) := hinterm
        _ = K * |A - B| := by rw [abs_of_nonneg (sub_nonneg.mpr hBA)]
  -- The integrands on [c,B] are integrable.
  have hfuB := t6_4_5d c d (fun z => f u v z) (hslice u hu v hv)
    c B le_rfl hBc hBd
  have hfxB := t6_4_5d c d (fun z => f x y z) (hslice x hx y hy)
    c B le_rfl hBc hBd
  -- Name the difference of the two integrands.
  let g : ℝ → ℝ := fun z => f u v z - f x y z
  -- This difference is integrable on [c,B].
  have hgB : Integrable c B g := by
    have hneg := t6_4_1b c B (-1) hBc (fun z => f x y z) hfxB.1
    have hadd := t6_4_1a c B hBc (fun z => f u v z)
      (fun z => -1 * f x y z) hfuB.1 hneg.1
    simpa [g, sub_eq_add_neg] using hadd.1
  -- Linearity expresses its integral as a difference.
  have hglin : integral c B g =
      integral c B (fun z => f u v z) - integral c B (fun z => f x y z) := by
    have hneg := t6_4_1b c B (-1) hBc (fun z => f x y z) hfxB.1
    have hadd := t6_4_1a c B hBc (fun z => f u v z)
      (fun z => -1 * f x y z) hfuB.1 hneg.1
    have hsum := hadd.2
    rw [hneg.2] at hsum
    simpa [g, sub_eq_add_neg] using hsum
  -- The pointwise error bounds the integral over [c,B].
  have hsecond : |integral c B g| < ε / 2 := by
    have hrange : ∀ z ∈ Set.Icc c B, -η ≤ g z ∧ g z ≤ η := by
      intro z hz
      have hzcd : z ∈ Set.Icc c d :=
        ⟨hz.1, le_trans hz.2 hBd⟩
      have hp := abs_lt.mp (hpoint z hzcd)
      constructor <;> dsimp [g] <;> linarith
    have hbound := t6_4_6b c B (-η) η hBc g hgB hrange
    have habs : |integral c B g| ≤ η * (B - c) := by
      apply abs_le.mpr
      constructor <;> nlinarith [hbound.1, hbound.2]
    have hlength : B - c ≤ d - c := sub_le_sub_right hBd c
    calc
      |integral c B g| ≤ η * (B - c) := habs
      _ ≤ η * (d - c) := mul_le_mul_of_nonneg_left hlength hηpos.le
      _ < ε / 2 := hηsmall
  -- The two contributions together give the desired estimate.
  have hdecomp : integral c A (fun z => f u v z) -
      integral c B (fun z => f x y z) =
      (integral c A (fun z => f u v z) -
        integral c B (fun z => f u v z)) +
      (integral c B (fun z => f u v z) -
        integral c B (fun z => f x y z)) := by ring
  rw [hdecomp]
  calc
    |(integral c A (fun z => f u v z) -
        integral c B (fun z => f u v z)) +
      (integral c B (fun z => f u v z) -
        integral c B (fun z => f x y z))|
        ≤ |integral c A (fun z => f u v z) -
            integral c B (fun z => f u v z)| +
          |integral c B (fun z => f u v z) -
            integral c B (fun z => f x y z)| := abs_add_le _ _
    _ < ε := by
      rw [hglin] at hsecond
      linarith [hfirst, hendsmall, hsecond]
end P_tIII_3_5d
alias tIII_3_5d := P_tIII_3_5d.tIII_3_5d

/- III.3.5e: The height of the ball over the plane -/
namespace P_tIII_3_5e
lemma ctsRect_of_continuous {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    CtsRect a b c d f := by
  intro x hx y hy ε hε
  obtain ⟨δ, hδ, hδf⟩ := (Metric.continuous_iff.mp hf) (x, y) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv huδ hvδ
  apply hδf (u, v)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt_iff.mpr ⟨huδ, hvδ⟩

theorem tIII_3_5e (R : ℝ) (hR : 0 < R) : CtsRect (-R) R (-R) R (fun x y => Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) ∧ CtsRect (-R) R (-R) R (fun x y => -Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) ∧ ∀ x y : ℝ, -R ≤ -Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ∧ -Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ≤ Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ∧ Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ≤ R := by
  -- The upper height is continuous in both coordinates.
  have hcont : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (R ^ 2 - p.1 ^ 2 - p.2 ^ 2)) := by
    fun_prop
  -- Negating the upper height preserves continuity.
  have hcontNeg : Continuous (fun p : ℝ × ℝ =>
      -Real.sqrt (R ^ 2 - p.1 ^ 2 - p.2 ^ 2)) := by
    fun_prop
  -- Continuity implies the required rectangle continuity condition.
  have hrect : CtsRect (-R) R (-R) R
      (fun x y => Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) :=
    ctsRect_of_continuous hcont
  -- The negative height has the same rectangle continuity property.
  have hrectNeg : CtsRect (-R) R (-R) R
      (fun x y => -Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) :=
    ctsRect_of_continuous hcontNeg
  refine ⟨hrect, hrectNeg, ?_⟩
  intro x y
  let s := Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)
  -- The square root is nonnegative.
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact Real.sqrt_nonneg _
  -- The radicand is at most the square of the radius.
  have hrad : R ^ 2 - x ^ 2 - y ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  -- The square root of the radicand is at most the radius.
  have hsle : s ≤ R := by
    dsimp [s]
    by_cases hq : 0 ≤ R ^ 2 - x ^ 2 - y ^ 2
    · calc
        Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt hrad
        _ = R := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hR]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq)]
      exact le_of_lt hR
  -- Nonnegativity gives the first two height inequalities.
  change -R ≤ -s ∧ -s ≤ s ∧ s ≤ R
  constructor
  · linarith
  constructor
  · linarith
  · exact hsle
end P_tIII_3_5e
alias tIII_3_5e := P_tIII_3_5e.tIII_3_5e

/- III.3.5f: The inner integral over the ball is continuous -/
namespace P_tIII_3_5f
theorem tIII_3_5f (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ x y z, Cts3 f x y z) : CtsRect (-R) R (-R) R (fun x y => integral (-Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (f x y)) := by
  -- f is continuous and bounded on the box.
  have hbox : CtsBox (-R) R (-R) R (-R) R f := fun x _ y _ z _ ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf x y z ε hε
    exact ⟨δ, hδ, fun u _ v _ w _ h1 h2 h3 => h u v w h1 h2 h3⟩
  have hbd := (tIII_3_2j (-R) R (-R) R (-R) R f hbox).2.2
  obtain ⟨s1, s2, s3⟩ := tIII_3_5e R hR
  have hRR : -R ≤ R := by linarith
  -- The integrals from -R to the two limits are continuous.
  have i1 := tIII_3_5d (-R) R (-R) R (-R) R hRR f hbox hbd _ s1
    (fun x _ y _ => ⟨(s3 x y).1.trans (s3 x y).2.1, (s3 x y).2.2⟩)
  have i2 := tIII_3_5d (-R) R (-R) R (-R) R hRR f hbox hbd _ s2
    (fun x _ y _ => ⟨(s3 x y).1, (s3 x y).2.1.trans (s3 x y).2.2⟩)
  -- So is their difference.
  have i3 := (tIII_0_3 (-R) R (-R) R _ _ (-1) i2 i2).2.2.2.2.1
  have hd := (tIII_0_3 (-R) R (-R) R _ _ 0 i1 i3).2.2.2.1
  -- The difference is the integral between the two limits.
  have hint : ∀ x y, Integrable (-R) R (f x y) := fun x y =>
    t6_1_9 (-R) R hRR (f x y) (fun z _ ε hε => by
      obtain ⟨δ, hδ, h⟩ := hf x y z ε hε
      exact ⟨δ, hδ, fun w _ hw => h x y w (by simpa using hδ) (by simpa using hδ) hw⟩)
  have e : (fun x y => integral (-Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2))
      (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (f x y)) =
      fun x y => integral (-R) (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (f x y) +
        -1 * integral (-R) (-Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (f x y) := by
    funext x y
    have h1 := (t6_4_5d (-R) R (f x y) (hint x y) _ _ (s3 x y).1 (s3 x y).2.1 (s3 x y).2.2).2
    linarith
  rw [e]
  exact hd
end P_tIII_3_5f
alias tIII_3_5f := P_tIII_3_5f.tIII_3_5f

/- III.3.5g: Moving one integral past two others -/
namespace P_tIII_3_5g
theorem integral_congr_on (a b : ℝ) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    integral a b f = integral a b g := by
  unfold integral lowerInt
  apply iSup_congr
  intro P
  unfold lowerSum
  apply Finset.sum_congr rfl
  intro x hx
  have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
  have hxne : x ≠ b := (Finset.mem_erase.mp hx).1
  have hxle : x ≤ b := (P.subset x hxmem).2
  have hxlt : x < b := lt_of_le_of_ne hxle hxne
  let S : Set ℝ := {y | y ∈ P.points ∧ x < y}
  -- The right endpoint b lies in the set of partition points after x.
  have hSnonempty : S.Nonempty := ⟨b, P.right_mem, hxlt⟩
  -- That set is finite, being contained in the finite set of partition points.
  have hSfinite : S.Finite :=
    P.points.finite_toSet.subset (by
      intro y hy
      exact hy.1)
  -- The next partition point is the infimum of this finite nonempty set, so it belongs to it.
  have hnextmem : P.next x ∈ S := by
    change sInf S ∈ S
    exact hSnonempty.csInf_mem hSfinite
  -- The next point lies in [a, b], so the interval [x, next x] lies in [a, b].
  have hnexthi : P.next x ≤ b := (P.subset (P.next x) hnextmem.1).2
  -- On [x, next x] the two functions take the same values, so their images agree.
  have himage :
      f '' Set.Icc x (P.next x) = g '' Set.Icc x (P.next x) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      exact (hfg u ⟨le_trans (P.subset x hxmem).1 hu.1,
        le_trans hu.2 hnexthi⟩).symm
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      exact hfg u ⟨le_trans (P.subset x hxmem).1 hu.1,
        le_trans hu.2 hnexthi⟩
  -- Hence the lower Darboux terms coincide, which gives the equality.
  rw [himage]

theorem tIII_3_5g (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h : ℝ → ℝ → ℝ → ℝ) (hh : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ h) (hh' : CtsBox a₁ b₁ a₃ b₃ a₂ b₂ (fun x z y => h x y z)) : integral a₃ b₃ (fun z => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => h x y z))) = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z))) := by
  let F : ℝ → ℝ → ℝ := fun x z => integral a₂ b₂ (fun y => h x y z)
  -- Integrating over y gives a function continuous in x and z.
  have hF : CtsRect a₁ b₁ a₃ b₃ F := by
    simpa [F] using
      (tIII_2_4 a₁ b₁ a₃ b₃ a₂ b₂ h₂
        (fun x z y => h x y z) hh')
  -- The integrals over x and z can therefore be exchanged.
  have hexchange :=
    tIII_1_7 a₁ b₁ a₃ b₃ h₁ h₃ F hF
  -- Each section h x is continuous on the rectangle [a₂, b₂] × [a₃, b₃].
  have hsections :=
    tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ h h hh hh
  -- For each fixed x, the integrals over y and z can be exchanged.
  have hpoint :
      ∀ x ∈ Set.Icc a₁ b₁,
        integral a₃ b₃ (fun z => integral a₂ b₂ (fun y => h x y z)) =
        integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z)) := by
    intro x hx
    have hrect : CtsRect a₂ b₂ a₃ b₃ (h x) := by
      simpa using hsections.2.2.1 x hx
    exact (tIII_1_7 a₂ b₂ a₃ b₃ h₂ h₃ (h x) hrect).symm
  -- Chain the two exchanges of integration order.
  calc
    integral a₃ b₃
        (fun z => integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => h x y z))) =
        integral a₁ b₁ (fun x => integral a₃ b₃ (fun z => F x z)) := by
          exact hexchange.symm
    _ = integral a₁ b₁
        (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => h x y z))) := by
          apply integral_congr_on a₁ b₁
          intro x hx
          simpa [F] using hpoint x hx
end P_tIII_3_5g
alias tIII_3_5g := P_tIII_3_5g.tIII_3_5g

/- III.3.5h: One meridian plane of the ball -/
namespace P_tIII_3_5h
theorem tIII_3_5h (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ x y z, Cts3 f x y z) (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) : integral 0 R (fun r => integral (-Real.sqrt (R ^ 2 - (r * p) ^ 2 - (r * q) ^ 2)) (Real.sqrt (R ^ 2 - (r * p) ^ 2 - (r * q) ^ 2)) (f (r * p) (r * q)) * r) = integral 0 R (fun ρ => integral 0 Real.pi (fun φ => ρ ^ 2 * Real.sin φ * f (ρ * Real.sin φ * p) (ρ * Real.sin φ * q) (ρ * Real.cos φ))) := by
  -- f is continuous as a function on space.
  have fc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
    continuous_iff_continuousAt.mpr fun p => (tIII_0_0c.2 f p.1 p.2.1 p.2.2).mp (hf _ _ _)
  have hg : Continuous (fun z : ℝ × ℝ => z.1 * f (z.1 * p) (z.1 * q) z.2) :=
    continuous_fst.mul (fc.comp (f := fun z : ℝ × ℝ => (z.1 * p, z.1 * q, z.2)) (by fun_prop))
  -- The half disc in polar coordinates.
  have h1 := tIII_3_5a R hR (fun r z => r * f (r * p) (r * q) z)
    ((tIII_0_0a _ _ _ _ _).mpr hg.continuousOn)
  refine Eq.trans (tIII_1_0a 0 R _ _ fun r _ => ?_).2 (h1.trans (tIII_1_0a 0 R _ _ fun ρ _ => ?_).2)
  -- The factor r moves inside, and (rp)² + (rq)² = r².
  · have e : R ^ 2 - (r * p) ^ 2 - (r * q) ^ 2 = R ^ 2 - r ^ 2 := by
      linear_combination (-r ^ 2) * hpq
    have hle : -Real.sqrt (R ^ 2 - r ^ 2) ≤ Real.sqrt (R ^ 2 - r ^ 2) := by
      linarith [Real.sqrt_nonneg (R ^ 2 - r ^ 2)]
    have hz : Continuous (fun z : ℝ => f (r * p) (r * q) z) :=
      fc.comp (f := fun z : ℝ => (r * p, r * q, z)) (by fun_prop)
    have hi : Integrable (-Real.sqrt (R ^ 2 - r ^ 2)) (Real.sqrt (R ^ 2 - r ^ 2))
        (f (r * p) (r * q)) := t6_1_9 _ _ hle _ (fun z _ ε hε => by
      obtain ⟨δ, hδ, h⟩ := hf (r * p) (r * q) z ε hε
      exact ⟨δ, hδ, fun w _ hw => h _ _ w (by simpa using hδ) (by simpa using hδ) hw⟩)
    have h2 := (t6_4_1b _ _ r hle _ hi).2
    beta_reduce
    rw [e, h2]
    ring
  · refine (tIII_1_0a 0 Real.pi _ _ fun φ _ => ?_).2
    ring
end P_tIII_3_5h
alias tIII_3_5h := P_tIII_3_5h.tIII_3_5h

/- III.3.5: Spherical coordinates -/
namespace P_tIII_3_5
theorem tIII_3_5 (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ x y z, Cts3 f x y z) : integral (-R) R (fun x => integral (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2)) (fun y => integral (-Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (f x y))) = integral 0 R (fun ρ => integral 0 Real.pi (fun φ => integral 0 (2 * Real.pi) (fun θ => ρ ^ 2 * Real.sin φ * f (ρ * Real.sin φ * Real.cos θ) (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ)))) := by
  have fc : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :=
    continuous_iff_continuousAt.mpr fun p => (tIII_0_0c.2 f p.1 p.2.1 p.2.2).mp (hf _ _ _)
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- The inner integral F is continuous, so polar coordinates apply to it.
  have hF := tIII_3_5f R hR f hf
  refine (tIII_3_3 R hR _ hF).trans ?_
  -- Exchange the integrals over r and θ.
  have hc : CtsRect 0 R 0 (2 * Real.pi) (fun r θ =>
      integral (-Real.sqrt (R ^ 2 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2))
        (Real.sqrt (R ^ 2 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2))
        (f (r * Real.cos θ) (r * Real.sin θ)) * r) := by
    refine (tIII_0_0a _ _ _ _ _).mpr (ContinuousOn.mul ?_ continuousOn_fst)
    refine ((tIII_0_0a _ _ _ _ _).mp hF).comp
      (f := fun z : ℝ × ℝ => (z.1 * Real.cos z.2, z.1 * Real.sin z.2)) (by fun_prop) ?_
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    replace hr : r ∈ Set.Icc 0 R := hr
    refine ⟨?_, ?_⟩
    · show r * Real.cos θ ∈ Set.Icc (-R) R
      constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, hr.1, hr.2]
    · show r * Real.sin θ ∈ Set.Icc (-R) R
      constructor <;> nlinarith [Real.neg_one_le_sin θ, Real.sin_le_one θ, hr.1, hr.2]
  refine (tIII_1_7 0 R 0 (2 * Real.pi) hR.le hpi _ hc).trans ?_
  -- For fixed θ use polar coordinates in the meridian plane.
  refine Eq.trans (tIII_1_0a 0 (2 * Real.pi) _ _ fun θ _ =>
    tIII_3_5h R hR f hf (Real.cos θ) (Real.sin θ)
      (by linarith [Real.sin_sq_add_cos_sq θ])).2 ?_
  -- Move the integral over θ inside.
  refine tIII_3_5g 0 R 0 Real.pi 0 (2 * Real.pi) hR.le Real.pi_pos.le hpi
    (fun ρ φ θ => ρ ^ 2 * Real.sin φ * f (ρ * Real.sin φ * Real.cos θ)
      (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ)) ?_ ?_
  · refine (tIII_0_0b _ _ _ _ _ _ _).mpr (Continuous.continuousOn ?_)
    have c1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 * Real.sin p.2.1) := by fun_prop
    exact c1.mul (fc.comp (f := fun p : ℝ × ℝ × ℝ =>
      (p.1 * Real.sin p.2.1 * Real.cos p.2.2, p.1 * Real.sin p.2.1 * Real.sin p.2.2,
        p.1 * Real.cos p.2.1)) (by fun_prop))
  · refine (tIII_0_0b _ _ _ _ _ _ _).mpr (Continuous.continuousOn ?_)
    have c1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 * Real.sin p.2.2) := by fun_prop
    exact c1.mul (fc.comp (f := fun p : ℝ × ℝ × ℝ =>
      (p.1 * Real.sin p.2.2 * Real.cos p.2.1, p.1 * Real.sin p.2.2 * Real.sin p.2.1,
        p.1 * Real.cos p.2.2)) (by fun_prop))
end P_tIII_3_5
alias tIII_3_5 := P_tIII_3_5.tIII_3_5

/- III.6.5a: The integrand of a surface integral is continuous -/
namespace P_tIII_6_5a
-- Helper: composing a continuous three-variable function with continuous coordinate maps on a set.
theorem cts_comp3_aux (g : ℝ → ℝ → ℝ → ℝ) (hg : ∀ x y z, Cts3 g x y z)
    (A B C : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) (hC : ContinuousOn C S) :
    ContinuousOn (fun p : ℝ × ℝ => g (A p) (B p) (C p)) S := by
  -- Fix a point of the set and show continuity there within the set.
  intro p hp
  -- The outer function g is continuous at the image point (A p, B p, C p).
  have h3 : ContinuousAt (fun r : ℝ × ℝ × ℝ => g r.1 r.2.1 r.2.2) (A p, B p, C p) :=
    (tIII_0_0c.2 g (A p) (B p) (C p)).mp (hg (A p) (B p) (C p))
  -- The map q ↦ (A q, B q, C q) is continuous within S at p.
  have hm : ContinuousWithinAt (fun q : ℝ × ℝ => (A q, B q, C q)) S p :=
    (hA p hp).prodMk ((hB p hp).prodMk (hC p hp))
  -- Composing the two gives continuity of the integrand-type function within S at p.
  have h4 : ContinuousWithinAt
      ((fun r : ℝ × ℝ × ℝ => g r.1 r.2.1 r.2.2) ∘ (fun q : ℝ × ℝ => (A q, B q, C q))) S p :=
    ContinuousAt.comp_continuousWithinAt h3 hm
  exact h4

-- Helper: the area element is continuous on a set when its six inputs are.
theorem areaEl_cont_aux (S : Set (ℝ × ℝ)) (f1 f2 f3 f4 f5 f6 : ℝ × ℝ → ℝ)
    (h1 : ContinuousOn f1 S) (h2 : ContinuousOn f2 S) (h3 : ContinuousOn f3 S)
    (h4 : ContinuousOn f4 S) (h5 : ContinuousOn f5 S) (h6 : ContinuousOn f6 S) :
    ContinuousOn (fun p : ℝ × ℝ => areaEl (f1 p) (f2 p) (f3 p) (f4 p) (f5 p) (f6 p)) S := by
  -- Unfold the definition: the area element is a square root of a sum of squares.
  unfold areaEl
  apply ContinuousOn.sqrt
  -- The three cross-product components are continuous on S.
  have k1 : ContinuousOn (fun p => f3 p * f6 p - f5 p * f4 p) S :=
    (h3.mul h6).sub (h5.mul h4)
  have k2 : ContinuousOn (fun p => f5 p * f2 p - f1 p * f6 p) S :=
    (h5.mul h2).sub (h1.mul h6)
  have k3 : ContinuousOn (fun p => f1 p * f4 p - f3 p * f2 p) S :=
    (h1.mul h4).sub (h3.mul h2)
  -- Sum of squares of the components is continuous on S.
  exact ((k1.pow 2).add (k2.pow 2)).add (k3.pow 2)

theorem tIII_6_5a (a b c d : ℝ) (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) (hc : ∀ g ∈ [X, Y, Z, Xu, Xv, Yu, Yv, Zu, Zv], CtsRect a b c d g) (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ x y z, Cts3 f x y z) : CtsRect a b c d (fun u v => f (X u v) (Y u v) (Z u v) * areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v)) := by
  -- Rewrite rectangle continuity as continuity on the product set.
  refine (tIII_0_0a a b c d _).mpr ?_
  -- The coordinate functions X, Y, Z are continuous on the rectangle.
  have hX : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d X).mp (hc X (by simp))
  have hY : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Y).mp (hc Y (by simp))
  have hZ : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Z).mp (hc Z (by simp))
  -- The six partial-derivative functions are continuous on the rectangle.
  have hXu : ContinuousOn (fun p : ℝ × ℝ => Xu p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Xu).mp (hc Xu (by simp))
  have hXv : ContinuousOn (fun p : ℝ × ℝ => Xv p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Xv).mp (hc Xv (by simp))
  have hYu : ContinuousOn (fun p : ℝ × ℝ => Yu p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Yu).mp (hc Yu (by simp))
  have hYv : ContinuousOn (fun p : ℝ × ℝ => Yv p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Yv).mp (hc Yv (by simp))
  have hZu : ContinuousOn (fun p : ℝ × ℝ => Zu p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Zu).mp (hc Zu (by simp))
  have hZv : ContinuousOn (fun p : ℝ × ℝ => Zv p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (tIII_0_0a a b c d Zv).mp (hc Zv (by simp))
  -- The integrand f(X, Y, Z) is continuous on the rectangle, since f is continuous in three variables.
  have hF : ContinuousOn (fun p : ℝ × ℝ => f (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    cts_comp3_aux f hf (fun p : ℝ × ℝ => X p.1 p.2) (fun p : ℝ × ℝ => Y p.1 p.2)
      (fun p : ℝ × ℝ => Z p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) hX hY hZ
  -- The area element is continuous on the rectangle.
  have hA : ContinuousOn (fun p : ℝ × ℝ => areaEl (Xu p.1 p.2) (Xv p.1 p.2) (Yu p.1 p.2)
      (Yv p.1 p.2) (Zu p.1 p.2) (Zv p.1 p.2)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    areaEl_cont_aux (Set.Icc a b ×ˢ Set.Icc c d) (fun p : ℝ × ℝ => Xu p.1 p.2)
      (fun p : ℝ × ℝ => Xv p.1 p.2) (fun p : ℝ × ℝ => Yu p.1 p.2)
      (fun p : ℝ × ℝ => Yv p.1 p.2) (fun p : ℝ × ℝ => Zu p.1 p.2)
      (fun p : ℝ × ℝ => Zv p.1 p.2) hXu hXv hYu hYv hZu hZv
  -- The product of two continuous functions on the rectangle is continuous there.
  exact hF.mul hA
end P_tIII_6_5a
alias tIII_6_5a := P_tIII_6_5a.tIII_6_5a

/- III.6.5b: Change of variables onto a whole rectangle -/
namespace P_tIII_6_5b
theorem tIII_6_5b (a b c d a' b' c' d' : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d') (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, (s, t) ∈ V) (p q ps pt qs qt : ℝ → ℝ → ℝ) (hp : C1On V p ps pt) (hq : C1On V q qs qt) (hinj : Set.InjOn (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) (Set.Ioo a b ×ˢ Set.Ioo c d)) (himg : (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) '' (Set.Icc a b ×ˢ Set.Icc c d) = Set.Icc a' b' ×ˢ Set.Icc c' d') (h : ℝ → ℝ → ℝ) (hh : CtsRect a' b' c' d' h) : integral2 a' b' c' d' h = integral2 a b c d (fun s t => h (p s t) (q s t) * |ps s t * qt s t - pt s t * qs s t|) := by
  -- The continuous integrand is integrable on the target rectangle.
  have hInt : Integrable2 a' b' c' d' h :=
    (tIII_1_6 a' b' c' d' hab' hcd' h hh).1
  -- On the target rectangle, the cut-off does not change the values of h:
  -- the point (x, y) lies in the rectangle, so the indicator condition holds.
  have hEq : ∀ x ∈ Set.Icc a' b', ∀ y ∈ Set.Icc c' d',
      cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h x y = h x y := by
    intro x hx y hy
    have hmem : (x, y) ∈ Set.Icc a' b' ×ˢ Set.Icc c' d' := ⟨hx, hy⟩
    unfold cut2
    exact if_pos hmem
  -- The cut-off function is integrable, since it equals h on the rectangle.
  have hCutInt : Integrable2 a' b' c' d'
      (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) :=
    (tIII_1_0 a' b' c' d' (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) h hEq).1.mpr hInt
  -- Change of variables onto the image rectangle, applied to the cut-off function.
  have hChange :
      integral2 a' b' c' d'
          (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) =
        integral2 a b c d
          (fun s t => h (p s t) (q s t) *
            |ps s t * qt s t - pt s t * qs s t|) :=
    tIII_3_2 a b c d a' b' c' d' hab hcd hab' hcd' V hV hR
      p q ps pt qs qt hp hq
      (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) rfl hinj
      (Set.Icc a' b' ×ˢ Set.Icc c' d') himg.symm
      (Set.Subset.rfl) h hh hCutInt
  -- The double integrals of h and its cut-off agree on the target rectangle.
  have hSame :
      integral2 a' b' c' d'
          (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) =
        integral2 a' b' c' d' h :=
    (tIII_1_0 a' b' c' d'
      (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) h hEq).2
  calc
    integral2 a' b' c' d' h =
        integral2 a' b' c' d'
          (cut2 (Set.Icc a' b' ×ˢ Set.Icc c' d') h) := hSame.symm
    _ = integral2 a b c d
          (fun s t => h (p s t) (q s t) *
            |ps s t * qt s t - pt s t * qs s t|) := hChange
end P_tIII_6_5b
alias tIII_6_5b := P_tIII_6_5b.tIII_6_5b

/- III.6.5: Surface integrals do not depend on the parametrisation -/
namespace P_tIII_6_5
theorem tIII_6_5 (a b c d a' b' c' d' : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d') (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, (s, t) ∈ V) (p q ps pt qs qt : ℝ → ℝ → ℝ) (hp : C1On V p ps pt) (hq : C1On V q qs qt) (hinj : Set.InjOn (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) (Set.Ioo a b ×ˢ Set.Ioo c d)) (himg : (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) '' (Set.Icc a b ×ˢ Set.Icc c d) = Set.Icc a' b' ×ˢ Set.Icc c' d') (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) (hc : ∀ g ∈ [X, Y, Z, Xu, Xv, Yu, Yv, Zu, Zv], CtsRect a' b' c' d' g) (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ x y z, Cts3 f x y z) : surfInt a b c d f (fun s t => X (p s t) (q s t)) (fun s t => Y (p s t) (q s t)) (fun s t => Z (p s t) (q s t)) (fun s t => Xu (p s t) (q s t) * ps s t + Xv (p s t) (q s t) * qs s t) (fun s t => Xu (p s t) (q s t) * pt s t + Xv (p s t) (q s t) * qt s t) (fun s t => Yu (p s t) (q s t) * ps s t + Yv (p s t) (q s t) * qs s t) (fun s t => Yu (p s t) (q s t) * pt s t + Yv (p s t) (q s t) * qt s t) (fun s t => Zu (p s t) (q s t) * ps s t + Zv (p s t) (q s t) * qs s t) (fun s t => Zu (p s t) (q s t) * pt s t + Zv (p s t) (q s t) * qt s t) = surfInt a' b' c' d' f X Y Z Xu Xv Yu Yv Zu Zv := by
  unfold surfInt
  let h : ℝ → ℝ → ℝ := fun u v =>
    f (X u v) (Y u v) (Z u v) *
      areaEl (Xu u v) (Xv u v) (Yu u v) (Yv u v) (Zu u v) (Zv u v)
  -- The target integrand is continuous on its rectangle.
  have hh : CtsRect a' b' c' d' h := by
    dsimp [h]
    exact tIII_6_5a a' b' c' d' X Y Z Xu Xv Yu Yv Zu Zv hc f hf
  rw [tIII_6_5b a b c d a' b' c' d' hab hcd hab' hcd' V hV hR
    p q ps pt qs qt hp hq hinj himg h hh]
  apply congrArg (integral2 a b c d)
  funext s t
  -- The chain-rule area element equals the original area element times the Jacobian factor.
  have harea :
      areaEl
          (Xu (p s t) (q s t) * ps s t + Xv (p s t) (q s t) * qs s t)
          (Xu (p s t) (q s t) * pt s t + Xv (p s t) (q s t) * qt s t)
          (Yu (p s t) (q s t) * ps s t + Yv (p s t) (q s t) * qs s t)
          (Yu (p s t) (q s t) * pt s t + Yv (p s t) (q s t) * qt s t)
          (Zu (p s t) (q s t) * ps s t + Zv (p s t) (q s t) * qs s t)
          (Zu (p s t) (q s t) * pt s t + Zv (p s t) (q s t) * qt s t) =
        areaEl (Xu (p s t) (q s t)) (Xv (p s t) (q s t))
          (Yu (p s t) (q s t)) (Yv (p s t) (q s t))
          (Zu (p s t) (q s t)) (Zv (p s t) (q s t)) *
          |ps s t * qt s t - pt s t * qs s t| := by
    exact (tIII_6_4 (Xu (p s t) (q s t)) (Xv (p s t) (q s t))
      (Yu (p s t) (q s t)) (Yv (p s t) (q s t))
      (Zu (p s t) (q s t)) (Zv (p s t) (q s t))
      (ps s t) (pt s t) (qs s t) (qt s t) 0 0 0).2
  dsimp [h]
  rw [harea]
  ring
end P_tIII_6_5
alias tIII_6_5 := P_tIII_6_5.tIII_6_5

/- III.6.6a: The area element of a sphere -/
namespace P_tIII_6_6a
theorem tIII_6_6a (R φ θ : ℝ) (hR : 0 < R) (hφ : φ ∈ Set.Icc 0 Real.pi) : areaEl (R * Real.cos φ * Real.cos θ) (-(R * Real.sin φ * Real.sin θ)) (R * Real.cos φ * Real.sin θ) (R * Real.sin φ * Real.cos θ) (-(R * Real.sin φ)) 0 = R ^ 2 * Real.sin φ := by
  -- The sine is nonnegative on the given interval.
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
  -- The angle θ satisfies cos²θ + sin²θ = 1.
  have e1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  -- The angle φ satisfies sin²φ + cos²φ = 1.
  have e2 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq φ
    linarith
  -- Rewrite the right side as the square root of its own square.
  unfold areaEl
  rw [← Real.sqrt_sq (mul_nonneg (sq_nonneg R) hs)]
  -- Reduce to showing the radicand equals (R² sin φ)².
  congr 1
  -- The radicand minus (R² sin φ)² is a combination of e1 and e2.
  linear_combination (R ^ 4 * Real.sin φ ^ 2 *
      (Real.sin φ ^ 2 + Real.cos φ ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) + 1))) * e1
    + (R ^ 4 * Real.sin φ ^ 2) * e2
end P_tIII_6_6a
alias tIII_6_6a := P_tIII_6_6a.tIII_6_6a

/- III.6.6b: The integral of the sine over half a period -/
namespace P_tIII_6_6b
theorem tIII_6_6b : Integrable 0 Real.pi Real.sin ∧ integral 0 Real.pi Real.sin = 2 := by
  -- The sine function is continuous on the interval [0, π].
  have hs : ContOn (Set.Icc 0 Real.pi) Real.sin :=
    (tIII_0_0d (Set.Icc 0 Real.pi) Real.sin).2 Real.continuous_sin.continuousOn
  -- Continuity on [0, π] gives Darboux integrability of sine there.
  have hi : Integrable 0 Real.pi Real.sin :=
    t6_1_9 0 Real.pi Real.pi_pos.le Real.sin hs
  -- The antiderivative F x = -cos x is continuous on [0, π].
  have hF : ContOn (Set.Icc 0 Real.pi) (fun x => -Real.cos x) :=
    (tIII_0_0d (Set.Icc 0 Real.pi) (fun x => -Real.cos x)).2
      Real.continuous_cos.neg.continuousOn
  -- At each point x, the function -cos has derivative sin x (ordinary derivative).
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => -Real.cos y) (Real.sin x) x := by
    intro x
    have h := (Real.hasDerivAt_cos x).neg
    rw [neg_neg] at h
    exact h
  -- Hence F has derivative sin x within [0, π] at each point of the open interval.
  have hd : ∀ x ∈ Set.Ioo 0 Real.pi,
      HasDer (Set.Icc 0 Real.pi) (fun x => -Real.cos x) x (Real.sin x) := by
    intro x _
    exact (t4_1_0w (Set.Icc 0 Real.pi) (fun y => -Real.cos y) x (Real.sin x)).2
      (hderiv x).hasDerivWithinAt
  -- The fundamental theorem of calculus gives the integral as F π - F 0.
  have hval : integral 0 Real.pi Real.sin =
      (-Real.cos Real.pi) - (-Real.cos 0) :=
    t6_5_1 0 Real.pi Real.pi_pos Real.sin (fun x => -Real.cos x) hi hF hd
  -- Evaluate the cosine values at the endpoints: the integral equals 1 + 1 = 2.
  constructor
  · exact hi
  · rw [hval, Real.cos_pi, Real.cos_zero]
    norm_num
end P_tIII_6_6b
alias tIII_6_6b := P_tIII_6_6b.tIII_6_6b

/- III.6.6: The area of a sphere -/
namespace P_tIII_6_6
theorem tIII_6_6 (R : ℝ) (hR : 0 < R) : surfInt 0 Real.pi 0 (2 * Real.pi) (fun _ _ _ => 1) (fun φ θ => R * Real.sin φ * Real.cos θ) (fun φ θ => R * Real.sin φ * Real.sin θ) (fun φ _ => R * Real.cos φ) (fun φ θ => R * Real.cos φ * Real.cos θ) (fun φ θ => -(R * Real.sin φ * Real.sin θ)) (fun φ θ => R * Real.cos φ * Real.sin θ) (fun φ θ => R * Real.sin φ * Real.cos θ) (fun φ _ => -(R * Real.sin φ)) (fun _ _ => 0) = 4 * Real.pi * R ^ 2 := by
  unfold surfInt
  -- Step 1: on the rectangle the area element equals R ^ 2 * sin φ, so the integrand can be replaced.
  refine (tIII_1_0 0 Real.pi 0 (2 * Real.pi) _ (fun φ _ => R ^ 2 * Real.sin φ) ?_).2.trans ?_
  · intro φ hφ θ hθ
    simp only [one_mul]
    exact tIII_6_6a R φ θ hR hφ
  · -- Step 2: the simpler integrand R ^ 2 * sin φ is continuous on the rectangle.
    have hcont : ContinuousOn (fun p : ℝ × ℝ => R ^ 2 * Real.sin p.1)
        (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      apply Continuous.continuousOn
      fun_prop
    have hrect : CtsRect 0 Real.pi 0 (2 * Real.pi) (fun φ _ => R ^ 2 * Real.sin φ) :=
      (tIII_0_0a 0 Real.pi 0 (2 * Real.pi) (fun φ _ => R ^ 2 * Real.sin φ)).2 hcont
    -- Step 3: the iterated integral formula applies.
    have hcd : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hiter := tIII_1_6 0 Real.pi 0 (2 * Real.pi) (le_of_lt Real.pi_pos) hcd
      (fun φ _ => R ^ 2 * Real.sin φ) hrect
    refine hiter.2.trans ?_
    -- Step 4: each inner integral of a constant equals the constant times the length 2π.
    have hpt : ∀ x ∈ Set.Icc 0 Real.pi,
        integral 0 (2 * Real.pi) (fun _ => R ^ 2 * Real.sin x) = 2 * Real.pi * R ^ 2 * Real.sin x := by
      intro x _
      rw [(t6_4_6a 0 (2 * Real.pi) (R ^ 2 * Real.sin x) hcd).2]
      ring
    -- Step 5: the outer integrand is unchanged pointwise, so the outer integral is the same.
    have houter := (tIII_1_0a 0 Real.pi
      (fun x => integral 0 (2 * Real.pi) (fun _ => R ^ 2 * Real.sin x))
      (fun x => 2 * Real.pi * R ^ 2 * Real.sin x) hpt).2
    -- Step 6: pull the constant 2π R ^ 2 out of the integral of sine.
    have hscale := (t6_4_1b 0 Real.pi (2 * Real.pi * R ^ 2) (le_of_lt Real.pi_pos)
      Real.sin tIII_6_6b.1).2
    -- Step 7: the integral of sine over [0, π] is 2.
    rw [tIII_6_6b.2] at hscale
    -- Step 8: combine everything and simplify.
    refine houter.trans (hscale.trans ?_)
    ring
end P_tIII_6_6
alias tIII_6_6 := P_tIII_6_6.tIII_6_6

/- III.8.4a: The first spherical coordinate -/
namespace P_tIII_8_4a
lemma hd_const (k x : ℝ) : HasDerivAt (fun _ : ℝ => k) 0 x := by
  simpa using hasDerivAt_const x k

lemma hd_lin (k x : ℝ) : HasDerivAt (fun t : ℝ => t * k) k x := by
  simpa using (hasDerivAt_id x).mul_const k

lemma hd_neg_lin (k x : ℝ) : HasDerivAt (fun t : ℝ => -(t * k)) (-k) x := by
  simpa using ((hasDerivAt_id x).mul_const k).fun_neg

lemma hd_sin_ab (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => a * Real.sin t * b) (a * Real.cos x * b) x := by
  simpa [mul_assoc] using ((Real.hasDerivAt_sin x).const_mul a).mul_const b

lemma hd_cos_ab (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => a * Real.cos t * b) (-(a * Real.sin x * b)) x := by
  simpa [mul_assoc] using ((Real.hasDerivAt_cos x).const_mul a).mul_const b

lemma hd_neg_sin_ab (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => -(a * Real.sin t * b)) (-(a * Real.cos x * b)) x := by
  simpa [mul_assoc] using (((Real.hasDerivAt_sin x).const_mul a).mul_const b).fun_neg

lemma hd_neg_cos_ab (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => -(a * Real.cos t * b)) (a * Real.sin x * b) x := by
  simpa [mul_assoc] using (((Real.hasDerivAt_cos x).const_mul a).mul_const b).fun_neg

lemma cts3_auto (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ)
    (h : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    Cts3 g a b c :=
  (tIII_0_0c.2 g a b c).2 (Continuous.continuousAt h)

theorem tIII_8_4a : ∃ f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ : ℝ → ℝ → ℝ → ℝ, C2On3 Set.univ (fun ρ φ θ => ρ * Real.sin φ * Real.cos θ) (fun ρ φ θ => Real.sin φ * Real.cos θ) (fun ρ φ θ => ρ * Real.cos φ * Real.cos θ) (fun ρ φ θ => -(ρ * Real.sin φ * Real.sin θ)) f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ := by
  refine ⟨fun _ _ _ => 0, fun _ φ θ => Real.cos φ * Real.cos θ,
    fun _ φ θ => -(Real.sin φ * Real.sin θ),
    fun _ φ θ => Real.cos φ * Real.cos θ,
    fun ρ φ θ => -(ρ * Real.sin φ * Real.cos θ),
    fun ρ φ θ => -(ρ * Real.cos φ * Real.sin θ),
    fun _ φ θ => -(Real.sin φ * Real.sin θ),
    fun ρ φ θ => -(ρ * Real.cos φ * Real.sin θ),
    fun ρ φ θ => -(ρ * Real.sin φ * Real.cos θ), ?_⟩
  unfold C2On3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_lin (Real.sin φ * Real.cos θ) ρ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_sin_ab ρ (Real.cos θ) φ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_cos_ab (ρ * Real.sin φ) 1 θ
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t4_1_0]
      simpa using hd_const (Real.sin φ * Real.cos θ) ρ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_sin_ab 1 (Real.cos θ) φ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_cos_ab (Real.sin φ) 1 θ
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_lin (Real.cos φ * Real.cos θ) ρ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_cos_ab ρ (Real.cos θ) φ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_cos_ab (ρ * Real.cos φ) 1 θ
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_neg_lin (Real.sin φ * Real.sin θ) ρ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_neg_sin_ab ρ (Real.sin θ) φ
    · rw [t4_1_0]
      simpa [mul_assoc] using hd_neg_sin_ab (ρ * Real.sin φ) 1 θ
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
    · exact cts3_auto _ _ _ _ (by fun_prop)
end P_tIII_8_4a
alias tIII_8_4a := P_tIII_8_4a.tIII_8_4a

/- III.8.4b: The second spherical coordinate -/
namespace P_tIII_8_4b
theorem tIII_8_4b : ∃ f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ : ℝ → ℝ → ℝ → ℝ, C2On3 Set.univ (fun ρ φ θ => ρ * Real.sin φ * Real.sin θ) (fun ρ φ θ => Real.sin φ * Real.sin θ) (fun ρ φ θ => ρ * Real.cos φ * Real.sin θ) (fun ρ φ θ => ρ * Real.sin φ * Real.cos θ) f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ := by
  -- Choose the second-order partials of f, fx, fy, fz explicitly
  refine ⟨fun _ _ _ => 0, fun _ φ θ => Real.cos φ * Real.sin θ,
    fun _ φ θ => Real.sin φ * Real.cos θ, fun _ φ θ => Real.cos φ * Real.sin θ,
    fun ρ φ θ => -(ρ * Real.sin φ * Real.sin θ),
    fun ρ φ θ => ρ * Real.cos φ * Real.cos θ,
    fun _ φ θ => Real.sin φ * Real.cos θ,
    fun ρ φ θ => ρ * Real.cos φ * Real.cos θ,
    fun ρ φ θ => -(ρ * Real.sin φ * Real.sin θ), ?_⟩
  unfold C2On3
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Step 1: first partials of f = ρ sin φ sin θ and their continuity
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- d/dρ f = sin φ sin θ
    · exact (t4_1_0 _ _ _).2 ((((hasDerivAt_id ρ).mul_const (Real.sin φ)).mul_const (Real.sin θ)).congr_deriv (by ring))
    -- d/dφ f = ρ cos φ sin θ
    · exact (t4_1_0 _ _ _).2 (((Real.hasDerivAt_sin φ).const_mul ρ).mul_const (Real.sin θ))
    -- d/dθ f = ρ sin φ cos θ
    · exact (t4_1_0 _ _ _).2 ((Real.hasDerivAt_sin θ).const_mul (ρ * Real.sin φ))
    -- continuity of fx
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    -- continuity of fy
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    -- continuity of fz
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  -- Step 2: first partials of fx = sin φ sin θ
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- fx is constant in ρ, so its derivative is 0
    · exact (t4_1_0 _ _ _).2 (hasDerivAt_const ρ (Real.sin φ * Real.sin θ))
    -- d/dφ (sin φ sin θ) = cos φ sin θ
    · exact (t4_1_0 _ _ _).2 ((Real.hasDerivAt_sin φ).mul_const (Real.sin θ))
    -- d/dθ (sin φ sin θ) = sin φ cos θ
    · exact (t4_1_0 _ _ _).2 ((Real.hasDerivAt_sin θ).const_mul (Real.sin φ))
    -- continuity of the second partials of f
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  -- Step 3: first partials of fy = ρ cos φ sin θ
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- d/dρ (ρ cos φ sin θ) = cos φ sin θ
    · exact (t4_1_0 _ _ _).2 ((((hasDerivAt_id ρ).mul_const (Real.cos φ)).mul_const (Real.sin θ)).congr_deriv (by ring))
    -- d/dφ (ρ cos φ sin θ) = -(ρ sin φ sin θ)
    · exact (t4_1_0 _ _ _).2 ((((Real.hasDerivAt_cos φ).const_mul ρ).mul_const (Real.sin θ)).congr_deriv (by ring))
    -- d/dθ (ρ cos φ sin θ) = ρ cos φ cos θ
    · exact (t4_1_0 _ _ _).2 ((Real.hasDerivAt_sin θ).const_mul (ρ * Real.cos φ))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  -- Step 4: first partials of fz = ρ sin φ cos θ
  · unfold C1On3
    intro ρ φ θ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    -- d/dρ (ρ sin φ cos θ) = sin φ cos θ
    · exact (t4_1_0 _ _ _).2 ((((hasDerivAt_id ρ).mul_const (Real.sin φ)).mul_const (Real.cos θ)).congr_deriv (by ring))
    -- d/dφ (ρ sin φ cos θ) = ρ cos φ cos θ
    · exact (t4_1_0 _ _ _).2 (((Real.hasDerivAt_sin φ).const_mul ρ).mul_const (Real.cos θ))
    -- d/dθ (ρ sin φ cos θ) = -(ρ sin φ sin θ)
    · exact (t4_1_0 _ _ _).2 (((Real.hasDerivAt_cos θ).const_mul (ρ * Real.sin φ)).congr_deriv (by ring))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
    · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
end P_tIII_8_4b
alias tIII_8_4b := P_tIII_8_4b.tIII_8_4b

/- III.8.4c: The third spherical coordinate -/
namespace P_tIII_8_4c
lemma tIII_8_4c_hd (f : ℝ → ℝ) (x d : ℝ) (h : HasDerivAt f d x) :
    HasDer Set.univ f x d :=
  (t4_1_0 f x d).2 h

lemma tIII_8_4c_aux1 :
    C1On3 Set.univ
      (fun ρ φ θ => ρ * Real.cos φ)
      (fun ρ φ θ => Real.cos φ)
      (fun ρ φ θ => -(ρ * Real.sin φ))
      (fun ρ φ θ => 0) := by
  intro x y z _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- derivative in ρ is cos φ
    have h : HasDerivAt (fun s : ℝ => s * Real.cos y) (Real.cos y) x := by
      have h0 := (hasDerivAt_id' x).mul_const (Real.cos y)
      rw [one_mul] at h0
      exact h0
    exact tIII_8_4c_hd _ _ _ h
  · -- derivative in φ is -(ρ sin φ)
    have h : HasDerivAt (fun t : ℝ => x * Real.cos t) (-(x * Real.sin y)) y := by
      have h0 := (Real.hasDerivAt_cos y).const_mul x
      rw [mul_neg] at h0
      exact h0
    exact tIII_8_4c_hd _ _ _ h
  · -- derivative in θ is 0
    exact tIII_8_4c_hd _ _ _ (hasDerivAt_const z (x * Real.cos y))
  · -- continuity of cos φ
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of -(ρ sin φ)
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of 0
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))

lemma tIII_8_4c_aux2 :
    C1On3 Set.univ
      (fun ρ φ θ => Real.cos φ)
      (fun ρ φ θ => 0)
      (fun ρ φ θ => -Real.sin φ)
      (fun ρ φ θ => 0) := by
  intro x y z _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- derivative in ρ is 0
    exact tIII_8_4c_hd _ _ _ (hasDerivAt_const x (Real.cos y))
  · -- derivative in φ is -sin φ
    exact tIII_8_4c_hd _ _ _ (Real.hasDerivAt_cos y)
  · -- derivative in θ is 0
    exact tIII_8_4c_hd _ _ _ (hasDerivAt_const z (Real.cos y))
  · -- continuity of 0
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of -sin φ
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of 0
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))

lemma tIII_8_4c_aux3 :
    C1On3 Set.univ
      (fun ρ φ θ => -(ρ * Real.sin φ))
      (fun ρ φ θ => -Real.sin φ)
      (fun ρ φ θ => -(ρ * Real.cos φ))
      (fun ρ φ θ => 0) := by
  intro x y z _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- derivative in ρ is -sin φ
    have h : HasDerivAt (fun s : ℝ => -(s * Real.sin y)) (-Real.sin y) x := by
      have h0 := ((hasDerivAt_id' x).mul_const (Real.sin y)).neg
      rw [one_mul] at h0
      exact h0
    exact tIII_8_4c_hd _ _ _ h
  · -- derivative in φ is -(ρ cos φ)
    exact tIII_8_4c_hd _ _ _ ((Real.hasDerivAt_sin y).const_mul x).neg
  · -- derivative in θ is 0
    exact tIII_8_4c_hd _ _ _ (hasDerivAt_const z (-(x * Real.sin y)))
  · -- continuity of -sin φ
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of -(ρ cos φ)
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · -- continuity of 0
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))

lemma tIII_8_4c_aux4 :
    C1On3 Set.univ
      (fun ρ φ θ => 0)
      (fun ρ φ θ => 0)
      (fun ρ φ θ => 0)
      (fun ρ φ θ => 0) := by
  intro x y z _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- all derivatives of the zero function are 0
    exact tIII_8_4c_hd _ _ _ (hasDerivAt_const x (0 : ℝ))
  · exact tIII_8_4c_hd _ _ _ (hasDerivAt_const y (0 : ℝ))
  · exact tIII_8_4c_hd _ _ _ (hasDerivAt_const z (0 : ℝ))
  · -- continuity of the zero function
    exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))
  · exact (tIII_0_0c.2 _ _ _ _).2 (Continuous.continuousAt (by fun_prop))

theorem tIII_8_4c : ∃ f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ : ℝ → ℝ → ℝ → ℝ, C2On3 Set.univ (fun ρ φ θ => ρ * Real.cos φ) (fun ρ φ θ => Real.cos φ) (fun ρ φ θ => -(ρ * Real.sin φ)) (fun ρ φ θ => 0) f₁₁ f₁₂ f₁₃ f₂₁ f₂₂ f₂₃ f₃₁ f₃₂ f₃₃ := by
  refine ⟨fun _ _ _ => 0, fun _ φ _ => -Real.sin φ, fun _ _ _ => 0,
    fun _ φ _ => -Real.sin φ, fun ρ φ _ => -(ρ * Real.cos φ),
    fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩
  exact ⟨tIII_8_4c_aux1, tIII_8_4c_aux2, tIII_8_4c_aux3, tIII_8_4c_aux4⟩
end P_tIII_8_4c
alias tIII_8_4c := P_tIII_8_4c.tIII_8_4c

/- III.8.4d: The determinant of spherical coordinates -/
namespace P_tIII_8_4d
theorem tIII_8_4d (ρ φ θ : ℝ) : det3 (Real.sin φ * Real.cos θ) (Real.sin φ * Real.sin θ) (Real.cos φ) (ρ * Real.cos φ * Real.cos θ) (ρ * Real.cos φ * Real.sin θ) (-(ρ * Real.sin φ)) (-(ρ * Real.sin φ * Real.sin θ)) (ρ * Real.sin φ * Real.cos θ) 0 = ρ ^ 2 * Real.sin φ := by
  -- The sine and cosine squares for φ sum to one.
  have h1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq φ
  -- The sine and cosine squares for θ sum to one.
  have h2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq θ
  -- Expanding the determinant gives the product of the two sums of squares.
  have h3 :
      det3 (Real.sin φ * Real.cos θ) (Real.sin φ * Real.sin θ) (Real.cos φ)
        (ρ * Real.cos φ * Real.cos θ) (ρ * Real.cos φ * Real.sin θ) (-(ρ * Real.sin φ))
        (-(ρ * Real.sin φ * Real.sin θ)) (ρ * Real.sin φ * Real.cos θ) 0 =
        ρ ^ 2 * Real.sin φ *
          (Real.sin φ ^ 2 + Real.cos φ ^ 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
    unfold det3
    ring
  -- Substituting both sums of squares proves the result.
  calc
    det3 (Real.sin φ * Real.cos θ) (Real.sin φ * Real.sin θ) (Real.cos φ)
        (ρ * Real.cos φ * Real.cos θ) (ρ * Real.cos φ * Real.sin θ) (-(ρ * Real.sin φ))
        (-(ρ * Real.sin φ * Real.sin θ)) (ρ * Real.sin φ * Real.cos θ) 0 =
        ρ ^ 2 * Real.sin φ *
          (Real.sin φ ^ 2 + Real.cos φ ^ 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) := h3
    _ = ρ ^ 2 * Real.sin φ := by rw [h1, h2]; ring
end P_tIII_8_4d
alias tIII_8_4d := P_tIII_8_4d.tIII_8_4d

/- III.8.4e: The double integral of a function that is zero on the rectangle -/
namespace P_tIII_8_4e
theorem tIII_8_4e (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ) (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, f x y = 0) : integral2 a b c d f = 0 := by
  -- The constant-zero function is continuous on the rectangle.
  have hcts : CtsRect a b c d (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) := by
    exact (tIII_0_0a a b c d (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ))).2 continuousOn_const
  -- Its double integral is the corresponding iterated integral.
  have hdouble :
      integral2 a b c d (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) =
        integral a b (fun x => integral c d (fun (_ : ℝ) => (0 : ℝ))) :=
    (tIII_1_6 a b c d hab hcd (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) hcts).2
  -- The inner integral of the constant-zero function is zero.
  have hin : integral c d (fun (_ : ℝ) => (0 : ℝ)) = 0 := by
    simpa using (t6_4_6a c d (0 : ℝ) hcd).2
  -- The resulting outer integral is also zero.
  have hout : integral a b (fun x => integral c d (fun (_ : ℝ) => (0 : ℝ))) = 0 := by
    simpa [hin] using (t6_4_6a a b (0 : ℝ) hab).2
  -- Replacing the function by zero gives the desired integral.
  calc
    integral2 a b c d f =
        integral2 a b c d (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) :=
      (tIII_1_0 a b c d f (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) h).2
    _ = integral a b (fun x => integral c d (fun (_ : ℝ) => (0 : ℝ))) := hdouble
    _ = 0 := hout
end P_tIII_8_4e
alias tIII_8_4e := P_tIII_8_4e.tIII_8_4e

/- III.8.4f: Gauss's theorem on a ball, in spherical coordinates -/
namespace P_tIII_8_4f
theorem tIII_8_4f (R : ℝ) (hR : 0 < R) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 Set.univ A Ax Ay Az) (hB : C1On3 Set.univ B Bx By Bz) (hC : C1On3 Set.univ C Cx Cy Cz) (x y z : ℝ → ℝ → ℝ → ℝ) (hx : x = fun ρ φ θ => ρ * Real.sin φ * Real.cos θ) (hy : y = fun ρ φ θ => ρ * Real.sin φ * Real.sin θ) (hz : z = fun ρ φ θ => ρ * Real.cos φ) : integral 0 R (fun ρ => integral 0 Real.pi (fun φ => integral 0 (2 * Real.pi) (fun θ => ρ ^ 2 * Real.sin φ * (Ax (x ρ φ θ) (y ρ φ θ) (z ρ φ θ) + By (x ρ φ θ) (y ρ φ θ) (z ρ φ θ) + Cz (x ρ φ θ) (y ρ φ θ) (z ρ φ θ))))) = fluxInt 0 Real.pi 0 (2 * Real.pi) A B C (fun φ θ => x R φ θ) (fun φ θ => y R φ θ) (fun φ θ => z R φ θ) (fun φ θ => R * Real.cos φ * Real.cos θ) (fun φ θ => -(R * Real.sin φ * Real.sin θ)) (fun φ θ => R * Real.cos φ * Real.sin θ) (fun φ θ => R * Real.sin φ * Real.cos θ) (fun φ _ => -(R * Real.sin φ)) (fun _ _ => 0) := by
  subst hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, ha⟩ := tIII_8_4a
  obtain ⟨_, _, _, _, _, _, _, _, _, hb⟩ := tIII_8_4b
  obtain ⟨_, _, _, _, _, _, _, _, _, hc⟩ := tIII_8_4c
  have hU : Open3 Set.univ := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ => trivial⟩
  -- The three flux functions of the parametrisation.
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → ℝ → ℝ, P = fun u v w =>
      det3 (A (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (B (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (C (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (u * Real.cos v * Real.cos w) (u * Real.cos v * Real.sin w) (-(u * Real.sin v))
        (-(u * Real.sin v * Real.sin w)) (u * Real.sin v * Real.cos w) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → ℝ → ℝ, Q = fun u v w =>
      det3 (A (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (B (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (C (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (-(u * Real.sin v * Real.sin w)) (u * Real.sin v * Real.cos w) 0
        (Real.sin v * Real.cos w) (Real.sin v * Real.sin w) (Real.cos v) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → ℝ → ℝ, S = fun u v w =>
      det3 (A (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (B (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (C (u * Real.sin v * Real.cos w) (u * Real.sin v * Real.sin w) (u * Real.cos v))
        (Real.sin v * Real.cos w) (Real.sin v * Real.sin w) (Real.cos v)
        (u * Real.cos v * Real.cos w) (u * Real.cos v * Real.sin w) (-(u * Real.sin v)) :=
    ⟨_, rfl⟩
  -- Gauss's theorem for the parametrised region.
  have G := tIII_8_3 Set.univ Set.univ hU hU A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hc
    0 R 0 Real.pi 0 (2 * Real.pi) hR Real.pi_pos (by positivity) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) P Q S hP hQ hS
  -- The left side: the Jacobian determinant is ρ² sin φ.
  refine (tIII_8_3j 0 R 0 Real.pi 0 (2 * Real.pi) _ _ fun ρ _ φ _ θ _ => ?_).trans (G.trans ?_)
  · have e := tIII_8_4d ρ φ θ
    beta_reduce
    rw [e]
    ring
  -- The right side: only the sphere ρ = R contributes.
  have z1 : integral2 0 Real.pi 0 (2 * Real.pi) (P 0) = 0 :=
    tIII_8_4e 0 Real.pi 0 (2 * Real.pi) Real.pi_pos.le (by positivity) _
      (fun v _ w _ => by rw [hP]; simp [det3])
  have z2 : integral2 0 R 0 (2 * Real.pi) (fun u w => Q u Real.pi w) = 0 :=
    tIII_8_4e 0 R 0 (2 * Real.pi) hR.le (by positivity) _
      (fun u _ w _ => by rw [hQ]; simp [det3])
  have z3 : integral2 0 R 0 (2 * Real.pi) (fun u w => Q u 0 w) = 0 :=
    tIII_8_4e 0 R 0 (2 * Real.pi) hR.le (by positivity) _
      (fun u _ w _ => by rw [hQ]; simp [det3])
  have z4 : (fun u v => S u v (2 * Real.pi)) = fun u v => S u v 0 := by
    funext u v
    rw [hS]
    beta_reduce
    rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have z5 : integral2 0 Real.pi 0 (2 * Real.pi) (P R) =
      fluxInt 0 Real.pi 0 (2 * Real.pi) A B C (fun φ θ => R * Real.sin φ * Real.cos θ)
        (fun φ θ => R * Real.sin φ * Real.sin θ) (fun φ _ => R * Real.cos φ)
        (fun φ θ => R * Real.cos φ * Real.cos θ) (fun φ θ => -(R * Real.sin φ * Real.sin θ))
        (fun φ θ => R * Real.cos φ * Real.sin θ) (fun φ θ => R * Real.sin φ * Real.cos θ)
        (fun φ _ => -(R * Real.sin φ)) (fun _ _ => 0) := by
    rw [hP]
    rfl
  rw [z1, z2, z3, z4, z5]
  ring
end P_tIII_8_4f
alias tIII_8_4f := P_tIII_8_4f.tIII_8_4f

/- III.8.4: Gauss's theorem on a ball -/
namespace P_tIII_8_4
theorem tIII_8_4 (R : ℝ) (hR : 0 < R) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 Set.univ A Ax Ay Az) (hB : C1On3 Set.univ B Bx By Bz) (hC : C1On3 Set.univ C Cx Cy Cz) : integral (-R) R (fun x => integral (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2)) (fun y => integral (-Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) (fun z => Ax x y z + By x y z + Cz x y z))) = fluxInt 0 Real.pi 0 (2 * Real.pi) A B C (fun φ θ => R * Real.sin φ * Real.cos θ) (fun φ θ => R * Real.sin φ * Real.sin θ) (fun φ _ => R * Real.cos φ) (fun φ θ => R * Real.cos φ * Real.cos θ) (fun φ θ => -(R * Real.sin φ * Real.sin θ)) (fun φ θ => R * Real.cos φ * Real.sin θ) (fun φ θ => R * Real.sin φ * Real.cos θ) (fun φ _ => -(R * Real.sin φ)) (fun _ _ => 0) := by
  -- The divergence is continuous.
  have hcts : ∀ x y z, Cts3 (fun x y z => Ax x y z + By x y z + Cz x y z) x y z := fun x y z =>
    (tIII_0_0c.2 _ x y z).mpr
      ((((tIII_0_0c.2 _ x y z).mp (hA x y z trivial).2.2.2.1).add
        ((tIII_0_0c.2 _ x y z).mp (hB x y z trivial).2.2.2.2.1)).add
        ((tIII_0_0c.2 _ x y z).mp (hC x y z trivial).2.2.2.2.2))
  -- Spherical coordinates, then the theorem in these coordinates.
  refine (tIII_3_5 R hR (fun x y z => Ax x y z + By x y z + Cz x y z) hcts).trans ?_
  exact tIII_8_4f R hR A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC _ _ _ rfl rfl rfl
end P_tIII_8_4
alias tIII_8_4 := P_tIII_8_4.tIII_8_4

/- III.3.7a: Polar coordinates are unique on an interval of length two pi -/
namespace P_tIII_3_7a
theorem tIII_3_7a (r r' θ θ' : ℝ) (hr : 0 < r) (hr' : 0 < r') (h : |θ - θ'| < 2 * Real.pi) (h₁ : r * Real.cos θ = r' * Real.cos θ') (h₂ : r * Real.sin θ = r' * Real.sin θ') : r = r' ∧ θ = θ' := by
  -- The squared radii are equal.
  have hrSq : r ^ 2 = r' ^ 2 := by
    calc
      r ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by ring
      _ = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by rw [h₁, h₂]
      _ = r' ^ 2 * (Real.cos θ' ^ 2 + Real.sin θ' ^ 2) := by ring
      _ = r' ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ']
  -- Positivity makes the radii equal.
  have hrEq : r = r' := by
    nlinarith
  -- The cosine coordinates are equal.
  have hcos : Real.cos θ = Real.cos θ' := by
    have heq : r * Real.cos θ = r * Real.cos θ' := by
      simpa [hrEq] using h₁
    exact mul_left_cancel₀ (ne_of_gt hr) heq
  -- The sine coordinates are equal.
  have hsin : Real.sin θ = Real.sin θ' := by
    have heq : r * Real.sin θ = r * Real.sin θ' := by
      simpa [hrEq] using h₂
    exact mul_left_cancel₀ (ne_of_gt hr) heq
  -- The cosine of the angle difference is one.
  have hcosDiff : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq θ']
  -- The angle difference is zero on the given interval.
  have hdiff : θ - θ' = 0 := by
    apply (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [abs_lt.mp h])
      (by linarith [abs_lt.mp h])).1
    exact hcosDiff
  -- The angles are equal.
  have hθEq : θ = θ' := by
    linarith
  exact ⟨hrEq, hθEq⟩
end P_tIII_3_7a
alias tIII_3_7a := P_tIII_3_7a.tIII_3_7a

/- III.3.7b: A linear substitution from the unit interval -/
namespace P_tIII_3_7b
theorem tIII_3_7b (p q : ℝ) (hpq : p < q) (g : ℝ → ℝ) (hg : ContOn (Set.Icc p q) g) : integral 0 1 (fun s => g (p + s * (q - p)) * (q - p)) = integral p q g := by
  -- The length q - p is positive.
  have hqp : 0 < q - p := by linarith
  -- The affine map sends each t in [0, 1] into [p, q] and has derivative q - p.
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun s : ℝ => p + s * (q - p)) t ∈ Set.Icc p q ∧
      HasDer (Set.Icc (0 : ℝ) 1) (fun s : ℝ => p + s * (q - p)) t (q - p) := by
    intro t ht
    -- The product t * (q - p) lies between 0 and q - p.
    have h1 : 0 ≤ t * (q - p) := mul_nonneg ht.1 hqp.le
    have h2 : t * (q - p) ≤ 1 * (q - p) := mul_le_mul_of_nonneg_right ht.2 hqp.le
    -- The point p + t * (q - p) lies in [p, q].
    have hmem : (fun s : ℝ => p + s * (q - p)) t ∈ Set.Icc p q := by
      rw [Set.mem_Icc]
      constructor
      · show p ≤ p + t * (q - p)
        linarith
      · show p + t * (q - p) ≤ q
        linarith
    -- The derivative of the affine map is q - p.
    have hd : HasDerivAt (fun s : ℝ => p + s * (q - p)) (q - p) t := by
      have h := ((hasDerivAt_id t).mul_const (q - p)).const_add p
      exact HasDerivAt.congr_deriv h (by ring)
    have hder : HasDerivWithinAt (fun s : ℝ => p + s * (q - p)) (q - p) (Set.Icc (0 : ℝ) 1) t :=
      hd.hasDerivWithinAt
    exact ⟨hmem, (t4_1_0w (Set.Icc (0 : ℝ) 1) (fun s : ℝ => p + s * (q - p)) t (q - p)).2 hder⟩
  -- The constant function q - p is continuous on [0, 1].
  have hconst : ContOn (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => q - p) :=
    (tIII_0_0d (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => q - p)).2 continuousOn_const
  -- Hence the constant derivative is integrable on [0, 1].
  have hφ' : Integrable 0 1 (fun _ : ℝ => q - p) :=
    t6_1_9 0 1 (by norm_num) (fun _ : ℝ => q - p) hconst
  -- The endpoint values of the affine map are ordered.
  have hle : p + (0 : ℝ) * (q - p) ≤ p + (1 : ℝ) * (q - p) := by
    nlinarith
  -- Apply the substitution theorem to the affine map.
  have key : integral 0 1 (fun t => g (p + t * (q - p)) * (q - p))
      = integral (p + (0 : ℝ) * (q - p)) (p + (1 : ℝ) * (q - p)) g :=
    t6_6_3 p q 0 1 hpq (by norm_num) g (fun s : ℝ => p + s * (q - p)) (fun _ : ℝ => q - p)
      hg hφ hφ' hle
  -- The endpoints of the affine map are p and q.
  have e0 : p + (0 : ℝ) * (q - p) = p := by ring
  have e1 : p + (1 : ℝ) * (q - p) = q := by ring
  rw [key, e0, e1]
end P_tIII_3_7b
alias tIII_3_7b := P_tIII_3_7b.tIII_3_7b

/- III.3.7c: A radially simple region in parameters -/
namespace P_tIII_3_7c
theorem cts2_of_cont (g : ℝ → ℝ → ℝ)
    (h : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) (a b : ℝ) :
    Cts2 g a b := by
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := Metric.continuous_iff.mp h (a, b) ε hε
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  have hdist : dist (x, y) (a, b) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hx) (by rw [Real.dist_eq]; exact hy)
  simpa [Real.dist_eq] using hD (x, y) hdist

theorem tIII_3_7c (g₁ g₂ g₁' g₂' : ℝ → ℝ) (hg : ∀ θ, HasDer Set.univ g₁ θ (g₁' θ) ∧ HasDer Set.univ g₂ θ (g₂' θ)) (hc₁ : ContOn Set.univ g₁') (hc₂ : ContOn Set.univ g₂') : C1On Set.univ (fun s θ => (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.cos θ) (fun _ θ => (g₂ θ - g₁ θ) * Real.cos θ) (fun s θ => (g₁' θ + s * (g₂' θ - g₁' θ)) * Real.cos θ - (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.sin θ) ∧ C1On Set.univ (fun s θ => (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.sin θ) (fun _ θ => (g₂ θ - g₁ θ) * Real.sin θ) (fun s θ => (g₁' θ + s * (g₂' θ - g₁' θ)) * Real.sin θ + (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.cos θ) := by
  -- Convert the given derivatives into ordinary derivatives.
  have hd1 : ∀ θ, HasDerivAt g₁ (g₁' θ) θ :=
    fun θ => hasDerivWithinAt_univ.mp ((t4_1_0w _ _ _ _).mp (hg θ).1)
  have hd2 : ∀ θ, HasDerivAt g₂ (g₂' θ) θ :=
    fun θ => hasDerivWithinAt_univ.mp ((t4_1_0w _ _ _ _).mp (hg θ).2)
  -- The differentiable functions are continuous.
  have hG1 : Continuous g₁ :=
    continuous_iff_continuousAt.mpr (fun θ => (hd1 θ).continuousAt)
  have hG2 : Continuous g₂ :=
    continuous_iff_continuousAt.mpr (fun θ => (hd2 θ).continuousAt)
  -- The hypotheses give continuity of both derivative functions.
  have hC1 : Continuous g₁' := by
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, h⟩ := hc₁ b (Set.mem_univ b) ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    exact h a (Set.mem_univ a) ha
  have hC2 : Continuous g₂' := by
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, h⟩ := hc₂ b (Set.mem_univ b) ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    exact h a (Set.mem_univ a) ha
  -- The partial derivatives of the first function are jointly continuous.
  have kFs : Continuous (fun p : ℝ × ℝ => (g₂ p.2 - g₁ p.2) * Real.cos p.2) := by
    fun_prop
  have kFt : Continuous (fun p : ℝ × ℝ =>
      (g₁' p.2 + p.1 * (g₂' p.2 - g₁' p.2)) * Real.cos p.2 -
        (g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.sin p.2) := by
    fun_prop
  -- The partial derivatives of the second function are jointly continuous.
  have kGs : Continuous (fun p : ℝ × ℝ => (g₂ p.2 - g₁ p.2) * Real.sin p.2) := by
    fun_prop
  have kGt : Continuous (fun p : ℝ × ℝ =>
      (g₁' p.2 + p.1 * (g₂' p.2 - g₁' p.2)) * Real.sin p.2 +
        (g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.cos p.2) := by
    fun_prop
  -- Ordinary derivatives yield the required derivatives on the universal set.
  have hder : ∀ (f : ℝ → ℝ) (x d : ℝ), HasDerivAt f d x → HasDer Set.univ f x d :=
    fun f x d h => (t4_1_0w _ _ _ _).mpr (hasDerivWithinAt_univ.mpr h)
  -- Record the derivatives of cosine and sine.
  have hcosd : ∀ θ, HasDerivAt Real.cos (-Real.sin θ) θ :=
    fun θ => Real.hasDerivAt_cos θ
  have hsind : ∀ θ, HasDerivAt Real.sin (Real.cos θ) θ :=
    fun θ => Real.hasDerivAt_sin θ
  -- Differentiate the first function with respect to its second variable.
  have hA : ∀ s θ, HasDerivAt
      (fun t => (g₁ t + s * (g₂ t - g₁ t)) * Real.cos t)
      ((g₁' θ + s * (g₂' θ - g₁' θ)) * Real.cos θ -
        (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.sin θ) θ := by
    intro s θ
    have h := ((hd1 θ).add (((hd2 θ).sub (hd1 θ)).const_mul s)).mul (hcosd θ)
    refine HasDerivAt.congr_deriv h ?_
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]) <;> ring
  -- Differentiate the second function with respect to its second variable.
  have hB : ∀ s θ, HasDerivAt
      (fun t => (g₁ t + s * (g₂ t - g₁ t)) * Real.sin t)
      ((g₁' θ + s * (g₂' θ - g₁' θ)) * Real.sin θ +
        (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.cos θ) θ := by
    intro s θ
    have h := ((hd1 θ).add (((hd2 θ).sub (hd1 θ)).const_mul s)).mul (hsind θ)
    refine HasDerivAt.congr_deriv h ?_
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]) <;> ring
  -- Differentiate the first function with respect to its first variable.
  have hS : ∀ θ s, HasDerivAt
      (fun s' : ℝ => (g₁ θ + s' * (g₂ θ - g₁ θ)) * Real.cos θ)
      ((g₂ θ - g₁ θ) * Real.cos θ) s := by
    intro θ s
    have h := ((hasDerivAt_const s (g₁ θ)).add
      ((hasDerivAt_id' s).mul_const (g₂ θ - g₁ θ))).mul
      (hasDerivAt_const s (Real.cos θ))
    refine HasDerivAt.congr_deriv h ?_
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]) <;> ring
  -- Differentiate the second function with respect to its first variable.
  have hT : ∀ θ s, HasDerivAt
      (fun s' : ℝ => (g₁ θ + s' * (g₂ θ - g₁ θ)) * Real.sin θ)
      ((g₂ θ - g₁ θ) * Real.sin θ) s := by
    intro θ s
    have h := ((hasDerivAt_const s (g₁ θ)).add
      ((hasDerivAt_id' s).mul_const (g₂ θ - g₁ θ))).mul
      (hasDerivAt_const s (Real.sin θ))
    refine HasDerivAt.congr_deriv h ?_
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]) <;> ring
  -- Assemble the differentiability and continuity facts for both functions.
  constructor
  · intro s θ _
    exact ⟨hder _ _ _ (hS θ s), hder _ _ _ (hA s θ),
      cts2_of_cont _ kFs s θ, cts2_of_cont _ kFt s θ⟩
  · intro s θ _
    exact ⟨hder _ _ _ (hT θ s), hder _ _ _ (hB s θ),
      cts2_of_cont _ kGs s θ, cts2_of_cont _ kGt s θ⟩
end P_tIII_3_7c
alias tIII_3_7c := P_tIII_3_7c.tIII_3_7c

/- III.3.7: Double integrals over radially simple regions in polar coordinates -/
namespace P_tIII_3_7
theorem tIII_3_7 (α β R : ℝ) (hα : α < β) (hβ : β ≤ α + 2 * Real.pi) (hR : 0 < R) (g₁ g₂ g₁' g₂' : ℝ → ℝ) (hg : ∀ θ, HasDer Set.univ g₁ θ (g₁' θ) ∧ HasDer Set.univ g₂ θ (g₂' θ)) (hc₁ : ContOn Set.univ g₁') (hc₂ : ContOn Set.univ g₂') (h : ∀ θ ∈ Set.Icc α β, 0 ≤ g₁ θ ∧ g₁ θ < g₂ θ ∧ g₂ θ ≤ R) (D : Set (ℝ × ℝ)) (hD : D = {p | ∃ θ ∈ Set.Icc α β, ∃ r ∈ Set.Icc (g₁ θ) (g₂ θ), p = (r * Real.cos θ, r * Real.sin θ)}) (f : ℝ → ℝ → ℝ) (hf : CtsRect (-R) R (-R) R f) (hi : Integrable2 (-R) R (-R) R (cut2 D f)) : integral2 (-R) R (-R) R (cut2 D f) = integral α β (fun θ => integral (g₁ θ) (g₂ θ) (fun r => f (r * Real.cos θ) (r * Real.sin θ) * r)) := by
  -- Points with radius at most R lie in the square.
  have hsq : ∀ r θ : ℝ, 0 ≤ r → r ≤ R →
      r * Real.cos θ ∈ Set.Icc (-R) R ∧ r * Real.sin θ ∈ Set.Icc (-R) R := by
    intro r θ h0 h1
    have c1 := Real.neg_one_le_cos θ
    have c2 := Real.cos_le_one θ
    have s1 := Real.neg_one_le_sin θ
    have s2 := Real.sin_le_one θ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  -- The radius ρ = g₁ θ + s (g₂ θ - g₁ θ) runs from g₁ θ to g₂ θ.
  have hρ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc α β,
      0 ≤ g₁ θ + s * (g₂ θ - g₁ θ) ∧ g₁ θ + s * (g₂ θ - g₁ θ) ≤ R ∧
      g₁ θ ≤ g₁ θ + s * (g₂ θ - g₁ θ) ∧ g₁ θ + s * (g₂ θ - g₁ θ) ≤ g₂ θ := by
    intro s hs θ hθ
    obtain ⟨h0, h1, h2⟩ := h θ hθ
    have e1 : 0 ≤ s * (g₂ θ - g₁ θ) := mul_nonneg hs.1 (sub_nonneg.mpr h1.le)
    have e2 : 0 ≤ (1 - s) * (g₂ θ - g₁ θ) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h1.le)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hX, hY⟩ := tIII_3_7c g₁ g₂ g₁' g₂' hg hc₁ hc₂
  have hV : Open2 Set.univ := fun x y _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩
  -- The map is injective inside the parameter rectangle.
  have hinj : Set.InjOn (fun p : ℝ × ℝ => ((g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.cos p.2,
      (g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.sin p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo α β) := by
    rintro ⟨s, θ⟩ ⟨hs, hθ⟩ ⟨s', θ'⟩ ⟨hs', hθ'⟩ e
    replace hs : s ∈ Set.Ioo (0 : ℝ) 1 := hs
    replace hθ : θ ∈ Set.Ioo α β := hθ
    replace hs' : s' ∈ Set.Ioo (0 : ℝ) 1 := hs'
    replace hθ' : θ' ∈ Set.Ioo α β := hθ'
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    dsimp only at e₁ e₂
    obtain ⟨h0, h1, h2⟩ := h θ (Set.Ioo_subset_Icc_self hθ)
    obtain ⟨k0, k1, k2⟩ := h θ' (Set.Ioo_subset_Icc_self hθ')
    have p1 : 0 < g₁ θ + s * (g₂ θ - g₁ θ) := by
      have := mul_pos hs.1 (sub_pos.mpr h1)
      linarith
    have p2 : 0 < g₁ θ' + s' * (g₂ θ' - g₁ θ') := by
      have := mul_pos hs'.1 (sub_pos.mpr k1)
      linarith
    have hd : |θ - θ'| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    obtain ⟨er, eθ⟩ := tIII_3_7a _ _ θ θ' p1 p2 hd e₁ e₂
    subst eθ
    have es : s = s' := mul_right_cancel₀ (sub_pos.mpr h1).ne' (by linarith)
    rw [es]
  -- D is the image of the parameter rectangle.
  have himg : D = (fun p : ℝ × ℝ => ((g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.cos p.2,
      (g₁ p.2 + p.1 * (g₂ p.2 - g₁ p.2)) * Real.sin p.2)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β) := by
    rw [hD]
    ext p
    constructor
    · rintro ⟨θ, hθ, r, hr, rfl⟩
      obtain ⟨h0, h1, h2⟩ := h θ hθ
      have hq : 0 < g₂ θ - g₁ θ := sub_pos.mpr h1
      have e : g₁ θ + (r - g₁ θ) / (g₂ θ - g₁ θ) * (g₂ θ - g₁ θ) = r := by
        rw [div_mul_cancel₀ _ hq.ne']
        ring
      refine ⟨((r - g₁ θ) / (g₂ θ - g₁ θ), θ), ⟨⟨div_nonneg (sub_nonneg.mpr hr.1) hq.le,
        (div_le_one hq).mpr (by linarith [hr.2])⟩, hθ⟩, ?_⟩
      dsimp only
      rw [e]
    · rintro ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
      exact ⟨θ, hθ, _, ⟨(hρ s hs θ hθ).2.2.1, (hρ s hs θ hθ).2.2.2⟩, rfl⟩
  have hB : D ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    rw [himg]
    rintro _ ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
    exact hsq _ θ (hρ s hs θ hθ).1 (hρ s hs θ hθ).2.1
  -- Change of variables, then the integral over θ outside and over s inside.
  have hmain := tIII_3_2 0 1 α β (-R) R (-R) R zero_le_one hα.le (by linarith) (by linarith)
    Set.univ hV (fun _ _ _ _ => trivial) _ _ _ _ _ _ hX hY _ rfl hinj D himg hB f hf hi
  have hc := tIII_3_2i 0 1 α β (-R) R (-R) R Set.univ hV (fun _ _ _ _ => trivial)
    _ _ _ _ _ _ hX hY
    (fun s hs θ hθ => hsq _ θ (hρ s hs θ hθ).1 (hρ s hs θ hθ).2.1) f hf
  rw [hmain, (tIII_1_6 0 1 α β zero_le_one hα.le _ hc).2, tIII_1_7 0 1 α β zero_le_one hα.le _ hc]
  refine (tIII_1_0a α β _ _ fun θ hθ => ?_).2
  obtain ⟨h0, h1, h2⟩ := h θ hθ
  -- For fixed θ the substitution r = g₁ θ + s (g₂ θ - g₁ θ) gives the integral over r.
  have hcr : ContOn (Set.Icc (g₁ θ) (g₂ θ))
      (fun r => f (r * Real.cos θ) (r * Real.sin θ) * r) := by
    refine (tIII_0_0d _ _).mpr (ContinuousOn.mul ?_ continuousOn_id)
    exact ((tIII_0_0a _ _ _ _ f).mp hf).comp
      (f := fun r : ℝ => (r * Real.cos θ, r * Real.sin θ)) (by fun_prop)
      (fun r hr => hsq r θ (h0.trans hr.1) (hr.2.trans h2))
  rw [← tIII_3_7b (g₁ θ) (g₂ θ) h1 _ hcr]
  refine (tIII_1_0a 0 1 _ _ fun s hs => ?_).2
  -- The Jacobian determinant is ρ (g₂ θ - g₁ θ), which is not negative.
  have hdet : (g₂ θ - g₁ θ) * Real.cos θ * ((g₁' θ + s * (g₂' θ - g₁' θ)) * Real.sin θ +
      (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.cos θ) -
      ((g₁' θ + s * (g₂' θ - g₁' θ)) * Real.cos θ -
        (g₁ θ + s * (g₂ θ - g₁ θ)) * Real.sin θ) * ((g₂ θ - g₁ θ) * Real.sin θ) =
      (g₁ θ + s * (g₂ θ - g₁ θ)) * (g₂ θ - g₁ θ) := by
    linear_combination ((g₂ θ - g₁ θ) * (g₁ θ + s * (g₂ θ - g₁ θ))) * Real.sin_sq_add_cos_sq θ
  beta_reduce
  rw [hdet, abs_of_nonneg (mul_nonneg (hρ s hs θ hθ).1 (sub_nonneg.mpr h1.le))]
  ring
end P_tIII_3_7
alias tIII_3_7 := P_tIII_3_7.tIII_3_7

/- III.3.6a: All fine grids give close triple sums -/
namespace P_tIII_3_6a
theorem tIII_3_6a (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃), P.MeshLe δ → Q.MeshLe δ → R.MeshLe δ → upperSum3 f P Q R - lowerSum3 f P Q R < ε := by
  -- The side lengths of the box are nonnegative.
  have hlen₁ : 0 ≤ b₁ - a₁ := sub_nonneg.mpr h₁
  have hlen₂ : 0 ≤ b₂ - a₂ := sub_nonneg.mpr h₂
  have hlen₃ : 0 ≤ b₃ - a₃ := sub_nonneg.mpr h₃
  -- The total volume of the box is nonnegative.
  have hD : 0 ≤ (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) :=
    mul_nonneg (mul_nonneg hlen₁ hlen₂) hlen₃
  have hden : 0 < (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) + 1 := by linarith
  have hne : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) + 1 ≠ 0 := ne_of_gt hden
  -- Choose the oscillation bound η = ε / (D + 1), which is positive.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε hden
  -- η times (D + 1) equals ε.
  have hηD1 : η * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) + 1) = ε := by
    rw [hηdef]
    field_simp
  -- Hence η times D is strictly less than ε.
  have hfinal : η * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) < ε := by
    nlinarith [hηD1, hη]
  -- Uniform continuity gives a δ such that every box of width at most δ has oscillation at most η.
  obtain ⟨δ, hδ, hosc⟩ := tIII_2_2b a₁ b₁ a₂ b₂ a₃ b₃ f hf η hη
  refine ⟨δ, hδ, ?_⟩
  intro P Q R hP hQ hR
  -- Each cell's oscillation times its volume is at most η times its volume.
  have hterm :
      ∀ x ∈ P.points.erase b₁, ∀ y ∈ Q.points.erase b₂, ∀ z ∈ R.points.erase b₃,
        (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
            sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
            ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ≤
          η * ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    intro x hx y hy z hz
    -- The cell endpoints lie in the box and the cell widths are at most δ.
    have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hymem : y ∈ Q.points := (Finset.mem_erase.mp hy).2
    have hzmem : z ∈ R.points := (Finset.mem_erase.mp hz).2
    have hxnext := t6_0_1 a₁ b₁ P x hx
    have hynext := t6_0_1 a₂ b₂ Q y hy
    have hznext := t6_0_1 a₃ b₃ R z hz
    have hxrange := P.subset x hxmem
    have hyrange := Q.subset y hymem
    have hzrange := R.subset z hzmem
    -- The oscillation on this cell is at most η.
    have hwidth := hosc x (P.next x) y (Q.next y) z (R.next z)
      hxrange.1 (le_of_lt hxnext.2.1) hxnext.2.2.1
      hyrange.1 (le_of_lt hynext.2.1) hynext.2.2.1
      hzrange.1 (le_of_lt hznext.2.1) hznext.2.2.1
      (hP x hx) (hQ y hy) (hR z hz)
    -- The cell volume is nonnegative.
    have hdx : 0 ≤ P.next x - x := sub_nonneg.mpr (le_of_lt hxnext.2.1)
    have hdy : 0 ≤ Q.next y - y := sub_nonneg.mpr (le_of_lt hynext.2.1)
    have hdz : 0 ≤ R.next z - z := sub_nonneg.mpr (le_of_lt hznext.2.1)
    have hvol : 0 ≤ (P.next x - x) * (Q.next y - y) * (R.next z - z) :=
      mul_nonneg (mul_nonneg hdx hdy) hdz
    exact mul_le_mul_of_nonneg_right hwidth hvol
  -- Summing the cellwise bounds over the grid.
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
    exact hterm x hx y hy z hz
  -- The total volume of the grid equals the volume of the box.
  have hvolume := tIII_2_2c a₁ b₁ a₂ b₂ a₃ b₃ P Q R
  -- The difference of the upper and lower sums is the sum of oscillation times volume.
  have hdiff :
      upperSum3 f P Q R - lowerSum3 f P Q R =
      ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
            sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
            ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    unfold upperSum3 lowerSum3
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  -- Chain the estimates: the difference is at most η times the box volume, which is below ε.
  calc upperSum3 f P Q R - lowerSum3 f P Q R
      = ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (sSup (vals3 f x (P.next x) y (Q.next y) z (R.next z)) -
            sInf (vals3 f x (P.next x) y (Q.next y) z (R.next z))) *
            ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := hdiff
    _ ≤ ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          η * ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := hsum
    _ = η * ∑ x ∈ P.points.erase b₁, ∑ y ∈ Q.points.erase b₂, ∑ z ∈ R.points.erase b₃,
          (P.next x - x) * (Q.next y - y) * (R.next z - z) := by
        simp only [Finset.mul_sum]
    _ = η * ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) := by
        rw [hvolume]
    _ < ε := hfinal
end P_tIII_3_6a
alias tIII_3_6a := P_tIII_3_6a.tIII_3_6a

/- III.3.6j: Comparing the values of two functions on a small box -/
namespace P_tIII_3_6j
theorem tIII_3_6j (x x' y y' z z' K L : ℝ) (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') (F G : ℝ → ℝ → ℝ → ℝ) (hF : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', ∀ w ∈ Set.Icc z z', |F u v w| ≤ K) (hG : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', ∀ w ∈ Set.Icc z z', |G u v w| ≤ L) (hFG : ∀ u ∈ Set.Icc x x', ∀ v ∈ Set.Icc y y', ∀ w ∈ Set.Icc z z', F u v w ≤ G u v w) : sInf (vals3 F x x' y y' z z') ≤ sInf (vals3 G x x' y y' z z') ∧ sSup (vals3 F x x' y y' z z') ≤ sSup (vals3 G x x' y y' z z') := by
  -- The values of F form a nonempty set.
  have hFne : (vals3 F x x' y y' z z').Nonempty := by
    refine ⟨F x y z, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, z, ⟨le_rfl, hz⟩, rfl⟩
  -- The values of G form a nonempty set.
  have hGne : (vals3 G x x' y y' z z').Nonempty := by
    refine ⟨G x y z, ?_⟩
    exact ⟨x, ⟨le_rfl, hx⟩, y, ⟨le_rfl, hy⟩, z, ⟨le_rfl, hz⟩, rfl⟩
  -- The values of F are bounded below by -K.
  have hFbound : BddBelow (vals3 F x x' y y' z z') := by
    refine ⟨-K, ?_⟩
    intro r hr
    rcases hr with ⟨u, hu, v, hv, w, hw, rfl⟩
    exact (abs_le.mp (hF u hu v hv w hw)).1
  -- The values of G are bounded above by L.
  have hGbound : BddAbove (vals3 G x x' y y' z z') := by
    refine ⟨L, ?_⟩
    intro r hr
    rcases hr with ⟨u, hu, v, hv, w, hw, rfl⟩
    exact (abs_le.mp (hG u hu v hv w hw)).2
  -- Every value of G is at least the infimum of the values of F.
  have hinf : ∀ r ∈ vals3 G x x' y y' z z',
      sInf (vals3 F x x' y y' z z') ≤ r := by
    intro r hr
    rcases hr with ⟨u, hu, v, hv, w, hw, rfl⟩
    have hmemF : F u v w ∈ vals3 F x x' y y' z z' := by
      exact ⟨u, hu, v, hv, w, hw, rfl⟩
    have hle : sInf (vals3 F x x' y y' z z') ≤ F u v w :=
      csInf_le hFbound hmemF
    exact hle.trans (hFG u hu v hv w hw)
  -- The infimum of F is no greater than the infimum of G.
  have hinf_final :
      sInf (vals3 F x x' y y' z z') ≤ sInf (vals3 G x x' y y' z z') :=
    le_csInf hGne hinf
  -- Every value of F is no greater than the supremum of the values of G.
  have hsup : ∀ r ∈ vals3 F x x' y y' z z',
      r ≤ sSup (vals3 G x x' y y' z z') := by
    intro r hr
    rcases hr with ⟨u, hu, v, hv, w, hw, rfl⟩
    have hmemG : G u v w ∈ vals3 G x x' y y' z z' := by
      exact ⟨u, hu, v, hv, w, hw, rfl⟩
    have hle : F u v w ≤ G u v w := hFG u hu v hv w hw
    have hleSup : G u v w ≤ sSup (vals3 G x x' y y' z z') :=
      le_csSup hGbound hmemG
    exact hle.trans hleSup
  -- The supremum of F is no greater than the supremum of G.
  have hsup_final :
      sSup (vals3 F x x' y y' z z') ≤ sSup (vals3 G x x' y y' z z') :=
    csSup_le hFne hsup
  exact ⟨hinf_final, hsup_final⟩
end P_tIII_3_6j
alias tIII_3_6j := P_tIII_3_6j.tIII_3_6j

/- III.3.6k: Comparing the triple sums of two functions -/
namespace P_tIII_3_6k
theorem tIII_3_6k (a₁ b₁ a₂ b₂ a₃ b₃ K L : ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (hF : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |F x y z| ≤ K) (hG : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, |G x y z| ≤ L) (hFG : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, F x y z ≤ G x y z) (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) : lowerSum3 F P Q R ≤ lowerSum3 G P Q R ∧ upperSum3 F P Q R ≤ upperSum3 G P Q R := by
  -- Compare both extrema on each small grid box after bounding it by the full box.
  have cell : ∀ x ∈ P.points.erase b₁, ∀ y ∈ Q.points.erase b₂, ∀ z ∈ R.points.erase b₃,
      sInf (vals3 F x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ≤
        sInf (vals3 G x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ∧
      sSup (vals3 F x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) ≤
        sSup (vals3 G x (P.next x) y (Q.next y) z (R.next z)) *
          ((P.next x - x) * (Q.next y - y) * (R.next z - z)) := by
    intro x hx y hy z hz
    -- Recover the grid points and their successors.
    have hxmem : x ∈ P.points := Finset.mem_of_mem_erase hx
    have hymem : y ∈ Q.points := Finset.mem_of_mem_erase hy
    have hzmem : z ∈ R.points := Finset.mem_of_mem_erase hz
    have hpx := t6_0_1 a₁ b₁ P x hx
    have hqy := t6_0_1 a₂ b₂ Q y hy
    have hrz := t6_0_1 a₃ b₃ R z hz
    -- Each coordinate interval of the small box lies in the full interval.
    have hxbox : ∀ u ∈ Set.Icc x (P.next x), u ∈ Set.Icc a₁ b₁ := by
      intro u hu
      exact ⟨le_trans (P.subset x hxmem).1 hu.1, le_trans hu.2 hpx.2.2.1⟩
    have hybox : ∀ v ∈ Set.Icc y (Q.next y), v ∈ Set.Icc a₂ b₂ := by
      intro v hv
      exact ⟨le_trans (Q.subset y hymem).1 hv.1, le_trans hv.2 hqy.2.2.1⟩
    have hzbox : ∀ w ∈ Set.Icc z (R.next z), w ∈ Set.Icc a₃ b₃ := by
      intro w hw
      exact ⟨le_trans (R.subset z hzmem).1 hw.1, le_trans hw.2 hrz.2.2.1⟩
    -- The lower and upper extrema are ordered on this small box.
    have hcompare := tIII_3_6j x (P.next x) y (Q.next y) z (R.next z) K L
      hpx.2.1.le hqy.2.1.le hrz.2.1.le F G
      (by
        intro u hu v hv w hw
        exact hF u (hxbox u hu) v (hybox v hv) w (hzbox w hw))
      (by
        intro u hu v hv w hw
        exact hG u (hxbox u hu) v (hybox v hv) w (hzbox w hw))
      (by
        intro u hu v hv w hw
        exact hFG u (hxbox u hu) v (hybox v hv) w (hzbox w hw))
    -- The volume of the small box is nonnegative.
    have hvol : 0 ≤ (P.next x - x) * (Q.next y - y) * (R.next z - z) := by
      apply mul_nonneg
      · apply mul_nonneg
        · linarith [hpx.2.1]
        · linarith [hqy.2.1]
      · linarith [hrz.2.1]
    -- Multiplying the extremum inequalities by the volume preserves them.
    exact ⟨mul_le_mul_of_nonneg_right hcompare.1 hvol,
      mul_le_mul_of_nonneg_right hcompare.2 hvol⟩
  -- Sum the lower-extremum comparisons over the whole grid.
  constructor
  · unfold lowerSum3
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cell x hx y hy z hz).1
  -- Sum the upper-extremum comparisons over the whole grid.
  · unfold upperSum3
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    exact (cell x hx y hy z hz).2
end P_tIII_3_6k
alias tIII_3_6k := P_tIII_3_6k.tIII_3_6k

/- III.3.6b: A function between two continuous functions on a box -/
namespace P_tIII_3_6b
lemma tIII36b_abs_bound (K L g F k : ℝ) (hg : |g| ≤ K) (hk : |k| ≤ L)
    (h1 : g ≤ F) (h2 : F ≤ k) : |F| ≤ max K L := by
  have hgK : -K ≤ g := (abs_le.mp hg).1
  have hkL : k ≤ L := (abs_le.mp hk).2
  have hKm : K ≤ max K L := le_max_left K L
  have hLm : L ≤ max K L := le_max_right K L
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma tIII36b_mesh_mono {a b : ℝ} (P : Partition a b) {δ δ' : ℝ}
    (h : P.MeshLe δ) (hle : δ ≤ δ') : P.MeshLe δ' := by
  unfold Partition.MeshLe at *
  intro x hx
  exact le_trans (h x hx) hle

lemma tIII36b_facts (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (F g k : ℝ → ℝ → ℝ → ℝ)
    (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) (hk : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ k)
    (hrel : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      g x y z ≤ F x y z ∧ F x y z ≤ k x y z)
    (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃) :
    lowerSum3 g P Q R ≤ lowerSum3 F P Q R ∧ upperSum3 g P Q R ≤ upperSum3 F P Q R ∧
      lowerSum3 F P Q R ≤ lowerSum3 k P Q R ∧ upperSum3 F P Q R ≤ upperSum3 k P Q R := by
  -- Both sandwiching functions are bounded on the box.
  obtain ⟨Kg, hKg⟩ := tIII_2_2d a₁ b₁ a₂ b₂ a₃ b₃ g hg
  obtain ⟨Lk, hLk⟩ := tIII_2_2d a₁ b₁ a₂ b₂ a₃ b₃ k hk
  -- F is bounded on the box, since it lies between g and k.
  have hFb : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      |F x y z| ≤ max Kg Lk := by
    intro x hx y hy z hz
    exact tIII36b_abs_bound Kg Lk (g x y z) (F x y z) (k x y z) (hKg x hx y hy z hz)
      (hLk x hx y hy z hz) (hrel x hx y hy z hz).1 (hrel x hx y hy z hz).2
  -- Pointwise comparisons g ≤ F and F ≤ k.
  have hgF : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      g x y z ≤ F x y z :=
    fun x hx y hy z hz => (hrel x hx y hy z hz).1
  have hFk : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      F x y z ≤ k x y z :=
    fun x hx y hy z hz => (hrel x hx y hy z hz).2
  -- Monotonicity of the Darboux sums for g ≤ F.
  have hA := tIII_3_6k a₁ b₁ a₂ b₂ a₃ b₃ Kg (max Kg Lk) g F hKg hFb hgF P Q R
  -- Monotonicity of the Darboux sums for F ≤ k.
  have hB := tIII_3_6k a₁ b₁ a₂ b₂ a₃ b₃ (max Kg Lk) Lk F k hFb hLk hFk P Q R
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

theorem tIII_3_6b (a₁ b₁ a₂ b₂ a₃ b₃ I : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (F : ℝ → ℝ → ℝ → ℝ) (h : ∀ ε > 0, ∃ g k : ℝ → ℝ → ℝ → ℝ, ∃ J J' : ℝ, CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g ∧ CtsBox a₁ b₁ a₂ b₂ a₃ b₃ k ∧ HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ g J ∧ HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ k J' ∧ (∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, g x y z ≤ F x y z ∧ F x y z ≤ k x y z) ∧ J ≤ I ∧ I ≤ J' ∧ J' - J < ε) : HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ F I := by
  -- For every accuracy e, the Darboux sums of F lie within e of I, using approximations g and k.
  have key : ∀ e > 0, ∀ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃),
      lowerSum3 F P Q R ≤ I + e ∧ I ≤ upperSum3 F P Q R + e := by
    intro e he P Q R
    rcases h e he with ⟨g, k, J, J', hg, hk, hIg, hIk, hrel, hJI, hIJ, hgap⟩
    unfold HasInt3 at hIg hIk
    -- Compare the sums of F with those of g and k on this grid.
    have hf := tIII36b_facts a₁ b₁ a₂ b₂ a₃ b₃ F g k hg hk hrel P Q R
    -- The lower sum of k is at most J', and the upper sum of g is at least J.
    have hk1 := (hIk.1 P Q R).1
    have hg2 := (hIg.1 P Q R).2
    constructor
    · -- The lower sum of F is at most lower k, which is at most J' < J + e ≤ I + e.
      linarith [hf.2.2.1, hk1]
    · -- I is at most J' < J + e, and J is at most upper g, which is at most upper F.
      linarith [hf.2.1, hg2]
  -- Lower sums of F never exceed I.
  have part1 : ∀ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃),
      lowerSum3 F P Q R ≤ I ∧ I ≤ upperSum3 F P Q R := by
    intro P Q R
    constructor
    · -- If a lower sum exceeded I, the key estimate with a small e gives a contradiction.
      by_contra hcon
      push_neg at hcon
      have := (key ((lowerSum3 F P Q R - I) / 2) (by linarith) P Q R).1
      linarith
    · -- If an upper sum were below I, the key estimate with a small e gives a contradiction.
      by_contra hcon
      push_neg at hcon
      have := (key ((I - upperSum3 F P Q R) / 2) (by linarith) P Q R).2
      linarith
  -- Some grid has upper sum minus lower sum below any given ε.
  have part2 : ∀ ε > 0, ∃ (P : Partition a₁ b₁) (Q : Partition a₂ b₂) (R : Partition a₃ b₃),
      upperSum3 F P Q R - lowerSum3 F P Q R < ε := by
    intro ε hε
    -- Take approximating g and k with gap below ε / 3.
    rcases h (ε / 3) (by linarith) with ⟨g, k, J, J', hg, hk, hIg, hIk, hrel, hJI, hIJ, hgap⟩
    unfold HasInt3 at hIg hIk
    -- Mesh bounds δ₁ for g and δ₂ for k, each ensuring the gap is below ε / 3.
    obtain ⟨δ₁, hδ₁, hgδ⟩ := tIII_3_6a a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ g hg (ε / 3) (by linarith)
    obtain ⟨δ₂, hδ₂, hkδ⟩ := tIII_3_6a a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ k hk (ε / 3) (by linarith)
    -- Build partitions whose mesh is at most the smaller of δ₁ and δ₂.
    obtain ⟨P, hP⟩ := t6_0_4 a₁ b₁ h₁ (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    obtain ⟨Q, hQ⟩ := t6_0_4 a₂ b₂ h₂ (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    obtain ⟨R, hR⟩ := t6_0_4 a₃ b₃ h₃ (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    -- The mesh bound is at most δ₁ and at most δ₂.
    have hP1 := tIII36b_mesh_mono P hP (min_le_left δ₁ δ₂)
    have hQ1 := tIII36b_mesh_mono Q hQ (min_le_left δ₁ δ₂)
    have hR1 := tIII36b_mesh_mono R hR (min_le_left δ₁ δ₂)
    have hP2 := tIII36b_mesh_mono P hP (min_le_right δ₁ δ₂)
    have hQ2 := tIII36b_mesh_mono Q hQ (min_le_right δ₁ δ₂)
    have hR2 := tIII36b_mesh_mono R hR (min_le_right δ₁ δ₂)
    -- The upper minus lower sum of g is below ε / 3 on this grid.
    have hgs := hgδ P Q R hP1 hQ1 hR1
    -- The upper minus lower sum of k is below ε / 3 on this grid.
    have hks := hkδ P Q R hP2 hQ2 hR2
    -- The sums of F are sandwiched between those of g and k.
    have hf := tIII36b_facts a₁ b₁ a₂ b₂ a₃ b₃ F g k hg hk hrel P Q R
    -- The lower sum of k is at most J', and the upper sum of g is at least J.
    have hk1 := (hIk.1 P Q R).1
    have hg2 := (hIg.1 P Q R).2
    refine ⟨P, Q, R, ?_⟩
    -- Combine: upper F ≤ upper k < lower k + ε/3 ≤ J' + ε/3, and lower F ≥ lower g > upper g - ε/3 ≥ J - ε/3.
    linarith [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  -- Both halves of the triple integral definition hold.
  unfold HasInt3
  exact ⟨part1, part2⟩
end P_tIII_3_6b
alias tIII_3_6b := P_tIII_3_6b.tIII_3_6b

/- III.3.6c: The iterated integral of a combination on a box -/
namespace P_tIII_3_6c
theorem tIII_3_6c (a₁ b₁ a₂ b₂ a₃ b₃ c : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (f g : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z + c * g x y z) ∧ integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z))) = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) + c * integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) := by
  -- The constant function c is continuous on the box.
  have hc : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun _ _ _ => c) := by
    intro x hx y hy z hz ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro u hu v hv w hw _ _ _
    simpa using hε
  -- c * g is continuous on the box.
  have hcg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => c * g x y z) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ (fun _ _ _ => c) g hc hg).2.1
  -- f + c * g is continuous on the box.
  have hsum : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => f x y z + c * g x y z) :=
    (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ f (fun x y z => c * g x y z) hf hcg).1
  -- For fixed x, y, the slice z ↦ q x y z is continuous on [a₃, b₃].
  have slice (q : ℝ → ℝ → ℝ → ℝ)
      (hq : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ q)
      (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁)
      (y : ℝ) (hy : y ∈ Set.Icc a₂ b₂) :
      ContOn (Set.Icc a₃ b₃) (q x y) := by
    intro z hz ε hε
    obtain ⟨δ, hδ, hb⟩ := hq x hx y hy z hz ε hε
    refine ⟨δ, hδ, ?_⟩
    intro w hw hdist
    exact hb x hx y hy w hw (by simp [hδ]) (by simp [hδ]) hdist
  -- Linearity of the integral for continuous integrands on [p, q].
  have lin : ∀ (p q : ℝ) (F G : ℝ → ℝ), p ≤ q → ContOn (Set.Icc p q) F →
      ContOn (Set.Icc p q) G →
      integral p q (fun t => F t + c * G t) = integral p q F + c * integral p q G := by
    intro p q F G hpq hF hG
    have hFi : Integrable p q F := t6_1_9 p q hpq F hF
    have hGi : Integrable p q G := t6_1_9 p q hpq G hG
    have hs := t6_4_1b p q c hpq G hGi
    have hsum' := t6_4_1a p q hpq F (fun t => c * G t) hFi hs.1
    have key : integral p q (fun t => F t + c * G t)
        = integral p q F + integral p q (fun t => c * G t) := hsum'.2
    rw [key, hs.2]
  -- For each fixed x, y, the innermost integrals satisfy linearity.
  have hin : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂,
      integral a₃ b₃ (fun z => f x y z + c * g x y z)
        = integral a₃ b₃ (f x y) + c * integral a₃ b₃ (g x y) :=
    fun x hx y hy => lin a₃ b₃ (f x y) (g x y) h₃
      (slice f hf x hx y hy) (slice g hg x hx y hy)
  -- The rectangle integrals are continuous on [a₁, b₁] × [a₂, b₂].
  have hrectF := tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ f hf
  have hrectG := tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ g hg
  -- For fixed x, y ↦ ∫ f x y z dz is continuous on [a₂, b₂].
  have contYF : ∀ x ∈ Set.Icc a₁ b₁,
      ContOn (Set.Icc a₂ b₂) (fun y => integral a₃ b₃ (f x y)) := by
    intro x hx y hy ε hε
    obtain ⟨δ, hδ, hb⟩ := hrectF x hx y hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro v hv hdist
    exact hb x hx v hv (by simp [hδ]) hdist
  -- Same for g.
  have contYG : ∀ x ∈ Set.Icc a₁ b₁,
      ContOn (Set.Icc a₂ b₂) (fun y => integral a₃ b₃ (g x y)) := by
    intro x hx y hy ε hε
    obtain ⟨δ, hδ, hb⟩ := hrectG x hx y hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro v hv hdist
    exact hb x hx v hv (by simp [hδ]) hdist
  -- Middle integrals: for fixed x, integrate over y.
  have hmid : ∀ x ∈ Set.Icc a₁ b₁,
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z))
        = integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))
          + c * integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)) := by
    intro x hx
    -- Replace the inner integral pointwise using linearity.
    have e1 : integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z))
        = integral a₂ b₂ (fun y => integral a₃ b₃ (f x y) + c * integral a₃ b₃ (g x y)) :=
      (tIII_1_0a a₂ b₂
        (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z))
        (fun y => integral a₃ b₃ (f x y) + c * integral a₃ b₃ (g x y))
        (fun y hy => hin x hx y hy)).2
    -- Linearity of the middle integral.
    have e2 := lin a₂ b₂ (fun y => integral a₃ b₃ (f x y))
      (fun y => integral a₃ b₃ (g x y)) h₂ (contYF x hx) (contYG x hx)
    exact e1.trans e2
  -- The outer integrals are continuous in x.
  have contOuterF : ContOn (Set.Icc a₁ b₁)
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => integral a₃ b₃ (f x y)) hrectF
  have contOuterG : ContOn (Set.Icc a₁ b₁)
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => integral a₃ b₃ (g x y)) hrectG
  -- Replace the middle integral pointwise in x.
  have e3 : integral a₁ b₁ (fun x => integral a₂ b₂
        (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z)))
      = integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))
          + c * integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) :=
    (tIII_1_0a a₁ b₁
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => f x y z + c * g x y z)))
      (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y))
          + c * integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)))
      (fun x hx => hmid x hx)).2
  -- Linearity of the outer integral gives the value.
  have eOuter := lin a₁ b₁
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (f x y)))
    (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)))
    h₁ contOuterF contOuterG
  exact ⟨hsum, e3.trans eOuter⟩
end P_tIII_3_6c
alias tIII_3_6c := P_tIII_3_6c.tIII_3_6c

/- III.3.6d: A bump along a graph over the base -/
namespace P_tIII_3_6d
theorem tIII_3_6d (a₁ b₁ a₂ b₂ a₃ b₃ N : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hN : 0 < N) (φ : ℝ → ℝ → ℝ) (hφ : CtsRect a₁ b₁ a₂ b₂ φ) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => 2 / (1 + (N * (z - φ x y)) ^ 2)) ∧ integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun z => 2 / (1 + (N * (z - φ x y)) ^ 2)))) ≤ 2 * Real.pi / N * (b₂ - a₂) * (b₁ - a₁) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃
  let F : ℝ → ℝ → ℝ :=
    fun x y => integral a₃ b₃ (fun z => 2 / (1 + (N * (z - φ x y)) ^ 2))
  let C : ℝ := 2 * Real.pi / N

  -- The given continuity condition makes the graph function continuous on its rectangle.
  have hφc : ContinuousOn (fun q : ℝ × ℝ => φ q.1 q.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    (tIII_0_0a a₁ b₁ a₂ b₂ φ).mp hφ

  -- The graph function remains continuous when viewed on the three-dimensional box.
  have hφlift : ContinuousOn (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1) S := by
    apply hφc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    intro p hp
    exact ⟨hp.1, hp.2.1⟩

  -- The difference between the height and the graph is continuous on the box.
  have harg : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => p.2.2 - φ p.1 p.2.1) S := by
    exact (continuous_snd.comp continuous_snd).continuousOn.sub hφlift

  -- The denominator is continuous on the box.
  have hden : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => 1 + (N * (p.2.2 - φ p.1 p.2.1)) ^ 2) S := by
    have hmul : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => N * (p.2.2 - φ p.1 p.2.1)) S :=
      continuousOn_const.mul harg
    exact continuousOn_const.add (hmul.pow 2)

  -- The denominator is nonzero everywhere.
  have hden_ne : ∀ p ∈ S,
      1 + (N * (p.2.2 - φ p.1 p.2.1)) ^ 2 ≠ 0 := by
    intro p hp
    have hpow : 0 ≤ (N * (p.2.2 - φ p.1 p.2.1)) ^ 2 := sq_nonneg _
    linarith

  -- The bump function is continuous on the box.
  have hpsi : ContinuousOn
      (fun p : ℝ × ℝ × ℝ =>
        2 / (1 + (N * (p.2.2 - φ p.1 p.2.1)) ^ 2)) S := by
    exact continuousOn_const.div hden hden_ne

  -- This continuity is exactly the required continuity on the box.
  have hbox : CtsBox a₁ b₁ a₂ b₂ a₃ b₃
      (fun x y z => 2 / (1 + (N * (z - φ x y)) ^ 2)) := by
    apply (tIII_0_0b a₁ b₁ a₂ b₂ a₃ b₃
      (fun x y z => 2 / (1 + (N * (z - φ x y)) ^ 2))).mpr
    simpa [S] using hpsi

  -- Integrating the bump in the last coordinate gives a continuous rectangle function.
  have hFrect : CtsRect a₁ b₁ a₂ b₂ F := by
    simpa [F] using
      (tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃
        (fun x y z => 2 / (1 + (N * (z - φ x y)) ^ 2)) hbox)

  -- Each last-coordinate integral has the stated uniform upper bound.
  have hinner (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁)
      (y : ℝ) (hy : y ∈ Set.Icc a₂ b₂) : F x y ≤ C := by
    have h := (tIII_1_11e a₃ b₃ (φ x y) N h₃ hN).2
    simpa [F, C] using h

  -- The sections of the rectangle function are continuous in the second coordinate.
  have hsections :
      ∀ x ∈ Set.Icc a₁ b₁, ContOn (Set.Icc a₂ b₂) (F x) :=
    (tIII_0_3 a₁ b₁ a₂ b₂ F F 0 hFrect hFrect).1

  -- Integrating each section in the second coordinate preserves the uniform bound.
  have hmid (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁) :
      integral a₂ b₂ (fun y => F x y) ≤ C * (b₂ - a₂) := by
    have hsec : ContOn (Set.Icc a₂ b₂) (F x) := hsections x hx
    have hI : Integrable a₂ b₂ (fun y => F x y) :=
      t6_1_9 a₂ b₂ h₂ (F x) hsec
    have hconst := tII_2_0 a₂ b₂ C h₂
    have hle := t6_4_6 a₂ b₂ h₂ (fun _ => C) (fun y => F x y)
      hconst.1 hI (by
        intro y hy
        exact hinner x hx y hy)
    calc
      integral a₂ b₂ (fun y => F x y) ≤ integral a₂ b₂ (fun _ => C) := hle
      _ = C * (b₂ - a₂) := hconst.2

  -- The iterated integral in the first coordinate is continuous.
  have hGcont : ContOn (Set.Icc a₁ b₁)
      (fun x => integral a₂ b₂ (F x)) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ F hFrect

  -- The outer integral is bounded by the integral of a constant.
  have houter :
      integral a₁ b₁ (fun x => integral a₂ b₂ (F x)) ≤
        (C * (b₂ - a₂)) * (b₁ - a₁) := by
    have hG : Integrable a₁ b₁ (fun x => integral a₂ b₂ (F x)) :=
      t6_1_9 a₁ b₁ h₁ (fun x => integral a₂ b₂ (F x)) hGcont
    have hconst := tII_2_0 a₁ b₁ (C * (b₂ - a₂)) h₁
    have hle := t6_4_6 a₁ b₁ h₁
      (fun _ => C * (b₂ - a₂))
      (fun x => integral a₂ b₂ (F x))
      hconst.1 hG (by
        intro x hx
        exact hmid x hx)
    calc
      integral a₁ b₁ (fun x => integral a₂ b₂ (F x)) ≤
          integral a₁ b₁ (fun _ => C * (b₂ - a₂)) := hle
      _ = (C * (b₂ - a₂)) * (b₁ - a₁) := hconst.2

  constructor
  · exact hbox
  · simpa [F, C] using houter
end P_tIII_3_6d
alias tIII_3_6d := P_tIII_3_6d.tIII_3_6d

/- III.3.6e: A bump along a graph in the base -/
namespace P_tIII_3_6e
-- The bump is continuous on the rectangle [a₁, b₁] × [a₂, b₂].

theorem tIII_3_6e (a₁ b₁ a₂ b₂ a₃ b₃ N : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hN : 0 < N) (α : ℝ → ℝ) (hα : ContOn (Set.Icc a₁ b₁) α) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y _ => 2 / (1 + (N * (y - α x)) ^ 2)) ∧ integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun _ => 2 / (1 + (N * (y - α x)) ^ 2)))) ≤ 2 * Real.pi / N * (b₃ - a₃) * (b₁ - a₁) := by
  have hRect : CtsRect a₁ b₁ a₂ b₂ (fun x y => 2 / (1 + (N * (y - α x)) ^ 2)) :=
    (tIII_1_11g a₁ b₁ a₂ b₂ N h₁ h₂ hN α hα).1

  -- The bump is continuous on the box; the third variable is ignored.
  have hBox : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y _ => 2 / (1 + (N * (y - α x)) ^ 2)) := by
    intro x hx y hy z hz ε hε
    obtain ⟨δ, hδ, hr⟩ := hRect x hx y hy ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u hu v hv w hw hux hvy hwz
    exact hr u hu v hv hux hvy

  -- The second-coordinate integral is continuous in x.
  have hHCont : ContOn (Set.Icc a₁ b₁)
      (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) :=
    tIII_1_6a a₁ b₁ a₂ b₂ h₂ (fun x y => 2 / (1 + (N * (y - α x)) ^ 2)) hRect

  -- Hence it is integrable in x.
  have hHInt : Integrable a₁ b₁
      (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) :=
    t6_1_9 a₁ b₁ h₁ (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) hHCont

  -- Each inner integral in y is at most 2π/N.
  have hPointBound : ∀ x : ℝ,
      integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2)) ≤ 2 * Real.pi / N :=
    fun x => (tIII_1_11e a₂ b₂ (α x) N h₂ hN).2

  -- The constant 2π/N is integrable on [a₁, b₁].
  have hConstInt : Integrable a₁ b₁ (fun _ => 2 * Real.pi / N) :=
    (tII_2_0 a₁ b₁ (2 * Real.pi / N) h₁).1

  -- Comparing with the constant gives the bound 2π/N · (b₁ - a₁) on the x-integral.
  have hCompare : integral a₁ b₁
      (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2)))
      ≤ 2 * Real.pi / N * (b₁ - a₁) := by
    have h1 := t6_4_6 a₁ b₁ h₁ (fun _ => 2 * Real.pi / N)
      (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2)))
      hConstInt hHInt (fun x _ => hPointBound x)
    exact le_of_le_of_eq h1 (tII_2_0 a₁ b₁ (2 * Real.pi / N) h₁).2

  -- The innermost integral over z is the constant times (b₃ - a₃).
  have hInner : ∀ x y : ℝ,
      integral a₃ b₃ (fun _ => 2 / (1 + (N * (y - α x)) ^ 2))
        = (b₃ - a₃) * (2 / (1 + (N * (y - α x)) ^ 2)) := by
    intro x y
    rw [(tII_2_0 a₃ b₃ (2 / (1 + (N * (y - α x)) ^ 2)) h₃).2]
    ring

  -- Taking the factor (b₃ - a₃) out of the y-integral.
  have hMid : ∀ x : ℝ,
      integral a₂ b₂ (fun y => integral a₃ b₃ (fun _ => 2 / (1 + (N * (y - α x)) ^ 2)))
        = (b₃ - a₃) * integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2)) := by
    intro x
    have hfun : (fun y => integral a₃ b₃ (fun _ => 2 / (1 + (N * (y - α x)) ^ 2)))
        = (fun y => (b₃ - a₃) * (2 / (1 + (N * (y - α x)) ^ 2))) :=
      funext fun y => hInner x y
    rw [hfun]
    exact (t6_4_1b a₂ b₂ (b₃ - a₃) h₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))
      (tIII_1_11e a₂ b₂ (α x) N h₂ hN).1).2

  -- The same factor comes out of the x-integral.
  have hFunEq : (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (fun _ => 2 / (1 + (N * (y - α x)) ^ 2))))
      = (fun x => (b₃ - a₃) * integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) :=
    funext hMid

  have hOuter : integral a₁ b₁ (fun x => (b₃ - a₃) * integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2)))
      = (b₃ - a₃) * integral a₁ b₁
          (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) :=
    (t6_4_1b a₁ b₁ (b₃ - a₃) h₁
      (fun x => integral a₂ b₂ (fun y => 2 / (1 + (N * (y - α x)) ^ 2))) hHInt).2

  refine ⟨hBox, ?_⟩
  rw [hFunEq, hOuter]

  -- Final estimate, using that b₃ - a₃ is nonnegative.
  have hc : 0 ≤ b₃ - a₃ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hCompare hc
  have e : 2 * Real.pi / N * (b₃ - a₃) * (b₁ - a₁)
      = (b₃ - a₃) * (2 * Real.pi / N * (b₁ - a₁)) := by ring
  rw [e]
  exact hmul
end P_tIII_3_6e
alias tIII_3_6e := P_tIII_3_6e.tIII_3_6e

/- III.3.6f: The continuous cut-off of a solid -/
namespace P_tIII_3_6f
-- Helper: the pointwise minimum of two functions continuous on a set is continuous on that set.
lemma tIII_aux_min (s : Set (ℝ × ℝ × ℝ)) (f g : ℝ × ℝ × ℝ → ℝ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => min (f p) (g p)) s := by
  have hf' := continuousOn_iff_continuous_restrict.mp hf
  have hg' := continuousOn_iff_continuous_restrict.mp hg
  exact continuousOn_iff_continuous_restrict.mpr (hf'.min hg')

-- Helper: the pointwise maximum of two functions continuous on a set is continuous on that set.
lemma tIII_aux_max (s : Set (ℝ × ℝ × ℝ)) (f g : ℝ × ℝ × ℝ → ℝ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => max (f p) (g p)) s := by
  have hf' := continuousOn_iff_continuous_restrict.mp hf
  have hg' := continuousOn_iff_continuous_restrict.mp hg
  exact continuousOn_iff_continuous_restrict.mpr (hf'.max hg')

theorem tIII_3_6f (a₁ b₁ a₂ b₂ a₃ b₃ N : ℝ) (α β : ℝ → ℝ) (hα : ContOn (Set.Icc a₁ b₁) α) (hβ : ContOn (Set.Icc a₁ b₁) β) (φ ψ : ℝ → ℝ → ℝ) (hφ : CtsRect a₁ b₁ a₂ b₂ φ) (hψ : CtsRect a₁ b₁ a₂ b₂ ψ) : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => max 0 (min 1 (N * min (y - α x) (β x - y))) * max 0 (min 1 (N * min (z - φ x y) (ψ x y - z)))) := by
  -- Reduce the box statement to continuity on the product set.
  refine (tIII_0_0b _ _ _ _ _ _ _).mpr ?_
  -- The three coordinate projections are continuous on the box.
  have hX : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    continuous_fst.continuousOn
  have hY : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hZ : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
    (continuous_snd.comp continuous_snd).continuousOn
  -- α and β are continuous on [a₁, b₁].
  have hαc : ContinuousOn α (Set.Icc a₁ b₁) :=
    (tIII_0_0d (Set.Icc a₁ b₁) α).mp hα
  have hβc : ContinuousOn β (Set.Icc a₁ b₁) :=
    (tIII_0_0d (Set.Icc a₁ b₁) β).mp hβ
  -- Composing α with the first projection keeps it continuous on the box.
  have hαp : ContinuousOn (fun p : ℝ × ℝ × ℝ => α p.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    exact hαc.comp hX (by
      intro p hp
      exact hp.1)
  -- Composing β with the first projection keeps it continuous on the box.
  have hβp : ContinuousOn (fun p : ℝ × ℝ × ℝ => β p.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    exact hβc.comp hX (by
      intro p hp
      exact hp.1)
  -- The projection to the first two coordinates is continuous.
  have hq : Continuous (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  -- φ and ψ are continuous on the base rectangle.
  have hφc : ContinuousOn (fun q : ℝ × ℝ => φ q.1 q.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    (tIII_0_0a a₁ b₁ a₂ b₂ φ).mp hφ
  have hψc : ContinuousOn (fun q : ℝ × ℝ => ψ q.1 q.2)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    (tIII_0_0a a₁ b₁ a₂ b₂ ψ).mp hψ
  -- Composing φ with the projection keeps it continuous on the box.
  have hφp : ContinuousOn (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    exact hφc.comp hq.continuousOn (by
      intro p hp
      exact ⟨hp.1, hp.2.1⟩)
  -- Composing ψ with the projection keeps it continuous on the box.
  have hψp : ContinuousOn (fun p : ℝ × ℝ × ℝ => ψ p.1 p.2.1)
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    exact hψc.comp hq.continuousOn (by
      intro p hp
      exact ⟨hp.1, hp.2.1⟩)
  -- The first cutoff factor is continuous on the box.
  have hfirst : ContinuousOn
      (fun p : ℝ × ℝ × ℝ =>
        max 0 (min 1 (N * min (p.2.1 - α p.1) (β p.1 - p.2.1))))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    -- The two differences y - α x and β x - y are continuous.
    have hleft : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1 - α p.1)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.sub hY hαp
    have hright : ContinuousOn (fun p : ℝ × ℝ × ℝ => β p.1 - p.2.1)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.sub hβp hY
    -- Their minimum is continuous.
    have hinner : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => min (p.2.1 - α p.1) (β p.1 - p.2.1))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      tIII_aux_min _ _ _ hleft hright
    -- Scaling by the constant N keeps continuity.
    have hscaled : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => N * min (p.2.1 - α p.1) (β p.1 - p.2.1))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.mul continuousOn_const hinner
    -- Truncating from above by 1 keeps continuity.
    have htruncated : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => min 1 (N * min (p.2.1 - α p.1) (β p.1 - p.2.1)))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      tIII_aux_min _ _ _ continuousOn_const hscaled
    -- Truncating from below by 0 keeps continuity.
    exact tIII_aux_max _ _ _ continuousOn_const htruncated
  -- The second cutoff factor is continuous on the box.
  have hsecond : ContinuousOn
      (fun p : ℝ × ℝ × ℝ =>
        max 0 (min 1 (N * min (p.2.2 - φ p.1 p.2.1) (ψ p.1 p.2.1 - p.2.2))))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) := by
    -- The two differences z - φ x y and ψ x y - z are continuous.
    have hleft : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2 - φ p.1 p.2.1)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.sub hZ hφp
    have hright : ContinuousOn (fun p : ℝ × ℝ × ℝ => ψ p.1 p.2.1 - p.2.2)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.sub hψp hZ
    -- Their minimum is continuous.
    have hinner : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => min (p.2.2 - φ p.1 p.2.1) (ψ p.1 p.2.1 - p.2.2))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      tIII_aux_min _ _ _ hleft hright
    -- Scaling by the constant N keeps continuity.
    have hscaled : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => N * min (p.2.2 - φ p.1 p.2.1) (ψ p.1 p.2.1 - p.2.2))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      ContinuousOn.mul continuousOn_const hinner
    -- Truncating from above by 1 keeps continuity.
    have htruncated : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => min 1 (N * min (p.2.2 - φ p.1 p.2.1) (ψ p.1 p.2.1 - p.2.2)))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ×ˢ Set.Icc a₃ b₃) :=
      tIII_aux_min _ _ _ continuousOn_const hscaled
    -- Truncating from below by 0 keeps continuity.
    exact tIII_aux_max _ _ _ continuousOn_const htruncated
  -- The product of the two continuous cutoff factors is continuous on the box.
  exact ContinuousOn.mul hfirst hsecond
end P_tIII_3_6f
alias tIII_3_6f := P_tIII_3_6f.tIII_3_6f

/- III.3.6g: The error of the product of two cut-offs -/
namespace P_tIII_3_6g
lemma ind_nonneg (P : Prop) [Decidable P] : (0:ℝ) ≤ (if P then (1:ℝ) else 0) := by
  split_ifs <;> norm_num

lemma ind_le_one (P : Prop) [Decidable P] : (if P then (1:ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma cut_nonneg (X : ℝ) : 0 ≤ max 0 (min 1 X) :=
  le_max_left _ _

lemma cut_le_one (X : ℝ) : max 0 (min 1 X) ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

-- Product estimate: if a - u and b - v are each controlled, so is a*b - u*v.
lemma aux_mul (a b u v w1 w2 : ℝ) (h1a : 0 ≤ a - u) (h1b : a - u ≤ w1)
    (h2a : 0 ≤ b - v) (h2b : b - v ≤ w2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ a * b - u * v ∧ a * b - u * v ≤ w1 + w2 := by
  -- Rewrite the product error as (a - u) * b + u * (b - v).
  have hid : a * b - u * v = (a - u) * b + u * (b - v) := by ring
  -- Both summands are nonnegative, so the error is nonnegative.
  have hlow : 0 ≤ (a - u) * b + u * (b - v) :=
    add_nonneg (mul_nonneg h1a hb0) (mul_nonneg hu0 h2a)
  -- Since 0 ≤ b ≤ 1, the first summand is at most a - u.
  have e1 : (a - u) * b ≤ a - u := by
    nlinarith [mul_nonneg h1a (sub_nonneg.2 hb1)]
  -- Since 0 ≤ u ≤ 1, the second summand is at most b - v.
  have e2 : u * (b - v) ≤ b - v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) h2a]
  constructor
  · rw [hid]
    exact hlow
  · rw [hid]
    linarith

theorem tIII_3_6g (p q y s t z N : ℝ) (hN : 0 < N) : 0 ≤ (open Classical in if p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t then (1 : ℝ) else 0) - max 0 (min 1 (N * min (y - p) (q - y))) * max 0 (min 1 (N * min (z - s) (t - z))) ∧ (open Classical in if p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t then (1 : ℝ) else 0) - max 0 (min 1 (N * min (y - p) (q - y))) * max 0 (min 1 (N * min (z - s) (t - z))) ≤ (2 / (1 + (N * (y - p)) ^ 2) + 2 / (1 + (N * (y - q)) ^ 2)) + (2 / (1 + (N * (z - s)) ^ 2) + 2 / (1 + (N * (z - t)) ^ 2)) := by
  -- The indicator of the conjunction is the product of the two indicators.
  have hI : (if p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t then (1 : ℝ) else 0) =
      (if p ≤ y ∧ y ≤ q then (1 : ℝ) else 0) * (if s ≤ z ∧ z ≤ t then (1 : ℝ) else 0) := by
    by_cases hA : p ≤ y ∧ y ≤ q <;> by_cases hB : s ≤ z ∧ z ≤ t
    · have hAB : p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t := ⟨hA.1, hA.2, hB.1, hB.2⟩
      rw [if_pos hAB, if_pos hA, if_pos hB] <;> norm_num
    · have hAB : ¬ (p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t) := fun h => hB ⟨h.2.2.1, h.2.2.2⟩
      rw [if_neg hAB, if_pos hA, if_neg hB] <;> norm_num
    · have hAB : ¬ (p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t) := fun h => hA ⟨h.1, h.2.1⟩
      rw [if_neg hAB, if_neg hA, if_pos hB] <;> norm_num
    · have hAB : ¬ (p ≤ y ∧ y ≤ q ∧ s ≤ z ∧ z ≤ t) := fun h => hA ⟨h.1, h.2.1⟩
      rw [if_neg hAB, if_neg hA, if_neg hB] <;> norm_num
  -- The one-dimensional cut-off estimates for each coordinate.
  have hcut1 := tIII_1_11d p q y N hN
  have hcut2 := tIII_1_11d s t z N hN
  rw [hI]
  exact aux_mul _ _ _ _ _ _ hcut1.1 hcut1.2 hcut2.1 hcut2.2
    (ind_nonneg _) (ind_le_one _) (cut_nonneg _) (cut_le_one _)
end P_tIII_3_6g
alias tIII_3_6g := P_tIII_3_6g.tIII_3_6g

/- III.3.6h: The integral over a vertical line of a solid -/
namespace P_tIII_3_6h
theorem tIII_3_6h (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₃ : a₃ ≤ b₃) (φ ψ : ℝ → ℝ → ℝ) (hφ : CtsRect a₁ b₁ a₂ b₂ φ) (hψ : CtsRect a₁ b₁ a₂ b₂ ψ) (h : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, a₃ ≤ φ x y ∧ φ x y ≤ ψ x y ∧ ψ x y ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : CtsRect a₁ b₁ a₂ b₂ (fun x y => integral (φ x y) (ψ x y) (f x y)) := by
  have hbd := tIII_2_2d a₁ b₁ a₂ b₂ a₃ b₃ f hf
  -- The integrals from a₃ to the two graphs are continuous.
  have i1 := tIII_3_5d a₁ b₁ a₂ b₂ a₃ b₃ h₃ f hf hbd ψ hψ (fun x hx y hy =>
    ⟨(h x hx y hy).1.trans (h x hx y hy).2.1, (h x hx y hy).2.2⟩)
  have i2 := tIII_3_5d a₁ b₁ a₂ b₂ a₃ b₃ h₃ f hf hbd φ hφ (fun x hx y hy =>
    ⟨(h x hx y hy).1, (h x hx y hy).2.1.trans (h x hx y hy).2.2⟩)
  -- Their difference is the integral between the graphs.
  refine (tIII_0_0a _ _ _ _ _).mpr
    ((((tIII_0_0a _ _ _ _ _).mp i1).sub ((tIII_0_0a _ _ _ _ _).mp i2)).congr ?_)
  intro p hp
  have hint : Integrable a₃ b₃ (f p.1 p.2) := t6_1_9 a₃ b₃ h₃ _ (fun z hz ε hε => by
    obtain ⟨δ, hδ, h'⟩ := hf p.1 hp.1 p.2 hp.2 z hz ε hε
    exact ⟨δ, hδ, fun w hw hwz => h' p.1 hp.1 p.2 hp.2 w hw (by simpa using hδ)
      (by simpa using hδ) hwz⟩)
  exact (t6_4_5d a₃ b₃ _ hint _ _ (h p.1 hp.1 p.2 hp.2).1 (h p.1 hp.1 p.2 hp.2).2.1
    (h p.1 hp.1 p.2 hp.2).2.2).2.symm
end P_tIII_3_6h
alias tIII_3_6h := P_tIII_3_6h.tIII_3_6h

/- III.3.6i: The iterated integral of a cut-off function over a solid -/
namespace P_tIII_3_6i
theorem tIII_3_6i (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (α β : ℝ → ℝ) (hα : ContOn (Set.Icc a₁ b₁) α) (hβ : ContOn (Set.Icc a₁ b₁) β) (hαβ : ∀ x ∈ Set.Icc a₁ b₁, a₂ ≤ α x ∧ α x ≤ β x ∧ β x ≤ b₂) (φ ψ : ℝ → ℝ → ℝ) (hφ : CtsRect a₁ b₁ a₂ b₂ φ) (hψ : CtsRect a₁ b₁ a₂ b₂ ψ) (h : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, a₃ ≤ φ x y ∧ φ x y ≤ ψ x y ∧ ψ x y ≤ b₃) (f g : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) (hg : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ g) : ((∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, g x y z ≤ open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) → integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y))) ≤ integral a₁ b₁ (fun x => integral (α x) (β x) (fun y => integral (φ x y) (ψ x y) (f x y)))) ∧ ((∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃, (open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) ≤ g x y z) → integral a₁ b₁ (fun x => integral (α x) (β x) (fun y => integral (φ x y) (ψ x y) (f x y))) ≤ integral a₁ b₁ (fun x => integral a₂ b₂ (fun y => integral a₃ b₃ (g x y)))) := by
  -- G is the integral over the vertical line, H is G cut off outside the plane region.
  have hG := tIII_3_6h a₁ b₁ a₂ b₂ a₃ b₃ h₃ φ ψ hφ hψ h f hf
  obtain ⟨j1, j2⟩ := tIII_1_11 a₁ b₁ a₂ b₂ h₁ h₂ α β hα hβ hαβ _ hG
  have k := tIII_1_6 a₁ b₁ a₂ b₂ h₁ h₂ _ (tIII_2_4 a₁ b₁ a₂ b₂ a₃ b₃ h₃ g hg)
  -- Sections of continuous functions along z.
  have sec : ∀ F : ℝ → ℝ → ℝ → ℝ, CtsBox a₁ b₁ a₂ b₂ a₃ b₃ F → ∀ x ∈ Set.Icc a₁ b₁,
      ∀ y ∈ Set.Icc a₂ b₂, ContOn (Set.Icc a₃ b₃) (F x y) := by
    intro F hF x hx y hy
    have q1 := (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ F F hF hF).2.2.1 x hx
    exact (tIII_0_3 a₂ b₂ a₃ b₃ _ _ 0 q1 q1).1 y hy
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → ℝ → ℝ, c = fun x y z => open Classical in
      if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0 := ⟨_, rfl⟩
  -- The integral of the cut-off function over z is H.
  have vc : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, Integrable a₃ b₃ (c x y) ∧
      integral a₃ b₃ (c x y) =
        onRegion α β (fun x y => integral (φ x y) (ψ x y) (f x y)) x y := by
    intro x hx y hy
    obtain ⟨b1, b2, b3⟩ := h x hx y hy
    unfold onRegion
    by_cases hr : α x ≤ y ∧ y ≤ β x
    · have q := tIII_1_11a a₃ b₃ (φ x y) (ψ x y) b1 b2 b3 (f x y) (sec f hf x hx y hy)
      have e := tIII_1_0a a₃ b₃ (c x y) _ (fun z _ => by
        have e' : c x y z = open Classical in if φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0 := by
          rw [hc]
          simp only [hr.1, hr.2, true_and]
        exact e')
      rw [if_pos hr]
      exact ⟨e.1.mpr q.1, e.2.trans q.2⟩
    · have q := tII_2_0 a₃ b₃ 0 h₃
      have e := tIII_1_0a a₃ b₃ (c x y) (fun _ => 0) (fun z _ => by
        rw [hc]
        exact if_neg (fun h' => hr ⟨h'.1, h'.2.1⟩))
      rw [if_neg hr]
      exact ⟨e.1.mpr q.1, by rw [e.2, q.2, zero_mul]⟩
  have ig : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, Integrable a₃ b₃ (g x y) :=
    fun x hx y hy => t6_1_9 a₃ b₃ h₃ _ (sec g hg x hx y hy)
  constructor
  -- g below the cut-off function.
  · intro hle
    rw [← k.2, ← j2]
    refine (tIII_1_15 a₁ b₁ a₂ b₂ 0 0 h₁ h₂ _ _ k.1 j1).2.1 fun x hx y hy => ?_
    rw [← (vc x hx y hy).2]
    refine t6_4_6 a₃ b₃ h₃ (c x y) (g x y) (vc x hx y hy).1 (ig x hx y hy) fun z hz => ?_
    rw [hc]
    exact hle x hx y hy z hz
  -- g above the cut-off function.
  · intro hle
    rw [← k.2, ← j2]
    refine (tIII_1_15 a₁ b₁ a₂ b₂ 0 0 h₁ h₂ _ _ j1 k.1).2.1 fun x hx y hy => ?_
    rw [← (vc x hx y hy).2]
    refine t6_4_6 a₃ b₃ h₃ (g x y) (c x y) (ig x hx y hy) (vc x hx y hy).1 fun z hz => ?_
    rw [hc]
    exact hle x hx y hy z hz
end P_tIII_3_6i
alias tIII_3_6i := P_tIII_3_6i.tIII_3_6i

/- III.3.6: Triple integrals over a solid between two graphs -/
namespace P_tIII_3_6
theorem tIII_3_6 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (α β : ℝ → ℝ) (hα : ContOn (Set.Icc a₁ b₁) α) (hβ : ContOn (Set.Icc a₁ b₁) β) (hαβ : ∀ x ∈ Set.Icc a₁ b₁, a₂ ≤ α x ∧ α x ≤ β x ∧ β x ≤ b₂) (φ ψ : ℝ → ℝ → ℝ) (hφ : CtsRect a₁ b₁ a₂ b₂ φ) (hψ : CtsRect a₁ b₁ a₂ b₂ ψ) (h : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, a₃ ≤ φ x y ∧ φ x y ≤ ψ x y ∧ ψ x y ≤ b₃) (f : ℝ → ℝ → ℝ → ℝ) (hf : CtsBox a₁ b₁ a₂ b₂ a₃ b₃ f) : HasInt3 a₁ b₁ a₂ b₂ a₃ b₃ (fun x y z => open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) (integral a₁ b₁ (fun x => integral (α x) (β x) (fun y => integral (φ x y) (ψ x y) (f x y)))) := by
  obtain ⟨K, hK⟩ := tIII_2_2d a₁ b₁ a₂ b₂ a₃ b₃ f hf
  have hK0 : 0 ≤ K :=
    (abs_nonneg _).trans (hK a₁ ⟨le_rfl, h₁⟩ a₂ ⟨le_rfl, h₂⟩ a₃ ⟨le_rfl, h₃⟩)
  have l₁ : 0 ≤ b₁ - a₁ := sub_nonneg.mpr h₁
  have l₂ : 0 ≤ b₂ - a₂ := sub_nonneg.mpr h₂
  have l₃ : 0 ≤ b₃ - a₃ := sub_nonneg.mpr h₃
  refine tIII_3_6b a₁ b₁ a₂ b₂ a₃ b₃ _ h₁ h₂ h₃ _ fun ε hε => ?_
  -- Choose N so large that the error is less than ε.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * K * (2 * (2 * Real.pi * (b₃ - a₃) * (b₁ - a₁)) +
      2 * (2 * Real.pi * (b₂ - a₂) * (b₁ - a₁))) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M / ε + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by
    rw [hNdef]
    positivity
  have hsmall : M / N < ε := by
    rw [div_lt_iff₀ hN, hNdef]
    have e : ε * (M / ε + 1) = M + ε := by field_simp
    linarith
  -- The continuous cut-off and the bumps along the four graphs.
  have cu := tIII_3_6f a₁ b₁ a₂ b₂ a₃ b₃ N α β hα hβ φ ψ hφ hψ
  obtain ⟨w1, v1⟩ := tIII_3_6e a₁ b₁ a₂ b₂ a₃ b₃ N h₁ h₂ h₃ hN α hα
  obtain ⟨w2, v2⟩ := tIII_3_6e a₁ b₁ a₂ b₂ a₃ b₃ N h₁ h₂ h₃ hN β hβ
  obtain ⟨w3, v3⟩ := tIII_3_6d a₁ b₁ a₂ b₂ a₃ b₃ N h₁ h₂ h₃ hN φ hφ
  obtain ⟨w4, v4⟩ := tIII_3_6d a₁ b₁ a₂ b₂ a₃ b₃ N h₁ h₂ h₃ hN ψ hψ
  obtain ⟨w12, v12⟩ := tIII_3_6c a₁ b₁ a₂ b₂ a₃ b₃ 1 h₁ h₂ h₃ _ _ w1 w2
  obtain ⟨w34, v34⟩ := tIII_3_6c a₁ b₁ a₂ b₂ a₃ b₃ 1 h₁ h₂ h₃ _ _ w3 w4
  obtain ⟨ww, vw⟩ := tIII_3_6c a₁ b₁ a₂ b₂ a₃ b₃ 1 h₁ h₂ h₃ _ _ w12 w34
  have fu := (tIII_0_8 a₁ b₁ a₂ b₂ a₃ b₃ _ _ hf cu).2.1
  -- The function lies between f u - K w and f u + K w.
  obtain ⟨g1, g2⟩ := tIII_3_6c a₁ b₁ a₂ b₂ a₃ b₃ (-K) h₁ h₂ h₃ _ _ fu ww
  obtain ⟨k1, k2⟩ := tIII_3_6c a₁ b₁ a₂ b₂ a₃ b₃ K h₁ h₂ h₃ _ _ fu ww
  have between : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ∀ z ∈ Set.Icc a₃ b₃,
      f x y z * (max 0 (min 1 (N * min (y - α x) (β x - y))) *
        max 0 (min 1 (N * min (z - φ x y) (ψ x y - z)))) +
        -K * (2 / (1 + (N * (y - α x)) ^ 2) + 1 * (2 / (1 + (N * (y - β x)) ^ 2)) +
          1 * (2 / (1 + (N * (z - φ x y)) ^ 2) + 1 * (2 / (1 + (N * (z - ψ x y)) ^ 2)))) ≤
        (open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) ∧
      (open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) ≤
        f x y z * (max 0 (min 1 (N * min (y - α x) (β x - y))) *
          max 0 (min 1 (N * min (z - φ x y) (ψ x y - z)))) +
        K * (2 / (1 + (N * (y - α x)) ^ 2) + 1 * (2 / (1 + (N * (y - β x)) ^ 2)) +
          1 * (2 / (1 + (N * (z - φ x y)) ^ 2) + 1 * (2 / (1 + (N * (z - ψ x y)) ^ 2)))) := by
    intro x hx y hy z hz
    obtain ⟨r1, r2⟩ := tIII_3_6g (α x) (β x) y (φ x y) (ψ x y) z N hN
    obtain ⟨m1, m2⟩ := tIII_1_11m _ _ _ (f x y z) K r1 r2 (hK x hx y hy z hz)
    have e : (open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then f x y z else 0) =
        (open Classical in if α x ≤ y ∧ y ≤ β x ∧ φ x y ≤ z ∧ z ≤ ψ x y then (1 : ℝ) else 0) *
          f x y z := by
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]
    rw [e]
    constructor
    · linarith
    · linarith
  refine ⟨_, _, _, _, g1, k1, tIII_2_3 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ _ g1,
    tIII_2_3 a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ _ k1, between, ?_, ?_, ?_⟩
  · exact (tIII_3_6i a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ α β hα hβ hαβ φ ψ hφ hψ h f _ hf g1).1
      (fun x hx y hy z hz => (between x hx y hy z hz).1)
  · exact (tIII_3_6i a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ α β hα hβ hαβ φ ψ hφ hψ h f _ hf k1).2
      (fun x hx y hy z hz => (between x hx y hy z hz).2)
  -- The two integrals differ by 2 K times the integral of the bumps.
  · refine lt_of_le_of_lt ?_ hsmall
    beta_reduce
    rw [g2, k2, vw, v12, v34]
    have e : M / N = 2 * K * (2 * (2 * Real.pi / N * (b₃ - a₃) * (b₁ - a₁)) +
        2 * (2 * Real.pi / N * (b₂ - a₂) * (b₁ - a₁))) := by
      rw [hM]
      ring
    rw [e]
    have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add v1 v2) (add_le_add v3 v4)) hK0
    linarith
end P_tIII_3_6
alias tIII_3_6 := P_tIII_3_6.tIII_3_6

/- III.6.7: The flux does not depend on the parametrisation -/
namespace P_tIII_6_7
theorem tIII_6_7 (a b c d a' b' c' d' : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d') (V : Set (ℝ × ℝ)) (hV : Open2 V) (hR : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, (s, t) ∈ V) (p q ps pt qs qt : ℝ → ℝ → ℝ) (hp : C1On V p ps pt) (hq : C1On V q qs qt) (hinj : Set.InjOn (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) (Set.Ioo a b ×ˢ Set.Ioo c d)) (himg : (fun z : ℝ × ℝ => (p z.1 z.2, q z.1 z.2)) '' (Set.Icc a b ×ˢ Set.Icc c d) = Set.Icc a' b' ×ˢ Set.Icc c' d') (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, 0 ≤ ps s t * qt s t - pt s t * qs s t) (X Y Z Xu Xv Yu Yv Zu Zv : ℝ → ℝ → ℝ) (hc : ∀ g ∈ [X, Y, Z, Xu, Xv, Yu, Yv, Zu, Zv], CtsRect a' b' c' d' g) (A B C : ℝ → ℝ → ℝ → ℝ) (hA : ∀ x y z, Cts3 A x y z) (hB : ∀ x y z, Cts3 B x y z) (hC : ∀ x y z, Cts3 C x y z) : fluxInt a b c d A B C (fun s t => X (p s t) (q s t)) (fun s t => Y (p s t) (q s t)) (fun s t => Z (p s t) (q s t)) (fun s t => Xu (p s t) (q s t) * ps s t + Xv (p s t) (q s t) * qs s t) (fun s t => Xu (p s t) (q s t) * pt s t + Xv (p s t) (q s t) * qt s t) (fun s t => Yu (p s t) (q s t) * ps s t + Yv (p s t) (q s t) * qs s t) (fun s t => Yu (p s t) (q s t) * pt s t + Yv (p s t) (q s t) * qt s t) (fun s t => Zu (p s t) (q s t) * ps s t + Zv (p s t) (q s t) * qs s t) (fun s t => Zu (p s t) (q s t) * pt s t + Zv (p s t) (q s t) * qt s t) = fluxInt a' b' c' d' A B C X Y Z Xu Xv Yu Yv Zu Zv := by
  -- The three coordinate functions and the tangent vectors are continuous on the rectangle.
  have hc' : ∀ g ∈ [X, Y, Z, Xu, Xv, Yu, Yv, Zu, Zv], ContinuousOn (fun r : ℝ × ℝ => g r.1 r.2)
      (Set.Icc a' b' ×ˢ Set.Icc c' d') := fun g hg => (tIII_0_0a a' b' c' d' g).mp (hc g hg)
  have hX := hc' X (by simp)
  have hY := hc' Y (by simp)
  have hZ := hc' Z (by simp)
  have hXu := hc' Xu (by simp)
  have hXv := hc' Xv (by simp)
  have hYu := hc' Yu (by simp)
  have hYv := hc' Yv (by simp)
  have hZu := hc' Zu (by simp)
  have hZv := hc' Zv (by simp)
  -- A component of the field is continuous along the surface.
  have hcomp : ∀ F : ℝ → ℝ → ℝ → ℝ, (∀ x y z, Cts3 F x y z) →
      ContinuousOn (fun r : ℝ × ℝ => F (X r.1 r.2) (Y r.1 r.2) (Z r.1 r.2))
        (Set.Icc a' b' ×ˢ Set.Icc c' d') := by
    intro F hF
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :=
      continuous_iff_continuousAt.mpr fun p => (tIII_0_0c.2 F p.1 p.2.1 p.2.2).mp (hF _ _ _)
    exact h1.comp_continuousOn (f := fun r : ℝ × ℝ => (X r.1 r.2, Y r.1 r.2, Z r.1 r.2))
      (hX.prodMk (hY.prodMk hZ))
  -- Hence the integrand on the right is continuous.
  have hh : CtsRect a' b' c' d' (fun u v => det3 (A (X u v) (Y u v) (Z u v))
      (B (X u v) (Y u v) (Z u v)) (C (X u v) (Y u v) (Z u v))
      (Xu u v) (Yu u v) (Zu u v) (Xv u v) (Yv u v) (Zv u v)) := by
    refine (tIII_0_0a a' b' c' d' _).mpr ?_
    exact (((hcomp A hA).mul ((hYu.mul hZv).sub (hZu.mul hYv))).add
      ((hcomp B hB).mul ((hZu.mul hXv).sub (hXu.mul hZv)))).add
      ((hcomp C hC).mul ((hXu.mul hYv).sub (hYu.mul hXv)))
  -- Substitute the new parameters in the double integral.
  have e := tIII_6_5b a b c d a' b' c' d' hab hcd hab' hcd' V hV hR p q ps pt qs qt hp hq
    hinj himg _ hh
  unfold fluxInt
  rw [e]
  -- The two integrands agree because the Jacobian determinant is not negative.
  refine (tIII_1_0 a b c d _ _ fun s hs t ht => ?_).2
  have h1 := (tIII_6_4 (Xu (p s t) (q s t)) (Xv (p s t) (q s t)) (Yu (p s t) (q s t))
    (Yv (p s t) (q s t)) (Zu (p s t) (q s t)) (Zv (p s t) (q s t)) (ps s t) (pt s t) (qs s t)
    (qt s t) (A (X (p s t) (q s t)) (Y (p s t) (q s t)) (Z (p s t) (q s t)))
    (B (X (p s t) (q s t)) (Y (p s t) (q s t)) (Z (p s t) (q s t)))
    (C (X (p s t) (q s t)) (Y (p s t) (q s t)) (Z (p s t) (q s t)))).1
  beta_reduce
  rw [abs_of_nonneg (hpos s hs t ht)]
  exact h1
end P_tIII_6_7
alias tIII_6_7 := P_tIII_6_7.tIII_6_7

