import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Sequences
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.II.Series
import AnalysisProofs.II.FunctionSeries

/-! # Improper integrals -/

open Course
set_option linter.all false

/- II.3.1: The value of an improper integral is unique -/
namespace P_tII_3_1
theorem tII_3_1 (a : ℝ) (f : ℝ → ℝ) (l m : ℝ) (hl : ImpInt a f l) (hm : ImpInt a f m) : l = m := by
  by_contra hne
  -- The difference l - m is nonzero, since l and m are distinct.
  have hne' : l - m ≠ 0 := sub_ne_zero.mpr hne
  -- So the distance |l - m| is strictly positive.
  have habs : 0 < |l - m| := abs_pos.mpr hne'
  -- Introduce the tolerance ε = |l - m| / 3, which is positive.
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = |l - m| / 3 := ⟨_, rfl⟩
  have heps : 0 < ε := by
    rw [hε]
    exact div_pos habs (by norm_num)
  -- By convergence to l, there is a cutoff B₁ beyond which the integral is within ε of l.
  obtain ⟨B₁, haB₁, hB₁⟩ := hl.2 ε heps
  -- By convergence to m, there is a cutoff B₂ beyond which the integral is within ε of m.
  obtain ⟨B₂, haB₂, hB₂⟩ := hm.2 ε heps
  -- Take a common endpoint b = max B₁ B₂, which lies beyond both cutoffs.
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max B₁ B₂ := ⟨_, rfl⟩
  have hB₁b : B₁ ≤ b := by
    rw [hb]
    exact le_max_left _ _
  have hB₂b : B₂ ≤ b := by
    rw [hb]
    exact le_max_right _ _
  -- At this endpoint, the integral is within ε of l.
  have h₁ := hB₁ b hB₁b
  -- At this endpoint, the same integral is within ε of m.
  have h₂ := hB₂ b hB₂b
  -- Rewrite the first distance in the symmetric order.
  have h₁' : |l - integral a b f| < ε := by
    rw [abs_sub_comm]
    exact h₁
  have h₂' : |integral a b f - m| < ε := h₂
  -- The triangle inequality bounds |l - m| by the two errors.
  have htri : |l - m| ≤ |l - integral a b f| + |integral a b f - m| :=
    abs_sub_le l (integral a b f) m
  -- Hence |l - m| is below 2ε.
  have hsmall : |l - m| < 2 * ε := by
    linarith
  -- But 2ε = (2/3)|l - m| < |l - m|, a contradiction.
  have h3 : |l - m| < |l - m| := by
    have h2ε : 2 * ε = 2 * (|l - m| / 3) := by
      rw [hε]
    linarith
  exact lt_irrefl _ h3
end P_tII_3_1
alias tII_3_1 := P_tII_3_1.tII_3_1

/- II.3.2: Linear combinations of improper integrals -/
namespace P_tII_3_2
theorem tII_3_2 (a : ℝ) (f g : ℝ → ℝ) (l m c d : ℝ) (hl : ImpInt a f l) (hm : ImpInt a g m) : ImpInt a (fun x => c * f x + d * g x) (c * l + d * m) := by
  constructor
  · intro b hab
    -- The two functions are integrable on every finite interval.
    have hf : Integrable a b f := hl.1 b hab
    have hg : Integrable a b g := hm.1 b hab
    -- Scaling preserves integrability.
    have hcf := t6_4_1b a b c hab f hf
    have hdg := t6_4_1b a b d hab g hg
    -- Adding the scaled functions preserves integrability.
    have hadd := t6_4_1a a b hab (fun x => c * f x) (fun x => d * g x) hcf.1 hdg.1
    exact hadd.1
  · intro ε hε
    -- Tolerance for f, chosen so that |c| * εf < ε / 2.
    obtain ⟨εf, hεf_def⟩ : ∃ t : ℝ, t = ε / (2 * (|c| + 1)) := ⟨_, rfl⟩
    -- Tolerance for g, chosen so that |d| * εg < ε / 2.
    obtain ⟨εg, hεg_def⟩ : ∃ t : ℝ, t = ε / (2 * (|d| + 1)) := ⟨_, rfl⟩
    have hden_c : (2 * (|c| + 1)) ≠ 0 := by positivity
    have hden_d : (2 * (|d| + 1)) ≠ 0 := by positivity
    -- Both tolerances are positive.
    have hεf : 0 < εf := by
      rw [hεf_def]
      exact div_pos hε (by positivity)
    have hεg : 0 < εg := by
      rw [hεg_def]
      exact div_pos hε (by positivity)
    -- Each tolerance multiplied back by its denominator gives ε.
    have h1c : εf * (2 * (|c| + 1)) = ε := by
      rw [hεf_def]
      field_simp
    have h1d : εg * (2 * (|d| + 1)) = ε := by
      rw [hεg_def]
      field_simp
    -- Hence |c| * εf < ε / 2, since this reduces to 0 < εf.
    have hcTol : |c| * εf < ε / 2 := by
      nlinarith [h1c, hεf, abs_nonneg c]
    -- Hence |d| * εg < ε / 2, since this reduces to 0 < εg.
    have hdTol : |d| * εg < ε / 2 := by
      nlinarith [h1d, hεg, abs_nonneg d]
    -- The improper integrals provide tail bounds for each function.
    obtain ⟨Bf, hBfa, hBf⟩ := hl.2 εf hεf
    obtain ⟨Bg, hBga, hBg⟩ := hm.2 εg hεg
    -- A common lower bound works for both tails.
    refine ⟨max Bf Bg, le_trans hBfa (le_max_left _ _), ?_⟩
    intro b hb
    have hbF : Bf ≤ b := le_trans (le_max_left _ _) hb
    have hbG : Bg ≤ b := le_trans (le_max_right _ _) hb
    -- Both functions are integrable on [a, b].
    have hf : Integrable a b f := hl.1 b (le_trans hBfa hbF)
    have hg : Integrable a b g := hm.1 b (le_trans hBga hbG)
    -- The finite-interval integral is linear for this combination.
    have hcf := t6_4_1b a b c (le_trans hBfa hbF) f hf
    have hdg := t6_4_1b a b d (le_trans hBga hbG) g hg
    have hadd := t6_4_1a a b (le_trans hBfa hbF)
      (fun x => c * f x) (fun x => d * g x) hcf.1 hdg.1
    -- Express the error as the same linear combination of the two errors.
    have hform :
        integral a b (fun x => c * f x + d * g x) - (c * l + d * m) =
          c * (integral a b f - l) + d * (integral a b g - m) := by
      linear_combination hadd.2 + hcf.2 + hdg.2
    -- The weighted error in f is bounded by |c| * εf < ε / 2.
    have hcErr : |c| * |integral a b f - l| < ε / 2 := by
      have he : |integral a b f - l| < εf := hBf b hbF
      have hmul : |c| * |integral a b f - l| ≤ |c| * εf :=
        mul_le_mul_of_nonneg_left (le_of_lt he) (abs_nonneg c)
      exact lt_of_le_of_lt hmul hcTol
    -- The weighted error in g is bounded by |d| * εg < ε / 2.
    have hdErr : |d| * |integral a b g - m| < ε / 2 := by
      have he : |integral a b g - m| < εg := hBg b hbG
      have hmul : |d| * |integral a b g - m| ≤ |d| * εg :=
        mul_le_mul_of_nonneg_left (le_of_lt he) (abs_nonneg d)
      exact lt_of_le_of_lt hmul hdTol
    -- The triangle inequality combines the two bounds.
    calc
      |integral a b (fun x => c * f x + d * g x) - (c * l + d * m)| =
          |c * (integral a b f - l) + d * (integral a b g - m)| := by
            rw [hform]
      _ ≤ |c * (integral a b f - l)| + |d * (integral a b g - m)| :=
        abs_add_le _ _
      _ = |c| * |integral a b f - l| + |d| * |integral a b g - m| := by
        rw [abs_mul, abs_mul]
      _ < ε / 2 + ε / 2 := add_lt_add hcErr hdErr
      _ = ε := by ring
end P_tII_3_2
alias tII_3_2 := P_tII_3_2.tII_3_2

/- II.3.3: Improper integrals of nonnegative functions -/
namespace P_tII_3_3
lemma tII_3_3_integral_self_zero (a : ℝ) (f : ℝ → ℝ) : integral a a f = 0 := by
  -- every lower sum over a partition of [a, a] is an empty sum, hence 0
  have hsum : ∀ P : Partition a a, lowerSum f P = 0 := by
    intro P
    unfold lowerSum
    apply Finset.sum_eq_zero
    intro x hx
    exfalso
    have hxne : x ≠ a := (Finset.mem_erase.mp hx).1
    have hxa : x ∈ P.points := (Finset.mem_erase.mp hx).2
    have hb := P.subset x hxa
    exact hxne (le_antisymm hb.2 hb.1)
  -- there is at least one partition of [a, a], namely {a}
  haveI hne : Nonempty (Partition a a) :=
    ⟨⟨{a}, by simp, by simp, fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact ⟨le_rfl, le_rfl⟩⟩⟩
  -- so the supremum of the constant value 0 is 0
  unfold integral lowerInt
  simp [hsum]

lemma tII_3_3_mono (a : ℝ) (f : ℝ → ℝ)
    (hI : ∀ b, a ≤ b → Integrable a b f)
    (h0 : ∀ x, a ≤ x → 0 ≤ f x)
    {b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    integral a b f ≤ integral a c f := by
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · -- case a = b: the left integral is 0, and the right one is nonnegative
    rw [← hab_eq, tII_3_3_integral_self_zero]
    have hac : a ≤ c := le_trans hab hbc
    have hIc : Integrable a c f := hI c hac
    have hzero := tII_2_0 a c 0 hac
    have hcomp : ∀ x ∈ Set.Icc a c, (fun _ : ℝ => (0:ℝ)) x ≤ f x :=
      fun x hx => h0 x hx.1
    have hle := t6_4_6 a c hac f (fun _ : ℝ => (0:ℝ)) hIc hzero.1 hcomp
    have h2 := hzero.2
    rw [zero_mul] at h2
    linarith
  · rcases eq_or_lt_of_le hbc with hbc_eq | hbc_lt
    · -- case b = c: the two sides are the same
      subst hbc_eq
      exact le_rfl
    · -- case a < b < c: split the integral at b and use nonnegativity on [b, c]
      have hsplit := t6_4_5 a c b hab_lt hbc_lt f
      have hIc : Integrable a c f := hI c (le_trans hab hbc)
      have hbcI : Integrable b c f := (hsplit.1.mp hIc).2
      have hsum := hsplit.2 hIc
      have hzero := tII_2_0 b c 0 hbc_lt.le
      have hcomp : ∀ x ∈ Set.Icc b c, (fun _ : ℝ => (0:ℝ)) x ≤ f x :=
        fun x hx => h0 x (le_trans hab hx.1)
      have hle := t6_4_6 b c hbc_lt.le f (fun _ : ℝ => (0:ℝ)) hbcI hzero.1 hcomp
      have h2 := hzero.2
      rw [zero_mul] at h2
      rw [hsum]
      linarith

theorem tII_3_3 (a : ℝ) (f : ℝ → ℝ) (hI : ∀ b, a ≤ b → Integrable a b f) (h0 : ∀ x, a ≤ x → 0 ≤ f x) : (∃ l, ImpInt a f l) ↔ ∃ K : ℝ, ∀ b, a ≤ b → integral a b f ≤ K := by
  constructor
  · -- a convergent improper integral is bounded above
    rintro ⟨l, hImp⟩
    unfold ImpInt at hImp
    obtain ⟨_, hconv⟩ := hImp
    obtain ⟨B, hAB, htail⟩ := hconv 1 (by norm_num)
    refine ⟨max (integral a B f) (l + 1), ?_⟩
    intro b hab
    rcases le_total b B with hle | hle
    · -- for b ≤ B use monotonicity up to B
      have hmono := tII_3_3_mono a f hI h0 hab hle
      exact le_trans hmono (le_max_left _ _)
    · -- for b ≥ B the integral is within 1 of l
      have habs := abs_lt.mp (htail b hle)
      have hupper : integral a b f ≤ l + 1 := by
        linarith [habs.2]
      exact le_trans hupper (le_max_right _ _)
  · -- a bounded monotone integral has a limit, namely its supremum
    rintro ⟨K, hK⟩
    -- the set of values of the integral
    obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {y | ∃ b, a ≤ b ∧ y = integral a b f} := ⟨_, rfl⟩
    have hmem : ∀ b, a ≤ b → integral a b f ∈ S := by
      intro b hb
      rw [hS, Set.mem_setOf_eq]
      exact ⟨b, hb, rfl⟩
    have hSne : S.Nonempty := ⟨integral a a f, hmem a le_rfl⟩
    have hSbd : BddAbove S := by
      refine ⟨K, ?_⟩
      rw [mem_upperBounds]
      intro y hy
      rw [hS] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact hK b hb
    -- the candidate limit is the supremum of S
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = sSup S := ⟨_, rfl⟩
    have hbound : ∀ b, a ≤ b → integral a b f ≤ l := by
      intro b hb
      rw [hl]
      exact le_csSup hSbd (hmem b hb)
    refine ⟨l, ?_⟩
    unfold ImpInt
    refine ⟨hI, ?_⟩
    intro ε hε
    -- some value of the integral lies above l - ε
    have hex : ∃ B, a ≤ B ∧ l - ε < integral a B f := by
      by_contra hn
      have hupper : ∀ y ∈ S, y ≤ l - ε := by
        intro y hy
        rw [hS] at hy
        obtain ⟨b, hab, rfl⟩ := hy
        by_contra hc
        push_neg at hc
        exact hn ⟨b, hab, hc⟩
      have hle : sSup S ≤ l - ε := csSup_le hSne hupper
      linarith
    rcases hex with ⟨B, hAB, hB⟩
    refine ⟨B, hAB, ?_⟩
    intro b hBb
    -- monotonicity traps every later value between l - ε and l
    have hmono := tII_3_3_mono a f hI h0 hAB hBb
    have hupper := hbound b (le_trans hAB hBb)
    have hlow : l - ε < integral a b f := lt_of_lt_of_le hB hmono
    have habs : |integral a b f - l| < ε := by
      apply abs_lt.mpr
      constructor <;> linarith
    exact habs
end P_tII_3_3
alias tII_3_3 := P_tII_3_3.tII_3_3

/- II.3.4: Comparison test for improper integrals -/
namespace P_tII_3_4
theorem tII_3_4 (a : ℝ) (f g : ℝ → ℝ) (hf : ∀ b, a ≤ b → Integrable a b f) (h : ∀ x, a ≤ x → 0 ≤ f x ∧ f x ≤ g x) (hg : ∃ l, ImpInt a g l) : ∃ l, ImpInt a f l := by
  -- Extract the limit l and the convergence data of the improper integral of g.
  obtain ⟨l, hl⟩ := hg
  -- The convergence statement supplies integrability of g on each bounded interval.
  have hgI : ∀ b, a ≤ b → Integrable a b g := hl.1
  -- The pointwise comparison makes g nonnegative on the integration domain.
  have hgpos : ∀ x, a ≤ x → 0 ≤ g x := by
    intro x hax
    exact le_trans (h x hax).1 (h x hax).2
  -- Convergence and nonnegativity give a uniform upper bound K for the integrals of g.
  obtain ⟨K, hK⟩ := (tII_3_3 a g hgI hgpos).mp ⟨l, hl⟩
  -- Bound the integrals of f on each bounded interval by the same constant K.
  have hboundf : ∃ K : ℝ, ∀ b, a ≤ b → integral a b f ≤ K := by
    refine ⟨K, ?_⟩
    intro b hab
    have hf_b : Integrable a b f := hf b hab
    have hg_b : Integrable a b g := hgI b hab
    -- On [a, b], f x ≤ g x, which is the pointwise comparison we need.
    have hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x := by
      intro x hx
      exact (h x hx.1).2
    -- Monotonicity of the integral: swap the roles so the hypothesis reads f ≤ g,
    -- giving integral f ≤ integral g.
    have hcmp : integral a b f ≤ integral a b g :=
      t6_4_6 a b hab g f hg_b hf_b hfg
    -- Combine with the uniform bound on the integrals of g.
    have hgBound : integral a b g ≤ K := hK b hab
    exact le_trans hcmp hgBound
  -- The uniform bound on the integrals of f, together with integrability of f,
  -- gives convergence of the improper integral of f.
  exact (tII_3_3 a f hf (fun x hax => (h x hax).1)).mpr hboundf
end P_tII_3_4
alias tII_3_4 := P_tII_3_4.tII_3_4

/- II.3.5a: The integral between two later points -/
namespace P_tII_3_5a
theorem tII_3_5a (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ) (h : Integrable a c f) : Integrable a b f ∧ Integrable b c f ∧ integral b c f = integral a c f - integral a b f := by
  by_cases habEq : a = b
  · subst b
    -- The degenerate interval [a, a] has integral zero.
    have hdiag := t6_4_5e a f
    refine ⟨hdiag.1, h, ?_⟩
    rw [hdiag.2, sub_zero]
  · by_cases hbcEq : b = c
    · subst c
      -- The degenerate interval [b, b] has integral zero.
      have hdiag := t6_4_5e b f
      refine ⟨h, hdiag.1, ?_⟩
      rw [hdiag.2, sub_self]
    · -- The two inequalities are strict, so split the interval at b.
      have hablt : a < b := lt_of_le_of_ne hab habEq
      have hbclt : b < c := lt_of_le_of_ne hbc hbcEq
      -- Apply the splitting theorem with the middle point b in the role of the last argument.
      obtain ⟨hiff, hsum⟩ := t6_4_5 a c b hablt hbclt f
      -- Integrability on both subintervals follows from integrability on [a, c].
      have hp : Integrable a b f ∧ Integrable b c f := hiff.mp h
      -- The integral over [a, c] splits as the sum of the two pieces.
      have hsum' : integral a c f = integral a b f + integral b c f := hsum h
      -- Rearranging gives the required identity for the integral over [b, c].
      exact ⟨hp.1, hp.2, by linarith⟩
end P_tII_3_5a
alias tII_3_5a := P_tII_3_5a.tII_3_5a

/- II.3.5: Cauchy's criterion for improper integrals -/
namespace P_tII_3_5
theorem tII_integral_self (a : ℝ) (f : ℝ → ℝ) : integral a a f = 0 := by
  -- Every partition of [a, a] has no points other than a, so every lower sum is empty.
  have hsum : ∀ P : Partition a a, lowerSum f P = 0 := by
    intro P
    unfold lowerSum
    apply Finset.sum_eq_zero
    intro x hx
    exfalso
    have hxP : x ∈ P.points := Finset.mem_of_mem_erase hx
    have hne : x ≠ a := Finset.ne_of_mem_erase hx
    rcases P.subset x hxP with ⟨h1, h2⟩
    exact hne (le_antisymm h2 h1)
  -- The partition {a} of [a, a] shows the index set is nonempty.
  have P0 : Partition a a :=
    { points := {a}
      left_mem := Finset.mem_singleton_self a
      right_mem := Finset.mem_singleton_self a
      subset := by
        intro x hx
        have hxa : x = a := Finset.mem_singleton.mp hx
        rw [hxa]
        exact ⟨le_rfl, le_rfl⟩ }
  haveI : Nonempty (Partition a a) := ⟨P0⟩
  -- The supremum of the constant zero family is zero.
  simp only [integral, lowerInt, hsum]
  exact ciSup_const

theorem tII_integral_segment (a : ℝ) (f : ℝ → ℝ) (x y : ℝ)
    (hax : a ≤ x) (hxy : x ≤ y)
    (hI : ∀ b, a ≤ b → Integrable a b f) :
    integral x y f = integral a y f - integral a x f := by
  -- Case a = x: both sides agree since integral a a f = 0.
  rcases eq_or_lt_of_le hax with h | hax'
  · subst h
    rw [tII_integral_self, sub_zero]
  -- Case x = y: both sides are zero.
  rcases eq_or_lt_of_le hxy with h2 | hxy'
  · subst h2
    rw [tII_integral_self, sub_self]
  -- Main case a < x < y: additivity of the integral over [a, y].
  have hsum := (t6_4_5 a y x hax' hxy' f).2 (hI y (le_trans hax hxy))
  linarith

theorem tII_cauchy_aux (a : ℝ) (f : ℝ → ℝ) (hI : ∀ b, a ≤ b → Integrable a b f)
    (B ε : ℝ) (haB : a ≤ B)
    (htail : ∀ b c, B ≤ b → b ≤ c → |integral b c f| < ε)
    (p q : ℝ) (hp : B ≤ p) (hpq : p ≤ q) :
    |integral a p f - integral a q f| < ε := by
  -- The tail integral over [p, q] equals the difference of the two partial integrals.
  have hap : a ≤ p := le_trans haB hp
  have hs := tII_integral_segment a f p q hap hpq hI
  have h := htail p q hp hpq
  rw [hs] at h
  rw [abs_sub_comm]
  exact h

theorem tII_3_5 (a : ℝ) (f : ℝ → ℝ) (hI : ∀ b, a ≤ b → Integrable a b f) : (∃ l, ImpInt a f l) ↔ ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ b c, B ≤ b → b ≤ c → |integral b c f| < ε := by
  constructor
  · -- If the improper integral converges, the tails are uniformly small.
    rintro ⟨l, hImp⟩
    unfold ImpInt at hImp
    obtain ⟨_, hlim⟩ := hImp
    intro ε hε
    obtain ⟨B, hB, htail⟩ := hlim (ε / 2) (by linarith)
    refine ⟨B, hB, ?_⟩
    intro b c hBb hbc
    have hb := htail b hBb
    have hc := htail c (le_trans hBb hbc)
    have hseg := tII_integral_segment a f b c (le_trans hB hBb) hbc hI
    rw [hseg]
    have h1 := abs_lt.mp hb
    have h2 := abs_lt.mp hc
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · -- Conversely, the Cauchy criterion gives a limit of the integrals from a.
    intro hcrit
    -- The integrals from a to a + n form a Cauchy sequence, by the uniform tail bound.
    let u : ℕ → ℝ := fun n => integral a (a + (n : ℝ)) f
    have hu : Cauchy u := by
      intro ε hε
      obtain ⟨B, hB, htail⟩ := hcrit ε hε
      have key : ∀ p q : ℝ, B ≤ p → p ≤ q → |integral a p f - integral a q f| < ε :=
        fun p q hp hpq => tII_cauchy_aux a f hI B ε hB htail p q hp hpq
      obtain ⟨N, hN⟩ := exists_nat_gt (B - a)
      refine ⟨N, ?_⟩
      intro m hm n hn
      -- Both endpoints lie beyond B, so the difference is controlled by the tail bound.
      have hm' : B ≤ a + (m : ℝ) := by
        have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hn' : B ≤ a + (n : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rcases le_total m n with hmn | hnm
      · have hmn' : a + (m : ℝ) ≤ a + (n : ℝ) := by
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          linarith
        show |integral a (a + (m : ℝ)) f - integral a (a + (n : ℝ)) f| < ε
        exact key _ _ hm' hmn'
      · have hnm' : a + (n : ℝ) ≤ a + (m : ℝ) := by
          have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
          linarith
        show |integral a (a + (m : ℝ)) f - integral a (a + (n : ℝ)) f| < ε
        rw [abs_sub_comm]
        exact key _ _ hn' hnm'
    -- The Cauchy sequence has a limit l, which is the candidate value of the improper integral.
    obtain ⟨l, hl⟩ := t2_12_4 u hu
    refine ⟨l, ?_⟩
    unfold ImpInt
    refine ⟨hI, ?_⟩
    intro ε hε
    obtain ⟨B, hB, htail⟩ := hcrit (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := hl (ε / 2) (by linarith)
    refine ⟨max B (a + (N : ℝ)), le_trans hB (le_max_left _ _), ?_⟩
    intro b hb
    have hBb : B ≤ b := le_trans (le_max_left _ _) hb
    have hNb : a + (N : ℝ) ≤ b := le_trans (le_max_right _ _) hb
    have hab : a ≤ b := le_trans hB hBb
    -- Pick a natural number n beyond b, so that the sequence term at n is close to l.
    obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
    have hbn : b ≤ a + (n : ℝ) := by linarith
    have hNn : N ≤ n := by
      have : (N : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hun : |integral a (a + (n : ℝ)) f - l| < ε / 2 := hN n hNn
    -- The tail integral from b to a + n equals the difference of the two partial integrals.
    have hseg := tII_integral_segment a f b (a + (n : ℝ)) hab hbn hI
    have htl := htail b (a + (n : ℝ)) hBb hbn
    rw [hseg] at htl
    -- Combine the two bounds with the triangle inequality.
    have h1 := abs_lt.mp htl
    have h2 := abs_lt.mp hun
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end P_tII_3_5
alias tII_3_5 := P_tII_3_5.tII_3_5

/- II.3.6: Absolutely convergent improper integrals converge -/
namespace P_tII_3_6
lemma tII_3_6_integral_self_zero (b : ℝ) (g : ℝ → ℝ) : integral b b g = 0 := by
  -- Every partition of the degenerate interval [b, b] has all its points equal to b,
  -- so the erased point set is empty and every lower Darboux sum is 0.
  have hz : ∀ P : Partition b b, lowerSum g P = 0 := by
    intro P
    unfold lowerSum
    apply Finset.sum_eq_zero
    intro x hx
    exfalso
    have hx' := Finset.mem_erase.mp hx
    have hxb := P.subset x hx'.2
    exact hx'.1 (le_antisymm hxb.2 hxb.1)
  -- The degenerate partition {b} shows the set of partitions is nonempty.
  haveI : Nonempty (Partition b b) :=
    ⟨⟨{b}, Finset.mem_singleton_self b, Finset.mem_singleton_self b,
      fun x hx => by
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact ⟨le_refl b, le_refl b⟩⟩⟩
  -- The supremum of the constant 0 is 0, so the lower integral is 0.
  have hlow : lowerInt b b g = 0 := by
    unfold lowerInt
    simp [hz]
  unfold integral
  exact hlow

theorem tII_3_6 (a : ℝ) (f : ℝ → ℝ) (hI : ∀ b, a ≤ b → Integrable a b f) (h : ∃ l, ImpInt a (fun x => |f x|) l) : ∃ l, ImpInt a f l := by
  obtain ⟨l, hl⟩ := h
  -- The absolute value is integrable on every [a, b], since the improper integral of |f| exists.
  have hIabs : ∀ b, a ≤ b → Integrable a b (fun x => |f x|) := hl.1
  -- The Cauchy criterion holds for the convergent improper integral of |f|.
  have hcrit : ∀ ε > 0, ∃ B, a ≤ B ∧
      ∀ b c, B ≤ b → b ≤ c → |integral b c (fun x => |f x|)| < ε :=
    (tII_3_5 a (fun x => |f x|) hIabs).mp ⟨l, hl⟩
  -- It suffices to verify the Cauchy criterion for f.
  apply (tII_3_5 a f hI).mpr
  intro ε hε
  obtain ⟨B₀, hB₀a, hsmall⟩ := hcrit ε hε
  -- Choose the cutoff B to be at least a + 1, so that a < b on the tail.
  have hB1 : a + 1 ≤ max B₀ (a + 1) := le_max_right _ _
  have hB0 : B₀ ≤ max B₀ (a + 1) := le_max_left _ _
  have hBa : a ≤ max B₀ (a + 1) := le_trans hB₀a hB0
  refine ⟨max B₀ (a + 1), hBa, ?_⟩
  intro b c hb hc
  have hab1 : a + 1 ≤ b := le_trans hB1 hb
  rcases eq_or_lt_of_le hc with hEq | hlt
  · -- Degenerate case b = c: the integral over a point is 0.
    rw [hEq, tII_3_6_integral_self_zero, abs_zero]
    exact hε
  · -- Strict case a < b < c: split the integral of f at b, so f is integrable on [b, c].
    have hab : a < b := by linarith
    have hac : a < c := by linarith
    have hsplit := (t6_4_5 a c b hab hlt f).1
    have hpair : Integrable a b f ∧ Integrable b c f :=
      hsplit.mp (hI c (le_of_lt hac))
    have hbc : Integrable b c f := hpair.2
    -- The integral of f is bounded in absolute value by the integral of |f|.
    have hbound := (t6_4_8 b c hc f hbc).2
    -- The tail of the integral of |f| is smaller than ε.
    have hsmallAbs := hsmall b c (le_trans hB0 hb) hc
    have hAbsLt : integral b c (fun x => |f x|) < ε :=
      lt_of_le_of_lt (le_abs_self _) hsmallAbs
    exact lt_of_le_of_lt hbound hAbsLt
end P_tII_3_6
alias tII_3_6 := P_tII_3_6.tII_3_6

/- II.3.7a: Comparison from some point on -/
namespace P_tII_3_7a
theorem tII_3_7a (a B K : ℝ) (hB : a ≤ B) (f g : ℝ → ℝ) (hf : ∀ b, a ≤ b → Integrable a b f) (hg : ∀ b, a ≤ b → Integrable a b g) (h : ∀ x, B ≤ x → 0 ≤ f x ∧ f x ≤ K * g x) (hi : ∃ l, ImpInt a g l) : ∃ l, ImpInt a f l := by
  obtain ⟨lg, hlg⟩ := hi
  -- The convergence of g gives its Cauchy tail criterion.
  have hgCriterion :=
    (tII_3_5 a g hg).mp ⟨lg, hlg⟩
  -- The comparison factor |K| + 1 is positive.
  have hfactor : 0 < |K| + 1 := by positivity
  -- The ratio |K| / (|K| + 1) is strictly smaller than one.
  have hratio : |K| / (|K| + 1) < 1 := by
    apply (div_lt_iff₀ hfactor).2
    nlinarith [abs_nonneg K]
  -- Multiplying the tail tolerance ε / (|K| + 1) by |K| stays below ε.
  have hscaled (ε : ℝ) (hε : 0 < ε) :
      |K| * (ε / (|K| + 1)) < ε := by
    calc
      |K| * (ε / (|K| + 1)) = ε * (|K| / (|K| + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hratio hε
      _ = ε := by ring
  -- We now obtain the Cauchy tail criterion for f.
  have hfCriterion :
      ∀ ε > 0, ∃ D, a ≤ D ∧
        ∀ b c, D ≤ b → b ≤ c → |integral b c f| < ε := by
    intro ε hε
    -- Tail tolerance for g, scaled by the comparison constant.
    have hδ : 0 < ε / (|K| + 1) := div_pos hε hfactor
    obtain ⟨C, haC, hC⟩ := hgCriterion (ε / (|K| + 1)) hδ
    -- A point beyond both the comparison point B and g's tail point C.
    let D : ℝ := max B C
    have hBD : B ≤ D := le_max_left B C
    have hCD : C ≤ D := le_max_right B C
    have haD : a ≤ D := le_trans hB hBD
    refine ⟨D, haD, ?_⟩
    intro b c hDb hbc
    -- The interval [a, b] and [a, c] are handled by the ordering a ≤ D ≤ b ≤ c.
    have hab : a ≤ b := le_trans haD hDb
    have hac : a ≤ c := le_trans hab hbc
    -- Both functions are integrable on [a, c], hence split at b.
    have hfc : Integrable a c f := hf c hac
    have hgc : Integrable a c g := hg c hac
    have hpartsF := tII_3_5a a b c hab hbc f hfc
    have hpartsG := tII_3_5a a b c hab hbc g hgc
    have hfb : Integrable b c f := hpartsF.2.1
    have hgb : Integrable b c g := hpartsG.2.1
    -- The tail criterion bounds the absolute value of g's integral on [b, c].
    have hIg : |integral b c g| < ε / (|K| + 1) :=
      hC b c (le_trans hCD hDb) hbc
    -- The zero function is integrable on [b, c] with integral 0.
    have hz := tII_2_0 b c 0 hbc
    -- f is nonnegative on [b, c], so its integral is nonnegative.
    have hIfNonneg : 0 ≤ integral b c f := by
      have htmp := t6_4_6 b c hbc f (fun _ => 0) hfb hz.1
        (by
          intro x hx
          have hxB : B ≤ x := le_trans (le_trans hBD hDb) hx.1
          exact (h x hxB).1)
      linarith [hz.2, htmp]
    -- The pointwise bound f ≤ K * g gives an integral bound.
    have hKg := t6_4_1b b c K hbc g hgb
    have hupper : integral b c f ≤ integral b c (fun x => K * g x) :=
      t6_4_6 b c hbc (fun x => K * g x) f hKg.1 hfb
        (by
          intro x hx
          have hxB : B ≤ x := le_trans (le_trans hBD hDb) hx.1
          exact (h x hxB).2)
    -- Pull the constant K out of the integral.
    have hcomparison : integral b c f ≤ K * integral b c g :=
      hupper.trans (le_of_eq hKg.2)
    -- K * I is bounded by |K| * |I|.
    have hKabs : K * integral b c g ≤ |K| * |integral b c g| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hterm : integral b c f ≤ |K| * |integral b c g| :=
      le_trans hcomparison hKabs
    -- The tail bound for g gives a strict ε bound for |K| * |I|.
    have hsmall : |K| * |integral b c g| < ε := by
      calc
        |K| * |integral b c g| ≤ |K| * (ε / (|K| + 1)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hIg) (abs_nonneg K)
        _ < ε := hscaled ε hε
    -- Conclude |integral b c f| < ε.
    rw [abs_of_nonneg hIfNonneg]
    exact lt_of_le_of_lt hterm hsmall
  -- Apply the Cauchy criterion to obtain convergence of f.
  exact (tII_3_5 a f hf).mpr hfCriterion
end P_tII_3_7a
alias tII_3_7a := P_tII_3_7a.tII_3_7a

/- II.3.7: Limit comparison for improper integrals -/
namespace P_tII_3_7
theorem tII_3_7 (a : ℝ) (f g : ℝ → ℝ) (hf : ∀ b, a ≤ b → Integrable a b f) (hg : ∀ b, a ≤ b → Integrable a b g) (h0 : ∀ x, a ≤ x → 0 ≤ f x ∧ 0 < g x) (L : ℝ) (hL : ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ x, B ≤ x → |f x / g x - L| < ε) : ((∃ l, ImpInt a g l) → ∃ l, ImpInt a f l) ∧ (0 < L → (∃ l, ImpInt a f l) → ∃ l, ImpInt a g l) := by
  constructor
  · intro hgInt
    -- With tolerance 1, the ratio f/g is below L + 1 on a tail [B, ∞).
    obtain ⟨B, hB, htail⟩ := hL 1 (by norm_num)
    -- On the tail, f is bounded above by a constant times g.
    have hbound : ∀ x, B ≤ x → 0 ≤ f x ∧ f x ≤ (|L| + 1) * g x := by
      intro x hx
      have hax : a ≤ x := le_trans hB hx
      have hpos : 0 < g x := (h0 x hax).2
      have hnonneg : 0 ≤ g x := le_of_lt hpos
      have hdiff := htail x hx
      -- Turn the ratio bound into f x / g x < L + 1.
      have hratio : f x / g x < L + 1 := by
        have hupper := (abs_lt.mp hdiff).2
        linarith
      -- Clear the denominator: f x < (L + 1) * g x.
      have hfx : f x < (L + 1) * g x :=
        (div_lt_iff₀ hpos).mp hratio
      -- Replace L + 1 by |L| + 1, which is at least as large.
      have hcoef : L + 1 ≤ |L| + 1 := by
        linarith [le_abs_self L]
      exact ⟨(h0 x hax).1,
        le_trans (le_of_lt hfx) (mul_le_mul_of_nonneg_right hcoef hnonneg)⟩
    -- Comparison theorem transfers convergence from g to f.
    exact tII_3_7a a B (|L| + 1) hB f g hf hg hbound hgInt
  · intro hLpos hfInt
    -- With tolerance L/2, the ratio f/g is above L/2 on a tail [B, ∞).
    obtain ⟨B, hB, htail⟩ := hL (L / 2) (by linarith)
    -- On the tail, g is bounded above by a constant times f.
    have hbound : ∀ x, B ≤ x → 0 ≤ g x ∧ g x ≤ (2 / L) * f x := by
      intro x hx
      have hax : a ≤ x := le_trans hB hx
      have hpos : 0 < g x := (h0 x hax).2
      have hdiff := htail x hx
      -- Turn the ratio bound into L/2 < f x / g x.
      have hratio : L / 2 < f x / g x := by
        have hlower := (abs_lt.mp hdiff).1
        linarith
      -- Clear the denominator: L/2 * g x < f x.
      have hmul : (L / 2) * g x < f x :=
        (lt_div_iff₀ hpos).mp hratio
      -- Rewrite as g x * L < 2 * f x.
      have hprod : g x * L < 2 * f x := by
        nlinarith
      -- Divide by L to get g x < 2 * f x / L.
      have hdiv : g x < (2 * f x) / L :=
        (lt_div_iff₀ hLpos).2 hprod
      -- Identify 2 * f x / L with (2 / L) * f x.
      have hrewrite : (2 * f x) / L = (2 / L) * f x := by
        ring
      have hgf : g x < (2 / L) * f x := by
        rw [← hrewrite]
        exact hdiv
      exact ⟨le_of_lt hpos, le_of_lt hgf⟩
    -- Comparison theorem with f and g exchanged.
    exact tII_3_7a a B (2 / L) hB g f hg hf hbound hfInt
end P_tII_3_7
alias tII_3_7 := P_tII_3_7.tII_3_7

/- II.3.8a: The integral of a power -/
namespace P_tII_3_8a
theorem aux_contAt (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (h : ContinuousAt f x₀) : ContAt X f x₀ := by
  -- Continuity in the Mathlib sense gives the ε-δ condition of ContAt.
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x _ hx => ?_⟩
  have h1 : dist x x₀ < δ := by
    rw [Real.dist_eq]
    exact hx
  have h2 := hδ' h1
  rw [Real.dist_eq] at h2
  exact h2

theorem tII_3_8a (p u v : ℝ) (hp : p ≠ 1) (hu : 0 < u) (huv : u ≤ v) : Integrable u v (fun x => 1 / x ^ p) ∧ integral u v (fun x => 1 / x ^ p) = (v ^ (1 - p) - u ^ (1 - p)) / (1 - p) := by
  -- For x > 0, the map y ↦ 1 / y ^ p is continuous at x, since y ^ p is continuous and nonzero there.
  have hcontpos : ∀ x : ℝ, 0 < x → ContinuousAt (fun y : ℝ => 1 / y ^ p) x := by
    intro x hx
    have hpow : ContinuousAt (fun y : ℝ => y ^ p) x :=
      (continuousAt_id).rpow_const (Or.inl hx.ne')
    have hne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
    exact ContinuousAt.div continuousAt_const hpow hne

  -- The denominator 1 - p is nonzero because p ≠ 1.
  have hden : 1 - p ≠ 0 := by
    intro h
    apply hp
    linarith

  -- The integrand is continuous on [u, v], hence integrable there.
  have hintegrable : Integrable u v (fun x : ℝ => 1 / x ^ p) := by
    refine t6_1_9 u v huv (fun x : ℝ => 1 / x ^ p) ?_
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hu hx.1
    exact aux_contAt _ _ x (hcontpos x hxpos)

  refine ⟨hintegrable, ?_⟩
  by_cases hlt : u < v
  · -- The antiderivative F x = x ^ (1 - p) / (1 - p) has derivative 1 / x ^ p at each x > 0.
    have hFder : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y ^ (1 - p) / (1 - p)) (1 / x ^ p) x := by
      intro x hx
      have h0 : HasDerivAt (fun y : ℝ => y ^ (1 - p)) ((1 - p) * x ^ ((1 - p) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.ne')
      have h1 := h0.div_const (1 - p)
      have hxp : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
      have e : (1 - p) * x ^ ((1 - p) - 1) / (1 - p) = 1 / x ^ p := by
        rw [show (1 - p) - 1 = -p by ring, Real.rpow_neg hx.le]
        first
          | (field_simp; done)
          | (field_simp; ring)
      rw [e] at h1
      exact h1

    -- The antiderivative is continuous on [u, v], since it is differentiable at each point there.
    have hFcont : ContOn (Set.Icc u v) (fun y : ℝ => y ^ (1 - p) / (1 - p)) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hu hx.1
      exact aux_contAt _ _ x (hFder x hxpos).continuousAt

    -- The derivative of F on the open interval is the integrand.
    have hFderiv : ∀ x ∈ Set.Ioo u v, HasDer (Set.Icc u v) (fun y : ℝ => y ^ (1 - p) / (1 - p)) x ((fun x : ℝ => 1 / x ^ p) x) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hu hx.1.le
      refine (t4_1_0w _ _ _ _).mpr ?_
      exact (hFder x hxpos).hasDerivWithinAt

    -- Apply the fundamental theorem of calculus, then simplify the endpoint values.
    have key := t6_5_1 u v hlt (fun x : ℝ => 1 / x ^ p) (fun y : ℝ => y ^ (1 - p) / (1 - p)) hintegrable hFcont hFderiv
    rw [key]
    show v ^ (1 - p) / (1 - p) - u ^ (1 - p) / (1 - p) = (v ^ (1 - p) - u ^ (1 - p)) / (1 - p)
    ring
  · -- Degenerate interval: u = v, so both sides are zero.
    have huvEq : u = v := le_antisymm huv (not_lt.mp hlt)
    rw [← huvEq]
    rw [(t6_4_5e u (fun x : ℝ => 1 / x ^ p)).2, sub_self, zero_div]
end P_tII_3_8a
alias tII_3_8a := P_tII_3_8a.tII_3_8a

/- II.3.8b: The integral of 1/x -/
namespace P_tII_3_8b
lemma contAt_of_continuousAt (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ)
    (h : ContinuousAt f x) : ContAt X f x := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := (Metric.continuousAt_iff.mp h) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  exact (by simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hdist))

theorem tII_3_8b (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : Integrable u v (fun x => 1 / x ^ (1 : ℝ)) ∧ integral u v (fun x => 1 / x ^ (1 : ℝ)) = Real.log v - Real.log u := by
  by_cases hEq : u = v
  · subst v
    simpa using (t6_4_5e u (fun x => 1 / x ^ (1 : ℝ)))
  · have hlt : u < v := lt_of_le_of_ne huv hEq
    -- The reciprocal is continuous on the interval.
    have hfcont : ContOn (Set.Icc u v) (fun x => 1 / x ^ (1 : ℝ)) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hu hx.1
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hcont : ContinuousAt (fun y : ℝ => 1 / y ^ (1 : ℝ)) x := by
        simpa [Real.rpow_one, one_div] using
          (hasDerivAt_inv hxne).continuousAt
      exact contAt_of_continuousAt (Set.Icc u v)
        (fun y => 1 / y ^ (1 : ℝ)) x hcont
    -- The logarithm is continuous on the interval.
    have hFcont : ContOn (Set.Icc u v) Real.log := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hu hx.1
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hcont : ContinuousAt Real.log x :=
        (Real.hasDerivAt_log hxne).continuousAt
      exact contAt_of_continuousAt (Set.Icc u v) Real.log x hcont
    -- The derivative of the logarithm is the reciprocal.
    have hderiv : ∀ x ∈ Set.Ioo u v,
        HasDer (Set.Icc u v) Real.log x (1 / x ^ (1 : ℝ)) := by
      intro x hx
      have hxpos : 0 < x := lt_trans hu hx.1
      have hxne : x ≠ 0 := ne_of_gt hxpos
      apply (t4_1_0w (Set.Icc u v) Real.log x (1 / x ^ (1 : ℝ))).2
      simpa [Real.rpow_one, one_div] using
        (Real.hasDerivAt_log hxne).hasDerivWithinAt
    -- Continuity gives integrability, and the fundamental theorem evaluates it.
    have hf : Integrable u v (fun x => 1 / x ^ (1 : ℝ)) :=
      t6_1_9 u v (le_of_lt hlt) (fun x => 1 / x ^ (1 : ℝ)) hfcont
    have hint :
        integral u v (fun x => 1 / x ^ (1 : ℝ)) = Real.log v - Real.log u :=
      t6_5_1 u v hlt (fun x => 1 / x ^ (1 : ℝ)) Real.log hf hFcont hderiv
    exact ⟨hf, hint⟩
end P_tII_3_8b
alias tII_3_8b := P_tII_3_8b.tII_3_8b

/- II.3.8c: Powers for large arguments -/
namespace P_tII_3_8c
theorem tII_3_8c (q : ℝ) : (q < 0 → ∀ ε > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ b, B ≤ b → b ^ q < ε) ∧ (0 < q → ∀ M : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ b, B ≤ b → M < b ^ q) := by
  constructor
  · intro hq ε hε
    -- For q < 0, the power b ^ q tends to 0 as b tends to infinity.
    have h : Filter.Tendsto (fun b : ℝ => b ^ q) Filter.atTop (nhds 0) := by
      have h0 := tendsto_rpow_neg_atTop (show (0:ℝ) < -q by linarith)
      simp only [neg_neg] at h0
      exact h0
    -- Hence, eventually, b ^ q lies in the interval below ε.
    have hev : Filter.Eventually (fun b : ℝ => b ^ q ∈ Set.Iio ε) Filter.atTop :=
      h.eventually (Iio_mem_nhds hε)
    -- Extract a threshold c after which this holds for all b ≥ c.
    obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 hev
    -- Take the maximum with 1 so that the threshold is at least 1.
    refine ⟨max 1 c, le_max_left 1 c, ?_⟩
    intro b hb
    -- Every b ≥ max 1 c is at least c, so b ^ q < ε.
    have h2 : b ^ q ∈ Set.Iio ε := hc b (le_trans (le_max_right 1 c) hb)
    exact h2
  · intro hq M
    -- For q > 0, the power b ^ q tends to infinity as b tends to infinity.
    have h : Filter.Tendsto (fun b : ℝ => b ^ q) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hq
    -- Hence, eventually, M < b ^ q.
    have hev : Filter.Eventually (fun b : ℝ => M < b ^ q) Filter.atTop :=
      h.eventually (Filter.eventually_gt_atTop M)
    -- Extract a threshold c after which this holds for all b ≥ c.
    obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 hev
    -- Take the maximum with 1 so that the threshold is at least 1.
    refine ⟨max 1 c, le_max_left 1 c, ?_⟩
    intro b hb
    -- Every b ≥ max 1 c is at least c, so M < b ^ q.
    exact hc b (le_trans (le_max_right 1 c) hb)
end P_tII_3_8c
alias tII_3_8c := P_tII_3_8c.tII_3_8c

/- II.3.8: The integral of 1/x^p from 1 to infinity -/
namespace P_tII_3_8
theorem tII_3_8 (p : ℝ) : (1 < p → ImpInt 1 (fun x => 1 / x ^ p) (1 / (p - 1))) ∧ (p ≤ 1 → ¬ ∃ l, ImpInt 1 (fun x => 1 / x ^ p) l) := by
  constructor
  · intro hp
    -- Basic sign facts about the exponents, and nonvanishing of the denominators.
    have hr : 0 < p - 1 := by linarith
    have hq : 1 - p < 0 := by linarith
    have hden : (1:ℝ) - p ≠ 0 := ne_of_lt hq
    have hr' : p - 1 ≠ 0 := hr.ne'
    refine ⟨?_, ?_⟩
    · -- Integrability on every [1, b] follows from the earlier formula theorem.
      intro b hb
      exact (tII_3_8a p 1 b hp.ne' (by norm_num) hb).1
    · intro ε hε
      -- The power b^(1-p) tends to 0, so it is below ε * (p - 1) for large b.
      obtain ⟨B, hB, hdec⟩ := (tII_3_8c (1 - p)).1 hq (ε * (p - 1)) (mul_pos hε hr)
      refine ⟨B, hB, ?_⟩
      intro b hb
      have hb1 : 1 ≤ b := le_trans hB hb
      have hposb : 0 < b := by linarith
      have hpow : b ^ (1 - p) < ε * (p - 1) := hdec b hb
      have hpwpos : 0 < b ^ (1 - p) := Real.rpow_pos_of_pos hposb _
      -- The integral over [1, b] equals (b^(1-p) - 1) / (1 - p).
      have hformula : integral 1 b (fun x => 1 / x ^ p) = (b ^ (1 - p) - 1) / (1 - p) := by
        have h := (tII_3_8a p 1 b hp.ne' (by norm_num) hb1).2
        rw [Real.one_rpow] at h
        exact h
      -- The difference from 1/(p-1) is -(b^(1-p) / (p-1)).
      have hdiff :
          integral 1 b (fun x => 1 / x ^ p) - 1 / (p - 1) = -(b ^ (1 - p) / (p - 1)) := by
        rw [hformula]
        field_simp
        <;> ring
      rw [hdiff, abs_neg, abs_of_pos (div_pos hpwpos hr)]
      exact (div_lt_iff₀ hr).2 hpow
  · intro hp
    rintro ⟨l, hl⟩
    have hlim := hl.2
    obtain ⟨B, hB, hnear⟩ := hlim 1 (by norm_num)
    rcases eq_or_lt_of_le hp with heq | hlt
    · -- Case p = 1: the integral over [1, b] is log b, which is unbounded.
      subst heq
      have hCpos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
      obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, Real.log (max B 1) ≤ t ∧ l + 2 ≤ t :=
        ⟨max (Real.log (max B 1)) (l + 2), le_max_left _ _, le_max_right _ _⟩
      obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.exp t := ⟨_, rfl⟩
      have hlogb : Real.log b = t := by
        rw [hbdef, Real.log_exp]
      -- The point b = exp t lies beyond max B 1.
      have hCle : max B 1 ≤ b := by
        have hexp : max B 1 = Real.exp (Real.log (max B 1)) := (Real.exp_log hCpos).symm
        rw [hbdef]
        calc max B 1 = Real.exp (Real.log (max B 1)) := hexp
          _ ≤ Real.exp t := Real.exp_le_exp.2 ht1
      have hbB : B ≤ b := le_trans (le_max_left B 1) hCle
      have hb1 : 1 ≤ b := le_trans (le_max_right B 1) hCle
      -- The integral over [1, b] equals log b.
      have hformula : integral 1 b (fun x => 1 / x ^ (1 : ℝ)) = Real.log b := by
        rw [(tII_3_8b 1 b (by norm_num) hb1).2, Real.log_one, sub_zero]
      -- Closeness to l forces log b < l + 1, contradicting log b ≥ l + 2.
      have h := abs_lt.mp (hnear b hbB)
      rw [hformula, hlogb] at h
      obtain ⟨h1, h2⟩ := h
      linarith
    · -- Case p < 1: the integral over [1, b] grows without bound.
      have hq : 0 < 1 - p := by linarith
      have hpne : p ≠ 1 := ne_of_lt hlt
      obtain ⟨C, hC, hgrowth⟩ := (tII_3_8c (1 - p)).2 hq (1 + (1 - p) * (l + 1))
      obtain ⟨b, hbB, hbC⟩ : ∃ b : ℝ, B ≤ b ∧ C ≤ b :=
        ⟨max B C, le_max_left _ _, le_max_right _ _⟩
      have hb1 : 1 ≤ b := le_trans hC hbC
      -- Closeness to l forces the integral below l + 1.
      have hupper : integral 1 b (fun x => 1 / x ^ p) < l + 1 := by
        have h := abs_lt.mp (hnear b hbB)
        linarith [h.2]
      have hformula : integral 1 b (fun x => 1 / x ^ p) = (b ^ (1 - p) - 1) / (1 - p) := by
        have h := (tII_3_8a p 1 b hpne (by norm_num) hb1).2
        rw [Real.one_rpow] at h
        exact h
      -- For large b, b^(1-p) exceeds 1 + (1-p)(l+1), so the integral exceeds l + 1.
      have hlarge : l + 1 < integral 1 b (fun x => 1 / x ^ p) := by
        rw [hformula, lt_div_iff₀ hq]
        have hg := hgrowth b hbC
        have hcomm : (l + 1) * (1 - p) = (1 - p) * (l + 1) := by ring
        linarith
      linarith
end P_tII_3_8
alias tII_3_8 := P_tII_3_8.tII_3_8

/- II.3.9a: Powers and the logarithm near zero -/
namespace P_tII_3_9a
theorem tII_3_9a (q : ℝ) : (0 < q → ∀ ε > 0, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c, 0 < c → c ≤ c₀ → c ^ q < ε) ∧ (q < 0 → ∀ M : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c, 0 < c → c ≤ c₀ → M < c ^ q) ∧ ∀ M : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c, 0 < c → c ≤ c₀ → M < -Real.log c := by
  -- Positive powers become arbitrarily small near zero.
  have hpos : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
        ∀ c, 0 < c → c ≤ c₀ → c ^ r < ε := by
    intro r hr ε he
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (ε / 2) ^ (1 / r) := ⟨_, rfl⟩
    -- The threshold a is positive.
    have ha : 0 < a := by
      rw [ha_def]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hr' : r ≠ 0 := ne_of_gt hr
    have hprod : (1 / r) * r = 1 := by
      field_simp
    -- Raising the threshold to the power r recovers ε/2.
    have hthreshold : a ^ r = ε / 2 := by
      rw [ha_def, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ε / 2), hprod, Real.rpow_one]
    refine ⟨min 1 a, lt_min one_pos ha, min_le_left _ _, ?_⟩
    intro c hc hle
    -- Every positive c below the cutoff is below a.
    have hct : c ≤ a := le_trans hle (min_le_right _ _)
    -- Monotonicity bounds c^r by a^r = ε/2 < ε.
    have hpow : c ^ r ≤ a ^ r := Real.rpow_le_rpow hc.le hct hr.le
    rw [hthreshold] at hpow
    linarith
  refine ⟨fun hq ε he => hpos q hq ε he, ?_, ?_⟩
  · intro hq M
    -- Use the small-power bound for -q with tolerance 1/(|M|+1).
    obtain ⟨c₀, hc₀pos, hc₀one, hsmall⟩ :=
      hpos (-q) (by linarith) (1 / (|M| + 1)) (by positivity)
    refine ⟨c₀, hc₀pos, hc₀one, ?_⟩
    intro c hc hle
    have hsmallc : c ^ (-q) < 1 / (|M| + 1) := hsmall c hc hle
    have hcpos : 0 < c ^ (-q) := Real.rpow_pos_of_pos hc _
    -- A negative power is the reciprocal of the positive power.
    have hid : c ^ (-q) = (c ^ q)⁻¹ := Real.rpow_neg hc.le q
    have hq' : c ^ q = (c ^ (-q))⁻¹ := by
      rw [hid, inv_inv]
    have key : (c ^ (-q)) * (|M| + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp hsmallc
    -- Reciprocating gives a bound larger than |M|+1.
    have hlt : |M| + 1 < (c ^ (-q))⁻¹ := by
      rw [← one_div, lt_div_iff₀ hcpos]
      linarith [mul_comm (c ^ (-q)) (|M| + 1)]
    rw [hq']
    linarith [le_abs_self M]
  · intro M
    -- The exponential cutoff is positive.
    have hexp : 0 < Real.exp (-(M + 1)) := Real.exp_pos _
    refine ⟨min 1 (Real.exp (-(M + 1))), lt_min one_pos hexp, min_le_left _ _, ?_⟩
    intro c hc hle
    -- Below the cutoff, c is at most exp(-(M+1)).
    have hct : c ≤ Real.exp (-(M + 1)) := le_trans hle (min_le_right _ _)
    have h := Real.log_le_log hc hct
    rw [Real.log_exp] at h
    linarith
end P_tII_3_9a
alias tII_3_9a := P_tII_3_9a.tII_3_9a

/- II.3.9: The integral of 1/x^p from 0 to 1 -/
namespace P_tII_3_9
theorem tII_3_9 (p : ℝ) : (p < 1 → ImpIntL 0 1 (fun x => 1 / x ^ p) (1 / (1 - p))) ∧ (1 ≤ p → ¬ ∃ l, ImpIntL 0 1 (fun x => 1 / x ^ p) l) := by
  constructor
  · intro hp
    have hq : 0 < 1 - p := by linarith
    have hne : p ≠ 1 := hp.ne
    constructor
    · -- integrability on [c, 1] for every 0 < c ≤ 1
      intro c hc hc1
      exact (tII_3_8a p c 1 hne hc hc1).1
    · intro ε hε
      -- choose c₀ so that c ^ (1 - p) < ε * (1 - p) on (0, c₀]
      obtain ⟨c₀, hc₀, hc₀1, htail⟩ :=
        (tII_3_9a (1 - p)).1 hq (ε * (1 - p)) (mul_pos hε hq)
      refine ⟨c₀, hc₀, hc₀1, ?_⟩
      intro c hc hc_le
      have hc1 : c ≤ 1 := le_trans hc_le hc₀1
      -- closed form of the integral over [c, 1]
      have h := (tII_3_8a p c 1 hne hc hc1).2
      rw [Real.one_rpow] at h
      have hpow : c ^ (1 - p) < ε * (1 - p) := htail c hc hc_le
      have hcnn : 0 ≤ c ^ (1 - p) := by positivity
      -- the difference from 1/(1-p) is -(c^(1-p)/(1-p))
      have hdiff : integral c 1 (fun x => 1 / x ^ p) - 1 / (1 - p)
          = -(c ^ (1 - p) / (1 - p)) := by
        rw [h, div_sub_div_same]
        ring
      -- its absolute value is c^(1-p)/(1-p), which is below ε
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hcnn hq.le)]
      exact (div_lt_iff₀ hq).2 hpow
  · intro hp hex
    rcases hex with ⟨l, hImp⟩
    by_cases hpeq : p = 1
    · -- p = 1: the integral is -log c, which is unbounded as c → 0
      subst hpeq
      obtain ⟨c₀, hc₀, hc₀1, hbound⟩ := hImp.2 1 (by norm_num)
      obtain ⟨c₁, hc₁, hc₁1, htail⟩ := (tII_3_9a 0).2.2 (|l| + 2)
      obtain ⟨c, hc, hc_le0, hc_le1⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ c₁ :=
        ⟨min c₀ c₁, lt_min hc₀ hc₁, min_le_left _ _, min_le_right _ _⟩
      have hc_le_one : c ≤ 1 := le_trans hc_le1 hc₁1
      have h := (tII_3_8b c 1 hc hc_le_one).2
      rw [Real.log_one, zero_sub] at h
      have hlog : |l| + 2 < -Real.log c := htail c hc hc_le1
      have hlarge : |l| + 2 < integral c 1 (fun x => 1 / x ^ (1 : ℝ)) := by
        rw [h]
        exact hlog
      have hl : l ≤ |l| := le_abs_self l
      have hdiff : 1 < integral c 1 (fun x => 1 / x ^ (1 : ℝ)) - l := by
        linarith
      have habs : 1 < |integral c 1 (fun x => 1 / x ^ (1 : ℝ)) - l| := by
        have hle := le_abs_self (integral c 1 (fun x => 1 / x ^ (1 : ℝ)) - l)
        linarith
      have hsmall := hbound c hc hc_le0
      linarith
    · -- p > 1: the integral is (c ^ (1-p) - 1)/(p-1), which is unbounded as c → 0
      have hp' : 1 < p := lt_of_le_of_ne hp (fun h => hpeq h.symm)
      have hpos : 0 < p - 1 := by linarith
      have hq : 1 - p ≠ 0 := (by linarith : (1 - p) < 0).ne
      obtain ⟨c₀, hc₀, hc₀1, hbound⟩ := hImp.2 1 (by norm_num)
      obtain ⟨c₁, hc₁, hc₁1, htail⟩ :=
        (tII_3_9a (1 - p)).2.1 (by linarith) (1 + (p - 1) * (|l| + 1))
      obtain ⟨c, hc, hc_le0, hc_le1⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ c₁ :=
        ⟨min c₀ c₁, lt_min hc₀ hc₁, min_le_left _ _, min_le_right _ _⟩
      have hc_le_one : c ≤ 1 := le_trans hc_le1 hc₁1
      have hpow : 1 + (p - 1) * (|l| + 1) < c ^ (1 - p) := htail c hc hc_le1
      -- closed form of the integral over [c, 1]
      have hformula : integral c 1 (fun x => 1 / x ^ p) = (c ^ (1 - p) - 1) / (p - 1) := by
        have h := (tII_3_8a p c 1 hpeq hc hc_le_one).2
        rw [h, Real.one_rpow, div_eq_div_iff hq hpos.ne']
        ring
      have hlarge : |l| + 1 < integral c 1 (fun x => 1 / x ^ p) := by
        rw [hformula, lt_div_iff₀ hpos]
        nlinarith [hpow]
      have hdiff : 1 < integral c 1 (fun x => 1 / x ^ p) - l := by
        have hl : l ≤ |l| := le_abs_self l
        linarith
      have habs : 1 < |integral c 1 (fun x => 1 / x ^ p) - l| := by
        have hle := le_abs_self (integral c 1 (fun x => 1 / x ^ p) - l)
        linarith
      have hsmall := hbound c hc hc_le0
      linarith
end P_tII_3_9
alias tII_3_9 := P_tII_3_9.tII_3_9

/- II.3.10b: One step of the integral test -/
namespace P_tII_3_10b
theorem tII_3_10b (f : ℝ → ℝ) (hm : AntitoneOn f (Set.Ici 1)) (u : ℝ) (hu : 1 ≤ u) : Integrable u (u + 1) f ∧ f (u + 1) ≤ integral u (u + 1) f ∧ integral u (u + 1) f ≤ f u := by
  -- The interval [u, u + 1] has its left endpoint before its right endpoint.
  have huub : u ≤ u + 1 := by
    linarith

  -- Every point of [u, u + 1] lies in [1, ∞), so f is antitone on [u, u + 1].
  have hsub : Set.Icc u (u + 1) ⊆ Set.Ici 1 := by
    intro x hx
    have hx' := Set.mem_Icc.mp hx
    exact Set.mem_Ici.mpr (by linarith [hx'.1])
  have hmono : AntitoneOn f (Set.Icc u (u + 1)) := hm.mono hsub

  -- f is integrable on [u, u + 1] because it is monotone there.
  have hf : Integrable u (u + 1) f :=
    t6_1_8 u (u + 1) huub f (Or.inr hmono)

  -- The endpoints u and u + 1 both belong to [u, u + 1].
  have hl : u ∈ Set.Icc u (u + 1) := Set.mem_Icc.mpr ⟨le_rfl, huub⟩
  have hr : u + 1 ∈ Set.Icc u (u + 1) := Set.mem_Icc.mpr ⟨huub, le_rfl⟩

  -- On [u, u + 1], f is at least its value at the right endpoint.
  have hlow : ∀ x ∈ Set.Icc u (u + 1), (fun _ => f (u + 1)) x ≤ f x := by
    intro x hx
    show f (u + 1) ≤ f x
    exact hmono hx hr (Set.mem_Icc.mp hx).2

  -- On [u, u + 1], f is at most its value at the left endpoint.
  have hupp : ∀ x ∈ Set.Icc u (u + 1), f x ≤ (fun _ => f u) x := by
    intro x hx
    show f x ≤ f u
    exact hmono hl hx (Set.mem_Icc.mp hx).1

  -- The constant function f (u + 1) is integrable with integral f (u + 1) * ((u + 1) - u).
  have hC1 := tII_2_0 u (u + 1) (f (u + 1)) huub

  -- The constant function f u is integrable with integral f u * ((u + 1) - u).
  have hC2 := tII_2_0 u (u + 1) (f u) huub

  -- The integral of the constant f (u + 1) equals f (u + 1).
  have hlowEq : integral u (u + 1) (fun _ => f (u + 1)) = f (u + 1) := by
    rw [hC1.2]
    ring

  -- The integral of the constant f u equals f u.
  have huppEq : integral u (u + 1) (fun _ => f u) = f u := by
    rw [hC2.2]
    ring

  -- Comparison with the lower constant gives the lower bound for the integral of f.
  have hlowInt : integral u (u + 1) (fun _ => f (u + 1)) ≤ integral u (u + 1) f :=
    t6_4_6 u (u + 1) huub f (fun _ => f (u + 1)) hf hC1.1 hlow

  -- Comparison with the upper constant gives the upper bound for the integral of f.
  have huppInt : integral u (u + 1) f ≤ integral u (u + 1) (fun _ => f u) :=
    t6_4_6 u (u + 1) huub (fun _ => f u) f hC2.1 hf hupp

  -- Combine the comparisons with the constant integrals.
  refine ⟨hf, ?_, ?_⟩
  · linarith
  · linarith
end P_tII_3_10b
alias tII_3_10b := P_tII_3_10b.tII_3_10b

/- II.3.10a: Integral and partial sums -/
namespace P_tII_3_10a
theorem tII_3_10a (f : ℝ → ℝ) (hm : AntitoneOn f (Set.Ici 1)) (n : ℕ) : ∑ k ∈ Finset.range n, f ((k : ℝ) + 2) ≤ integral 1 ((n : ℝ) + 1) f ∧ integral 1 ((n : ℝ) + 1) f ≤ ∑ k ∈ Finset.range n, f ((k : ℝ) + 1) := by
  induction n with
  | zero =>
      -- The integral over the degenerate interval [1, 1] is zero, and both sums are empty.
      have hz := t6_4_5e 1 f
      constructor <;> simp [hz.2]
  | succ n ih =>
      obtain ⟨ihlow, ihupp⟩ := ih
      -- The natural number n is nonnegative as a real number.
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      -- The left endpoint x = n + 1 is at least 1.
      have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      -- The right endpoint x + 1 is at least 1 and at least x.
      have h1x2 : (1 : ℝ) ≤ (n : ℝ) + 1 + 1 := by linarith
      have hxle : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + 1 := by linarith
      -- Rewrite the cast of n + 1 as n + 1 throughout the goal.
      have e1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [e1]
      -- The function is antitone on the whole interval [1, n + 2], so it is integrable there.
      have hmono :
          MonotoneOn f (Set.Icc 1 ((n : ℝ) + 1 + 1)) ∨
            AntitoneOn f (Set.Icc 1 ((n : ℝ) + 1 + 1)) := by
        right
        intro x hx y hy hxy
        exact hm (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
      -- Integrability on the whole interval from monotonicity.
      have hwhole : Integrable 1 ((n : ℝ) + 1 + 1) f :=
        t6_1_8 1 ((n : ℝ) + 1 + 1) h1x2 f hmono
      -- Splitting the integral at x = n + 1 gives the difference of the two pieces.
      have hsplit := tII_3_5a 1 ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) hx1 hxle f hwhole
      obtain ⟨_, _, hdiff⟩ := hsplit
      -- On the last unit interval the integral lies between the endpoint values of f.
      have hunit := tII_3_10b f hm ((n : ℝ) + 1) hx1
      obtain ⟨_, hlow, hupp⟩ := hunit
      -- The lower sum gains the term f(n + 2), which is the same point as f(n + 1 + 1).
      have h2 : (n : ℝ) + 2 = (n : ℝ) + 1 + 1 := by ring
      have hsumlow :
          (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) + 2)) =
            (∑ k ∈ Finset.range n, f ((k : ℝ) + 2)) + f ((n : ℝ) + 1 + 1) := by
        rw [Finset.sum_range_succ, h2]
      -- The upper sum gains the term f(n + 1).
      have hsumupp :
          (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) + 1)) =
            (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) + f ((n : ℝ) + 1) := by
        rw [Finset.sum_range_succ]
      -- Lower bound: the old lower sum plus the new term is at most the full integral.
      -- Uses the induction hypothesis, the endpoint bound, and the splitting identity.
      have hlowerbound :
          (∑ k ∈ Finset.range n, f ((k : ℝ) + 2)) + f ((n : ℝ) + 1 + 1) ≤
            integral 1 ((n : ℝ) + 1 + 1) f := by
        linarith
      -- Upper bound: the full integral is at most the old upper sum plus the new term.
      -- Uses the induction hypothesis, the endpoint bound, and the splitting identity.
      have hupperbound :
          integral 1 ((n : ℝ) + 1 + 1) f ≤
            (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) + f ((n : ℝ) + 1) := by
        linarith
      -- Combine the two bounds with the partial sum identities.
      constructor
      · linarith [hsumlow, hlowerbound]
      · linarith [hsumupp, hupperbound]
end P_tII_3_10a
alias tII_3_10a := P_tII_3_10a.tII_3_10a

/- II.3.10: Integral test for series -/
namespace P_tII_3_10
lemma tII_3_10_integral_self (a : ℝ) (f : ℝ → ℝ)
    (hf : Integrable a a f) : integral a a f = 0 := by
  -- A constant function is integrable on the degenerate interval.
  have hconst := tII_2_0 a a (f a) le_rfl
  -- The constant function is bounded above by f at the only point.
  have hle : integral a a (fun _ => f a) ≤ integral a a f :=
    t6_4_6 a a le_rfl f (fun _ => f a) hf hconst.1
      (by
        intro x hx
        have hx' : x = a := le_antisymm hx.2 hx.1
        subst x
        rfl)
  -- The function f is bounded above by that constant at the only point.
  have hge : integral a a f ≤ integral a a (fun _ => f a) :=
    t6_4_6 a a le_rfl (fun _ => f a) f hconst.1 hf
      (by
        intro x hx
        have hx' : x = a := le_antisymm hx.2 hx.1
        subst x
        rfl)
  -- Both integrals agree with the constant integral.
  rw [hconst.2] at hle hge
  have heq : integral a a f = (f a) * (a - a) :=
    le_antisymm hge hle
  simpa using heq

lemma tII_3_10_integral_mono (f : ℝ → ℝ)
    (h0 : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hm : AntitoneOn f (Set.Ici 1))
    {b c : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) :
    integral 1 b f ≤ integral 1 c f := by
  -- The function is integrable on both intervals.
  have hIb : Integrable 1 b f :=
    t6_1_8 1 b hb f (Or.inr (by
      intro x hx y hy hxy
      exact hm hx.1 hy.1 hxy))
  have hIc : Integrable 1 c f :=
    t6_1_8 1 c (le_trans hb hbc) f (Or.inr (by
      intro x hx y hy hxy
      exact hm hx.1 hy.1 hxy))
  -- Equal endpoints give equal integrals.
  by_cases heq : b = c
  · subst c
    exact le_rfl
  -- Distinct ordered endpoints are strictly ordered.
  have hbc' : b < c := lt_of_le_of_ne hbc heq
  -- If b is above 1, split the interval at b.
  by_cases hb' : 1 < b
  · have hsplit : Integrable 1 b f ∧ Integrable b c f :=
      (t6_4_5 1 c b (by linarith) hbc' f).1.1 hIc
    have hadd : integral 1 c f = integral 1 b f + integral b c f :=
      (t6_4_5 1 c b (by linarith) hbc' f).2 hIc
    -- Nonnegativity makes the added interval's integral nonnegative.
    have hzero := tII_2_0 b c 0 hbc
    have hpos : integral b c (fun _ => 0) ≤ integral b c f :=
      t6_4_6 b c hbc f (fun _ => 0) hsplit.2 hzero.1
        (by
          intro x hx
          exact h0 x (le_trans hb hx.1))
    rw [hzero.2] at hpos
    rw [hadd]
    linarith
  · -- If b is not above 1, it equals 1.
    have hbEq : b = 1 := le_antisymm (le_of_not_gt hb') hb
    subst b
    -- The integral on the degenerate interval is zero.
    have hself : integral 1 1 f = 0 :=
      tII_3_10_integral_self 1 f hIb
    -- Nonnegativity bounds the integral on [1,c] below.
    have hzero := tII_2_0 1 c 0 (le_trans hb hbc)
    have hpos : integral 1 c (fun _ => 0) ≤ integral 1 c f :=
      t6_4_6 1 c (le_trans hb hbc) f (fun _ => 0) hIc hzero.1
        (by
          intro x hx
          exact h0 x hx.1)
    rw [hzero.2] at hpos
    rw [hself]
    simpa using hpos

lemma tII_3_10_sum_succ (f : ℝ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) + 1)) =
      f 1 + ∑ k ∈ Finset.range n, f ((k : ℝ) + 2) := by
  -- Split off the first term, then move it to the front.
  rw [Finset.sum_range_succ', add_comm]
  -- Match the first term, then the remaining summands.
  congr 1
  · norm_num
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    push_cast
    ring

theorem tII_3_10 (f : ℝ → ℝ) (h0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hm : AntitoneOn f (Set.Ici 1)) : Conv (fun n : ℕ => f ((n : ℝ) + 1)) ↔ ∃ l, ImpInt 1 f l := by
  -- Every term of the series is nonnegative.
  have hnonneg : ∀ n : ℕ, 0 ≤ f ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact h0 _ (by linarith)
  -- The function is integrable on every interval beginning at 1.
  have hI : ∀ b, 1 ≤ b → Integrable 1 b f := by
    intro b hb
    exact t6_1_8 1 b hb f (Or.inr (by
      intro x hx y hy hxy
      exact hm hx.1 hy.1 hxy))
  -- The integral criterion reduces the result to boundedness.
  have hcriterion := tII_3_3 1 f hI h0
  constructor
  · intro hconv
    -- Convergence bounds all partial sums.
    obtain ⟨K, hK⟩ :=
      (tII_1_8 (fun n : ℕ => f ((n : ℝ) + 1)) hnonneg).1 hconv
    -- It suffices to bound the integrals over [1, b] uniformly.
    apply hcriterion.2
    refine ⟨K, fun b hb => ?_⟩
    -- Pick a natural number N beyond b.
    obtain ⟨N, hN⟩ := exists_nat_ge b
    have hbc : b ≤ (N : ℝ) + 1 := by linarith
    -- The integral is monotone in the upper endpoint.
    have hmono := tII_3_10_integral_mono f h0 hm hb hbc
    -- The integral up to N + 1 is at most the partial sum of length N.
    have hA := (tII_3_10a f hm N).2
    -- The partial sum is at most K.
    have hKN : ∑ k ∈ Finset.range N, f ((k : ℝ) + 1) ≤ K := hK N
    linarith
  · intro hex
    obtain ⟨l, hl⟩ := hex
    -- The integral criterion gives a uniform bound on the integrals.
    obtain ⟨K, hK⟩ := hcriterion.1 ⟨l, hl⟩
    -- Show the partial sums are bounded by f 1 + |K|.
    apply (tII_1_8 (fun n : ℕ => f ((n : ℝ) + 1)) hnonneg).2
    refine ⟨f 1 + |K|, fun m => ?_⟩
    show ∑ k ∈ Finset.range m, f ((k : ℝ) + 1) ≤ f 1 + |K|
    rcases m with _ | n
    · -- The empty sum is zero, and f 1 is nonnegative.
      rw [Finset.sum_range_zero]
      linarith [abs_nonneg K, h0 1 le_rfl]
    · -- Split off the first term of the partial sum.
      rw [tII_3_10_sum_succ f n]
      -- The remaining sum is bounded by the integral over [1, n + 1].
      have h1 := (tII_3_10a f hm n).1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      -- That integral is bounded by K.
      have h2 := hK ((n : ℝ) + 1) (by linarith)
      have h3 := le_abs_self K
      linarith
end P_tII_3_10
alias tII_3_10 := P_tII_3_10.tII_3_10

/- II.3.11: A proper integral is also an improper one -/
namespace P_tII_3_11
lemma lowerInt_same_endpoint (x : ℝ) (f : ℝ → ℝ) : lowerInt x x f = 0 := by
  -- Every partition of the degenerate interval [x, x] has point set {x}.
  have hpoints (P : Partition x x) : P.points = {x} := by
    ext y
    constructor
    · intro hy
      have hy' := P.subset y hy
      simp only [Finset.mem_singleton]
      exact le_antisymm hy'.2 hy'.1
    · intro hy
      have hy' : y = x := by simpa using hy
      rw [hy']
      exact P.right_mem
  -- Every lower Darboux sum over such a partition is an empty sum, hence 0.
  have hlow (P : Partition x x) : lowerSum f P = 0 := by
    unfold lowerSum
    rw [hpoints P, Finset.erase_singleton, Finset.sum_empty]
  -- The singleton partition {x} is a partition of [x, x], so the index type is nonempty.
  let P₀ : Partition x x :=
    ⟨{x}, by simp, by simp, by
      intro y hy
      have hy' : y = x := by simpa using hy
      rw [hy']
      exact ⟨le_rfl, le_rfl⟩⟩
  haveI : Nonempty (Partition x x) := ⟨P₀⟩
  -- The supremum of a constant family of zeros is zero.
  simp [lowerInt, hlow]

lemma upperInt_same_endpoint (x : ℝ) (f : ℝ → ℝ) : upperInt x x f = 0 := by
  -- Every partition of the degenerate interval [x, x] has point set {x}.
  have hpoints (P : Partition x x) : P.points = {x} := by
    ext y
    constructor
    · intro hy
      have hy' := P.subset y hy
      simp only [Finset.mem_singleton]
      exact le_antisymm hy'.2 hy'.1
    · intro hy
      have hy' : y = x := by simpa using hy
      rw [hy']
      exact P.right_mem
  -- Every upper Darboux sum over such a partition is an empty sum, hence 0.
  have hupp (P : Partition x x) : upperSum f P = 0 := by
    unfold upperSum
    rw [hpoints P, Finset.erase_singleton, Finset.sum_empty]
  -- The singleton partition {x} is a partition of [x, x], so the index type is nonempty.
  let P₀ : Partition x x :=
    ⟨{x}, by simp, by simp, by
      intro y hy
      have hy' : y = x := by simpa using hy
      rw [hy']
      exact ⟨le_rfl, le_rfl⟩⟩
  haveI : Nonempty (Partition x x) := ⟨P₀⟩
  -- The infimum of a constant family of zeros is zero.
  simp [upperInt, hupp]

lemma integrable_same_endpoint (x : ℝ) (f : ℝ → ℝ) : Integrable x x f := by
  -- The function is bounded on the one-point interval [x, x], by the bound |f x|.
  have hbdd : BddOn x x f := by
    refine ⟨|f x|, ?_⟩
    intro y hy
    have hy' : y = x := le_antisymm hy.2 hy.1
    simp [hy']
  -- Lower and upper integrals both vanish, so they agree.
  have hl : lowerInt x x f = 0 := lowerInt_same_endpoint x f
  have hu : upperInt x x f = 0 := upperInt_same_endpoint x f
  exact ⟨hbdd, by rw [hl, hu]⟩

theorem tII_3_11 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : Integrable a b f) : ImpIntL a b f (integral a b f) := by
  -- Choose a bound for the function on the whole interval.
  obtain ⟨K, hKbound⟩ := hf.1
  have hK : 0 ≤ K := by
    have h := hKbound a ⟨le_rfl, le_of_lt hab⟩
    linarith [abs_nonneg (f a)]
  -- Every truncated interval [c, b] is integrable, including the degenerate endpoint.
  constructor
  · intro c hac hcb
    by_cases hcb' : c = b
    · rw [hcb']
      exact integrable_same_endpoint b f
    · have hcb'' : c < b := lt_of_le_of_ne hcb hcb'
      have hsplit := t6_4_5 a b c hac hcb'' f
      exact (hsplit.1.mp hf).2
  · intro ε hε
    -- Choose a positive distance d from a, small enough for the bound K.
    let d := min ((b - a) / 2) (ε / (2 * (K + 1)))
    have hden : 0 < 2 * (K + 1) := by linarith
    have hdpos : 0 < d := by
      show 0 < min ((b - a) / 2) (ε / (2 * (K + 1)))
      apply lt_min
      · linarith
      · exact div_pos hε hden
    have hdleft : d ≤ (b - a) / 2 := min_le_left _ _
    have hdright : d ≤ ε / (2 * (K + 1)) := min_le_right _ _
    refine ⟨a + d, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro c hac hca
      have hcb : c < b := by linarith
      -- Split the proper integral at c.
      have hsplit := t6_4_5 a b c hac hcb f
      have hIntAC : Integrable a c f := (hsplit.1.mp hf).1
      have hboundAC : ∀ x ∈ Set.Icc a c, |f x| ≤ K := by
        intro x hx
        exact hKbound x ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩
      -- The integral from a to c is bounded by K times the length c - a.
      have hdiff : |integral a c f| ≤ K * (c - a) := by
        have h6 := t6_5_6a a c K (le_of_lt hac) f hIntAC hboundAC
        have h := h6 a ⟨le_rfl, le_of_lt hac⟩ c ⟨le_of_lt hac, le_rfl⟩
        have hzero : integral a a f = 0 := by
          unfold integral
          exact lowerInt_same_endpoint a f
        rw [hzero, sub_zero, abs_of_pos (sub_pos.mpr hac)] at h
        exact h
      -- Since c - a is at most d, the bound K * (c - a) is at most ε / 2.
      have hcd : c - a ≤ d := by linarith
      have hsmall : K * (c - a) ≤ ε / 2 := by
        have h1 : K * (c - a) ≤ K * (ε / (2 * (K + 1))) :=
          mul_le_mul_of_nonneg_left (le_trans hcd hdright) hK
        have h2 : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hden]
          nlinarith
        linarith
      -- The split identity identifies the error with the short initial integral.
      have hsplitInt := hsplit.2 hf
      have herr : integral c b f - integral a b f = -integral a c f := by
        rw [hsplitInt]
        ring
      rw [herr, abs_neg]
      exact lt_of_le_of_lt (le_trans hdiff hsmall) (by linarith)
end P_tII_3_11
alias tII_3_11 := P_tII_3_11.tII_3_11

/- II.3.12a: A decreasing function with limit zero is not negative -/
namespace P_tII_3_12a
theorem tII_3_12a (a : ℝ) (g g' : ℝ → ℝ) (hg : ∀ x, a ≤ x → HasDer (Set.Ici a) g x (g' x)) (hm : ∀ x, a ≤ x → g' x ≤ 0) (h0 : ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ x, B ≤ x → |g x| < ε) : (∀ x y, a ≤ x → x ≤ y → g y ≤ g x) ∧ ∀ x, a ≤ x → 0 ≤ g x := by
  -- g is continuous on [a, ∞), since it has a derivative there (within [a, ∞)).
  have hcont : ContinuousOn g (Set.Ici a) := by
    intro x hx
    have hx' : a ≤ x := hx
    exact ((t4_1_0w (Set.Ici a) g x (g' x)).mp (hg x hx')).continuousWithinAt
  -- At interior points (x > a), g is differentiable with derivative g' x.
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici a)) := by
    intro x hx
    have hx' : a ≤ x := interior_subset hx
    have hd := (t4_1_0w (Set.Ici a) g x (g' x)).mp (hg x hx')
    have hA : HasDerivAt g (g' x) x := hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
    exact hA.differentiableAt.differentiableWithinAt
  -- The derivative is nonpositive at interior points, by hm.
  have hderiv : ∀ x ∈ interior (Set.Ici a), deriv g x ≤ 0 := by
    intro x hx
    have hx' : a ≤ x := interior_subset hx
    have hd := (t4_1_0w (Set.Ici a) g x (g' x)).mp (hg x hx')
    have hA : HasDerivAt g (g' x) x := hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
    rw [hA.deriv]
    exact hm x hx'
  -- A continuous function with nonpositive derivative on the interior is antitone.
  have hanti : AntitoneOn g (Set.Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a) hcont hdiff hderiv
  constructor
  · -- g is decreasing on [a, ∞).
    intro x y hax hxy
    have hy : a ≤ y := le_trans hax hxy
    exact hanti (Set.mem_Ici.mpr hax) (Set.mem_Ici.mpr hy) hxy
  · -- If g x < 0, then g stays below g x, contradicting that g tends to 0.
    intro x hax
    by_contra hnot
    have hneg : g x < 0 := not_le.mp hnot
    obtain ⟨B, hBa, hB⟩ := h0 (-g x) (by linarith)
    -- Pick a point y ≥ max x B.
    have hxy : x ≤ max x B := le_max_left x B
    have hyB : B ≤ max x B := le_max_right x B
    have hay : a ≤ max x B := le_trans hax hxy
    have hgy : g (max x B) ≤ g x :=
      hanti (Set.mem_Ici.mpr hax) (Set.mem_Ici.mpr hay) hxy
    -- Since |g y| < -g x, and g y < 0, we get -g y < -g x, i.e. g y > g x: contradiction.
    have habs : |g (max x B)| < -g x := hB _ hyB
    have hyneg : g (max x B) < 0 := lt_of_le_of_lt hgy hneg
    rw [abs_of_neg hyneg] at habs
    linarith
end P_tII_3_12a
alias tII_3_12a := P_tII_3_12a.tII_3_12a

/- II.3.12b: Integration by parts bounds the integral of a product -/
namespace P_tII_3_12b
theorem hasDer_neg_aux (I : Set ℝ) (f : ℝ → ℝ) (x d : ℝ)
    (h : HasDer I f x d) : HasDer I (fun y => -f y) x (-d) := by
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyx hdist
  have hquot := hh y hy hyx hdist
  have hform :
      ((-f y - -f x) / (y - x) - -d) =
        -((f y - f x) / (y - x) - d) := by
    ring
  rw [hform, abs_neg]
  exact hquot

theorem contOn_neg_aux (I : Set ℝ) (f : ℝ → ℝ)
    (hf : ContOn I f) : ContOn I (fun x => -f x) := by
  intro x hx ε hε
  obtain ⟨δ, hδ, hlim⟩ := hf x hx ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  show |(-f y) - (-f x)| < ε
  have hval : |(-f y) - (-f x)| = |f y - f x| := by
    have h2 : (-f y) - (-f x) = -(f y - f x) := by ring
    rw [h2, abs_neg]
  rw [hval]
  exact hlim y hy hdist

theorem tII_3_12b (a K : ℝ) (F f g g' : ℝ → ℝ) (hF : ∀ x, a ≤ x → HasDer (Set.Ici a) F x (f x)) (hf : ContOn (Set.Ici a) f) (hK : ∀ x, a ≤ x → |F x| ≤ K) (hg : ∀ x, a ≤ x → HasDer (Set.Ici a) g x (g' x)) (hg' : ContOn (Set.Ici a) g') (hm : ∀ x, a ≤ x → g' x ≤ 0) (hp : ∀ x, a ≤ x → 0 ≤ g x) (b c : ℝ) (hb : a ≤ b) (hbc : b < c) : Integrable b c (fun x => f x * g x) ∧ |integral b c (fun x => f x * g x)| ≤ 2 * K * g b := by
  -- The interval [b,c] lies within the domain [a,∞).
  have hsub : Set.Icc b c ⊆ Set.Ici a := by
    intro x hx
    exact le_trans hb hx.1
  have hac : a ≤ c := le_trans hb (le_of_lt hbc)

  -- Restrict continuity of f and g' to [b,c].
  have hfI : ContOn (Set.Icc b c) f := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub f x 0).1
      (hf x (hsub hx))
  have hg'I : ContOn (Set.Icc b c) g' := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub g' x 0).1
      (hg' x (hsub hx))

  -- Restrict the derivatives of F and g to [b,c].
  have hFder : ∀ x ∈ Set.Icc b c,
      HasDer (Set.Icc b c) F x (f x) := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub F x (f x)).2
      (hF x (hsub hx))
  have hgder : ∀ x ∈ Set.Icc b c,
      HasDer (Set.Icc b c) g x (g' x) := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub g x (g' x)).2
      (hg x (hsub hx))

  -- Derivatives give continuity of F and g on [b,c].
  have hFI : ContOn (Set.Icc b c) F := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub F x (f x)).1
      (t4_1_2 (Set.Ici a) F x (f x) (hF x (hsub hx)))
  have hgI : ContOn (Set.Icc b c) g := by
    intro x hx
    exact (t4_1_0m (Set.Ici a) (Set.Icc b c) hsub g x (g' x)).1
      (t4_1_2 (Set.Ici a) g x (g' x) (hg x (hsub hx)))

  -- Continuous functions are integrable on [b,c].
  have hfInt : Integrable b c f :=
    t6_1_9 b c (le_of_lt hbc) f hfI
  have hgInt : Integrable b c g :=
    t6_1_9 b c (le_of_lt hbc) g hgI
  have hFInt : Integrable b c F :=
    t6_1_9 b c (le_of_lt hbc) F hFI
  have hg'Int : Integrable b c g' :=
    t6_1_9 b c (le_of_lt hbc) g' hg'I

  -- The product f*g is integrable (first claim).
  have hfgInt : Integrable b c (fun x => f x * g x) :=
    t6_4_3 b c (le_of_lt hbc) f g hfInt hgInt

  -- The product F*g' is integrable.
  have hFg'Int : Integrable b c (fun x => F x * g' x) :=
    t6_4_3 b c (le_of_lt hbc) F g' hFInt hg'Int

  -- Integration by parts expresses the integral of f*g.
  have hIBP :
      integral b c (fun x => f x * g x) =
        F c * g c - F b * g b -
          integral b c (fun x => F x * g' x) :=
    t6_6_1 b c hbc F g f g' hFder hgder hfInt hg'Int

  -- The negative of g' is integrable and the negative of g is continuous.
  have hnegG'Int : Integrable b c (fun x => -g' x) :=
    t6_1_9 b c (le_of_lt hbc) (fun x => -g' x)
      (contOn_neg_aux (Set.Icc b c) g' hg'I)
  have hnegGI : ContOn (Set.Icc b c) (fun x => -g x) :=
    contOn_neg_aux (Set.Icc b c) g hgI

  -- Fundamental theorem: the integral of -g' equals (-g c) - (-g b).
  -- The negative of g has derivative -g' at points of (b,c).
  have hd : ∀ x ∈ Set.Ioo b c,
      HasDer (Set.Icc b c) (fun y => -g y) x (-g' x) := by
    intro x hx
    exact hasDer_neg_aux (Set.Icc b c) g x (g' x)
      (hgder x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hFTC : integral b c (fun x => -g' x) = (-g c) - (-g b) :=
    t6_5_1 b c hbc (fun x => -g' x) (fun x => -g x) hnegG'Int hnegGI hd

  -- Bound |F c * g c| by K * g c, using g c ≥ 0 and |F c| ≤ K.
  have hgc0 : 0 ≤ g c := hp c hac
  have hgb0 : 0 ≤ g b := hp b hb
  have hA : |F c * g c| ≤ K * g c := by
    rw [abs_mul, abs_of_nonneg hgc0]
    exact mul_le_mul_of_nonneg_right (hK c hac) hgc0

  -- Bound |F b * g b| by K * g b, using g b ≥ 0 and |F b| ≤ K.
  have hB : |F b * g b| ≤ K * g b := by
    rw [abs_mul, abs_of_nonneg hgb0]
    exact mul_le_mul_of_nonneg_right (hK b hb) hgb0

  -- Pointwise bound |F x * g' x| ≤ K * (-g' x) on [b,c].
  have hpt : ∀ x ∈ Set.Icc b c, |F x * g' x| ≤ K * (-g' x) := by
    intro x hx
    have hax : a ≤ x := le_trans hb hx.1
    rw [abs_mul, abs_of_nonpos (hm x hax)]
    exact mul_le_mul_of_nonneg_right (hK x hax) (neg_nonneg.mpr (hm x hax))

  -- Integrability facts for the comparison of integrals.
  have hK2Int : Integrable b c (fun x => K * (-g' x)) :=
    (t6_4_1b b c K (le_of_lt hbc) (fun x => -g' x) hnegG'Int).1
  have hAbsInt : Integrable b c (fun x => |F x * g' x|) :=
    (t6_4_8 b c (le_of_lt hbc) (fun x => F x * g' x) hFg'Int).1

  -- Scalar multiple rule and the value of the integral of -g'.
  have hK2 : integral b c (fun x => K * (-g' x)) =
      K * integral b c (fun x => -g' x) :=
    (t6_4_1b b c K (le_of_lt hbc) (fun x => -g' x) hnegG'Int).2
  rw [hFTC] at hK2

  -- Bound the integral of F * g' in absolute value by K * (g b - g c).
  have hC : |integral b c (fun x => F x * g' x)| ≤ K * ((-g c) - (-g b)) := by
    have h1 : |integral b c (fun x => F x * g' x)| ≤
        integral b c (fun x => |F x * g' x|) :=
      (t6_4_8 b c (le_of_lt hbc) (fun x => F x * g' x) hFg'Int).2
    have h2 : integral b c (fun x => |F x * g' x|) ≤
        integral b c (fun x => K * (-g' x)) :=
      t6_4_6 b c (le_of_lt hbc) (fun x => K * (-g' x)) (fun x => |F x * g' x|)
        hK2Int hAbsInt hpt
    linarith

  -- Combine the three bounds using the integration by parts identity.
  refine ⟨hfgInt, ?_⟩
  rw [hIBP]
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  obtain ⟨hC1, hC2⟩ := abs_le.mp hC
  rw [abs_le]
  constructor <;> linarith
end P_tII_3_12b
alias tII_3_12b := P_tII_3_12b.tII_3_12b

/- II.3.12: Dirichlet's test for improper integrals -/
namespace P_tII_3_12
theorem tII_3_12 (a K : ℝ) (F f g g' : ℝ → ℝ) (hF : ∀ x, a ≤ x → HasDer (Set.Ici a) F x (f x)) (hf : ContOn (Set.Ici a) f) (hK : ∀ x, a ≤ x → |F x| ≤ K) (hg : ∀ x, a ≤ x → HasDer (Set.Ici a) g x (g' x)) (hg' : ContOn (Set.Ici a) g') (hm : ∀ x, a ≤ x → g' x ≤ 0) (h0 : ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ x, B ≤ x → |g x| < ε) : ∃ l, ImpInt a (fun x => f x * g x) l := by
  -- The function g is nonnegative and nonincreasing on the tail.
  have hmono := tII_3_12a a g g' hg hm h0
  have hpos : ∀ x, a ≤ x → 0 ≤ g x := hmono.2
  -- The bound K is nonnegative.
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (F a)) (hK a le_rfl)
  -- The product is integrable on every bounded interval starting at a.
  have hI : ∀ b, a ≤ b → Integrable a b (fun x => f x * g x) := by
    intro b hab
    by_cases heq : b = a
    · subst b
      exact (t6_4_5e a (fun x => f x * g x)).1
    · have hab' : a < b := lt_of_le_of_ne hab (Ne.symm heq)
      exact (tII_3_12b a K F f g g' hF hf hK hg hg' hm hpos a b le_rfl hab').1
  -- A sufficiently small tail value of g makes every tail interval integral small.
  have hcrit : ∀ ε > 0, ∃ B, a ≤ B ∧ ∀ b c, B ≤ b → b ≤ c →
      |integral b c (fun x => f x * g x)| < ε := by
    intro ε hε
    have hden : 0 < 2 * K + 1 := by nlinarith
    obtain ⟨B, hB, hsmall⟩ := h0 (ε / (2 * K + 1)) (by positivity)
    refine ⟨B, hB, ?_⟩
    intro b c hBb hbc
    by_cases heq : b = c
    · subst c
      have hzero : integral b b (fun x => f x * g x) = 0 :=
        (t6_4_5e b (fun x => f x * g x)).2
      rw [hzero]
      simpa using hε
    · have hbc' : b < c := lt_of_le_of_ne hbc heq
      have hbound := (tII_3_12b a K F f g g' hF hf hK hg hg' hm hpos b c
        (le_trans hB hBb) hbc').2
      have hgb : g b < ε / (2 * K + 1) :=
        (abs_lt.mp (hsmall b hBb)).2
      have hmul : 2 * K * g b ≤ 2 * K * (ε / (2 * K + 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hgb) (by positivity)
      have hfac : 2 * K * (ε / (2 * K + 1)) < ε := by
        field_simp [ne_of_gt hden]
        nlinarith
      exact lt_of_le_of_lt (le_trans hbound hmul) hfac
  -- The Cauchy criterion for improper integrals gives convergence.
  exact (tII_3_5 a (fun x => f x * g x) hI).2 hcrit
end P_tII_3_12
alias tII_3_12 := P_tII_3_12.tII_3_12

/- II.3.13a: Integrals of nonnegative functions near a singular point -/
namespace P_tII_3_13a
theorem integral_antitone_aux (a b c d : ℝ) (hca : a < c) (hcd : c ≤ d)
    (hdb : d ≤ b) (f : ℝ → ℝ)
    (hf : ∀ c, a < c → c ≤ b → Integrable c b f)
    (h0 : ∀ x, a < x → x ≤ b → 0 ≤ f x) :
    integral d b f ≤ integral c b f := by
  -- Splitting the integral at d expresses it as the two subinterval integrals.
  have hsplit := tII_3_5a c d b hcd hdb f (hf c hca (le_trans hcd hdb))
  rcases hsplit with ⟨hcdInt, _, hsplitEq⟩
  -- The constant zero function is integrable on [c, d] with integral 0.
  have hconst := tII_2_0 c d 0 hcd
  rcases hconst with ⟨hconstInt, hconstEq⟩
  -- The function f is nonnegative on [c, d].
  have hnonneg : ∀ x ∈ Set.Icc c d, (fun _ : ℝ => (0:ℝ)) x ≤ f x := by
    intro x hx
    exact h0 x (lt_of_lt_of_le hca hx.1) (le_trans hx.2 hdb)
  -- Comparison: the integral of zero is at most the integral of f on [c, d].
  have hcompare : integral c d (fun _ : ℝ => (0:ℝ)) ≤ integral c d f :=
    t6_4_6 c d hcd f (fun _ : ℝ => (0:ℝ)) hcdInt hconstInt hnonneg
  -- Hence the subinterval integral of f is nonnegative.
  have harea : 0 ≤ integral c d f := by
    rw [hconstEq] at hcompare
    linarith
  -- Subtracting this nonnegative piece gives the claimed ordering.
  linarith [hsplitEq]

theorem tII_3_13a (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ∀ c, a < c → c ≤ b → Integrable c b f) (h0 : ∀ x, a < x → x ≤ b → 0 ≤ f x) : (∃ l, ImpIntL a b f l) ↔ ∃ K : ℝ, ∀ c, a < c → c ≤ b → integral c b f ≤ K := by
  constructor
  · rintro ⟨l, hlim⟩
    rcases hlim with ⟨_, hlimit⟩
    -- Convergence within one unit bounds all integrals sufficiently near a.
    rcases hlimit 1 (by norm_num) with ⟨c₀, hac₀, hc₀b, hnear⟩
    -- A single bound covers both the nearby integrals and the rest.
    refine ⟨max (l + 1) (integral c₀ b f), ?_⟩
    intro c hac hcb
    rcases lt_or_ge c c₀ with hcc₀ | hc₀c
    · -- The limit estimate bounds the integral when c is near a.
      have hdiff : integral c b f - l < 1 :=
        (abs_lt.mp (hnear c hac (le_of_lt hcc₀))).2
      have hbound : integral c b f ≤ l + 1 := by
        linarith
      exact le_trans hbound (le_max_left _ _)
    · -- Monotonicity bounds every remaining integral by the value at c₀.
      have hmono :=
        integral_antitone_aux a b c₀ c hac₀ hc₀c hcb f hf h0
      exact le_trans hmono (le_max_right _ _)
  · rintro ⟨K, hK⟩
    -- Collect all truncated integral values into a set.
    let S : Set ℝ := {y | ∃ c, a < c ∧ c ≤ b ∧ y = integral c b f}
    -- The value at b belongs to this set.
    have hSNonempty : S.Nonempty := by
      refine ⟨integral b b f, ?_⟩
      exact ⟨b, hab, le_rfl, rfl⟩
    -- The assumed bound makes the set bounded above.
    have hSBounded : BddAbove S := by
      refine ⟨K, ?_⟩
      intro y hy
      rcases hy with ⟨c, hac, hcb, rfl⟩
      exact hK c hac hcb
    -- For any ε > 0, some truncated value lies within ε of the supremum.
    have hSupApproach (ε : ℝ) (hε : 0 < ε) :
        ∃ d, a < d ∧ d ≤ b ∧ sSup S - ε < integral d b f := by
      have hlt : sSup S - ε < sSup S := by
        linarith
      obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hSNonempty hlt
      obtain ⟨d, had, hdb, rfl⟩ := hyS
      exact ⟨d, had, hdb, hylt⟩
    -- Assemble the improper integral statement with limit sSup S.
    refine ⟨sSup S, ?_⟩
    unfold ImpIntL
    refine ⟨hf, ?_⟩
    intro ε hε
    obtain ⟨d, had, hdb, hnearSup⟩ := hSupApproach ε hε
    refine ⟨d, had, hdb, ?_⟩
    intro c hac hcd
    -- Monotonicity transfers the nearby lower bound at d to c.
    have hmono := integral_antitone_aux a b c d hac hcd hdb f hf h0
    have hlower : sSup S - ε < integral c b f := lt_of_lt_of_le hnearSup hmono
    -- Membership in S gives the upper bound by the supremum.
    have hupper : integral c b f ≤ sSup S :=
      le_csSup hSBounded ⟨c, hac, le_trans hcd hdb, rfl⟩
    apply abs_lt.mpr
    constructor <;> linarith
end P_tII_3_13a
alias tII_3_13a := P_tII_3_13a.tII_3_13a

/- II.3.13: Comparison test near a singular point -/
namespace P_tII_3_13
theorem tII_3_13 (a b : ℝ) (hab : a < b) (f g : ℝ → ℝ) (hf : ∀ c, a < c → c ≤ b → Integrable c b f) (h : ∀ x, a < x → x ≤ b → 0 ≤ f x ∧ f x ≤ g x) (hg : ∃ l, ImpIntL a b g l) : ∃ l, ImpIntL a b f l := by
  -- Unpack the convergent improper integral of g.
  rcases hg with ⟨l, hgl⟩
  -- The comparison hypotheses make g nonnegative on the interval.
  have hg_nonneg : ∀ x, a < x → x ≤ b → 0 ≤ g x := by
    intro x hax hxb
    exact le_trans (h x hax hxb).1 (h x hax hxb).2
  -- Convergence of the improper integral of g bounds all its truncated integrals.
  have hg_bound : ∃ K : ℝ, ∀ c, a < c → c ≤ b → integral c b g ≤ K :=
    (tII_3_13a a b hab g hgl.1 hg_nonneg).mp ⟨l, hgl⟩
  rcases hg_bound with ⟨K, hK⟩
  -- On every truncated interval [c, b], the integral of f is at most that of g.
  have hf_bound : ∃ K : ℝ, ∀ c, a < c → c ≤ b → integral c b f ≤ K := by
    refine ⟨K, ?_⟩
    intro c hac hcb
    -- Pointwise comparison of f and g on [c, b].
    have hfg : ∀ x ∈ Set.Icc c b, f x ≤ g x := by
      intro x hx
      exact (h x (lt_of_lt_of_le hac hx.1) hx.2).2
    calc
      integral c b f ≤ integral c b g :=
        t6_4_6 c b hcb g f (hgl.1 c hac hcb) (hf c hac hcb) hfg
      _ ≤ K := hK c hac hcb
  -- Nonnegativity of f and its bounded truncated integrals give convergence.
  have hf_nonneg : ∀ x, a < x → x ≤ b → 0 ≤ f x := by
    intro x hax hxb
    exact (h x hax hxb).1
  exact (tII_3_13a a b hab f hf hf_nonneg).mpr hf_bound
end P_tII_3_13
alias tII_3_13 := P_tII_3_13.tII_3_13

/- II.3.14a: Cauchy's criterion near a singular point -/
namespace P_tII_3_14a
theorem tII_3_14a (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ∀ c, a < c → c ≤ b → Integrable c b f) : (∃ l, ImpIntL a b f l) ↔ ∀ ε > 0, ∃ c₀, a < c₀ ∧ c₀ ≤ b ∧ ∀ c d, a < c → c ≤ d → d ≤ c₀ → |integral c d f| < ε := by
  constructor
  · -- Forward direction: the tails are close to the limit, so differences of tails are small.
    rintro ⟨l, hl⟩
    unfold ImpIntL at hl
    obtain ⟨_, hlim⟩ := hl
    intro ε hε
    obtain ⟨c₀, hac₀, hc₀b, hclose⟩ := hlim (ε / 2) (by linarith)
    refine ⟨c₀, hac₀, hc₀b, ?_⟩
    intro c d hac hcd hdc₀
    -- Both endpoints lie in the window where the tail integrals are within ε/2 of l.
    have hdb : d ≤ b := le_trans hdc₀ hc₀b
    have hcb : c ≤ b := le_trans hcd hdb
    have hcc : |integral c b f - l| < ε / 2 := hclose c hac (le_trans hcd hdc₀)
    have hdd : |integral d b f - l| < ε / 2 := hclose d (lt_of_lt_of_le hac hcd) hdc₀
    -- Additivity of the integral: the piece [c, d] is the difference of the two tails.
    obtain ⟨_, _, hid⟩ := tII_3_5a c d b hcd hdb f (hf c hac hcb)
    have hsplit : integral c d f = integral c b f - integral d b f := by
      linarith
    have htri := abs_sub_le (integral c b f) l (integral d b f)
    have hsym : |l - integral d b f| = |integral d b f - l| := abs_sub_comm l (integral d b f)
    rw [hsplit]
    linarith
  · -- Backward direction: build the limit from a Cauchy sequence of tail integrals.
    intro hcrit
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ n : ℕ, x n = a + (b - a) / ((n : ℝ) + 1) :=
      ⟨fun n => a + (b - a) / ((n : ℝ) + 1), fun n => rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ n : ℕ, u n = integral (x n) b f :=
      ⟨fun n => integral (x n) b f, fun n => rfl⟩

    -- Splitting: the integral over [p, q] is the difference of the tails at p and q.
    have hdiff : ∀ p q : ℝ, a < p → p ≤ q → q ≤ b →
        integral p b f - integral q b f = integral p q f := by
      intro p q hp hpq hqb
      obtain ⟨_, _, heq⟩ := tII_3_5a p q b hpq hqb f (hf p hp (le_trans hpq hqb))
      linarith

    -- Two tails starting inside the window (a, c₀] differ by less than ε.
    have htails : ∀ ε > 0, ∃ c₀, a < c₀ ∧ c₀ ≤ b ∧ ∀ p q, a < p → p ≤ c₀ → a < q → q ≤ c₀ → |integral p b f - integral q b f| < ε := by
      intro ε hε
      obtain ⟨c₀, hac₀, hc₀b, hsmall⟩ := hcrit ε hε
      refine ⟨c₀, hac₀, hc₀b, ?_⟩
      intro p q hp hpc hq hqc
      rcases le_total p q with hpq | hqp
      · have hqb' : q ≤ b := le_trans hqc hc₀b
        rw [hdiff p q hp hpq hqb']
        exact hsmall p q hp hpq hqc
      · have hpb' : p ≤ b := le_trans hpc hc₀b
        rw [abs_sub_comm, hdiff q p hq hqp hpb']
        exact hsmall q p hq hqp hpc

    -- Each point x n lies strictly to the right of a.
    have hxleft : ∀ n : ℕ, a < x n := by
      intro n
      rw [hx n]
      have hpos : 0 < (b - a) / ((n : ℝ) + 1) :=
        div_pos (sub_pos.mpr hab) (by positivity)
      linarith

    -- Eventually the points x n lie below any fixed point c > a.
    have heventually : ∀ c : ℝ, a < c → ∃ N : ℕ, ∀ n ≥ N, x n ≤ c := by
      intro c hc
      have hcpos : 0 < c - a := sub_pos.mpr hc
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (c - a))
      refine ⟨N, fun n hn => ?_⟩
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hdpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (b - a) / (c - a) < (n : ℝ) + 1 := by linarith
      have h2 : b - a < ((n : ℝ) + 1) * (c - a) := (div_lt_iff₀ hcpos).mp h1
      have h3 : (b - a) / ((n : ℝ) + 1) ≤ c - a := by
        rw [div_le_iff₀ hdpos]
        linarith [mul_comm ((n : ℝ) + 1) (c - a)]
      rw [hx n]
      linarith

    -- The tail integrals u n form a Cauchy sequence, by the window estimate above.
    have huCauchy : Cauchy u := by
      intro ε hε
      obtain ⟨c₀, hac₀, hc₀b, hT⟩ := htails ε hε
      obtain ⟨N, hN⟩ := heventually c₀ hac₀
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [hu m, hu n]
      exact hT (x m) (x n) (hxleft m) (hN m hm) (hxleft n) (hN n hn)

    -- A Cauchy sequence converges, so the tails u n have a limit L.
    obtain ⟨L, hL⟩ := t2_12_4 u huCauchy
    unfold Lim at hL
    refine ⟨L, ?_⟩
    unfold ImpIntL
    refine ⟨fun c hc hcb => hf c hc hcb, ?_⟩

    -- For c near a, the tail integral at c is within ε of L.
    intro ε hε
    obtain ⟨c₀, hac₀, hc₀b, hsmall⟩ := hcrit (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := hL (ε / 2) (by linarith)
    refine ⟨c₀, hac₀, hc₀b, ?_⟩
    intro c hc hcc
    obtain ⟨M, hM⟩ := heventually c hc
    have hnN : N ≤ max N M := le_max_left N M
    have hnM : M ≤ max N M := le_max_right N M
    set n := max N M with hn_def
    have hxn : x n ≤ c := hM n hnM
    have hxa : a < x n := hxleft n
    have hun : |u n - L| < ε / 2 := hN n hnN
    rw [hu n] at hun
    have hsm : |integral (x n) c f| < ε / 2 := hsmall (x n) c hxa hxn hcc
    have hcb : c ≤ b := le_trans hcc hc₀b
    have hid := hdiff (x n) c hxa hxn hcb
    have hrel : integral c b f - integral (x n) b f = -(integral (x n) c f) := by
      linarith
    have habs : |integral c b f - integral (x n) b f| < ε / 2 := by
      rw [hrel, abs_neg]
      exact hsm
    have htri := abs_sub_le (integral c b f) (integral (x n) b f) L
    linarith
end P_tII_3_14a
alias tII_3_14a := P_tII_3_14a.tII_3_14a

/- II.3.14: Absolute convergence near a singular point -/
namespace P_tII_3_14
theorem tII_3_14 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ∀ c, a < c → c ≤ b → Integrable c b f) (h : ∃ l, ImpIntL a b (fun x => |f x|) l) : ∃ l, ImpIntL a b f l := by
  -- The absolute-value function satisfies the improper Cauchy criterion.
  obtain ⟨lA, hIA⟩ := h
  have hcritA :=
    (tII_3_14a a b hab (fun x => |f x|) hIA.1).mp ⟨lA, hIA⟩
  -- The Cauchy criterion also holds for the original function.
  have hcritF : ∀ ε > 0, ∃ c₀, a < c₀ ∧ c₀ ≤ b ∧
      ∀ c d, a < c → c ≤ d → d ≤ c₀ → |integral c d f| < ε := by
    intro ε hε
    obtain ⟨c₀, hac₀, hc₀b, hbound⟩ := hcritA ε hε
    refine ⟨c₀, hac₀, hc₀b, ?_⟩
    intro c d hac hcd hd₀
    -- The interval from c to d is integrable for f.
    have hcb : c ≤ b := le_trans hcd (le_trans hd₀ hc₀b)
    have hcdInt := (tII_3_5a c d b hcd (le_trans hd₀ hc₀b) f (hf c hac hcb)).1
    -- The integral of |f| on this interval is nonnegative and bounds |integral f|.
    have hineq := (t6_4_8 c d hcd f hcdInt).2
    have hnonneg : 0 ≤ integral c d (fun x => |f x|) :=
      le_trans (abs_nonneg (integral c d f)) hineq
    -- The absolute-value Cauchy bound therefore bounds the integral of |f|.
    have hsmall := hbound c d hac hcd hd₀
    rw [abs_of_nonneg hnonneg] at hsmall
    exact lt_of_le_of_lt hineq hsmall
  -- Apply the improper Cauchy criterion to f.
  exact (tII_3_14a a b hab f hf).mpr hcritF
end P_tII_3_14
alias tII_3_14 := P_tII_3_14.tII_3_14

