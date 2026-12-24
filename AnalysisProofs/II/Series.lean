import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Sequences

/-! # Series -/

open Course
set_option linter.all false

/- II.1.0: The course's limit of a sequence agrees with Mathlib's -/
namespace P_tII_1_0
theorem tII_1_0 (a : ℕ → ℝ) (l : ℝ) : Lim a l ↔ Filter.Tendsto a Filter.atTop (nhds l) := by
  rw [Lim, Metric.tendsto_atTop]
  simp only [Real.dist_eq, Filter.eventually_atTop]
end P_tII_1_0
alias tII_1_0 := P_tII_1_0.tII_1_0

/- II.1.1: The sum of a series is unique -/
namespace P_tII_1_1
theorem tII_1_1 (a : ℕ → ℝ) (s t : ℝ) (hs : SumsTo a s) (ht : SumsTo a t) : s = t := by
  -- Unfold the definition of a series sum to obtain limits of its partial sums.
  unfold SumsTo at hs ht
  -- The limits of the same sequence are equal.
  exact t2_2_6 _ _ _ hs ht
end P_tII_1_1
alias tII_1_1 := P_tII_1_1.tII_1_1

/- II.1.2: The terms of a convergent series tend to zero -/
namespace P_tII_1_2
theorem tII_1_2 (a : ℕ → ℝ) (h : Conv a) : Lim a 0 := by
  -- Unpack the convergence hypothesis: there is a sum s of the partial sums.
  rcases h with ⟨s, hs⟩
  change Lim (fun n => ∑ k ∈ Finset.range n, a k) s at hs
  -- Fix a target error ε > 0.
  intro ε hε
  -- Half the requested error is still positive.
  have hε2 : ε / 2 > 0 := by linarith
  -- Choose N so that partial sums from N on are within ε / 2 of s.
  obtain ⟨N, hN⟩ := hs (ε / 2) hε2
  -- Show the bound for every n ≥ N.
  refine ⟨N, fun n hn => ?_⟩
  -- The partial sums at n + 1 and n are both within ε / 2 of the limit.
  have hnext :
      |(∑ k ∈ Finset.range (n + 1), a k) - s| < ε / 2 :=
    hN (n + 1) (by omega)
  have hcur :
      |(∑ k ∈ Finset.range n, a k) - s| < ε / 2 :=
    hN n hn
  -- Reversing the subtraction preserves its absolute value.
  have hrev :
      |s - (∑ k ∈ Finset.range n, a k)| < ε / 2 := by
    have heq :
        s - (∑ k ∈ Finset.range n, a k) =
          -((∑ k ∈ Finset.range n, a k) - s) := by ring
    rw [heq, abs_neg]
    exact hcur
  -- The difference of consecutive partial sums is bounded by both errors.
  have hbound :
      |(∑ k ∈ Finset.range (n + 1), a k) -
          (∑ k ∈ Finset.range n, a k)| ≤
        |(∑ k ∈ Finset.range (n + 1), a k) - s| +
          |s - (∑ k ∈ Finset.range n, a k)| :=
    abs_sub_le _ _ _
  -- Adding the two errors gives a total below ε.
  have hsmall :
      |(∑ k ∈ Finset.range (n + 1), a k) - s| +
          |s - (∑ k ∈ Finset.range n, a k)| < ε := by
    linarith
  -- So the difference of consecutive partial sums is below ε.
  have hdiff :
      |(∑ k ∈ Finset.range (n + 1), a k) -
          (∑ k ∈ Finset.range n, a k)| < ε :=
    lt_of_le_of_lt hbound hsmall
  -- The term a n is the difference of the consecutive partial sums.
  have hterm :
      a n =
        (∑ k ∈ Finset.range (n + 1), a k) -
          (∑ k ∈ Finset.range n, a k) := by
    rw [Finset.sum_range_succ]
    ring
  -- Rewrite the goal |a n - 0| < ε into the bound on the difference.
  rw [sub_zero, hterm]
  exact hdiff
end P_tII_1_2
alias tII_1_2 := P_tII_1_2.tII_1_2

/- II.1.3: Linear combinations of series -/
namespace P_tII_1_3
theorem tII_1_3 (a b : ℕ → ℝ) (s t c d : ℝ) (hs : SumsTo a s) (ht : SumsTo b t) : SumsTo (fun n => c * a n + d * b n) (c * s + d * t) := by
  -- The partial sum of the linear combination is the linear combination of the partial sums.
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, (c * a k + d * b k)) =
        c * (∑ k ∈ Finset.range n, a k) + d * (∑ k ∈ Finset.range n, b k) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  -- The partial sums of each series have the stated limits.
  change Lim (fun n => ∑ k ∈ Finset.range n, a k) s at hs
  change Lim (fun n => ∑ k ∈ Finset.range n, b k) t at ht
  -- The partial sums of the combined series are the corresponding linear combination.
  have hseq :
      (fun n => ∑ k ∈ Finset.range n, (c * a k + d * b k)) =
        (fun n => c * (∑ k ∈ Finset.range n, a k) +
          d * (∑ k ∈ Finset.range n, b k)) := by
    funext n
    exact hsum n
  -- Apply the limit rule for linear combinations.
  change Lim (fun n => ∑ k ∈ Finset.range n, (c * a k + d * b k)) (c * s + d * t)
  rw [hseq]
  exact t2_6_3
    (fun n => ∑ k ∈ Finset.range n, a k)
    (fun n => ∑ k ∈ Finset.range n, b k)
    s t c d hs ht
end P_tII_1_3
alias tII_1_3 := P_tII_1_3.tII_1_3

/- II.1.4: Finitely many terms do not matter -/
namespace P_tII_1_4
lemma sum_range_shift_identity (a : ℕ → ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range n, a (k + m)) =
      (∑ k ∈ Finset.range (n + m), a k) - ∑ k ∈ Finset.range m, a k := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- The longer unshifted sum adds the term at index n + m.
      have hfull :
          (∑ k ∈ Finset.range (n + 1 + m), a k) =
            (∑ k ∈ Finset.range (n + m), a k) + a (n + m) := by
        have hidx : n + 1 + m = n + m + 1 := by omega
        rw [hidx, Finset.sum_range_succ]
      -- The shifted sum adds the same term at index n.
      calc
        (∑ k ∈ Finset.range (n + 1), a (k + m)) =
            (∑ k ∈ Finset.range n, a (k + m)) + a (n + m) := by
              rw [Finset.sum_range_succ]
        _ = (∑ k ∈ Finset.range (n + 1 + m), a k) -
              ∑ k ∈ Finset.range m, a k := by
              rw [ih, hfull]
              ring

theorem tII_1_4 (a : ℕ → ℝ) (m : ℕ) (s : ℝ) : SumsTo a s ↔ SumsTo (fun n => a (n + m)) (s - ∑ k ∈ Finset.range m, a k) := by
  constructor
  · intro h
    change Lim (fun n => ∑ k ∈ Finset.range n, a k) s at h
    change Lim (fun n => ∑ k ∈ Finset.range n, a (k + m))
      (s - ∑ k ∈ Finset.range m, a k)
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    -- The longer partial sum is also past the convergence threshold.
    have hn' : n + m ≥ N := by omega
    -- Subtracting the fixed initial sum gives the same error.
    have hdiff :
        (∑ k ∈ Finset.range n, a (k + m)) -
            (s - ∑ k ∈ Finset.range m, a k) =
          (∑ k ∈ Finset.range (n + m), a k) - s := by
      rw [sum_range_shift_identity]
      ring
    rw [hdiff]
    exact hN (n + m) hn'
  · intro h
    change Lim (fun n => ∑ k ∈ Finset.range n, a (k + m))
      (s - ∑ k ∈ Finset.range m, a k) at h
    change Lim (fun n => ∑ k ∈ Finset.range n, a k) s
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N + m, ?_⟩
    intro n hn
    -- Removing the first m indices leaves an index beyond N.
    have hn' : n - m ≥ N := by omega
    -- This shifted index returns to n after adding m.
    have hidx : (n - m) + m = n := by omega
    -- The partial-sum errors agree at these corresponding indices.
    have hdiff :
        (∑ k ∈ Finset.range (n - m), a (k + m)) -
            (s - ∑ k ∈ Finset.range m, a k) =
          (∑ k ∈ Finset.range n, a k) - s := by
      rw [sum_range_shift_identity, hidx]
      ring
    have habs :
        |(∑ k ∈ Finset.range n, a k) - s| =
          |(∑ k ∈ Finset.range (n - m), a (k + m)) -
            (s - ∑ k ∈ Finset.range m, a k)| := by
      rw [← hdiff]
    rw [habs]
    exact hN (n - m) hn'
end P_tII_1_4
alias tII_1_4 := P_tII_1_4.tII_1_4

/- II.1.5: Cauchy's criterion for series -/
namespace P_tII_1_5
theorem tII_1_5 (a : ℕ → ℝ) : Conv a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → |∑ k ∈ Finset.Ico m n, a k| < ε := by
  constructor
  · rintro ⟨s, hs⟩
    -- The series sums to s, so its partial sums converge to s.
    have hL : Lim (fun n => ∑ k ∈ Finset.range n, a k) s := hs
    -- A convergent sequence of partial sums is Cauchy.
    have hc : Cauchy (fun n => ∑ k ∈ Finset.range n, a k) := (t2_12_5 _).mp ⟨s, hL⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, ?_⟩
    intro m n hNm hmn
    -- Splitting the first n terms at m shows the interval sum is a difference of partial sums.
    have key : ∑ k ∈ Finset.range m, a k + ∑ k ∈ Finset.Ico m n, a k = ∑ k ∈ Finset.range n, a k :=
      Finset.sum_range_add_sum_Ico a hmn
    -- The Cauchy bound controls the difference of the partial sums at m and n.
    have hclose : |(∑ k ∈ Finset.range m, a k) - (∑ k ∈ Finset.range n, a k)| < ε :=
      hN m hNm n (le_trans hNm hmn)
    -- The interval sum equals the negative of that difference.
    have hd : ∑ k ∈ Finset.Ico m n, a k = -((∑ k ∈ Finset.range m, a k) - (∑ k ∈ Finset.range n, a k)) := by
      linarith
    rw [hd, abs_neg]
    exact hclose
  · intro h
    -- The interval bounds imply that the partial sums are Cauchy.
    have hc : Cauchy (fun n => ∑ k ∈ Finset.range n, a k) := by
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, ?_⟩
      intro m hm n hn
      show |(∑ k ∈ Finset.range m, a k) - (∑ k ∈ Finset.range n, a k)| < ε
      rcases le_total m n with hmn | hnm
      · -- Case m ≤ n: the difference of partial sums is minus the interval sum from m to n.
        have key : ∑ k ∈ Finset.range m, a k + ∑ k ∈ Finset.Ico m n, a k = ∑ k ∈ Finset.range n, a k :=
          Finset.sum_range_add_sum_Ico a hmn
        have hsmall : |∑ k ∈ Finset.Ico m n, a k| < ε := hN m n hm hmn
        have hx : (∑ k ∈ Finset.range m, a k) - (∑ k ∈ Finset.range n, a k) = -(∑ k ∈ Finset.Ico m n, a k) := by
          linarith
        rw [hx, abs_neg]
        exact hsmall
      · -- Case n ≤ m: the difference of partial sums is the interval sum from n to m.
        have key : ∑ k ∈ Finset.range n, a k + ∑ k ∈ Finset.Ico n m, a k = ∑ k ∈ Finset.range m, a k :=
          Finset.sum_range_add_sum_Ico a hnm
        have hsmall : |∑ k ∈ Finset.Ico n m, a k| < ε := hN n m hn hnm
        have hx : (∑ k ∈ Finset.range m, a k) - (∑ k ∈ Finset.range n, a k) = ∑ k ∈ Finset.Ico n m, a k := by
          linarith
        rw [hx]
        exact hsmall
    -- The Cauchy criterion gives a limit for the partial sums, which is the sum of the series.
    obtain ⟨s, hs⟩ := (t2_12_5 _).mpr hc
    refine ⟨s, ?_⟩
    exact hs
end P_tII_1_5
alias tII_1_5 := P_tII_1_5.tII_1_5

/- II.1.6a: The geometric series -/
namespace P_tII_1_6a
lemma tII_1_6a_closed_form (q : ℝ) (n : ℕ) :
    (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem tII_1_6a (q : ℝ) (hq : |q| < 1) : SumsTo (fun n => q ^ n) (1 / (1 - q)) := by
  -- The hypothesis puts q strictly below one.
  have hq_lt : q < 1 := (abs_lt.mp hq).2
  -- Therefore the denominator 1 - q is positive.
  have hden : 0 < 1 - q := by linarith
  -- In particular the denominator is nonzero.
  have hne : (1 - q) ≠ 0 := ne_of_gt hden
  -- Hence q differs from one.
  have hq_ne : q ≠ 1 := ne_of_lt hq_lt
  -- The powers of q converge to zero.
  have hpow_lim : Lim (fun n => q ^ n) 0 := t2_8_1b q hq
  -- The absolute value of the denominator is positive.
  have habs : 0 < |1 - q| := abs_pos.mpr hne
  -- Unfold the definitions of the series limit and of convergence.
  unfold SumsTo Lim
  intro ε hε
  -- Choose a power bound scaled by the absolute denominator.
  obtain ⟨N, hN⟩ := hpow_lim (ε * |1 - q|) (mul_pos hε habs)
  refine ⟨N, ?_⟩
  intro n hn
  -- The power term satisfies the chosen bound.
  have hpower : |q ^ n| < ε * |1 - q| := by
    simpa only [sub_zero] using hN n hn
  -- The partial sum is (1 - q^n) / (1 - q), from the closed form times the nonzero denominator.
  have hS : ∑ k ∈ Finset.range n, q ^ k = (1 - q ^ n) / (1 - q) := by
    rw [eq_div_iff hne]
    linear_combination tII_1_6a_closed_form q n
  -- Rewrite the target in terms of the partial sum.
  show |(∑ k ∈ Finset.range n, q ^ k) - 1 / (1 - q)| < ε
  rw [hS]
  -- Combine the two fractions over the common denominator.
  rw [← sub_div]
  -- The numerator simplifies to minus the power term.
  rw [show (1 - q ^ n - 1) = -(q ^ n) by ring]
  -- Split the absolute value of the quotient.
  rw [abs_div, abs_neg]
  -- Divide the power bound by the positive absolute denominator.
  exact (div_lt_iff₀ habs).2 hpower
end P_tII_1_6a
alias tII_1_6a := P_tII_1_6a.tII_1_6a

/- II.1.6b: The geometric series diverges when the ratio is at least 1 in absolute value -/
namespace P_tII_1_6b
lemma pow_abs_ge_one (q : ℝ) (hq : 1 ≤ |q|) : ∀ n : ℕ, 1 ≤ |q| ^ n := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ]
      -- The product of the two nonnegative differences is nonnegative.
      have hprod : 0 ≤ (|q| ^ n - 1) * (|q| - 1) :=
        mul_nonneg (sub_nonneg.mpr ih) (sub_nonneg.mpr hq)
      nlinarith

theorem tII_1_6b (q : ℝ) (hq : 1 ≤ |q|) : ¬ Conv (fun n => q ^ n) := by
  intro hconv
  -- Convergence of the series forces its terms to tend to zero.
  have hlim : Lim (fun n => q ^ n) 0 := tII_1_2 (fun n => q ^ n) hconv
  -- Eventually, every term has absolute value less than one half.
  obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  -- The term at index N has absolute value at least one.
  have hlarge : 1 ≤ |q ^ N| := by
    rw [abs_pow]
    exact pow_abs_ge_one q hq N
  -- The same term has absolute value less than one half.
  have hsmall : |q ^ N| < 1 / 2 := by
    simpa using hN N le_rfl
  linarith
end P_tII_1_6b
alias tII_1_6b := P_tII_1_6b.tII_1_6b

/- II.1.7: Telescoping series -/
namespace P_tII_1_7
theorem tII_1_7 (b : ℕ → ℝ) (l : ℝ) (hb : Lim b l) : SumsTo (fun n => b n - b (n + 1)) (b 0 - l) := by
  -- The partial sums telescope: the sum of the first n differences is b 0 - b n.
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, (b k - b (k + 1))) = b 0 - b n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  -- Unfold the definitions so the goal is the epsilon-N statement for the partial sums.
  unfold SumsTo Lim
  intro ε hε
  -- Use the convergence of b to get an index N beyond which b n is within ε of l.
  obtain ⟨N, hN⟩ := hb ε hε
  refine ⟨N, ?_⟩
  intro n hn
  -- Rewrite the goal to the explicit partial-sum expression (beta-reduced).
  show |(∑ k ∈ Finset.range n, (b k - b (k + 1))) - (b 0 - l)| < ε
  -- Replace the partial sum with b 0 - b n.
  rw [hsum n]
  -- The error equals -(b n - l), whose absolute value is |b n - l|.
  have heq : b 0 - b n - (b 0 - l) = -(b n - l) := by
    ring
  rw [heq, abs_neg]
  -- Conclude from the convergence of b.
  exact hN n hn
end P_tII_1_7
alias tII_1_7 := P_tII_1_7.tII_1_7

/- II.1.8: Series with nonnegative terms -/
namespace P_tII_1_8
theorem tII_1_8 (a : ℕ → ℝ) (h : ∀ n, 0 ≤ a n) : Conv a ↔ ∃ K : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, a k ≤ K := by
  constructor
  · rintro ⟨s, hs⟩
    -- Convergence makes the sequence of partial sums bounded.
    have hb : BddSeq (fun n => ∑ k ∈ Finset.range n, a k) :=
      t2_4_4 _ _ hs
    rcases hb with ⟨K, hK⟩
    -- Each partial sum is at most its absolute value.
    refine ⟨K, fun n => ?_⟩
    exact (le_abs_self _).trans (hK n)
  · rintro ⟨K, hK⟩
    let p : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, a k
    -- Nonnegative terms make the partial sums increasing.
    have hmono : ∀ n, p n ≤ p (n + 1) := by
      intro n
      dsimp [p]
      rw [Finset.sum_range_succ]
      linarith [h n]
    -- The given bound bounds every partial sum from above.
    have hbdd : ∃ M, ∀ n, p n ≤ M := by
      exact ⟨K, hK⟩
    -- An increasing sequence bounded above converges to its supremum.
    refine ⟨sSup (Set.range p), ?_⟩
    simpa [p, SumsTo] using (t2_9_5a p hmono hbdd)
end P_tII_1_8
alias tII_1_8 := P_tII_1_8.tII_1_8

/- II.1.8b: Partial sums do not exceed the sum -/
namespace P_tII_1_8b
theorem tII_1_8b (a : ℕ → ℝ) (h : ∀ n, 0 ≤ a n) (s : ℝ) (hs : SumsTo a s) (n : ℕ) : ∑ k ∈ Finset.range n, a k ≤ s := by
  let P : ℕ → ℝ := fun j => ∑ k ∈ Finset.range j, a k
  change P n ≤ s
  -- Each successive partial sum is at least the preceding one.
  have hstep (j : ℕ) : P j ≤ P (j + 1) := by
    dsimp [P]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (h j)
  -- The partial sums are nondecreasing.
  have hmono : ∀ {m : ℕ}, n ≤ m → P n ≤ P m := by
    intro m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hnm ih => exact le_trans ih (hstep m)
  -- Assume the chosen partial sum is greater than the proposed sum.
  by_contra hnot
  have hps : s < P n := lt_of_not_ge hnot
  -- Its excess over s gives a positive tolerance.
  have heps : 0 < P n - s := by linarith
  -- Convergence supplies a later partial sum within that tolerance.
  change Lim (fun j => ∑ k ∈ Finset.range j, a k) s at hs
  rcases hs (P n - s) heps with ⟨N, hN⟩
  -- Choose an index at least as large as both n and N.
  have hclose : |P (max n N) - s| < P n - s := by
    simpa [P] using hN (max n N) (le_max_right n N)
  -- Monotonicity and the limit estimate contradict the assumed excess.
  have hlarge : P n ≤ P (max n N) :=
    hmono (le_max_left n N)
  have hupper : P (max n N) - s < P n - s :=
    (abs_lt.mp hclose).2
  linarith
end P_tII_1_8b
alias tII_1_8b := P_tII_1_8b.tII_1_8b

/- II.1.9: Comparison test -/
namespace P_tII_1_9
theorem tII_1_9 (a b : ℕ → ℝ) (N : ℕ) (h : ∀ n ≥ N, 0 ≤ a n ∧ a n ≤ b n) (hb : Conv b) : Conv a := by
  -- Choose a sum for the convergent series b.
  obtain ⟨s, hs⟩ := hb
  -- The shifted terms of a are nonnegative.
  have htailA : ∀ n, 0 ≤ a (n + N) := by
    intro n
    exact (h (n + N) (by omega)).1
  -- The shifted terms of b are nonnegative.
  have htailB : ∀ n, 0 ≤ b (n + N) := by
    intro n
    have hh := h (n + N) (by omega)
    exact le_trans hh.1 hh.2
  -- Shifting b preserves convergence.
  have hbt : Conv (fun n => b (n + N)) := by
    refine ⟨s - ∑ k ∈ Finset.range N, b k, ?_⟩
    exact (tII_1_4 b N s).mp hs
  -- The partial sums of the shifted b-series have a common upper bound.
  obtain ⟨K, hK⟩ := (tII_1_8 (fun n => b (n + N)) htailB).mp hbt
  -- Each partial sum of the shifted a-series is at most the corresponding one for b.
  have hcmp : ∀ n, (∑ k ∈ Finset.range n, a (k + N)) ≤
      ∑ k ∈ Finset.range n, b (k + N) := by
    intro n
    apply Finset.sum_le_sum
    intro k hk
    exact (h (k + N) (by omega)).2
  -- The partial sums of the shifted a-series are bounded above.
  have hta : ∀ n, (∑ k ∈ Finset.range n, a (k + N)) ≤ K := by
    intro n
    exact le_trans (hcmp n) (hK n)
  -- The shifted a-series converges.
  have hat : Conv (fun n => a (n + N)) :=
    (tII_1_8 (fun n => a (n + N)) htailA).mpr ⟨K, hta⟩
  -- Choose a sum for the shifted a-series.
  obtain ⟨t, ht⟩ := hat
  -- Restore the first N terms to obtain convergence of the original series.
  refine ⟨t + ∑ k ∈ Finset.range N, a k, ?_⟩
  apply (tII_1_4 a N (t + ∑ k ∈ Finset.range N, a k)).2
  -- The shifted-series sum in the equivalence simplifies to t.
  have heq : (t + ∑ k ∈ Finset.range N, a k) -
      ∑ k ∈ Finset.range N, a k = t := by
    ring
  rw [heq]
  exact ht
end P_tII_1_9
alias tII_1_9 := P_tII_1_9.tII_1_9

/- II.1.10: Limit comparison test -/
namespace P_tII_1_10
theorem tII_1_10 (a b : ℕ → ℝ) (L : ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) (hL : Lim (fun n => a n / b n) L) : (Conv b → Conv a) ∧ (0 < L → Conv a → Conv b) := by
  -- The zero series converges to zero.
  have hzero : SumsTo (fun _ : ℕ => (0 : ℝ)) 0 := by
    change ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(∑ k ∈ Finset.range n, (0 : ℝ)) - 0| < ε
    intro ε hε
    refine ⟨0, ?_⟩
    intro n hn
    simpa using hε
  -- Multiplying a convergent series by a constant preserves convergence.
  have hscale (x : ℕ → ℝ) (s c : ℝ) (hs : SumsTo x s) :
      Conv (fun n => c * x n) := by
    have hsum := tII_1_3 x (fun _ : ℕ => (0 : ℝ)) s 0 c 0 hs hzero
    refine ⟨c * s, ?_⟩
    simpa using hsum
  constructor
  · intro hconvb
    rcases hconvb with ⟨s, hs⟩
    let C : ℝ := |L| + 1
    -- The limit bound gives an eventual upper bound for the ratios.
    obtain ⟨N, hN⟩ := hL 1 (by norm_num)
    have htail : ∀ n ≥ N, 0 ≤ a n ∧ a n ≤ C * b n := by
      intro n hn
      have habs : |a n / b n - L| < 1 := hN n hn
      have hupper : a n / b n < |L| + 1 := by
        have hlt := (abs_lt.mp habs).2
        have hLle : L ≤ |L| := le_abs_self L
        linarith
      -- Cancel the division by b n.
      have hdiv : a n / b n * b n = a n := by
        field_simp [ne_of_gt (hb n)]
      have hmul := mul_lt_mul_of_pos_right hupper (hb n)
      rw [hdiv] at hmul
      exact ⟨ha n, by simpa [C] using le_of_lt hmul⟩
    -- The comparison series is a constant multiple of the convergent series.
    have hconvscaled : Conv (fun n => C * b n) := hscale b s C hs
    exact tII_1_9 a (fun n => C * b n) N htail hconvscaled
  · intro hLpos hconva
    rcases hconva with ⟨s, hs⟩
    -- The limit bound gives an eventual lower bound for the ratios.
    obtain ⟨N, hN⟩ := hL (L / 2) (by positivity)
    have htail : ∀ n ≥ N, 0 ≤ b n ∧ b n ≤ (2 / L) * a n := by
      intro n hn
      have habs : |a n / b n - L| < L / 2 := hN n hn
      have hratio : L / 2 < a n / b n := by
        have hlt := (abs_lt.mp habs).1
        linarith
      -- Cancel the division by b n.
      have hdiv : a n / b n * b n = a n := by
        field_simp [ne_of_gt (hb n)]
      have hprod := mul_lt_mul_of_pos_right hratio (hb n)
      rw [hdiv] at hprod
      -- The constant 2 / L times L / 2 equals 1.
      have hcoef : (2 / L) * (L / 2) = 1 := by
        field_simp [ne_of_gt hLpos]
      have hscaled : (2 / L) * ((L / 2) * b n) < (2 / L) * a n :=
        mul_lt_mul_of_pos_left hprod (by positivity)
      have heq : (2 / L) * ((L / 2) * b n) = b n := by
        calc
          (2 / L) * ((L / 2) * b n) = ((2 / L) * (L / 2)) * b n := by ring
          _ = b n := by rw [hcoef, one_mul]
      rw [heq] at hscaled
      exact ⟨le_of_lt (hb n), le_of_lt hscaled⟩
    -- The comparison series is a constant multiple of the convergent series.
    have hconvscaled : Conv (fun n => (2 / L) * a n) := hscale a s (2 / L) hs
    exact tII_1_9 b (fun n => (2 / L) * a n) N htail hconvscaled
end P_tII_1_10
alias tII_1_10 := P_tII_1_10.tII_1_10

/- II.1.11a: Blocks of length 2^k -/
namespace P_tII_1_11a
lemma tII_1_11a_step (a : ℕ → ℝ) (hm : ∀ n ≥ 1, a (n + 1) ≤ a n) (n k : ℕ) (hn : 1 ≤ n) :
    a (n + k) ≤ a n := by
  -- The sequence is nonincreasing from index 1 on, so stepping forward by k never increases it.
  induction k with
  | zero => simp
  | succ k ih =>
    -- One more step: a (n + k + 1) ≤ a (n + k).
    have h1 : a (n + k + 1) ≤ a (n + k) := hm (n + k) (by omega)
    have h2 : n + (k + 1) = n + k + 1 := by omega
    rw [h2]
    linarith

lemma tII_1_11a_anti (a : ℕ → ℝ) (hm : ∀ n ≥ 1, a (n + 1) ≤ a n) (n m : ℕ) (hn : 1 ≤ n)
    (hnm : n ≤ m) : a m ≤ a n := by
  -- Write m = n + k and apply the step lemma.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact tII_1_11a_step a hm n k hn

lemma tII_1_11a_block (a : ℕ → ℝ) (hm : ∀ n ≥ 1, a (n + 1) ≤ a n) (p : ℕ) (hp : 1 ≤ p) :
    (∑ n ∈ Finset.Ico p (2 * p), a n ≤ (p : ℝ) * a p) ∧
      ((p : ℝ) * a (2 * p) ≤ ∑ n ∈ Finset.Ico p (2 * p), a n) := by
  -- The block Ico p (2p) has exactly p terms.
  have hcard : (Finset.Ico p (2 * p)).card = p := by
    rw [Nat.card_Ico]
    omega
  constructor
  · -- Each term is at most a p, so the block is at most p * a p.
    have h : ∑ n ∈ Finset.Ico p (2 * p), a n ≤ ∑ n ∈ Finset.Ico p (2 * p), a p :=
      Finset.sum_le_sum (fun n hn => tII_1_11a_anti a hm p n hp (Finset.mem_Ico.mp hn).1)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h
    exact h
  · -- Each term is at least a (2p), so the block is at least p * a (2p).
    have h : ∑ n ∈ Finset.Ico p (2 * p), a (2 * p) ≤ ∑ n ∈ Finset.Ico p (2 * p), a n :=
      Finset.sum_le_sum (fun n hn =>
        tII_1_11a_anti a hm n (2 * p)
          (by
            have := (Finset.mem_Ico.mp hn).1
            omega)
          (Finset.mem_Ico.mp hn).2.le)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h
    exact h

theorem tII_1_11a (a : ℕ → ℝ) (hm : ∀ n ≥ 1, a (n + 1) ≤ a n) (K : ℕ) : ∑ n ∈ Finset.Ico 1 (2 ^ K), a n ≤ ∑ k ∈ Finset.range K, 2 ^ k * a (2 ^ k) ∧ ∑ k ∈ Finset.range K, 2 ^ (k + 1) * a (2 ^ (k + 1)) ≤ 2 * ∑ n ∈ Finset.Ico 1 (2 ^ K), a n := by
  induction K with
  | zero =>
    -- Both sides are zero when K = 0, since Ico 1 1 is empty.
    constructor <;> simp
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih
    -- Basic size facts: 2^K is positive and at least 1, and 2^K ≤ 2^(K+1).
    have hpos : 0 < 2 ^ K := by positivity
    have h1 : 1 ≤ 2 ^ K := hpos
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := by
      rw [pow_succ]
      linarith
    -- Split the sum up to 2^(K+1) into the part up to 2^K and the block after it.
    have hS : ∑ n ∈ Finset.Ico 1 (2 ^ (K + 1)), a n =
        ∑ n ∈ Finset.Ico 1 (2 ^ K), a n + ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), a n := by
      rw [Finset.sum_Ico_consecutive a h1 h2]
    -- Bounds on the block [2^K, 2^(K+1)), which has 2^K terms.
    have hB := tII_1_11a_block a hm (2 ^ K) h1
    have h2K : 2 * 2 ^ K = 2 ^ (K + 1) := by ring
    rw [h2K] at hB
    obtain ⟨hB1, hB2⟩ := hB
    push_cast at hB1 hB2
    -- The new terms added to each of the two range sums.
    have hT : ∑ k ∈ Finset.range (K + 1), 2 ^ k * a (2 ^ k) =
        ∑ k ∈ Finset.range K, 2 ^ k * a (2 ^ k) + 2 ^ K * a (2 ^ K) := by
      rw [Finset.sum_range_succ]
    have hU : ∑ k ∈ Finset.range (K + 1), 2 ^ (k + 1) * a (2 ^ (k + 1)) =
        ∑ k ∈ Finset.range K, 2 ^ (k + 1) * a (2 ^ (k + 1)) + 2 ^ (K + 1) * a (2 ^ (K + 1)) := by
      rw [Finset.sum_range_succ]
    -- The newest term of the second sum is twice the block's lower-bound term.
    have hpow : (2 : ℝ) ^ (K + 1) * a (2 ^ (K + 1)) = 2 * ((2 : ℝ) ^ K * a (2 ^ (K + 1))) := by
      rw [pow_succ]
      ring
    rw [hT, hU, hS]
    constructor
    · -- The first inequality: the old bound plus the block upper bound.
      linarith
    · -- The second inequality: double the old bound and use the block lower bound.
      linarith [hpow]
end P_tII_1_11a
alias tII_1_11a := P_tII_1_11a.tII_1_11a

/- II.1.11: Cauchy's condensation test -/
namespace P_tII_1_11
lemma sum_range_shift_identity (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) =
      f 0 + (∑ k ∈ Finset.range n, f (k + 1)) - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [ih]
      ring

lemma sum_range_le_first_add_shift (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) ≤
      f 0 + (∑ k ∈ Finset.range n, f (k + 1)) := by
  rw [sum_range_shift_identity]
  linarith [hf n]

lemma partial_sum_le_initial_add_Ico (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∀ n, (∑ k ∈ Finset.range n, a k) ≤
      a 0 + (∑ k ∈ Finset.Ico 1 n, a k) := by
  intro n
  induction n with
  | zero =>
      simpa using ha 0
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simp
      · have hnpos : 1 ≤ n := by omega
        have hset : Finset.Ico 1 (n + 1) =
            insert n (Finset.Ico 1 n) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hmem : n ∉ Finset.Ico 1 n := by
          simp
        have hIco :
            (∑ k ∈ Finset.Ico 1 (n + 1), a k) =
              (∑ k ∈ Finset.Ico 1 n, a k) + a n := by
          rw [hset, Finset.sum_insert hmem]
          ring
        rw [Finset.sum_range_succ, hIco]
        linarith

lemma nat_lt_two_pow_succ (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      have hx : n + 1 ≤ 2 ^ (n + 1) := by omega
      have hp : 0 < 2 ^ (n + 1) := by positivity
      calc
        n + 1 < 2 ^ (n + 1) * 2 := by nlinarith
        _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; ring

theorem tII_1_11 (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (hm : ∀ n ≥ 1, a (n + 1) ≤ a n) : Conv a ↔ Conv (fun k => 2 ^ k * a (2 ^ k)) := by
  constructor
  · -- Bounded partial sums of `a` give bounded partial sums of the condensed series.
    intro h
    -- Each condensed term is nonnegative.
    have hb : ∀ k, 0 ≤ 2 ^ k * a (2 ^ k) := fun k =>
      mul_nonneg (pow_nonneg (by norm_num) _) (h0 _)
    -- Partial sums of `a` are bounded by some `C`.
    obtain ⟨C, hC⟩ := (tII_1_8 a h0).mp h
    apply (tII_1_8 (fun k => 2 ^ k * a (2 ^ k)) hb).mpr
    refine ⟨2 ^ 0 * a (2 ^ 0) + 2 * C, ?_⟩
    intro n
    -- Block comparison from the earlier theorem.
    have hblock := tII_1_11a a hm n
    -- The block `Ico 1 (2^n)` is contained in `range (2^n)`, so its sum is at most `C`.
    have hsubset : Finset.Ico 1 (2 ^ n) ⊆ Finset.range (2 ^ n) := by
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hIco : (∑ k ∈ Finset.Ico 1 (2 ^ n), a k) ≤ (∑ k ∈ Finset.range (2 ^ n), a k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => h0 k)
    have hshift : (∑ k ∈ Finset.range n, 2 ^ (k + 1) * a (2 ^ (k + 1)))
        ≤ 2 * (∑ k ∈ Finset.Ico 1 (2 ^ n), a k) := hblock.2
    have hpartial : (∑ k ∈ Finset.range (2 ^ n), a k) ≤ C := hC (2 ^ n)
    -- The shifted condensed sum is bounded by `2 * C`.
    have hshiftb : (∑ k ∈ Finset.range n, 2 ^ (k + 1) * a (2 ^ (k + 1))) ≤ 2 * C := by
      linarith
    -- Split off the first term of the condensed partial sum.
    have hsum : (∑ k ∈ Finset.range n, 2 ^ k * a (2 ^ k))
        ≤ 2 ^ 0 * a (2 ^ 0) + ∑ k ∈ Finset.range n, 2 ^ (k + 1) * a (2 ^ (k + 1)) :=
      sum_range_le_first_add_shift (fun k => 2 ^ k * a (2 ^ k)) hb n
    show (∑ k ∈ Finset.range n, 2 ^ k * a (2 ^ k)) ≤ 2 ^ 0 * a (2 ^ 0) + 2 * C
    linarith
  · -- Bounded condensed partial sums give bounded partial sums of `a`.
    intro h
    have hb : ∀ k, 0 ≤ 2 ^ k * a (2 ^ k) := fun k =>
      mul_nonneg (pow_nonneg (by norm_num) _) (h0 _)
    obtain ⟨C, hC⟩ :=
      (tII_1_8 (fun k => 2 ^ k * a (2 ^ k)) hb).mp h
    apply (tII_1_8 a h0).mpr
    refine ⟨a 0 + C, ?_⟩
    intro n
    -- Since `n < 2^(n+1)`, the block `Ico 1 n` sits inside `Ico 1 (2^(n+1))`.
    have hnM : n ≤ 2 ^ (n + 1) := le_of_lt (nat_lt_two_pow_succ n)
    -- Initial-block bound for the partial sums of `a`.
    have hpartial : (∑ k ∈ Finset.range n, a k) ≤ a 0 + (∑ k ∈ Finset.Ico 1 n, a k) :=
      partial_sum_le_initial_add_Ico a h0 n
    have hsub : Finset.Ico 1 n ⊆ Finset.Ico 1 (2 ^ (n + 1)) := by
      intro k hk
      exact Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hk).1, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hnM⟩
    have hIco : (∑ k ∈ Finset.Ico 1 n, a k) ≤ (∑ k ∈ Finset.Ico 1 (2 ^ (n + 1)), a k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => h0 k)
    -- The block sum of `a` up to `2^(n+1)` is bounded by the condensed partial sum.
    have hcond : (∑ k ∈ Finset.Ico 1 (2 ^ (n + 1)), a k)
        ≤ (∑ k ∈ Finset.range (n + 1), 2 ^ k * a (2 ^ k)) :=
      (tII_1_11a a hm (n + 1)).1
    have hbound : (∑ k ∈ Finset.range (n + 1), 2 ^ k * a (2 ^ k)) ≤ C := hC (n + 1)
    linarith
end P_tII_1_11
alias tII_1_11 := P_tII_1_11.tII_1_11

/- II.1.12a: The condensed terms are powers -/
namespace P_tII_1_12a
theorem tII_1_12a (p : ℝ) (k : ℕ) : (2 : ℝ) ^ k * (1 / (((2 ^ k : ℕ) : ℝ)) ^ p) = ((2 : ℝ) ^ (1 - p)) ^ k := by
  -- The real cast of the natural number 2^k is the real number (2:ℝ)^k.
  have hA : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    norm_num
  -- The real power ((2:ℝ)^k)^p is the single power 2^(k*p).
  have hB : ((2 : ℝ) ^ k) ^ p = (2 : ℝ) ^ ((k : ℝ) * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  -- Rewrite the left side using these two facts.
  rw [hA, hB]
  -- Turn the right side into a real power 2^((1-p)*k), and the left side into 2^k * 2^(-(k*p)).
  -- Then combine the two powers of 2 into one and compare exponents.
  rw [← Real.rpow_natCast (2 ^ (1 - p)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast (2 : ℝ) k, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  -- The exponents agree: k + (-(k*p)) = (1-p)*k.
  congr 1
  ring
end P_tII_1_12a
alias tII_1_12a := P_tII_1_12a.tII_1_12a

/- II.1.12c: The series diverges for exponents that are not positive -/
namespace P_tII_1_12c
theorem tII_1_12c (p : ℝ) (hp : p ≤ 0) : ¬ Conv (fun n : ℕ => 1 / (n : ℝ) ^ p) := by
  intro hconv
  -- Convergence of the series would force its terms to tend to zero.
  have hlim : Lim (fun n : ℕ => 1 / (n : ℝ) ^ p) 0 :=
    tII_1_2 (fun n : ℕ => 1 / (n : ℝ) ^ p) hconv
  -- Choose a positive tolerance for this limit.
  have hsmall := hlim (1 / 2) (by norm_num)
  rcases hsmall with ⟨N, hN⟩
  -- Choose an index at least both the cutoff and one.
  let n := max N 1
  have hnN : n ≥ N := Nat.le_max_left N 1
  have hn1 : n ≥ 1 := Nat.le_max_right N 1
  -- This index, viewed as a real, is at least one.
  have hx : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn1
  -- Its real power is positive and at most one.
  have hpowpos : 0 < (n : ℝ) ^ p :=
    Real.rpow_pos_of_pos (by linarith) p
  have hpowle : (n : ℝ) ^ p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx hp
  -- Therefore the corresponding term is at least one.
  have hterm : 1 ≤ 1 / (n : ℝ) ^ p := by
    apply (le_div_iff₀ hpowpos).2
    simpa using hpowle
  -- The limit estimate makes that same term less than one half.
  have hclose := hN n hnN
  have habs := abs_lt.mp hclose
  linarith
end P_tII_1_12c
alias tII_1_12c := P_tII_1_12c.tII_1_12c

/- II.1.12d: The terms decrease for positive exponents -/
namespace P_tII_1_12d
theorem tII_1_12d (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : 1 ≤ n) : 1 / ((n + 1 : ℕ) : ℝ) ^ p ≤ 1 / (n : ℝ) ^ p := by
  -- The cast of n is positive, since n ≥ 1.
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- The bases are ordered: n ≤ n + 1.
  have hbase : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ n
  -- Raising these nonnegative bases to the positive power p preserves their order.
  have hpow : (n : ℝ) ^ p ≤ ((n + 1 : ℕ) : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) hbase hp.le
  -- The power of the smaller base is positive.
  have hpos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hnR p
  -- Taking reciprocals reverses the order.
  exact one_div_le_one_div_of_le hpos hpow
end P_tII_1_12d
alias tII_1_12d := P_tII_1_12d.tII_1_12d

/- II.1.12: The series of 1/n^p -/
namespace P_tII_1_12
theorem tII_1_12 (p : ℝ) : Conv (fun n : ℕ => 1 / (n : ℝ) ^ p) ↔ 1 < p := by
  constructor
  · intro hcv
    by_cases hp0 : p ≤ 0
    · exact False.elim ((tII_1_12c p hp0) hcv)
    · have hp : 0 < p := lt_of_not_ge hp0
      let a : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ p
      let q : ℝ := (2 : ℝ) ^ (1 - p)
      -- The original terms are nonnegative.
      have h0 : ∀ n, 0 ≤ a n := by
        intro n
        dsimp [a]
        positivity
      -- The terms decrease after the first index.
      have hm : ∀ n ≥ 1, a (n + 1) ≤ a n := by
        intro n hn
        simpa [a] using tII_1_12d p hp n hn
      -- Condensation rewrites the series as a geometric series.
      have hseq :
          (fun k : ℕ => (2 : ℝ) ^ k * a (2 ^ k)) = fun k => q ^ k := by
        funext k
        simpa [a, q] using tII_1_12a p k
      -- The convergence statements are equivalent by condensation.
      have hcond : Conv a ↔ Conv (fun k : ℕ => q ^ k) := by
        have h := tII_1_11 a h0 hm
        rw [hseq] at h
        exact h
      -- The geometric ratio is positive.
      have hqpos : 0 < q := by
        dsimp [q]
        positivity
      -- Failure of p > 1 would make the ratio at least one.
      by_contra hnot
      have hple : p ≤ 1 := le_of_not_gt hnot
      have hqge : 1 ≤ q := by
        dsimp [q]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      have hqabs : 1 ≤ |q| := by
        rw [abs_of_pos hqpos]
        exact hqge
      exact (tII_1_6b q hqabs) (hcond.mp hcv)
  · intro hp1
    have hp : 0 < p := by linarith
    let a : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ p
    let q : ℝ := (2 : ℝ) ^ (1 - p)
    -- The original terms are nonnegative.
    have h0 : ∀ n, 0 ≤ a n := by
      intro n
      dsimp [a]
      positivity
    -- The terms decrease after the first index.
    have hm : ∀ n ≥ 1, a (n + 1) ≤ a n := by
      intro n hn
      simpa [a] using tII_1_12d p hp n hn
    -- Condensation rewrites the series as a geometric series.
    have hseq :
        (fun k : ℕ => (2 : ℝ) ^ k * a (2 ^ k)) = fun k => q ^ k := by
      funext k
      simpa [a, q] using tII_1_12a p k
    -- The convergence statements are equivalent by condensation.
    have hcond : Conv a ↔ Conv (fun k : ℕ => q ^ k) := by
      have h := tII_1_11 a h0 hm
      rw [hseq] at h
      exact h
    -- The geometric ratio is positive.
    have hqpos : 0 < q := by
      dsimp [q]
      positivity
    -- The geometric ratio is less than one.
    have hq_lt : q < 1 := by
      dsimp [q]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    -- The geometric series therefore converges.
    have hqabs : |q| < 1 := by
      rw [abs_of_pos hqpos]
      exact hq_lt
    have hsum : SumsTo (fun k : ℕ => q ^ k) (1 / (1 - q)) :=
      tII_1_6a q hqabs
    have hgeom : Conv (fun k : ℕ => q ^ k) := ⟨1 / (1 - q), hsum⟩
    exact hcond.mpr hgeom
end P_tII_1_12
alias tII_1_12 := P_tII_1_12.tII_1_12

/- II.1.12b: The harmonic series diverges -/
namespace P_tII_1_12b
theorem tII_1_12b : ¬ Conv (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  intro hconv
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)

  -- Every term of the series is nonnegative.
  have hnonneg : ∀ n, 0 ≤ f n := by
    intro n
    dsimp [f]
    positivity

  -- A block of m terms starting at m has sum at least one half.
  have block_bound : ∀ m : ℕ, 0 < m →
      (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range m, f (m + i) := by
    intro m hm
    have hterm : ∀ i ∈ Finset.range m,
        1 / (2 * (m : ℝ)) ≤ f (m + i) := by
      intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      have hnat : m + i + 1 ≤ 2 * m := by omega
      have hcast : ((m + i + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hden : ((m + i : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul] at hcast ⊢
        linarith
      have hpos : 0 < ((m + i : ℕ) : ℝ) + 1 := by positivity
      simpa [f] using (one_div_le_one_div_of_le hpos hden)
    have hconst :
        (1 / 2 : ℝ) =
          ∑ i ∈ Finset.range m, (1 / (2 * (m : ℝ))) := by
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      calc
        (1 / 2 : ℝ) = (m : ℝ) * (1 / (2 * (m : ℝ))) := by
          field_simp
        _ = ∑ i ∈ Finset.range m, (1 / (2 * (m : ℝ))) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (1 / 2 : ℝ) = ∑ i ∈ Finset.range m, (1 / (2 * (m : ℝ))) := hconst
      _ ≤ ∑ i ∈ Finset.range m, f (m + i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hterm i hi

  -- The partial sum through 2^k terms is at least k/2.
  have lower_bound : ∀ k : ℕ,
      (k : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), f i := by
    intro k
    induction k with
    | zero =>
        norm_num [f]
    | succ k ih =>
        have hm : 0 < 2 ^ k := by positivity
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [pow_succ]
          omega
        have hsplit :
            (∑ i ∈ Finset.range (2 ^ (k + 1)), f i) =
              (∑ i ∈ Finset.range (2 ^ k), f i) +
                ∑ i ∈ Finset.range (2 ^ k), f (2 ^ k + i) := by
          rw [hp]
          exact Finset.sum_range_add f (2 ^ k) (2 ^ k)
        have hblock :
            (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range (2 ^ k), f (2 ^ k + i) :=
          block_bound (2 ^ k) hm
        rw [hsplit]
        push_cast
        linarith

  -- Convergence of a nonnegative series would bound all its partial sums.
  obtain ⟨K, hK⟩ := (tII_1_8 f hnonneg).mp hconv

  -- Choose a partial sum whose lower bound exceeds that fixed bound.
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K)
  have hlower := lower_bound k
  have hupper := hK (2 ^ k)
  have hkcast : 2 * K < (k : ℝ) := hk
  linarith
end P_tII_1_12b
alias tII_1_12b := P_tII_1_12b.tII_1_12b

/- II.1.15: Absolutely convergent series converge -/
namespace P_tII_1_15
theorem tII_1_15 (a : ℕ → ℝ) (h : AbsConv a) : Conv a := by
  -- Unpack the absolute convergence to get a limit for the absolute-value partial sums.
  obtain ⟨s, hs⟩ := h
  -- The absolute-value series satisfies the Cauchy criterion.
  have habsCauchy := (tII_1_5 (fun n => |a n|)).mp ⟨s, hs⟩
  -- It suffices to prove the Cauchy criterion for the original series.
  apply (tII_1_5 a).mpr
  intro ε hε
  -- Take N from the Cauchy condition for the absolute values.
  obtain ⟨N, hN⟩ := habsCauchy ε hε
  refine ⟨N, ?_⟩
  intro m n hm hmn
  -- The sum of absolute values over the interval is nonnegative.
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico m n, |a k| := by
    apply Finset.sum_nonneg
    intro k _
    exact abs_nonneg _
  -- The absolute-value interval sum is below ε, by the Cauchy bound for |a|.
  have hsmall : |(∑ k ∈ Finset.Ico m n, |a k|)| < ε := hN m n hm hmn
  -- Since that sum is nonnegative, its absolute value equals the sum itself.
  rw [abs_of_nonneg hnonneg] at hsmall
  -- The absolute value of a sum is at most the sum of absolute values.
  have hbound : |∑ k ∈ Finset.Ico m n, a k| ≤ ∑ k ∈ Finset.Ico m n, |a k| :=
    Finset.abs_sum_le_sum_abs _ _
  -- Combine the two bounds to get the Cauchy condition for a.
  exact lt_of_le_of_lt hbound hsmall
end P_tII_1_15
alias tII_1_15 := P_tII_1_15.tII_1_15

/- II.1.15b: The triangle inequality for series -/
namespace P_tII_1_15b
theorem tII_1_15b (a : ℕ → ℝ) (s t : ℝ) (hs : SumsTo a s) (ht : SumsTo (fun n => |a n|) t) : |s| ≤ t := by
  -- Assume the claimed bound fails.
  by_contra h
  -- Failure of the bound means that t is strictly below |s|.
  have hts : t < |s| := lt_of_not_ge h
  -- Choose an error small enough to contradict that strict gap.
  let ε : ℝ := (|s| - t) / 3
  have heps : ε > 0 := by
    dsimp [ε]
    linarith
  -- Obtain convergence bounds for both sequences of partial sums.
  obtain ⟨Ns, hNs⟩ := hs ε heps
  obtain ⟨Nt, hNt⟩ := ht ε heps
  -- Use an index large enough for both convergence bounds.
  let N := max Ns Nt
  have hN_s : Ns ≤ N := by
    dsimp [N]
    exact Nat.le_max_left _ _
  have hN_t : Nt ≤ N := by
    dsimp [N]
    exact Nat.le_max_right _ _
  -- Name the two partial sums at this index.
  let P : ℝ := ∑ k ∈ Finset.range N, a k
  let Q : ℝ := ∑ k ∈ Finset.range N, |a k|
  -- The first partial sum is within ε of s.
  have hPs : |P - s| < ε := by
    simpa [P] using hNs N hN_s
  -- The second partial sum is within ε of t.
  have hQt : |Q - t| < ε := by
    simpa [Q] using hNt N hN_t
  -- The triangle inequality bounds the absolute partial sum by Q.
  have hPQ : |P| ≤ Q := by
    simpa [P, Q] using
      (Finset.abs_sum_le_sum_abs (fun k : ℕ => a k) (Finset.range N))
  -- The triangle inequality also compares |s| to |P|.
  have hbound : |s| ≤ |s - P| + |P| := by
    calc
      |s| = |(s - P) + P| := by congr 1 <;> ring
      _ ≤ |s - P| + |P| := abs_add_le _ _
  -- The convergence bound for P also bounds |s - P|.
  have hPs' : |s - P| < ε := by
    simpa [abs_sub_comm] using hPs
  -- The convergence bound for Q gives an upper bound on Q.
  have hQt' : Q - t < ε := (abs_lt.mp hQt).2
  -- Combining these bounds puts |s| strictly below t + 2ε.
  have htotal : |s| < t + 2 * ε := by
    linarith
  -- This contradicts the choice of ε and the strict gap.
  dsimp [ε] at htotal
  linarith
end P_tII_1_15b
alias tII_1_15b := P_tII_1_15b.tII_1_15b

/- II.1.13: Ratio test -/
namespace P_tII_1_13
theorem tII_1_13 (a : ℕ → ℝ) (h0 : ∀ n, a n ≠ 0) (L : ℝ) (hL : Lim (fun n => |a (n + 1) / a n|) L) : (L < 1 → AbsConv a) ∧ (1 < L → ¬ Conv a) := by
  constructor
  · intro hLlt
    -- The limit of the nonnegative ratios is nonnegative.
    have hLnonneg : 0 ≤ L := by
      by_contra hn
      push_neg at hn
      obtain ⟨N, hN⟩ := hL (-L) (by linarith)
      have h1 : abs (abs (a (N + 1) / a N) - L) < -L := hN N le_rfl
      have h2 := (abs_lt.mp h1).2
      have h3 : 0 ≤ |a (N + 1) / a N| := abs_nonneg _
      linarith
    -- Choose a ratio q strictly between L and 1.
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (L + 1) / 2 := ⟨_, rfl⟩
    have hqpos : 0 < q := by linarith
    have hqone : q < 1 := by linarith
    have hLq : L < q := by linarith
    have hqne : q ≠ 0 := ne_of_gt hqpos
    -- The ratios are eventually bounded above by q.
    obtain ⟨N, hN⟩ := hL (q - L) (by linarith)
    have hratio_bound : ∀ n ≥ N, |a (n + 1)| ≤ q * |a n| := by
      intro n hn
      have h' : abs (abs (a (n + 1) / a n) - L) < q - L := hN n hn
      have hr : |a (n + 1) / a n| < q := by
        linarith [(abs_lt.mp h').2]
      have hne : |a n| ≠ 0 := abs_ne_zero.mpr (h0 n)
      have hden : 0 < |a n| := abs_pos.mpr (h0 n)
      have hmul : |a (n + 1) / a n| * |a n| = |a (n + 1)| := by
        rw [abs_div]
        field_simp
      have hlt : |a (n + 1) / a n| * |a n| < q * |a n| :=
        mul_lt_mul_of_pos_right hr hden
      rw [hmul] at hlt
      exact hlt.le
    -- A geometric series converges.
    have hgeom : SumsTo (fun n => q ^ n) (1 / (1 - q)) :=
      tII_1_6a q (abs_lt.mpr ⟨by linarith, hqone⟩)
    -- Constant C matching the first term.
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |a N| / q ^ N := ⟨_, rfl⟩
    have hbase : C * q ^ N = |a N| := by
      rw [hC]
      field_simp
    -- Induction: every later term is bounded by the scaled geometric sequence.
    have hpow : ∀ k : ℕ, |a (N + k)| ≤ C * q ^ (N + k) := by
      intro k
      induction k with
      | zero =>
          rw [Nat.add_zero]
          exact le_of_eq hbase.symm
      | succ k ih =>
          have hstep := hratio_bound (N + k) (by omega)
          show |a (N + k + 1)| ≤ C * q ^ (N + k + 1)
          calc |a (N + k + 1)| ≤ q * |a (N + k)| := hstep
            _ ≤ q * (C * q ^ (N + k)) := mul_le_mul_of_nonneg_left ih hqpos.le
            _ = C * (q ^ (N + k) * q) := by ring
            _ = C * q ^ (N + k + 1) := by ring
    -- Scale the geometric series by C (arguments s, t, c, d in the stated order).
    have hscaled : SumsTo (fun n => C * q ^ n) (C * (1 / (1 - q))) := by
      have key := tII_1_3 (fun n => q ^ n) (fun n => q ^ n) (1 / (1 - q)) (1 / (1 - q)) C 0 hgeom hgeom
      simpa only [zero_mul, add_zero] using key
    -- Compare the absolute-value series with the convergent geometric series.
    show Conv (fun n => |a n|)
    refine tII_1_9 (fun n => |a n|) (fun n => C * q ^ n) N ?_ ?_
    · intro n hn
      have hbound := hpow (n - N)
      have hidx : N + (n - N) = n := by omega
      rw [hidx] at hbound
      exact ⟨abs_nonneg _, hbound⟩
    · exact ⟨C * (1 / (1 - q)), hscaled⟩
  · intro hLgt hconv
    -- Choose a ratio bound p strictly between 1 and L.
    obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (L + 1) / 2 := ⟨_, rfl⟩
    have hp1 : 1 < p := by linarith
    have hpL : p < L := by linarith
    obtain ⟨N, hN⟩ := hL (L - p) (by linarith)
    -- Past N the absolute values strictly increase.
    have hgrow : ∀ n ≥ N, |a n| < |a (n + 1)| := by
      intro n hn
      have h' : abs (abs (a (n + 1) / a n) - L) < L - p := hN n hn
      have hr : p < |a (n + 1) / a n| := by
        linarith [(abs_lt.mp h').1]
      have hden : 0 < |a n| := abs_pos.mpr (h0 n)
      have hmul : |a (n + 1) / a n| * |a n| = |a (n + 1)| := by
        rw [abs_div]
        field_simp
      have hlt : p * |a n| < |a (n + 1) / a n| * |a n| :=
        mul_lt_mul_of_pos_right hr hden
      rw [hmul] at hlt
      have hpos : |a n| < p * |a n| := by nlinarith [hden, hp1]
      linarith
    -- So |a N| ≤ |a (N + k)| for all k.
    have hmono : ∀ k : ℕ, |a N| ≤ |a (N + k)| := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have h1 := hgrow (N + k) (by omega)
          rw [show N + (k + 1) = N + k + 1 by omega]
          linarith
    -- A convergent series has terms tending to 0, but |a n| stays at least |a N| > 0.
    have hLim := tII_1_2 a hconv
    obtain ⟨M, hM⟩ := hLim (|a N|) (abs_pos.mpr (h0 N))
    have h1 := hM (N + M) (by omega)
    simp only [sub_zero] at h1
    have h2 := hmono M
    linarith
end P_tII_1_13
alias tII_1_13 := P_tII_1_13.tII_1_13

/- II.1.14: Root test -/
namespace P_tII_1_14
lemma tII_1_14_root_pow (x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  -- n is nonzero, so (n : ℝ) is nonzero
  have hn0 : n ≠ 0 := by omega
  have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  -- (1/n) * n = 1
  have hmul : (1 / (n : ℝ)) * (n : ℝ) = 1 := by
    field_simp
  by_cases hx0 : x = 0
  · -- the case x = 0: 0 raised to a nonzero real power is 0
    have he : (1 / (n : ℝ)) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
        apply div_pos one_pos
        exact_mod_cast Nat.pos_of_ne_zero hn0
      exact ne_of_gt hpos
    rw [hx0, Real.zero_rpow he]
    simp [hn0]
  · -- the case x ≠ 0: convert the natural power to a real power and combine exponents
    have hh : (x ^ (1 / (n : ℝ))) ^ n = (x ^ (1 / (n : ℝ))) ^ (n : ℝ) :=
      (Real.rpow_natCast _ _).symm
    rw [hh, ← Real.rpow_mul hx, hmul, Real.rpow_one]

lemma tII_1_14_pow_gt_one (q : ℝ) (hq : 1 < q) :
    ∀ n : ℕ, 1 ≤ n → 1 < q ^ n := by
  intro n
  induction n with
  | zero =>
      intro hn
      omega
  | succ n ih =>
      intro hn
      have hpow : 1 ≤ q ^ n := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hn' : 1 ≤ n := by omega
          exact le_of_lt (ih hn')
      have hpos : 0 < q ^ n := by positivity
      have hmul : 1 < q ^ n * q := by
        nlinarith [mul_pos hpos (sub_pos.mpr hq)]
      simpa [pow_succ] using hmul

lemma tII_1_14_pow_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) k)

theorem tII_1_14 (a : ℕ → ℝ) (L : ℝ) (hL : Lim (fun n : ℕ => |a n| ^ (1 / (n : ℝ))) L) : (L < 1 → AbsConv a) ∧ (1 < L → ¬ Conv a) := by
  constructor
  · intro hLlt
    -- choose q with max L 0 < q < 1
    have hmax : max L 0 < 1 := max_lt_iff.mpr ⟨hLlt, by norm_num⟩
    obtain ⟨q, hqlo, hqhi⟩ := exists_between hmax
    have hqpos : 0 < q := lt_of_le_of_lt (le_max_right L 0) hqlo
    have hε : 0 < q - max L 0 := by linarith
    obtain ⟨N, hN⟩ := hL (q - max L 0) hε
    -- the geometric series with ratio q converges
    have hb : Conv (fun n : ℕ => q ^ n) := by
      refine ⟨1 / (1 - q), ?_⟩
      exact tII_1_6a q (by rw [abs_of_pos hqpos]; exact hqhi)
    show Conv (fun n : ℕ => |a n|)
    refine tII_1_9 (fun n : ℕ => |a n|) (fun n : ℕ => q ^ n) (max N 1) ?_ hb
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    -- for large n, the n-th root of |a n| is below q
    have hnear : |(|a n| ^ (1 / (n : ℝ))) - L| < q - max L 0 := hN n hnN
    have hupper := (abs_lt.mp hnear).2
    have hLmax : L ≤ max L 0 := le_max_left L 0
    have hr : |a n| ^ (1 / (n : ℝ)) < q := by linarith
    have hrnonneg : 0 ≤ |a n| ^ (1 / (n : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    -- raise to the n-th power to compare |a n| with q^n
    have hp : (|a n| ^ (1 / (n : ℝ))) ^ n ≤ q ^ n :=
      tII_1_14_pow_mono _ _ hrnonneg (le_of_lt hr) n
    have heq : |a n| = (|a n| ^ (1 / (n : ℝ))) ^ n :=
      (tII_1_14_root_pow |a n| n hn1 (abs_nonneg _)).symm
    show 0 ≤ |a n| ∧ |a n| ≤ q ^ n
    exact ⟨abs_nonneg _, by linarith⟩
  · intro hLgt hc
    -- a convergent series has terms tending to 0
    have hzero : Lim a 0 := tII_1_2 a hc
    obtain ⟨N₀, hN₀⟩ := hzero 1 (by norm_num)
    -- choose q with 1 < q < L
    obtain ⟨q, hqlo, hqhi⟩ := exists_between hLgt
    have hqone : 1 < q := hqlo
    have hqpos : 0 < q := by linarith
    have hε : 0 < L - q := by linarith
    obtain ⟨N₁, hN₁⟩ := hL (L - q) hε
    -- pick one index large enough for both conditions
    obtain ⟨n, hnN₁, hnN₀, hn1⟩ : ∃ n : ℕ, N₁ ≤ n ∧ N₀ ≤ n ∧ 1 ≤ n :=
      ⟨max N₁ (max N₀ 1), le_max_left _ _,
        le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩
    have hnear : |(|a n| ^ (1 / (n : ℝ))) - L| < L - q := hN₁ n hnN₁
    have hlower := (abs_lt.mp hnear).1
    -- the n-th root of |a n| is above q
    have hr : q < |a n| ^ (1 / (n : ℝ)) := by linarith
    -- |a n| is small
    have hsmall : |a n| < 1 := by
      have h := hN₀ n hnN₀
      simpa using h
    -- so the n-th power of the root exceeds 1
    have hqn : 1 < q ^ n := tII_1_14_pow_gt_one q hqone n hn1
    have hmono : q ^ n ≤ (|a n| ^ (1 / (n : ℝ))) ^ n :=
      tII_1_14_pow_mono q _ (le_of_lt hqpos) (le_of_lt hr) n
    have hrpow : 1 < (|a n| ^ (1 / (n : ℝ))) ^ n := lt_of_lt_of_le hqn hmono
    have heq : |a n| = (|a n| ^ (1 / (n : ℝ))) ^ n :=
      (tII_1_14_root_pow |a n| n hn1 (abs_nonneg _)).symm
    -- contradiction: |a n| < 1 but |a n| > 1
    linarith
end P_tII_1_14
alias tII_1_14 := P_tII_1_14.tII_1_14

/- II.1.16a: Abel's summation by parts -/
namespace P_tII_1_16a
theorem tII_1_16a (a b : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), a k * b k = (∑ k ∈ Finset.range (n + 1), a k) * b n + ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)) := by
  induction n with
  | zero =>
      simp [Finset.sum_range_succ]
  | succ n ih =>
      -- The left-hand sum gains its final term.
      have hL :
          (∑ k ∈ Finset.range (n + 2), a k * b k) =
            (∑ k ∈ Finset.range (n + 1), a k * b k) +
              a (n + 1) * b (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
      -- The partial sum of the a terms gains its final term.
      have hA :
          (∑ k ∈ Finset.range (n + 2), a k) =
            (∑ k ∈ Finset.range (n + 1), a k) + a (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
      -- The correction sum gains its final summand.
      have hT :
          (∑ k ∈ Finset.range (n + 1),
              (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1))) =
            (∑ k ∈ Finset.range n,
              (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1))) +
              (∑ j ∈ Finset.range (n + 1), a j) * (b n - b (n + 1)) := by
        rw [Finset.sum_range_succ]
      rw [hL, hA, hT, ih]
      ring
end P_tII_1_16a
alias tII_1_16a := P_tII_1_16a.tII_1_16a

/- II.1.16: Dirichlet's test -/
namespace P_tII_1_16
theorem tII_1_16 (a b : ℕ → ℝ) (K : ℝ) (hA : ∀ n : ℕ, |∑ k ∈ Finset.range n, a k| ≤ K) (hb : ∀ n, b (n + 1) ≤ b n) (h0 : Lim b 0) : Conv (fun n => a n * b n) := by
  let P : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, a k
  let c : ℕ → ℝ := fun k => P (k + 1) * (b k - b (k + 1))
  let f : ℕ → ℝ := fun n => P (n + 1) * b n

  -- The bound on the partial sums implies that K is nonnegative.
  have hK : 0 ≤ K := by
    simpa using hA 0

  -- The differences of b are nonnegative by monotonicity.
  have hdelta : ∀ k, 0 ≤ b k - b (k + 1) := by
    intro k
    linarith [hb k]

  -- The difference series converges to b 0.
  have hdiff : SumsTo (fun k => b k - b (k + 1)) (b 0) := by
    simpa using tII_1_7 b 0 h0

  -- The zero series converges to zero.
  have hzero : SumsTo (fun _ : ℕ => (0 : ℝ)) 0 := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro n hn
    simpa using hε

  -- Scaling the difference series gives a convergent comparison series.
  have hcompS :
      SumsTo (fun k => K * (b k - b (k + 1))) (K * b 0) := by
    have h := tII_1_3 (fun k => b k - b (k + 1))
      (fun _ => (0 : ℝ)) (b 0) 0 K 0 hdiff hzero
    simpa using h

  -- Consequently the comparison series converges.
  have hcomp : Conv (fun k => K * (b k - b (k + 1))) :=
    ⟨K * b 0, hcompS⟩

  -- Each term of c is bounded in absolute value by the comparison term.
  have hcBound : ∀ k, 0 ≤ |c k| ∧
      |c k| ≤ K * (b k - b (k + 1)) := by
    intro k
    have hd := hdelta k
    constructor
    · exact abs_nonneg _
    · dsimp [c]
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hA (k + 1)) hd

  -- Comparison shows that the series of absolute values of c converges.
  have hcabs : Conv (fun k => |c k|) := by
    apply tII_1_9 (fun k => |c k|)
      (fun k => K * (b k - b (k + 1))) 0
    · intro k hk
      exact hcBound k
    · exact hcomp

  -- Thus the series with terms c itself converges.
  have hcconv : Conv c := tII_1_15 c hcabs
  rcases hcconv with ⟨s, hs⟩

  -- The first term in the summation-by-parts identity tends to zero.
  have hf : Lim f 0 := by
    intro ε hε
    have hden : 0 < K + 1 := by linarith
    have hne : K + 1 ≠ 0 := ne_of_gt hden
    obtain ⟨N, hN⟩ := h0 (ε / (K + 1)) (div_pos hε hden)
    refine ⟨N, ?_⟩
    intro n hn
    have hsmall := hN n hn
    have hP : |P (n + 1)| ≤ K := by
      simpa [P] using hA (n + 1)
    have hP' : |P (n + 1)| ≤ K + 1 := by linarith
    have hprod : |f n| ≤ (K + 1) * |b n| := by
      dsimp [f]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hP' (abs_nonneg _)
    -- Bound (K + 1) * |b n| by ε using the smallness of b n.
    have hstrict : (K + 1) * |b n| < ε := by
      have h1 : |b n| < ε / (K + 1) := by
        rw [sub_zero] at hsmall
        exact hsmall
      have h2 : (K + 1) * |b n| < (K + 1) * (ε / (K + 1)) :=
        mul_lt_mul_of_pos_left h1 hden
      have h3 : (K + 1) * (ε / (K + 1)) = ε := by
        field_simp
      linarith
    simpa [f] using lt_of_le_of_lt hprod hstrict

  -- Choose a common tail on which both convergences hold.
  have hsumLim : Lim (fun n => ∑ k ∈ Finset.range n, a k * b k) s := by
    intro ε hε
    obtain ⟨Nf, hNf⟩ := hf (ε / 2) (by linarith)
    obtain ⟨Ns, hNs⟩ := hs (ε / 2) (by linarith)
    refine ⟨max Nf Ns + 1, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := le_max_left Nf Ns
    have h2 := le_max_right Nf Ns
    have hmNf : m ≥ Nf := by omega
    have hmNs : m ≥ Ns := by omega

    -- The summation-by-parts identity expresses this partial sum using f and c.
    have hid :
        (∑ k ∈ Finset.range (m + 1), a k * b k) =
          f m + ∑ k ∈ Finset.range m, c k := by
      simpa [P, c, f] using tII_1_16a a b m

    -- The two convergent pieces together approximate s.
    have hfm' : |f m| < ε / 2 := by
      have := hNf m hmNf
      rw [sub_zero] at this
      exact this
    have hcm : |(∑ k ∈ Finset.range m, c k) - s| < ε / 2 := hNs m hmNs
    have hclose :
        |(f m + ∑ k ∈ Finset.range m, c k) - s| < ε := by
      calc
        |(f m + ∑ k ∈ Finset.range m, c k) - s|
            = |f m + ((∑ k ∈ Finset.range m, c k) - s)| := by
                congr 1
                ring
        _ ≤ |f m| + |(∑ k ∈ Finset.range m, c k) - s| :=
              abs_add_le _ _
        _ < ε := by
              linarith

    show |(∑ k ∈ Finset.range (m + 1), a k * b k) - s| < ε
    rw [hid]
    exact hclose

  exact ⟨s, hsumLim⟩
end P_tII_1_16
alias tII_1_16 := P_tII_1_16.tII_1_16

/- II.1.17: Abel's test -/
namespace P_tII_1_17
lemma lim_bounded_aux (x : ℕ → ℝ) (l : ℝ) (h : Lim x l) :
    ∃ K, ∀ n, |x n| ≤ K := by
  -- Choose N so that all terms from N on lie within 1 of l.
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  refine ⟨(∑ k ∈ Finset.range N, |x k|) + (|l| + 1), ?_⟩
  intro n
  have hl : 0 ≤ |l| := abs_nonneg l
  -- The finite sum of absolute values is nonnegative.
  have hnon : 0 ≤ ∑ k ∈ Finset.range N, |x k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (x k))
  by_cases hn : n < N
  · -- Early terms are bounded by the finite sum of their absolute values.
    have hnmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hsum : |x n| ≤ ∑ k ∈ Finset.range N, |x k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (x k)) hnmem
    linarith
  · -- Late terms are within 1 of l, so they are bounded by |l| + 1.
    have hclose : |x n - l| < 1 := hN n (by omega)
    have habs : |x n| ≤ |x n - l| + |l| := by
      calc
        |x n| = |(x n - l) + l| := by congr 1 <;> ring
        _ ≤ |x n - l| + |l| := abs_add_le _ _
    linarith

lemma lim_sub_zero_aux (b : ℕ → ℝ) (l : ℝ) (h : Lim b l) :
    Lim (fun n => b n - l) 0 := by
  -- Shifting the sequence by its limit gives a sequence tending to zero.
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |b n - l| < ε := hN n hn
  show |b n - l - 0| < ε
  rw [sub_zero]
  exact h1

lemma lim_neg_sub_zero_aux (b : ℕ → ℝ) (l : ℝ) (h : Lim b l) :
    Lim (fun n => l - b n) 0 := by
  -- The reversed difference l - b n also tends to zero.
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |b n - l| < ε := hN n hn
  show |l - b n - 0| < ε
  rw [sub_zero, abs_sub_comm]
  exact h1

theorem tII_1_17 (a b : ℕ → ℝ) (ha : Conv a) (hb : (∀ n, b n ≤ b (n + 1)) ∨ ∀ n, b (n + 1) ≤ b n) (K : ℝ) (hK : ∀ n, |b n| ≤ K) : Conv (fun n => a n * b n) := by
  rcases ha with ⟨s, hs⟩
  -- The partial sums of the convergent series are bounded.
  have hs' : Lim (fun n => ∑ k ∈ Finset.range n, a k) s := hs
  obtain ⟨M, hM⟩ := lim_bounded_aux (fun n => ∑ k ∈ Finset.range n, a k) s hs'
  rcases hb with hinc | hdec
  · -- The bounded increasing sequence b converges to some limit l.
    have hbdd : ∃ B, ∀ n, b n ≤ B :=
      ⟨K, fun n => le_trans (le_abs_self (b n)) (hK n)⟩
    obtain ⟨l, hl⟩ : ∃ l, Lim b l := ⟨_, t2_9_5a b hinc hbdd⟩
    -- The sequence l - b n is decreasing.
    have hmono : ∀ n, (l - b (n + 1)) ≤ l - b n := fun n => by
      linarith [hinc n]
    -- The sequence l - b n tends to zero.
    have hzero : Lim (fun n => l - b n) 0 := lim_neg_sub_zero_aux b l hl
    -- Abel's auxiliary theorem gives convergence of the difference series.
    have hconv : Conv (fun n => a n * (l - b n)) :=
      tII_1_16 a (fun n => l - b n) M hM hmono hzero
    rcases hconv with ⟨t, ht⟩
    -- Combining with l times the original series gives the series of a n * b n.
    have hlin :
        SumsTo (fun n => (-1) * (a n * (l - b n)) + l * a n) ((-1) * t + l * s) :=
      tII_1_3 (fun n => a n * (l - b n)) a t s (-1) l ht hs
    have key : SumsTo (fun n => a n * b n) ((-1) * t + l * s) := by
      -- Rewrite the summand so that it matches the combined series.
      have e : (fun n => a n * b n) = (fun n => (-1) * (a n * (l - b n)) + l * a n) := by
        funext n
        ring
      rw [e]
      exact hlin
    exact ⟨(-1) * t + l * s, key⟩
  · -- The bounded decreasing sequence b converges to some limit l.
    have hbdd : ∃ m, ∀ n, m ≤ b n :=
      ⟨-K, fun n => by have := neg_abs_le (b n); linarith [hK n]⟩
    obtain ⟨l, hl⟩ : ∃ l, Lim b l := ⟨_, t2_9_5b b hdec hbdd⟩
    -- The sequence b n - l is decreasing.
    have hmono : ∀ n, (b (n + 1) - l) ≤ b n - l := fun n => by
      linarith [hdec n]
    -- The sequence b n - l tends to zero.
    have hzero : Lim (fun n => b n - l) 0 := lim_sub_zero_aux b l hl
    -- Abel's auxiliary theorem gives convergence of the difference series.
    have hconv : Conv (fun n => a n * (b n - l)) :=
      tII_1_16 a (fun n => b n - l) M hM hmono hzero
    rcases hconv with ⟨t, ht⟩
    -- Combining with l times the original series gives the series of a n * b n.
    have hlin :
        SumsTo (fun n => 1 * (a n * (b n - l)) + l * a n) (1 * t + l * s) :=
      tII_1_3 (fun n => a n * (b n - l)) a t s 1 l ht hs
    have key : SumsTo (fun n => a n * b n) (t + l * s) := by
      -- Rewrite the summand and the limit value so that they match the combined series.
      have e : (fun n => a n * b n) = (fun n => 1 * (a n * (b n - l)) + l * a n) := by
        funext n
        ring
      have ev : t + l * s = 1 * t + l * s := by ring
      rw [e, ev]
      exact hlin
    exact ⟨t + l * s, key⟩
end P_tII_1_17
alias tII_1_17 := P_tII_1_17.tII_1_17

/- II.1.18: Leibniz's test for alternating series -/
namespace P_tII_1_18
lemma alt_geom_partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k) =
      (1 - (-1 : ℝ) ^ n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

theorem tII_1_18 (b : ℕ → ℝ) (hb : ∀ n, b (n + 1) ≤ b n) (h0 : Lim b 0) : Conv (fun n => (-1) ^ n * b n) := by
  -- The powers of negative one have absolute value one.
  have hp (n : ℕ) : |(-1 : ℝ) ^ n| = 1 := by
    simp
  -- The partial sums of the alternating signs are bounded by one.
  have hA : ∀ n : ℕ, |∑ k ∈ Finset.range n, (-1 : ℝ) ^ k| ≤ 1 := by
    intro n
    rw [alt_geom_partial_sum]
    have htri : |1 - (-1 : ℝ) ^ n| ≤ 2 := by
      calc
        |1 - (-1 : ℝ) ^ n| = |1 + -((-1 : ℝ) ^ n)| := by
          congr 1 <;> ring
        _ ≤ |(1 : ℝ)| + |-((-1 : ℝ) ^ n)| := abs_add_le _ _
        _ = 2 := by rw [abs_one, abs_neg, hp n]; norm_num
    have heq :
        |(1 - (-1 : ℝ) ^ n) / 2| = |1 - (-1 : ℝ) ^ n| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    nlinarith
  -- Apply the convergence test to the bounded partial sums and the given sequence.
  exact tII_1_16 (fun n : ℕ => (-1 : ℝ) ^ n) b 1 hA hb h0
end P_tII_1_18
alias tII_1_18 := P_tII_1_18.tII_1_18

/- II.1.18b: The error of an alternating series -/
namespace P_tII_1_18b
lemma tII_b_nonneg (b : ℕ → ℝ) (hb : ∀ n, b (n + 1) ≤ b n)
    (h0 : Lim b 0) : ∀ n, 0 ≤ b n := by
  -- b is decreasing, so b (n + d) ≤ b n for every d
  have hmono : ∀ n d, b (n + d) ≤ b n := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega]
      exact le_trans (hb (n + d)) ih
  intro n
  by_contra h
  push_neg at h
  -- b n < 0, so eventually |b j| < -b n, which forces b j > b n
  obtain ⟨N, hN⟩ := h0 (-b n) (by linarith)
  have hclose := hN (n + N) (by omega)
  rw [sub_zero] at hclose
  have hlow := (abs_lt.mp hclose).1
  -- but b (n + N) ≤ b n, a contradiction
  have hup := hmono n N
  linarith

lemma tII_alt_rec (b : ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b (n + k)) =
      b n - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b (n + 1 + k) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.add_zero]
  have hsum :
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * b (n + (k + 1))) =
        -(∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b (n + 1 + k)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hidx : n + (k + 1) = n + 1 + k := by omega
    rw [hidx, pow_succ]
    ring
  rw [hsum]
  ring

lemma tII_alt_bound (b : ℕ → ℝ) (hb : ∀ n, b (n + 1) ≤ b n)
    (hpos : ∀ n, 0 ≤ b n) :
    ∀ n m, 0 ≤ (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b (n + k)) ∧
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b (n + k)) ≤ b n := by
  intro n m
  revert n
  induction m with
  | zero =>
      intro n
      -- the empty partial sum is 0, which lies in [0, b n]
      simp [hpos n]
  | succ m ih =>
      intro n
      -- peel off the first term: the sum equals b n minus the sum shifted by one
      rw [tII_alt_rec]
      obtain ⟨hh1, hh2⟩ := ih (n + 1)
      have hmono := hb n
      constructor
      · linarith
      · linarith

lemma tII_range_add (f : ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range (n + m), f k) =
      (∑ k ∈ Finset.range n, f k) +
        ∑ k ∈ Finset.range m, f (n + k) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      calc
        (∑ k ∈ Finset.range (n + (m + 1)), f k) =
            (∑ k ∈ Finset.range (n + m), f k) + f (n + m) := by
              rw [show n + (m + 1) = (n + m) + 1 by omega,
                Finset.sum_range_succ]
        _ = (∑ k ∈ Finset.range n, f k) +
              (∑ k ∈ Finset.range m, f (n + k)) + f (n + m) := by
                rw [ih]
        _ = (∑ k ∈ Finset.range n, f k) +
              ∑ k ∈ Finset.range (m + 1), f (n + k) := by
                rw [Finset.sum_range_succ]
                ring

lemma tII_shift_sum (b : ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (n + k) * b (n + k)) =
      (-1 : ℝ) ^ n *
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * b (n + k)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_add]
  ring

theorem tII_1_18b (b : ℕ → ℝ) (hb : ∀ n, b (n + 1) ≤ b n) (h0 : Lim b 0) (s : ℝ) (hs : SumsTo (fun n => (-1) ^ n * b n) s) (n : ℕ) : |s - ∑ k ∈ Finset.range n, (-1) ^ k * b k| ≤ b n := by
  -- every term b j is nonnegative
  have hpos : ∀ j, 0 ≤ b j := tII_b_nonneg b hb h0
  -- restate the convergence of the partial sums
  have hs' : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N,
      |(∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * b k) - s| < ε := hs
  -- key step: the partial sums from index n on stay within b n of P n
  have hkey : ∀ m, |(∑ k ∈ Finset.range (n + m), (-1 : ℝ) ^ k * b k) -
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * b k| ≤ b n := by
    intro m
    -- the difference of partial sums is a shifted alternating sum
    have hsplit := tII_range_add (fun k => (-1 : ℝ) ^ k * b k) n m
    have hdiff : (∑ k ∈ Finset.range (n + m), (-1 : ℝ) ^ k * b k) -
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * b k =
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (n + k) * b (n + k) := by
      have hs2 : (∑ k ∈ Finset.range (n + m), (-1 : ℝ) ^ k * b k) =
          (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * b k) +
            ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (n + k) * b (n + k) := hsplit
      linarith
    -- factor out the sign (-1)^n
    rw [hdiff, tII_shift_sum b n m]
    -- the inner alternating sum lies in [0, b n]
    have halt := tII_alt_bound b hb hpos n m
    -- the absolute value of the sign is 1
    have hsg : |(-1 : ℝ) ^ n| = 1 := by simp
    rw [abs_mul, hsg, one_mul, abs_le]
    constructor
    · linarith [halt.1, hpos n]
    · linarith [halt.2]
  -- pass to the limit: if |s - P n| > b n, a far-out partial sum gives a contradiction
  by_contra hbad
  push_neg at hbad
  obtain ⟨N, hN⟩ := hs' (|s - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * b k| - b n) (by linarith)
  have hnear := hN (n + N) (by omega)
  have hcomm : |s - ∑ k ∈ Finset.range (n + N), (-1 : ℝ) ^ k * b k| =
      |(∑ k ∈ Finset.range (n + N), (-1 : ℝ) ^ k * b k) - s| :=
    abs_sub_comm _ _
  have htri := abs_sub_le s (∑ k ∈ Finset.range (n + N), (-1 : ℝ) ^ k * b k)
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * b k)
  have hk := hkey N
  linarith
end P_tII_1_18b
alias tII_1_18b := P_tII_1_18b.tII_1_18b

/- II.1.20a: Finite sums far out are small -/
namespace P_tII_1_20a
theorem tII_1_20a (a : ℕ → ℝ) (h : AbsConv a) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Finset ℕ, (∀ k ∈ s, N ≤ k) → ∑ k ∈ s, |a k| < ε := by
  -- Absolute convergence gives the Cauchy criterion for the series of absolute values.
  have habs : Conv (fun n => |a n|) := h
  have hcauchy := (tII_1_5 (fun n => |a n|)).mp habs
  -- Pick a tail threshold N so that block sums of |a| beyond N are below ε.
  obtain ⟨N, htail⟩ := hcauchy ε hε
  refine ⟨N, ?_⟩
  intro s hs
  -- Every index of s lies in the interval [N, s.sup id + 1 + N).
  have hsub : s ⊆ Finset.Ico N (s.sup id + 1 + N) := by
    intro k hk
    rw [Finset.mem_Ico]
    have hksup : k ≤ s.sup id := Finset.le_sup (f := id) hk
    exact ⟨hs k hk, by omega⟩
  -- The right endpoint is at least N.
  have hNM : N ≤ s.sup id + 1 + N := by omega
  -- The block sum of |a| over that interval is below ε, by the Cauchy bound.
  have hInt : ∑ k ∈ Finset.Ico N (s.sup id + 1 + N), |a k| < ε := by
    have h1 := htail N (s.sup id + 1 + N) le_rfl hNM
    exact (abs_lt.mp h1).2
  -- Since all terms are nonnegative, the finite sum over s is at most the block sum.
  have hle : (∑ k ∈ s, |a k|) ≤ ∑ k ∈ Finset.Ico N (s.sup id + 1 + N), |a k| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k _ _
    exact abs_nonneg (a k)
  -- Combine the two bounds.
  exact lt_of_le_of_lt hle hInt
end P_tII_1_20a
alias tII_1_20a := P_tII_1_20a.tII_1_20a

/- II.1.20b: A rearrangement reaches the first terms -/
namespace P_tII_1_20b
theorem tII_1_20b (σ : ℕ ≃ ℕ) (N : ℕ) : ∃ M : ℕ, ∀ m ≥ M, Finset.range N ⊆ (Finset.range m).image σ := by
  refine ⟨(Finset.range N).sup (fun k => σ.symm k) + 1, ?_⟩
  intro m hm k hk
  have hbound : σ.symm k ≤ (Finset.range N).sup (fun k => σ.symm k) := by
    exact Finset.le_sup (f := fun k => σ.symm k) hk
  have hindex : σ.symm k < m := by
    omega
  refine Finset.mem_image.mpr ⟨σ.symm k, ?_, ?_⟩
  · simpa only [Finset.mem_range] using hindex
  · simp
end P_tII_1_20b
alias tII_1_20b := P_tII_1_20b.tII_1_20b

/- II.1.20c: A rearrangement converges absolutely -/
namespace P_tII_1_20c
theorem tII_1_20c (a : ℕ → ℝ) (σ : ℕ ≃ ℕ) (h : AbsConv a) : AbsConv (fun n => a (σ n)) := by
  -- The terms of the absolute-value series are nonnegative.
  have habs_nonneg : ∀ n, 0 ≤ |a n| := by
    intro n
    exact abs_nonneg (a n)
  obtain ⟨s, hs⟩ := h
  -- Every partial sum of the original absolute-value series is bounded by its sum.
  have hbound : ∀ n, ∑ k ∈ Finset.range n, |a k| ≤ s := by
    intro n
    exact tII_1_8b (fun k => |a k|) habs_nonneg s hs n
  change Conv (fun n => |a (σ n)|)
  apply (tII_1_8 (fun n => |a (σ n)|) (by
    intro n
    exact abs_nonneg (a (σ n)))).2
  refine ⟨s, ?_⟩
  intro m
  -- The image of the first m indices lies inside the initial segment below
  -- (the largest of those indices) + 1.
  have hsub : (Finset.range m).image σ ⊆
      Finset.range ((Finset.range m).sup σ + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    have hle : σ i ≤ (Finset.range m).sup σ := Finset.le_sup (f := σ) hi
    simp only [Finset.mem_range]
    omega
  -- The sum over the image is bounded by the sum over that initial segment.
  have hsumle :
      ∑ k ∈ (Finset.range m).image σ, |a k| ≤
        ∑ k ∈ Finset.range ((Finset.range m).sup σ + 1), |a k| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k hk hkn
    exact abs_nonneg (a k)
  -- Injectivity of the permutation identifies the rearranged sum with the image sum.
  have heq :
      (∑ n ∈ Finset.range m, |a (σ n)|) =
        ∑ k ∈ (Finset.range m).image σ, |a k| := by
    symm
    apply Finset.sum_image
    intro x _ y _ hxy
    exact σ.injective hxy
  calc
    ∑ n ∈ Finset.range m, |a (σ n)| =
        ∑ k ∈ (Finset.range m).image σ, |a k| := heq
    _ ≤ ∑ k ∈ Finset.range ((Finset.range m).sup σ + 1), |a k| := hsumle
    _ ≤ s := hbound _
end P_tII_1_20c
alias tII_1_20c := P_tII_1_20c.tII_1_20c

/- II.1.20: Rearranging an absolutely convergent series -/
namespace P_tII_1_20
theorem tII_1_20 (a : ℕ → ℝ) (σ : ℕ ≃ ℕ) (h : AbsConv a) (s : ℝ) (hs : SumsTo a s) : AbsConv (fun n => a (σ n)) ∧ SumsTo (fun n => a (σ n)) s := by
  -- The first part is the absolute convergence of the rearranged series.
  constructor
  · exact tII_1_20c a σ h
  -- For the second part, show the rearranged partial sums converge to s.
  · change Lim (fun n => ∑ k ∈ Finset.range n, a (σ k)) s
    intro ε hε
    -- Take the tail threshold N₁ for ε / 2 from absolute convergence.
    obtain ⟨N₁, htail⟩ := tII_1_20a a h (ε / 2) (by linarith)
    -- Take the partial-sum threshold N₀ for ε / 2.
    obtain ⟨N₀, hpartial⟩ := hs (ε / 2) (by linarith)
    -- Choose a single index N beyond both thresholds.
    obtain ⟨N, hN₁, hN₀⟩ : ∃ N : ℕ, N₁ ≤ N ∧ N₀ ≤ N :=
      ⟨max N₁ N₀, le_max_left _ _, le_max_right _ _⟩
    -- The original partial sum at N is within ε / 2 of s.
    have hclose : |(∑ k ∈ Finset.range N, a k) - s| < ε / 2 := by
      exact hpartial N hN₀
    -- Choose M so that for m ≥ M, the permuted range m contains the first N indices.
    obtain ⟨M, hM⟩ := tII_1_20b σ N
    refine ⟨M, ?_⟩
    intro m hm
    show |(∑ k ∈ Finset.range m, a (σ k)) - s| < ε
    -- The permuted partial sum equals the sum over the image set T.
    have hperm : ∑ k ∈ Finset.image σ (Finset.range m), a k
        = ∑ k ∈ Finset.range m, a (σ k) :=
      Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)
    -- The image T contains range N.
    have hinc : Finset.range N ⊆ Finset.image σ (Finset.range m) :=
      hM m hm
    -- Splitting T into range N and the remaining part gives the difference.
    have hsplit : ∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, a k
        = (∑ k ∈ Finset.image σ (Finset.range m), a k) - ∑ k ∈ Finset.range N, a k := by
      have h1 := Finset.sum_sdiff (f := a) hinc
      linarith
    -- Every index in the remaining part is at least N₁.
    have hmem : ∀ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, N₁ ≤ k := by
      intro k hk
      obtain ⟨_, hkN⟩ := Finset.mem_sdiff.mp hk
      have hnlt : ¬ k < N := fun hlt => hkN (Finset.mem_range.mpr hlt)
      omega
    -- The tail sum of a over the remaining part is below ε / 2.
    have htailBound : |∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, a k| < ε / 2 := by
      have h1 := htail (Finset.image σ (Finset.range m) \ Finset.range N) hmem
      have h2 : |∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, a k|
          ≤ ∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, |a k| :=
        Finset.abs_sum_le_sum_abs a _
      linarith
    -- Express the permuted partial sum minus s as tail plus original error.
    have hdiff : (∑ k ∈ Finset.range m, a (σ k)) - s
        = (∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, a k)
          + ((∑ k ∈ Finset.range N, a k) - s) := by
      linarith [hperm, hsplit]
    -- Apply the triangle inequality to finish.
    have htri := abs_add_le (∑ k ∈ Finset.image σ (Finset.range m) \ Finset.range N, a k)
      ((∑ k ∈ Finset.range N, a k) - s)
    rw [hdiff]
    linarith
end P_tII_1_20
alias tII_1_20 := P_tII_1_20.tII_1_20

/- II.1.22b: The triangle lies in the square -/
namespace P_tII_1_22b
theorem tII_1_22b (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) : ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), a k * b (m - k) ≤ (∑ i ∈ Finset.range n, a i) * ∑ j ∈ Finset.range n, b j := by
  classical
  -- Step 1: the nested sum is a sum over the sigma set of pairs (m, k) with k ≤ m < n.
  have hsum : (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), a k * b (m - k)) =
      ∑ x ∈ (Finset.range n).sigma (fun m => Finset.range (m + 1)),
        a x.2 * b (x.1 - x.2) := by
    simp [Finset.sum_sigma']
  -- Step 2: reindex the sigma sum by the pairs (k, m - k), which lie in the square with i + j < n.
  have hT : (∑ x ∈ (Finset.range n).sigma (fun m => Finset.range (m + 1)),
        a x.2 * b (x.1 - x.2)) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 + p.2 < n),
        a p.1 * b p.2 := by
    refine Finset.sum_nbij'
      (fun x : Sigma (fun _ : ℕ => ℕ) => ((x.2, x.1 - x.2) : ℕ × ℕ))
      (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Sigma (fun _ : ℕ => ℕ)))
      ?_ ?_ ?_ ?_ ?_
    · -- the image of a sigma pair lies in the filtered square
      rintro ⟨m, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hm, hk⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · -- the preimage of a pair with i + j < n lies in the sigma set
      rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hi, hj⟩, hij⟩ := hp
      show (⟨i + j, i⟩ : Sigma (fun _ : ℕ => ℕ)) ∈
        (Finset.range n).sigma (fun m => Finset.range (m + 1))
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · -- going to the pair and back gives the identity on the sigma set
      rintro ⟨m, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hm, hk⟩ := hx
      show (⟨k + (m - k), k⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m, k⟩
      rw [Sigma.mk.inj_iff]
      exact ⟨by omega, HEq.rfl⟩
    · -- going to the sigma pair and back gives the identity on the square
      rintro ⟨i, j⟩ hp
      show ((i, i + j - i) : ℕ × ℕ) = (i, j)
      rw [show i + j - i = j by omega]
    · -- the summands agree
      intro x hx
      rfl
  -- Step 3: drop the pairs with i + j ≥ n, since all terms are nonnegative.
  have hle : (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 + p.2 < n),
        a p.1 * b p.2) ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n, a p.1 * b p.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (Finset.mem_filter.mp hp).1
    · intro p _ _
      exact mul_nonneg (ha _) (hb _)
  -- Step 4: the sum over the full square is the product of the two sums.
  have hprod : (∑ p ∈ Finset.range n ×ˢ Finset.range n, a p.1 * b p.2) =
      (∑ i ∈ Finset.range n, a i) * ∑ j ∈ Finset.range n, b j := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Finset.mul_sum]
  -- Conclude by chaining the steps.
  rw [hsum, hT]
  exact hle.trans hprod.le
end P_tII_1_22b
alias tII_1_22b := P_tII_1_22b.tII_1_22b

/- II.1.22c: The square lies in the triangle of twice the size -/
namespace P_tII_1_22c
theorem tII_1_22c (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) : (∑ i ∈ Finset.range n, a i) * ∑ j ∈ Finset.range n, b j ≤ ∑ m ∈ Finset.range (2 * n), ∑ k ∈ Finset.range (m + 1), a k * b (m - k) := by
  -- Express the product as a sum over the square of pairs.
  have hL : (∑ i ∈ Finset.range n, a i) * ∑ j ∈ Finset.range n, b j
      = ∑ p ∈ Finset.range n ×ˢ Finset.range n, a p.1 * b p.2 := by
    calc
      _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * b j := by
        rw [Finset.sum_mul_sum]
      _ = ∑ p ∈ Finset.range n ×ˢ Finset.range n, a p.1 * b p.2 := by
        rw [← Finset.sum_product']
  -- Express the right-hand side as a sum over its sigma index set.
  have hR : ∑ m ∈ Finset.range (2 * n), ∑ k ∈ Finset.range (m + 1), a k * b (m - k)
      = ∑ x ∈ (Finset.range (2 * n)).sigma (fun m => Finset.range (m + 1)), a x.2 * b (x.1 - x.2) := by
    simp [Finset.sum_sigma']
  -- The map from a pair to its sum and first coordinate is injective.
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ↑(Finset.range n ×ˢ Finset.range n) := by
    intro p _ q _ h
    simp only [Sigma.mk.inj_iff, heq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext h2 (by omega)
  -- Reindex the square by this injective map.
  have key : ∑ p ∈ Finset.range n ×ˢ Finset.range n, a p.1 * b p.2
      = ∑ x ∈ (Finset.range n ×ˢ Finset.range n).image
          (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)), a x.2 * b (x.1 - x.2) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p _
    simp
  -- The reindexed square is contained in the sigma index set.
  rw [hL, hR, key]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro x _ _
    exact mul_nonneg (ha _) (hb _)
end P_tII_1_22c
alias tII_1_22c := P_tII_1_22c.tII_1_22c

/- II.1.22a: The Cauchy product of nonnegative series -/
namespace P_tII_1_22a
theorem tII_1_22a (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (s t : ℝ) (hs : SumsTo a s) (ht : SumsTo b t) : SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) (s * t) := by
  let p : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, a k
  let q : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, b k
  let d : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

  -- The limits of the two original partial-sum sequences are s and t.
  have hp_lim : Lim p s := by
    change Lim p s at hs
    exact hs
  have hq_lim : Lim q t := by
    change Lim q t at ht
    exact ht

  -- The limits s and t are nonnegative.
  have hs_nonneg : 0 ≤ s := by
    have h := tII_1_8b a ha s hs 0
    simpa using h
  have ht_nonneg : 0 ≤ t := by
    have h := tII_1_8b b hb t ht 0
    simpa using h

  -- Every term of the Cauchy product is nonnegative.
  have hd_nonneg : ∀ n, 0 ≤ d n := by
    intro n
    change 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
    exact Finset.sum_nonneg fun k hk => mul_nonneg (ha k) (hb (n - k))

  -- The original partial sums are nonnegative.
  have hp_nonneg : ∀ n, 0 ≤ p n := by
    intro n
    exact Finset.sum_nonneg fun k hk => ha k
  have hq_nonneg : ∀ n, 0 ≤ q n := by
    intro n
    exact Finset.sum_nonneg fun k hk => hb k

  -- The Cauchy-product partial sums are bounded above by s * t.
  have hbound : ∀ n, (∑ k ∈ Finset.range n, d k) ≤ s * t := by
    intro n
    calc
      (∑ k ∈ Finset.range n, d k) ≤ p n * q n := by
        simpa [d, p, q] using tII_1_22b a b ha hb n
      _ ≤ s * t := by
        exact mul_le_mul (tII_1_8b a ha s hs n)
          (tII_1_8b b hb t ht n) (hq_nonneg n) hs_nonneg

  -- The nonnegative Cauchy-product series therefore converges.
  have hconv : Conv d :=
    (tII_1_8 d hd_nonneg).2 ⟨s * t, hbound⟩
  rcases hconv with ⟨c, hc⟩

  -- The product of the original partial sums tends to s * t.
  have hp : Filter.Tendsto p Filter.atTop (nhds s) :=
    (tII_1_0 p s).mp hp_lim
  have hq : Filter.Tendsto q Filter.atTop (nhds t) :=
    (tII_1_0 q t).mp hq_lim
  have hpq : Filter.Tendsto (fun n => p n * q n) Filter.atTop (nhds (s * t)) :=
    hp.mul hq

  -- The Cauchy-product partial sums tend to c.
  have hc_lim : Lim (fun n => ∑ k ∈ Finset.range n, d k) c := by
    change Lim (fun n => ∑ k ∈ Finset.range n, d k) c at hc
    exact hc
  have hC : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, d k)
      Filter.atTop (nhds c) :=
    (tII_1_0 (fun n => ∑ k ∈ Finset.range n, d k) c).mp hc_lim

  -- The Cauchy-product partial sums along indices 2 * n also tend to c.
  have hc2_lim : Lim (fun n => ∑ k ∈ Finset.range (2 * n), d k) c := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact hN (2 * n) (by omega)
  have hC2 : Filter.Tendsto (fun n => ∑ k ∈ Finset.range (2 * n), d k)
      Filter.atTop (nhds c) :=
    (tII_1_0 (fun n => ∑ k ∈ Finset.range (2 * n), d k) c).mp hc2_lim

  -- The product partial sums are bounded above by the Cauchy-product partial sums at 2 * n.
  have hcompare : ∀ n, p n * q n ≤ ∑ k ∈ Finset.range (2 * n), d k := by
    intro n
    simpa [d, p, q] using tII_1_22c a b ha hb n
  -- Passing to the limit gives s * t ≤ c.
  have hst_le_c : s * t ≤ c :=
    le_of_tendsto_of_tendsto' hpq hC2 hcompare

  -- The constant sequence s * t tends to s * t.
  have hconst : Filter.Tendsto (fun _ : ℕ => s * t) Filter.atTop (nhds (s * t)) :=
    tendsto_const_nhds
  -- Passing to the limit gives c ≤ s * t.
  have hc_le_st : c ≤ s * t :=
    le_of_tendsto_of_tendsto' hC hconst hbound

  -- The two bounds identify c with s * t.
  have hc_eq : c = s * t := le_antisymm hc_le_st hst_le_c

  -- Thus the Cauchy-product partial sums tend to s * t.
  change Lim
    (fun n => ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (k + 1), a j * b (k - j)) (s * t)
  simpa [d, hc_eq] using hc_lim
end P_tII_1_22a
alias tII_1_22a := P_tII_1_22a.tII_1_22a

/- II.1.22d: An absolutely convergent series is a difference of nonnegative ones -/
namespace P_tII_1_22d
theorem tII_1_22d (a : ℕ → ℝ) (ha : AbsConv a) (s : ℝ) (hs : SumsTo a s) : ∃ (u v : ℕ → ℝ) (p q : ℝ), (∀ n, 0 ≤ u n) ∧ (∀ n, 0 ≤ v n) ∧ SumsTo u p ∧ SumsTo v q ∧ (∀ n, a n = u n - v n) ∧ s = p - q := by
  -- Take the sum t of the absolute-value series.
  rcases ha with ⟨t, ht⟩
  -- Define the two nonnegative parts and their sums.
  let u : ℕ → ℝ := fun n => (1 / 2 : ℝ) * |a n| + (1 / 2 : ℝ) * a n
  let v : ℕ → ℝ := fun n => (1 / 2 : ℝ) * |a n| + (-(1 / 2 : ℝ)) * a n
  let p : ℝ := (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * s
  let q : ℝ := (1 / 2 : ℝ) * t + (-(1 / 2 : ℝ)) * s
  refine ⟨u, v, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The first part is nonnegative, since a n ≥ -|a n|.
    intro n
    show (0 : ℝ) ≤ (1 / 2 : ℝ) * |a n| + (1 / 2 : ℝ) * a n
    linarith [neg_abs_le (a n), abs_nonneg (a n)]
  · -- The second part is nonnegative, since a n ≤ |a n|.
    intro n
    show (0 : ℝ) ≤ (1 / 2 : ℝ) * |a n| + (-(1 / 2 : ℝ)) * a n
    linarith [le_abs_self (a n), abs_nonneg (a n)]
  · -- The first part has sum p, by linearity of series sums.
    change SumsTo
      (fun n => (1 / 2 : ℝ) * |a n| + (1 / 2 : ℝ) * a n)
      ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * s)
    exact tII_1_3 (fun n => |a n|) a t s (1 / 2 : ℝ) (1 / 2 : ℝ) ht hs
  · -- The second part has sum q, by linearity of series sums.
    change SumsTo
      (fun n => (1 / 2 : ℝ) * |a n| + (-(1 / 2 : ℝ)) * a n)
      ((1 / 2 : ℝ) * t + (-(1 / 2 : ℝ)) * s)
    exact tII_1_3 (fun n => |a n|) a t s (1 / 2 : ℝ) (-(1 / 2 : ℝ)) ht hs
  · -- Their difference is the original term a n.
    intro n
    dsimp [u, v]
    ring
  · -- Their sums differ by s.
    dsimp [p, q]
    ring
end P_tII_1_22d
alias tII_1_22d := P_tII_1_22d.tII_1_22d

/- II.1.22e: The Cauchy product of absolutely convergent series converges absolutely -/
namespace P_tII_1_22e
theorem tII_1_22e (a b : ℕ → ℝ) (ha : AbsConv a) (hb : AbsConv b) : AbsConv (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) := by
  -- Obtain sums for the absolute values of each factor.
  rcases ha with ⟨s, hs⟩
  rcases hb with ⟨t, ht⟩

  -- The convolution of the absolute values has sum equal to the product.
  have hnonneg_a : ∀ n, 0 ≤ |a n| := by
    intro n
    exact abs_nonneg _
  have hnonneg_b : ∀ n, 0 ≤ |b n| := by
    intro n
    exact abs_nonneg _
  have hconv_prod :
      SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)|) (s * t) :=
    tII_1_22a (fun n => |a n|) (fun n => |b n|) hnonneg_a hnonneg_b s t hs ht
  -- Thus that convolution is a convergent majorant.
  have hmajorant :
      Conv (fun n => ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)|) :=
    ⟨s * t, hconv_prod⟩

  -- Each term of the absolute convolution is bounded by the majorant.
  have hbound (n : ℕ) :
      |∑ k ∈ Finset.range (n + 1), a k * b (n - k)| ≤
        ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)| := by
    calc
      |∑ k ∈ Finset.range (n + 1), a k * b (n - k)| ≤
          ∑ k ∈ Finset.range (n + 1), |a k * b (n - k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)| := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [abs_mul]

  -- Apply the comparison theorem to conclude absolute convergence.
  have hconv :
      Conv (fun n => |∑ k ∈ Finset.range (n + 1), a k * b (n - k)|) :=
    tII_1_9
      (fun n => |∑ k ∈ Finset.range (n + 1), a k * b (n - k)|)
      (fun n => ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)|)
      0
      (by
        intro n hn
        exact ⟨abs_nonneg _, hbound n⟩)
      hmajorant
  exact hconv
end P_tII_1_22e
alias tII_1_22e := P_tII_1_22e.tII_1_22e

/- II.1.22: The Cauchy product of absolutely convergent series -/
namespace P_tII_1_22
lemma sub_sumsTo_aux (f g : ℕ → ℝ) (s t : ℝ) (hf : SumsTo f s) (hg : SumsTo g t) :
    SumsTo (fun n => f n - g n) (s - t) := by
  have h := tII_1_3 f g s t 1 (-1) hf hg
  convert h using 1 <;> first | (funext n; ring) | ring

theorem tII_1_22 (a b : ℕ → ℝ) (ha : AbsConv a) (hb : AbsConv b) (s t : ℝ) (hs : SumsTo a s) (ht : SumsTo b t) : AbsConv (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) ∧ SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) (s * t) := by
  constructor
  · -- The Cauchy product of absolutely convergent series is absolutely convergent.
    exact tII_1_22e a b ha hb
  · -- Split each series into a difference of two nonnegative series.
    obtain ⟨u, v, p, q, hu, hv, hup, hvq, hav, hspq⟩ := tII_1_22d a ha s hs
    obtain ⟨u', v', p', q', hu', hv', hup', hvq', hbv, htpq⟩ := tII_1_22d b hb t ht
    -- The four Cauchy products of nonnegative parts converge to the products of their limits.
    have hF1 : SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), u k * u' (n - k)) (p * p') :=
      tII_1_22a u u' hu hu' p p' hup hup'
    have hF2 : SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), u k * v' (n - k)) (p * q') :=
      tII_1_22a u v' hu hv' p q' hup hvq'
    have hF3 : SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), v k * u' (n - k)) (q * p') :=
      tII_1_22a v u' hv hu' q p' hvq hup'
    have hF4 : SumsTo (fun n => ∑ k ∈ Finset.range (n + 1), v k * v' (n - k)) (q * q') :=
      tII_1_22a v v' hv hv' q q' hvq hvq'
    -- Subtracting the first two products gives a series converging to p p' - p q'.
    have hx : SumsTo (fun n => (∑ k ∈ Finset.range (n + 1), u k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), u k * v' (n - k)) (p * p' - p * q') :=
      sub_sumsTo_aux _ _ _ _ hF1 hF2
    -- Subtracting the last two products gives a series converging to q p' - q q'.
    have hy : SumsTo (fun n => (∑ k ∈ Finset.range (n + 1), v k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), v k * v' (n - k)) (q * p' - q * q') :=
      sub_sumsTo_aux _ _ _ _ hF3 hF4
    -- Subtracting these two differences gives a series converging to the combined limit.
    have hxy : SumsTo (fun n => ((∑ k ∈ Finset.range (n + 1), u k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), u k * v' (n - k)) - ((∑ k ∈ Finset.range (n + 1), v k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), v k * v' (n - k))) ((p * p' - p * q') - (q * p' - q * q')) :=
      sub_sumsTo_aux _ _ _ _ hx hy
    -- Pointwise, the Cauchy product equals the combination of the four convolutions.
    have hfun : (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) = (fun n => ((∑ k ∈ Finset.range (n + 1), u k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), u k * v' (n - k)) - ((∑ k ∈ Finset.range (n + 1), v k * u' (n - k)) - ∑ k ∈ Finset.range (n + 1), v k * v' (n - k))) := by
      funext n
      -- Each term a k * b (n - k) expands into the four product terms.
      have hterm : ∀ k ∈ Finset.range (n + 1), a k * b (n - k) = u k * u' (n - k) - u k * v' (n - k) - (v k * u' (n - k) - v k * v' (n - k)) := by
        intro k _
        rw [hav k, hbv (n - k)]
        ring
      -- Summing the expansions and distributing the sums gives the claimed identity.
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib]
    -- The product of the sums equals the combined limit.
    have hval : s * t = (p * p' - p * q') - (q * p' - q * q') := by
      rw [hspq, htpq]
      ring
    -- Conclude by rewriting the sequence and the limit.
    rw [hfun, hval]
    exact hxy
end P_tII_1_22
alias tII_1_22 := P_tII_1_22.tII_1_22

/- II.1.23: Grouping the terms of a convergent series -/
namespace P_tII_1_23
theorem tII_1_23 (a : ℕ → ℝ) (s : ℝ) (h : SumsTo a s) (m : ℕ → ℕ) (h0 : m 0 = 0) (hm : StrictMono m) : SumsTo (fun k => ∑ j ∈ Finset.Ico (m k) (m (k + 1)), a j) s := by
  -- The first n groups sum to the first m n terms.
  have hsum : ∀ n, (∑ k ∈ Finset.range n, ∑ j ∈ Finset.Ico (m k) (m (k + 1)), a j) = ∑ j ∈ Finset.range (m n), a j := by
    intro n
    induction n with
    | zero =>
        simp [h0]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        -- Strict monotonicity gives m n ≤ m (n + 1), so the interval [m n, m (n+1)) is the gap between the two ranges.
        have hmle : m n ≤ m (n + 1) := (hm (Nat.lt_succ_self n)).le
        exact Finset.sum_range_add_sum_Ico a hmle
  change Lim (fun n => ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Ico (m k) (m (k + 1)), a j) s
  change Lim (fun n => ∑ k ∈ Finset.range n, a k) s at h
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  -- The partial sum index m n is at least n, hence at least N.
  have hnm : N ≤ m n := le_trans hn (hm.id_le n)
  -- Remove the beta-redex so the rewrite with the grouping identity applies.
  dsimp only
  rw [hsum n]
  exact hN (m n) hnm
end P_tII_1_23
alias tII_1_23 := P_tII_1_23.tII_1_23

