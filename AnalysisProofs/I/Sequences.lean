import AnalysisProofs.I.Definitions

/-! # Sequences -/

open Course
set_option linter.all false

/- 2.2.3: A constant sequence converges -/
namespace P_t2_2_3
theorem t2_2_3 (c : ℝ) : Lim (fun _ => c) c := by
  -- Unfold the definition of convergence.
  intro ε hε
  -- Choose zero as the index from which the bound holds.
  refine ⟨0, ?_⟩
  intro n hn
  -- The constant sequence differs from its limit by zero.
  simpa using hε
end P_t2_2_3
alias t2_2_3 := P_t2_2_3.t2_2_3

/- 2.2.6: The limit is unique -/
namespace P_t2_2_6
theorem t2_2_6 (a : ℕ → ℝ) (l m : ℝ) (hl : Lim a l) (hm : Lim a m) : l = m := by
  -- Assume, for contradiction, that the two limits differ.
  by_contra h
  -- The distance between the two proposed limits is positive.
  have hdist : 0 < |l - m| := abs_pos.mpr (sub_ne_zero.mpr h)
  -- Half that distance is a positive tolerance.
  have hε : 0 < |l - m| / 2 := by linarith
  -- The first limit gives an index after which the terms are close to l.
  obtain ⟨N₁, hN₁⟩ := hl _ hε
  -- The second limit gives an index after which the terms are close to m.
  obtain ⟨N₂, hN₂⟩ := hm _ hε
  -- Both bounds hold at the larger of the two indices.
  have h₁ : |a (max N₁ N₂) - l| < |l - m| / 2 :=
    hN₁ (max N₁ N₂) (le_max_left _ _)
  have h₂ : |a (max N₁ N₂) - m| < |l - m| / 2 :=
    hN₂ (max N₁ N₂) (le_max_right _ _)
  -- Unpack the absolute value bounds into two-sided inequalities.
  obtain ⟨h₁a, h₁b⟩ := abs_lt.mp h₁
  obtain ⟨h₂a, h₂b⟩ := abs_lt.mp h₂
  -- Split on the sign of l - m, so that |l - m| is replaced by a linear expression.
  -- In each case, l - m (or m - l) is bounded by the sum of the two errors, which is |l - m|.
  -- This contradicts the strict inequality, so the assumption fails.
  rcases abs_cases (l - m) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    linarith [h₁a, h₁b, h₂a, h₂b]
end P_t2_2_6
alias t2_2_6 := P_t2_2_6.t2_2_6

/- 2.3.2: Reciprocals of sequences tending to infinity -/
namespace P_t2_3_2
theorem t2_3_2 (a : ℕ → ℝ) (h0 : ∀ n, a n ≠ 0) (h : LimTop a ∨ LimBot a) : Lim (fun n => 1 / a n) 0 := by
  intro ε hε
  rcases h with htop | hbot
  · -- Eventually the terms exceed the reciprocal of epsilon.
    obtain ⟨N, hN⟩ := htop (1 / ε)
    refine ⟨N, ?_⟩
    intro n hn
    have ha : 1 / ε < a n := hN n hn
    -- These terms are positive.
    have hp : 0 < a n := by
      have hrec : 0 < 1 / ε := by positivity
      linarith
    -- Multiplication by epsilon gives the needed product bound.
    have hprod : 1 < ε * a n := by
      have hmul := mul_lt_mul_of_pos_left ha hε
      have hs : ε * (1 / ε) = 1 := by field_simp
      rw [hs] at hmul
      exact hmul
    -- The reciprocal is positive and less than epsilon.
    have hsmall : 1 / a n < ε := (div_lt_iff₀ hp).2 hprod
    have habs : |1 / a n| = 1 / a n := by
      rw [abs_of_pos (div_pos (by norm_num) hp)]
    rw [sub_zero, habs]
    exact hsmall
  · -- Eventually the terms are below the negative reciprocal of epsilon.
    obtain ⟨N, hN⟩ := hbot (-1 / ε)
    refine ⟨N, ?_⟩
    intro n hn
    -- Rewrite -1/ε as -(1/ε), so the bound is in terms of the atom 1/ε.
    have h3 : (-1 : ℝ) / ε = -(1 / ε) := by ring
    have h1 : a n < -(1 / ε) := by
      linarith [hN n hn, h3]
    -- The negated terms exceed the reciprocal of epsilon.
    have hneg : 1 / ε < -(a n) := by
      linarith
    have hp : 0 < -(a n) := by
      have hrec : 0 < 1 / ε := by positivity
      linarith
    -- Multiplication by epsilon gives the needed product bound.
    have hprod : 1 < ε * (-(a n)) := by
      have hmul := mul_lt_mul_of_pos_left hneg hε
      have hs : ε * (1 / ε) = 1 := by field_simp
      rw [hs] at hmul
      exact hmul
    -- The absolute reciprocal is less than epsilon.
    have hsmall : 1 / (-(a n)) < ε := (div_lt_iff₀ hp).2 hprod
    have habs : |1 / a n| = 1 / (-(a n)) := by
      rw [abs_div, abs_one, abs_of_neg (by linarith : a n < 0)]
    rw [sub_zero, habs]
    exact hsmall
end P_t2_3_2
alias t2_3_2 := P_t2_3_2.t2_3_2

/- 2.4.3: Bounded means bounded in absolute value -/
namespace P_t2_4_3
theorem t2_4_3 (a : ℕ → ℝ) : (∃ m M : ℝ, ∀ n, m ≤ a n ∧ a n ≤ M) ↔ BddSeq a := by
  constructor
  · intro h
    rcases h with ⟨m, M, hBounds⟩
    refine ⟨|m| + |M|, ?_⟩
    intro n
    have hn := hBounds n
    -- The lower bound on the sequence is at least the negative of this bound.
    have hLower : -( |m| + |M|) ≤ a n := by
      have hm : -|m| ≤ m := neg_abs_le m
      have hM : 0 ≤ |M| := abs_nonneg M
      linarith
    -- The upper bound on the sequence is at most this bound.
    have hUpper : a n ≤ |m| + |M| := by
      have hM : M ≤ |M| := le_abs_self M
      have hm : 0 ≤ |m| := abs_nonneg m
      linarith
    exact abs_le.mpr ⟨hLower, hUpper⟩
  · intro h
    rcases h with ⟨K, hK⟩
    refine ⟨-K, K, ?_⟩
    intro n
    -- The absolute-value bound gives both required inequalities.
    exact (abs_le.mp (hK n))
end P_t2_4_3
alias t2_4_3 := P_t2_4_3.t2_4_3

/- 2.4.4: Convergent sequences are bounded -/
namespace P_t2_4_4
theorem t2_4_4 (a : ℕ → ℝ) (l : ℝ) (h : Lim a l) : BddSeq a := by
  -- Pick N so that every term from index N on is within 1 of the limit.
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  -- The sum of the absolute values of the first N terms is nonnegative.
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, |a i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  -- The absolute value of the limit is nonnegative.
  have hl : 0 ≤ |l| := abs_nonneg l
  -- Use the bound |l| + 1 + (sum of the first N absolute values) for every term.
  refine ⟨|l| + 1 + ∑ i ∈ Finset.range N, |a i|, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · -- Triangle inequality: |a n| ≤ |a n - l| + |l|, checked by splitting on signs.
    have htri : |a n| ≤ |a n - l| + |l| := by
      rcases abs_cases (a n) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (a n - l) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases abs_cases l with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      linarith
    -- In the tail, the distance from the limit is less than 1.
    have htail : |a n - l| < 1 := hN n hn
    -- Combine: |a n| < |l| + 1, which is at most the chosen bound.
    linarith
  · -- For an early index n < N, |a n| is one of the summands, so it is at most the sum.
    have hnlt : n < N := by omega
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hnlt
    -- A single term is at most the whole sum of nonnegative terms.
    have hfin : |a n| ≤ ∑ i ∈ Finset.range N, |a i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (a i)) hmem
    -- Adding the nonnegative |l| + 1 gives the bound.
    linarith
end P_t2_4_4
alias t2_4_4 := P_t2_4_4.t2_4_4

/- 2.4.6: Bounded times null is null -/
namespace P_t2_4_6
theorem t2_4_6 (a b : ℕ → ℝ) (ha : BddSeq a) (hb : Lim b 0) : Lim (fun n => a n * b n) 0 := by
  -- Take an arbitrary tolerance ε > 0.
  intro ε hε
  -- Unpack the bound K with |a n| ≤ K for all n.
  rcases ha with ⟨K, hKbound⟩
  -- K is nonnegative, since it bounds |a 0|.
  have hKnonneg : 0 ≤ K := le_trans (abs_nonneg (a 0)) (hKbound 0)
  -- K + 1 is strictly positive.
  have hden : 0 < K + 1 := by linarith
  -- The scaled tolerance δ = ε / (K + 1) is strictly positive.
  have hδ : 0 < ε / (K + 1) := div_pos hε hden
  -- Since b → 0, there is N beyond which |b n| < δ.
  obtain ⟨N, hN⟩ := hb (ε / (K + 1)) hδ
  -- Multiplying δ back by K + 1 recovers ε.
  have hrel : (K + 1) * (ε / (K + 1)) = ε := by
    field_simp [hden.ne']
  -- Choose N as the index threshold for the product sequence.
  refine ⟨N, ?_⟩
  intro n hn
  -- For n ≥ N, b n is strictly smaller than δ in absolute value.
  have hbsmall : |b n| < ε / (K + 1) := by
    have h := hN n hn
    rw [sub_zero] at h
    exact h
  -- The absolute value of the product splits as |a n| * |b n|.
  have hprod : |a n * b n - 0| = |a n| * |b n| := by
    rw [sub_zero, abs_mul]
  -- Bounding |a n| by K gives |a n| * |b n| ≤ K * |b n|.
  have hanb : |a n| * |b n| ≤ K * |b n| :=
    mul_le_mul_of_nonneg_right (hKbound n) (abs_nonneg (b n))
  -- Since K + 1 > 0 and |b n| < δ, we get (K + 1) * |b n| < (K + 1) * δ = ε.
  have hlt : (K + 1) * |b n| < ε := by
    have hp : 0 < (K + 1) * (ε / (K + 1) - |b n|) :=
      mul_pos hden (sub_pos.mpr hbsmall)
    nlinarith [hp, hrel]
  -- K * |b n| is at most (K + 1) * |b n|, because |b n| ≥ 0.
  have hKle : K * |b n| ≤ (K + 1) * |b n| := by
    nlinarith [abs_nonneg (b n)]
  -- Chain the inequalities to conclude |a n * b n - 0| < ε.
  show |a n * b n - 0| < ε
  rw [hprod]
  linarith [hanb, hKle, hlt]
end P_t2_4_6
alias t2_4_6 := P_t2_4_6.t2_4_6

/- 2.4.7: Null sequences and absolute values -/
namespace P_t2_4_7
theorem t2_4_7 (a : ℕ → ℝ) : Lim a 0 ↔ Lim (fun n => |a n|) 0 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    -- The original sequence is bounded in absolute value by ε after N.
    have hN' : ∀ n ≥ N, |a n| < ε := by
      intro n hn
      simpa using hN n hn
    refine ⟨N, ?_⟩
    intro n hn
    simpa using hN' n hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    -- The absolute-value sequence gives the same bound for a.
    have hN' : ∀ n ≥ N, |a n| < ε := by
      intro n hn
      simpa using hN n hn
    refine ⟨N, ?_⟩
    intro n hn
    simpa using hN' n hn
end P_t2_4_7
alias t2_4_7 := P_t2_4_7.t2_4_7

/- 2.5.1: Squeeze theorem -/
namespace P_t2_5_1
theorem t2_5_1 (a b c : ℕ → ℝ) (l : ℝ) (m₀ : ℕ) (h : ∀ n ≥ m₀, a n ≤ b n ∧ b n ≤ c n) (ha : Lim a l) (hc : Lim c l) : Lim b l := by
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha ε hε
  obtain ⟨Nc, hNc⟩ := hc ε hε
  refine ⟨max m₀ (max Na Nc), ?_⟩
  intro n hn
  -- The chosen index is at least the starting index for the order bounds.
  have hn0 : m₀ ≤ n := le_trans (Nat.le_max_left m₀ (max Na Nc)) hn
  -- The chosen index is at least the index for the lower sequence.
  have hna : Na ≤ n :=
    le_trans (Nat.le_max_left Na Nc) (le_trans (Nat.le_max_right m₀ (max Na Nc)) hn)
  -- The chosen index is at least the index for the upper sequence.
  have hnc : Nc ≤ n :=
    le_trans (Nat.le_max_right Na Nc) (le_trans (Nat.le_max_right m₀ (max Na Nc)) hn)
  -- The lower sequence is within epsilon of the limit.
  have hA := abs_lt.mp (hNa n hna)
  -- The upper sequence is within epsilon of the limit.
  have hC := abs_lt.mp (hNc n hnc)
  -- The squeeze bounds place the middle sequence within epsilon.
  have horder := h n hn0
  apply abs_lt.mpr
  constructor <;> linarith
end P_t2_5_1
alias t2_5_1 := P_t2_5_1.t2_5_1

/- 2.5.2: Squeeze theorem for null sequences -/
namespace P_t2_5_2
theorem t2_5_2 (b c : ℕ → ℝ) (hb : ∀ n, 0 < b n) (h : ∀ n, b n ≤ c n) (hc : Lim c 0) : Lim b 0 := by
  -- The zero sequence is bounded above by b, and b is bounded above by c.
  have hbounds : ∀ n ≥ 0, (fun _ : ℕ => (0 : ℝ)) n ≤ b n ∧ b n ≤ c n := by
    intro n hn
    constructor
    · exact le_of_lt (hb n)
    · exact h n
  -- The zero sequence converges to zero.
  have hzero : Lim (fun _ : ℕ => (0 : ℝ)) 0 := t2_2_3 0
  -- Squeezing b between two sequences converging to zero proves the result.
  exact t2_5_1 (fun _ : ℕ => (0 : ℝ)) b c 0 0 hbounds hzero hc
end P_t2_5_2
alias t2_5_2 := P_t2_5_2.t2_5_2

/- 2.5.4: Every real number is a limit of rationals -/
namespace P_t2_5_4
theorem t2_5_4 (x : ℝ) : ∃ q : ℕ → ℚ, Lim (fun n => (q n : ℝ)) x := by
  -- For each n, there is a rational strictly between x and x + 1/(n+1).
  have key : ∀ n : ℕ, ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 1 / ((n : ℝ) + 1) := by
    intro n
    have h : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  -- Choose the rational approximations q n together with their bounds.
  choose q hqlo hqhi using key
  refine ⟨q, ?_⟩
  intro ε hε
  -- Pick a natural number N with 1/ε < N.
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro n hn
  show |(q n : ℝ) - x| < ε
  -- Since n ≥ N, we have N ≤ n + 1 as reals.
  have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show N ≤ n + 1 by omega)
  -- Turn 1/ε < N into 1 < N * ε.
  have hprod : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  -- Hence 1 < ε * (n + 1).
  have hprod' : (1 : ℝ) < ε * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hle hε.le, hprod]
  -- Hence the gap 1/(n+1) is less than ε.
  have hgap : (1 : ℝ) / ((n : ℝ) + 1) < ε :=
    (div_lt_iff₀ (by positivity)).2 hprod'
  -- The rational lies above x, so the absolute value is the difference.
  have hpos : 0 < (q n : ℝ) - x := sub_pos.mpr (hqlo n)
  rw [abs_of_pos hpos]
  -- It also lies below x + 1/(n+1), so the difference is below the gap, hence below ε.
  have := hqhi n
  linarith
end P_t2_5_4
alias t2_5_4 := P_t2_5_4.t2_5_4

/- 2.5.5: Every real number is a limit of irrationals -/
namespace P_t2_5_5
theorem t2_5_5 (x : ℝ) : ∃ z : ℕ → ℝ, (∀ n, Irrational (z n)) ∧ Lim z x := by
  classical
  -- For each index, choose an irrational in the interval (x, x + 1/(n+1)).
  have hex : ∀ n : ℕ, ∃ y : ℝ, Irrational y ∧ x < y ∧ y < x + 1 / ((n : ℝ) + 1) := by
    intro n
    -- The interval has positive length.
    have hlen : x < x + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    -- Density of irrationals gives an irrational strictly between the endpoints.
    obtain ⟨y, hyirr, hxy, hyb⟩ := exists_irrational_btwn hlen
    exact ⟨y, hyirr, hxy, hyb⟩
  -- Pick one such irrational z n for each index n.
  choose z hz using hex
  refine ⟨z, ?_, ?_⟩
  · -- Every term z n is irrational by construction.
    intro n
    exact (hz n).1
  · -- Show that z n converges to x.
    intro ε hε
    -- Choose an index N larger than 1/ε.
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro n hn
    -- Convert the choice of N into the bound 1 < ε * N.
    have hNprod : (1 : ℝ) < ε * (N : ℝ) := by
      have htemp : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    -- The index n is at least N as a real number.
    have hncast : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    -- Multiplying by ε preserves the inequality between the indices.
    have hmul : ε * (N : ℝ) ≤ ε * ((n : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · exact le_of_lt hε
    -- So the width 1/(n+1) of the interval is less than ε.
    have hfrac : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      nlinarith
    -- z n lies strictly above x, so the distance is z n - x.
    have hnn : 0 ≤ z n - x := by
      linarith [(hz n).2.1]
    -- Rewrite the absolute value using that nonnegativity.
    rw [abs_of_nonneg hnn]
    -- z n is below x + 1/(n+1), which has width less than ε.
    linarith [(hz n).2.2]
end P_t2_5_5
alias t2_5_5 := P_t2_5_5.t2_5_5

/- 2.6.1: Limit of a sum -/
namespace P_t2_6_1
theorem t2_6_1 (a b : ℕ → ℝ) (l m : ℝ) (ha : Lim a l) (hb : Lim b m) : Lim (fun n => a n + b n) (l + m) := by
  -- Unfold the definition of Lim so we can work with the ε-N condition directly
  unfold Lim at ha hb ⊢
  intro ε hε
  -- Step 1: take half of ε for each sequence, which will sum to ε
  have hhalf : ε / 2 > 0 := by linarith
  -- Step 2: a → l gives an index N₁ beyond which |a n - l| < ε/2
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) hhalf
  -- Step 3: b → m gives an index N₂ beyond which |b n - m| < ε/2
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) hhalf
  -- Step 4: past max N₁ N₂, both estimates hold at once
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have h1 : n ≥ N₁ := le_trans (le_max_left _ _) hn
  have h2 : n ≥ N₂ := le_trans (le_max_right _ _) hn
  have e1 := hN₁ n h1
  have e2 := hN₂ n h2
  -- Step 5: write the goal in plain form and convert absolute values to two-sided bounds
  show |a n + b n - (l + m)| < ε
  rw [abs_lt] at e1 e2 ⊢
  obtain ⟨e1l, e1r⟩ := e1
  obtain ⟨e2l, e2r⟩ := e2
  -- Step 6: the sum of the two errors is below ε/2 + ε/2 = ε in both directions
  constructor <;> linarith
end P_t2_6_1
alias t2_6_1 := P_t2_6_1.t2_6_1

/- 2.6.2: Limit of a product -/
namespace P_t2_6_2
theorem t2_6_2 (a b : ℕ → ℝ) (l m : ℝ) (ha : Lim a l) (hb : Lim b m) : Lim (fun n => a n * b n) (l * m) := by
  intro ε hε
  -- A convergent sequence is bounded, so a is bounded by some K.
  obtain ⟨K, hK⟩ := t2_4_4 a l ha
  -- The bound K is nonnegative, since it bounds |a 0|.
  have hK0 : 0 ≤ K := by
    linarith [abs_nonneg (a 0), hK 0]
  -- Introduce a coefficient C that bounds both |a n| and |m|.
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = K + |m| + 1 := ⟨_, rfl⟩
  -- The coefficient C is positive.
  have hC : 0 < C := by
    rw [hCdef]
    linarith [abs_nonneg m]
  -- C is nonzero, which is needed to simplify the tolerance.
  have hC' : C ≠ 0 := ne_of_gt hC
  -- Introduce the error tolerance δ = ε / (2C).
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (2 * C) := ⟨_, rfl⟩
  -- The tolerance δ is positive.
  have hδ : 0 < δ := by
    rw [hδdef]
    apply div_pos hε
    linarith
  -- Two copies of C times δ give exactly ε.
  have hdelta : 2 * C * δ = ε := by
    rw [hδdef]
    field_simp
  -- Obtain an index controlling the error in a.
  obtain ⟨N₁, hA⟩ := ha δ hδ
  -- Obtain an index controlling the error in b.
  obtain ⟨N₂, hB⟩ := hb δ hδ
  -- Use an index beyond both convergence bounds.
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  show |a n * b n - l * m| < ε
  -- The index is beyond the bound for a.
  have hn₁ : n ≥ N₁ := le_trans (Nat.le_max_left N₁ N₂) hn
  -- The index is beyond the bound for b.
  have hn₂ : n ≥ N₂ := le_trans (Nat.le_max_right N₁ N₂) hn
  -- The error in a is less than δ.
  have hAn : |a n - l| < δ := hA n hn₁
  -- The error in b is less than δ.
  have hBn : |b n - m| < δ := hB n hn₂
  -- The absolute value of a n is at most C.
  have hAc : |a n| ≤ C := by
    have h := hK n
    rw [hCdef]
    linarith [abs_nonneg m]
  -- The absolute value of m is at most C.
  have hMc : |m| ≤ C := by
    rw [hCdef]
    linarith [hK0]
  -- Bound the first product of errors.
  have hfirst : |a n| * |b n - m| < C * δ := by
    calc
      |a n| * |b n - m| ≤ C * |b n - m| :=
        mul_le_mul_of_nonneg_right hAc (abs_nonneg (b n - m))
      _ < C * δ := mul_lt_mul_of_pos_left hBn hC
  -- Bound the second product of errors.
  have hsecond : |m| * |a n - l| < C * δ := by
    calc
      |m| * |a n - l| ≤ C * |a n - l| :=
        mul_le_mul_of_nonneg_right hMc (abs_nonneg (a n - l))
      _ < C * δ := mul_lt_mul_of_pos_left hAn hC
  -- Rewrite the product error as a sum of two error terms.
  have hidentity : a n * b n - l * m = a n * (b n - m) + m * (a n - l) := by
    ring
  -- The triangle inequality for the sum of the two error terms.
  have htri : |a n * (b n - m) + m * (a n - l)| ≤ |a n * (b n - m)| + |m * (a n - l)| := by
    have h1 := neg_abs_le (a n * (b n - m))
    have h2 := le_abs_self (a n * (b n - m))
    have h3 := neg_abs_le (m * (a n - l))
    have h4 := le_abs_self (m * (a n - l))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Split the absolute values of the products.
  rw [abs_mul, abs_mul] at htri
  -- Combine the bounds to get the final estimate.
  calc
    |a n * b n - l * m| = |a n * (b n - m) + m * (a n - l)| := by
      rw [hidentity]
    _ ≤ |a n| * |b n - m| + |m| * |a n - l| := htri
    _ < C * δ + C * δ := add_lt_add hfirst hsecond
    _ = ε := by
      rw [← hdelta]
      ring
end P_t2_6_2
alias t2_6_2 := P_t2_6_2.t2_6_2

/- 2.6.3: Limit of a linear combination -/
namespace P_t2_6_3
theorem t2_6_3 (a b : ℕ → ℝ) (l m s t : ℝ) (ha : Lim a l) (hb : Lim b m) : Lim (fun n => s * a n + t * b n) (s * l + t * m) := by
  -- The constant sequence with value s converges to s.
  have hs : Lim (fun _ : ℕ => s) s := t2_2_3 s
  -- The constant sequence with value t converges to t.
  have ht : Lim (fun _ : ℕ => t) t := t2_2_3 t
  -- Multiplying the first convergent sequence by s gives a limit of s * l.
  have hsa : Lim (fun n => s * a n) (s * l) := by
    simpa using (t2_6_2 (fun _ : ℕ => s) a s l hs ha)
  -- Multiplying the second convergent sequence by t gives a limit of t * m.
  have htb : Lim (fun n => t * b n) (t * m) := by
    simpa using (t2_6_2 (fun _ : ℕ => t) b t m ht hb)
  -- Adding the two convergent sequences gives the required limit.
  exact t2_6_1 (fun n => s * a n) (fun n => t * b n) (s * l) (t * m) hsa htb
end P_t2_6_3
alias t2_6_3 := P_t2_6_3.t2_6_3

/- 2.6.4: Limit of a power -/
namespace P_t2_6_4
theorem t2_6_4 (a : ℕ → ℝ) (l : ℝ) (k : ℕ) (ha : Lim a l) : Lim (fun n => a n ^ k) (l ^ k) := by
  induction k with
  | zero =>
      simpa using (t2_2_3 (1 : ℝ))
  | succ k ih =>
      -- The next power is the product of the preceding power and the sequence.
      have hprod : Lim (fun n => a n ^ k * a n) (l ^ k * l) :=
        t2_6_2 (fun n => a n ^ k) a (l ^ k) l ih ha
      simpa [pow_succ] using hprod
end P_t2_6_4
alias t2_6_4 := P_t2_6_4.t2_6_4

/- 2.6.6: A sequence with nonzero limit stays away from zero -/
namespace P_t2_6_6
theorem t2_6_6 (b : ℕ → ℝ) (m : ℝ) (hm : m ≠ 0) (hb : Lim b m) : ∃ N : ℕ, ∀ n ≥ N, |m| / 2 ≤ |b n| := by
  -- The absolute value of a nonzero number is positive.
  have habs : 0 < |m| := abs_pos.mpr hm
  -- Half the absolute value of the nonzero limit is positive.
  have heps : 0 < |m| / 2 := by
    linarith
  -- For any reals x and y, |x| is at most |y - x| + |y| (triangle inequality, proved by cases on signs).
  have key : ∀ x y : ℝ, |x| ≤ |y - x| + |y| := by
    intro x y
    rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (y - x) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases y with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    linarith
  -- Convergence gives a point after which the sequence is within that distance.
  obtain ⟨N, hN⟩ := hb (|m| / 2) heps
  refine ⟨N, ?_⟩
  intro n hn
  -- The triangle inequality bounds |m| by the deviation plus the term.
  have htri : |m| ≤ |b n - m| + |b n| := key m (b n)
  -- The deviation is less than half of |m|.
  have hclose : |b n - m| < |m| / 2 := hN n hn
  -- Combining these gives the lower bound on |b n|.
  linarith
end P_t2_6_6
alias t2_6_6 := P_t2_6_6.t2_6_6

/- 2.6.5: Limit of a quotient -/
namespace P_t2_6_5
theorem t2_6_5 (a b : ℕ → ℝ) (l m : ℝ) (hm : m ≠ 0) (h0 : ∀ n, b n ≠ 0) (ha : Lim a l) (hb : Lim b m) : Lim (fun n => a n / b n) (l / m) := by
  -- The reciprocal sequence converges to the reciprocal of the limit.
  have hinv : Lim (fun n => 1 / b n) (1 / m) := by
    intro ε hε
    -- The nonzero limit gives an eventual lower bound for the denominator.
    obtain ⟨N1, hN1⟩ := t2_6_6 b m hm hb
    -- The chosen scale makes the numerator error small enough.
    have hscale : 0 < ε * (|m| * |m| / 2) := by
      positivity
    obtain ⟨N2, hN2⟩ := hb (ε * (|m| * |m| / 2)) hscale
    refine ⟨max N1 N2, ?_⟩
    intro n hn
    -- Both eventual estimates hold beyond the maximum index.
    have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
    have hbnd : |m| / 2 ≤ |b n| := hN1 n hn1
    have hdelta : |b n - m| < ε * (|m| * |m| / 2) := hN2 n hn2
    -- The difference of reciprocals has the stated absolute-value form.
    have hfrac : 1 / b n - 1 / m = (m - b n) / (b n * m) := by
      field_simp [h0 n, hm] <;> ring
    have hident : |1 / b n - 1 / m| = |b n - m| / (|b n| * |m|) := by
      calc
        |1 / b n - 1 / m| = |(m - b n) / (b n * m)| := by rw [hfrac]
        _ = |b n - m| / (|b n| * |m|) := by rw [abs_div, abs_sub_comm, abs_mul]
    -- The denominator is bounded below by the scale used above.
    have hdenlower : |m| * |m| / 2 ≤ |b n| * |m| := by
      nlinarith [mul_le_mul_of_nonneg_right hbnd (abs_nonneg m)]
    -- The denominator in the quotient is positive.
    have hdenpos : 0 < |b n| * |m| :=
      mul_pos (abs_pos.mpr (h0 n)) (abs_pos.mpr hm)
    -- The numerator error is smaller than epsilon times this denominator.
    have hmul : ε * (|m| * |m| / 2) ≤ ε * (|b n| * |m|) :=
      mul_le_mul_of_nonneg_left hdenlower (le_of_lt hε)
    have hquot : |b n - m| / (|b n| * |m|) < ε := by
      apply (div_lt_iff₀ hdenpos).2
      nlinarith
    calc
      |1 / b n - 1 / m| = |b n - m| / (|b n| * |m|) := hident
      _ < ε := hquot
  -- Multiplying the original sequence by its reciprocal gives the quotient.
  have hprod : Lim (fun n => a n * (1 / b n)) (l * (1 / m)) :=
    t2_6_2 a (fun n => 1 / b n) l (1 / m) ha hinv
  simpa [div_eq_mul_inv] using hprod
end P_t2_6_5
alias t2_6_5 := P_t2_6_5.t2_6_5

/- 2.6.7: Limits preserve signs -/
namespace P_t2_6_7
theorem t2_6_7 (a : ℕ → ℝ) (l : ℝ) (ha : Lim a l) (h : ∀ n, 0 ≤ a n) : 0 ≤ l := by
  by_contra hnot
  -- A failed nonnegativity claim means the limit is negative.
  have hl : l < 0 := lt_of_not_ge hnot
  -- Half the distance from the limit to zero is positive.
  have hε : 0 < -l / 2 := by nlinarith
  -- Convergence gives an index where the sequence is within that distance.
  obtain ⟨N, hN⟩ := ha (-l / 2) hε
  -- The absolute-value bound gives an upper bound on the difference.
  have hx : a N - l < -l / 2 := (abs_lt.mp (hN N le_rfl)).2
  -- This upper bound forces a term of the sequence to be negative.
  have hneg : a N < 0 := by nlinarith
  -- This contradicts the nonnegativity of every term.
  exact (not_lt_of_ge (h N)) hneg
end P_t2_6_7
alias t2_6_7 := P_t2_6_7.t2_6_7

/- 2.6.8: Limit of k-th roots -/
namespace P_t2_6_8
lemma my_sub_pow_succ_le (x y : ℝ) (m : ℕ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x - y) ^ (m + 1) ≤ x ^ (m + 1) - y ^ (m + 1) := by
  induction m with
  | zero =>
      -- For exponent 1 the claim is just x - y ≤ x - y.
      simp
  | succ m ih =>
      -- The difference x - y is nonnegative, and so is x.
      have hd : 0 ≤ x - y := sub_nonneg.mpr hxy
      have hx : 0 ≤ x := le_trans hy hxy
      -- Multiplying the inductive bound by x preserves it.
      have hA : x * (x - y) ^ (m + 1) ≤ x * (x ^ (m + 1) - y ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left ih hx
      -- Since x - y ≤ x, multiplying the power (x-y)^(m+1) by x-y is at most multiplying by x.
      have hB : (x - y) * (x - y) ^ (m + 1) ≤ x * (x - y) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd _)
      -- The leftover term y^(m+1) * (x - y) is nonnegative.
      have hC : 0 ≤ y ^ (m + 1) * (x - y) :=
        mul_nonneg (pow_nonneg hy _) hd
      calc
        (x - y) ^ (m + 1 + 1) = (x - y) * (x - y) ^ (m + 1) := by ring
        _ ≤ x * (x - y) ^ (m + 1) := hB
        _ ≤ x * (x ^ (m + 1) - y ^ (m + 1)) := hA
        _ = x ^ (m + 1 + 1) - y ^ (m + 1 + 1) - y ^ (m + 1) * (x - y) := by ring
        _ ≤ x ^ (m + 1 + 1) - y ^ (m + 1 + 1) := by linarith

lemma my_abs_sub_pow_le (x y : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ k ≤ |x ^ k - y ^ k| := by
  -- Write the exponent as m + 1 so the power lemma applies.
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases le_total y x with hxy | hyx
  · -- Case y ≤ x: the difference x - y is nonnegative.
    have hd : 0 ≤ x - y := sub_nonneg.mpr hxy
    have hp := my_sub_pow_succ_le x y m hy hxy
    have h2 : 0 ≤ x ^ (m + 1) - y ^ (m + 1) := le_trans (pow_nonneg hd _) hp
    -- Remove the absolute values, since both quantities are nonnegative.
    rw [abs_of_nonneg hd, abs_of_nonneg h2]
    exact hp
  · -- Case x ≤ y: swap the roles of x and y.
    have hd : 0 ≤ y - x := sub_nonneg.mpr hyx
    have hp := my_sub_pow_succ_le y x m hx hyx
    have h2 : 0 ≤ y ^ (m + 1) - x ^ (m + 1) := le_trans (pow_nonneg hd _) hp
    have h1 : |x - y| = y - x := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hd
    have h3 : |x ^ (m + 1) - y ^ (m + 1)| = y ^ (m + 1) - x ^ (m + 1) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg h2
    rw [h1, h3]
    exact hp

lemma my_rpow_nat_root_pow (z : ℝ) (k : ℕ) (hk : 2 ≤ k) (hz : 0 ≤ z) :
    (z ^ (1 / (k : ℝ))) ^ k = z := by
  -- The cast of k is positive, hence nonzero.
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  -- The reciprocal of k times k is one.
  have he : (1 / (k : ℝ)) * (k : ℝ) = 1 := by
    field_simp
  calc
    (z ^ (1 / (k : ℝ))) ^ k = (z ^ (1 / (k : ℝ))) ^ ((k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    _ = z ^ ((1 / (k : ℝ)) * (k : ℝ)) := by
      rw [Real.rpow_mul hz]
    _ = z := by
      rw [he, Real.rpow_one]

theorem t2_6_8 (a : ℕ → ℝ) (l : ℝ) (k : ℕ) (hk : 2 ≤ k) (ha : Lim a l) (h : ∀ n, 0 ≤ a n) : Lim (fun n => a n ^ (1 / (k : ℝ))) (l ^ (1 / (k : ℝ))) := by
  -- The limit is nonnegative because every term is nonnegative.
  have hl : 0 ≤ l := t2_6_7 a l ha h
  intro ε hε
  have hε' : 0 ≤ ε := le_of_lt hε
  -- Use the kth power of epsilon as the tolerance for the original sequence.
  have heps : 0 < ε ^ k := pow_pos hε k
  obtain ⟨N, hN⟩ := ha (ε ^ k) heps
  refine ⟨N, ?_⟩
  intro n hn
  show |a n ^ (1 / (k : ℝ)) - l ^ (1 / (k : ℝ))| < ε
  -- Both real roots, when raised to the kth power, recover their bases.
  have hxpow : (a n ^ (1 / (k : ℝ))) ^ k = a n :=
    my_rpow_nat_root_pow (a n) k hk (h n)
  have hypow : (l ^ (1 / (k : ℝ))) ^ k = l :=
    my_rpow_nat_root_pow l k hk hl
  -- The original sequence term is within epsilon to the kth power.
  have hclose : |a n - l| < ε ^ k := hN n hn
  -- The power inequality bounds the kth power of the root difference.
  have hpower :
      |a n ^ (1 / (k : ℝ)) - l ^ (1 / (k : ℝ))| ^ k < ε ^ k := by
    have hineq := my_abs_sub_pow_le
      (a n ^ (1 / (k : ℝ))) (l ^ (1 / (k : ℝ))) k (by omega)
      (Real.rpow_nonneg (h n) _) (Real.rpow_nonneg hl _)
    rw [hxpow, hypow] at hineq
    exact lt_of_le_of_lt hineq hclose
  -- If the root difference were at least epsilon, its kth power would be at least epsilon's.
  by_contra hnot
  have hle : ε ≤ |a n ^ (1 / (k : ℝ)) - l ^ (1 / (k : ℝ))| :=
    le_of_not_gt hnot
  have hpowle :
      ε ^ k ≤ |a n ^ (1 / (k : ℝ)) - l ^ (1 / (k : ℝ))| ^ k := by
    gcongr
  linarith
end P_t2_6_8
alias t2_6_8 := P_t2_6_8.t2_6_8

/- 2.7.1: Bernoulli's inequality -/
namespace P_t2_7_1
theorem t2_7_1 (n : ℕ) (a : ℝ) (ha : -1 < a) : 1 + n * a ≤ (1 + a) ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- The base is positive, so multiplying the induction hypothesis preserves the inequality.
      have hx : 0 < 1 + a := by
        linarith
      have hmul : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
        mul_le_mul_of_nonneg_right ih (le_of_lt hx)
      -- The extra term in the product is nonnegative.
      have hn : 0 ≤ (n : ℝ) := by
        exact_mod_cast Nat.zero_le n
      have hna : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg hn (sq_nonneg a)
      have hbase : 1 + (↑(Nat.succ n) : ℝ) * a ≤ (1 + (n : ℝ) * a) * (1 + a) := by
        push_cast
        nlinarith [hna]
      calc
        1 + Nat.succ n * a ≤ (1 + (n : ℝ) * a) * (1 + a) := hbase
        _ ≤ (1 + a) ^ n * (1 + a) := hmul
        _ = (1 + a) ^ Nat.succ n := by
          rw [pow_succ]
end P_t2_7_1
alias t2_7_1 := P_t2_7_1.t2_7_1

/- 2.7.2: Bernoulli's inequality, second form -/
namespace P_t2_7_2
theorem t2_7_2 (n : ℕ) (x : ℝ) (hx : 0 < x) : 1 + n * (x - 1) ≤ x ^ n := by
  -- The value x - 1 is greater than -1.
  have ha : -1 < x - 1 := by
    linarith
  -- Apply the first form of Bernoulli's inequality to x - 1.
  have h := t2_7_1 n (x - 1) ha
  -- Rewriting 1 + (x - 1) as x gives the desired bound.
  have heq : 1 + (x - 1) = x := by
    ring
  simpa [heq] using h
end P_t2_7_2
alias t2_7_2 := P_t2_7_2.t2_7_2

/- 2.7.5: Arithmetic and geometric mean -/
namespace P_t2_7_5
lemma t2_7_5_step (A B x : ℝ) (n : ℕ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (hrel : ((n : ℝ) + 1) * B = (n : ℝ) * A + x) : A ^ n * x ≤ B ^ (n + 1) := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  -- The ratio B / A is positive.
  have hr : 0 < B / A := div_pos hB hA
  -- The auxiliary inequality applied to B / A with exponent n + 1.
  have h1 := t2_7_2 (n + 1) (B / A) hr
  push_cast at h1
  -- Basic identity: (B / A) * A = B.
  have hBA : B / A * A = B := by field_simp
  -- The linear term 1 + (n+1)(B/A - 1) equals x / A.
  have h2 : 1 + ((n : ℝ) + 1) * (B / A - 1) = x / A := by
    rw [eq_div_iff hA0]
    linear_combination ((n : ℝ) + 1) * hBA + hrel
  -- So x / A is bounded by (B / A)^(n+1).
  have h1' : x / A ≤ (B / A) ^ (n + 1) := by
    rw [← h2]
    linarith
  -- Multiply the bound by A^(n+1) > 0.
  have h3 : A ^ (n + 1) * (x / A) ≤ A ^ (n + 1) * (B / A) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h1' (pow_pos hA _).le
  -- The left side simplifies to A^n * x.
  have hxA : x / A * A = x := by field_simp
  have h4 : A ^ (n + 1) * (x / A) = A ^ n * x := by
    calc A ^ (n + 1) * (x / A) = A ^ n * (x / A * A) := by ring
      _ = A ^ n * x := by rw [hxA]
  -- The right side simplifies to B^(n+1).
  have h5 : A ^ (n + 1) * (B / A) ^ (n + 1) = B ^ (n + 1) := by
    rw [← mul_pow, mul_comm A, hBA]
  calc A ^ n * x = A ^ (n + 1) * (x / A) := h4.symm
    _ ≤ A ^ (n + 1) * (B / A) ^ (n + 1) := h3
    _ = B ^ (n + 1) := h5

lemma t2_7_5_all (n : ℕ) (a : ℕ → ℝ) (h : ∀ i, 0 < a i) :
    (∏ i ∈ Finset.range n, a i) ≤ ((∑ i ∈ Finset.range n, a i) / n) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      simp
    · -- For n ≥ 1 the mean of the first n terms is positive.
      have hm : (0 : ℝ) < n := by exact_mod_cast hn
      have hn0' : (n : ℝ) ≠ 0 := ne_of_gt hm
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hS : 0 < ∑ i ∈ Finset.range n, a i :=
        Finset.sum_pos (fun i _ => h i) ⟨0, Finset.mem_range.mpr hn⟩
      have hA : 0 < (∑ i ∈ Finset.range n, a i) / n := div_pos hS hm
      -- The mean of the first n+1 terms is positive.
      have hB : 0 < ((∑ i ∈ Finset.range n, a i) + a n) / ((n : ℝ) + 1) :=
        div_pos (by linarith [h n]) (by positivity)
      -- n times the mean of the first n terms is their sum.
      have e1 : (n : ℝ) * ((∑ i ∈ Finset.range n, a i) / n) = ∑ i ∈ Finset.range n, a i := by
        field_simp
      -- (n+1) times the mean of the first n+1 terms is their sum.
      have e2 : ((n : ℝ) + 1) * (((∑ i ∈ Finset.range n, a i) + a n) / ((n : ℝ) + 1))
          = (∑ i ∈ Finset.range n, a i) + a n := by
        field_simp
      -- The two means satisfy the relation needed by the step lemma.
      have hrel : ((n : ℝ) + 1) * (((∑ i ∈ Finset.range n, a i) + a n) / ((n : ℝ) + 1))
          = (n : ℝ) * ((∑ i ∈ Finset.range n, a i) / n) + a n := by
        rw [e2, e1]
      -- Key bound: (mean of n terms)^n * a n ≤ (mean of n+1 terms)^(n+1).
      have hkey := t2_7_5_step _ _ (a n) n hA hB (h n) hrel
      -- Split the product and the sum at their last term, then combine.
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_right ih (h n).le) hkey

theorem t2_7_5 (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ) (h : ∀ i, 0 < a i) : (∏ i ∈ Finset.range n, a i) ≤ ((∑ i ∈ Finset.range n, a i) / n) ^ n := by
  exact t2_7_5_all n a h
end P_t2_7_5
alias t2_7_5 := P_t2_7_5.t2_7_5

/- 2.8.1a: Powers of a number greater than one -/
namespace P_t2_8_1a
theorem t2_8_1a (r : ℝ) (hr : 1 < r) : LimTop (fun n => r ^ n) := by
  intro M
  -- The increment from one is positive.
  have hpos : 0 < r - 1 := by linarith
  -- Choose a natural number whose linear lower bound exceeds M.
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - 1) / (r - 1))
  -- This choice makes the linear lower bound exceed M.
  have hbase : M < 1 + (N : ℝ) * (r - 1) := by
    have hscaled : M - 1 < (N : ℝ) * (r - 1) :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  refine ⟨N, ?_⟩
  intro n hn
  -- The natural-number bound also holds for their real casts.
  have hncast : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  -- The linear lower bound stays above M for every n ≥ N.
  have hlinear : M < 1 + (n : ℝ) * (r - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - (N : ℝ) by linarith)
      (le_of_lt hpos)]
  -- Bernoulli's inequality bounds the power below by that linear expression.
  have hbern : 1 + (n : ℝ) * (r - 1) ≤ (1 + (r - 1)) ^ n :=
    t2_7_1 n (r - 1) (by linarith)
  -- Rewrite the power base as r.
  have hpow : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
    simpa only [show 1 + (r - 1) = r by ring] using hbern
  -- Therefore the power exceeds M.
  linarith
end P_t2_8_1a
alias t2_8_1a := P_t2_8_1a.t2_8_1a

/- 2.8.1b: Powers of a number of absolute value less than one -/
namespace P_t2_8_1b
theorem t2_8_1b (r : ℝ) (hr : |r| < 1) : Lim (fun n => r ^ n) 0 := by
  by_cases hrz : r = 0
  · subst r
    intro ε hε
    refine ⟨1, ?_⟩
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simpa [hn0] using hε
  · -- The absolute value of r is positive.
    have hrabspos : 0 < |r| := abs_pos.mpr hrz
    -- The reciprocal of |r| is greater than one.
    have hq : 1 < 1 / |r| := by
      apply (lt_div_iff₀ hrabspos).2
      simpa using hr
    let q : ℝ := 1 / |r|
    -- The reciprocal base is positive.
    have hqpos : 0 < q := by
      dsimp [q]
      positivity
    -- The powers of q tend to positive infinity.
    have htop : LimTop (fun n => q ^ n) := t2_8_1a q hq
    -- Their reciprocals tend to zero.
    have hrec : Lim (fun n : ℕ => 1 / q ^ n) 0 :=
      t2_3_2 (fun n => q ^ n)
        (fun n => pow_ne_zero n (ne_of_gt hqpos))
        (Or.inl htop)
    -- Each power of q is the reciprocal of the corresponding power of |r|.
    have hqpow (n : ℕ) : q ^ n = 1 / |r| ^ n := by
      dsimp [q]
      rw [div_pow]
      simp
    -- The absolute powers of r equal the reciprocals of the powers of q.
    have heq (n : ℕ) : |r ^ n| = 1 / q ^ n := by
      rw [abs_pow, hqpow]
      field_simp [pow_ne_zero n (ne_of_gt hrabspos)]
    -- The absolute powers of r tend to zero.
    have habs : Lim (fun n => |r ^ n|) 0 := by
      intro ε hε
      obtain ⟨N, hN⟩ := hrec ε hε
      refine ⟨N, ?_⟩
      intro n hn
      simpa [heq n] using hN n hn
    -- Convergence of the absolute powers gives convergence of the powers.
    exact (t2_4_7 (fun n => r ^ n)).mpr habs
end P_t2_8_1b
alias t2_8_1b := P_t2_8_1b.t2_8_1b

/- 2.8.1c: n-th roots of a positive number -/
namespace P_t2_8_1c
theorem t2_8_1c (c : ℝ) (hc : 0 < c) : Lim (fun n : ℕ => c ^ (1 / ((n : ℝ) + 1))) 1 := by
  intro ε hε
  -- Choose a tolerance δ with 0 < δ < 1 and δ ≤ ε.
  obtain ⟨δ, hδpos, hδlt, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ε :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), min_le_left _ _⟩
  -- The endpoints 1 - δ and 1 + δ are positive, and their logs have the right signs.
  have hLpos : 0 < 1 - δ := by linarith
  have hLlt : 1 - δ < 1 := by linarith
  have hUgt : 1 < 1 + δ := by linarith
  have hL : Real.log (1 - δ) < 0 := Real.log_neg hLpos hLlt
  have hU : 0 < Real.log (1 + δ) := Real.log_pos hUgt
  -- Choose a common positive distance d below both log endpoints.
  obtain ⟨d, hd, hdL, hdU⟩ :
      ∃ d : ℝ, 0 < d ∧ d ≤ -Real.log (1 - δ) ∧ d ≤ Real.log (1 + δ) :=
    ⟨min (-Real.log (1 - δ)) (Real.log (1 + δ)),
      lt_min (by linarith) hU, min_le_left _ _, min_le_right _ _⟩
  -- Choose N so that |log c| / d < N.
  obtain ⟨N, hN⟩ := exists_nat_gt (|Real.log c| / d)
  refine ⟨N, ?_⟩
  intro n hn
  show |c ^ (1 / ((n : ℝ) + 1)) - 1| < ε
  -- For n ≥ N, the exponent log c / (n+1) is within distance d of zero.
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hNreal : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : |Real.log c| / d < (n : ℝ) + 1 := by linarith
  have h1 : |Real.log c| < ((n : ℝ) + 1) * d := (div_lt_iff₀ hd).mp hratio
  have h2 : |Real.log c| < d * ((n : ℝ) + 1) := by
    rw [mul_comm]
    exact h1
  have habs : |Real.log c / ((n : ℝ) + 1)| < d := by
    rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    exact h2
  have hzlow : -d < Real.log c / ((n : ℝ) + 1) := (abs_lt.mp habs).1
  have hzhigh : Real.log c / ((n : ℝ) + 1) < d := (abs_lt.mp habs).2
  -- The exponent lies strictly between the two log endpoints.
  have hzlow' : Real.log (1 - δ) < Real.log c / ((n : ℝ) + 1) := by linarith
  have hzhigh' : Real.log c / ((n : ℝ) + 1) < Real.log (1 + δ) := by linarith
  -- Exponentiating keeps the exponent between 1 - δ and 1 + δ.
  have hxlow : 1 - δ < Real.exp (Real.log c / ((n : ℝ) + 1)) := by
    have h := Real.exp_lt_exp.mpr hzlow'
    rw [Real.exp_log hLpos] at h
    exact h
  have hxhigh : Real.exp (Real.log c / ((n : ℝ) + 1)) < 1 + δ := by
    have h := Real.exp_lt_exp.mpr hzhigh'
    rw [Real.exp_log (by linarith : (0 : ℝ) < 1 + δ)] at h
    exact h
  -- Rewrite the real power as an exponential of log c / (n+1).
  have hexp : c ^ (1 / ((n : ℝ) + 1)) = Real.exp (Real.log c / ((n : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos hc]
    congr 1
    ring
  -- Finish: the value lies within δ ≤ ε of 1.
  rw [hexp, abs_lt]
  constructor <;> linarith
end P_t2_8_1c
alias t2_8_1c := P_t2_8_1c.t2_8_1c

/- 2.8.1d: n-th root of n -/
namespace P_t2_8_1d
theorem aux_nonneg_t2_8_1d (k : ℕ) : (0:ℝ) ≤ (k:ℝ) * ((k:ℝ) - 1) := by
  -- For a natural number k, k(k-1) is nonnegative.
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  · have h1 : (1:ℝ) ≤ k := by exact_mod_cast h
    nlinarith

theorem binom_est_t2_8_1d (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    1 + (k:ℝ) * x + (k:ℝ) * ((k:ℝ) - 1) / 2 * x^2 ≤ (1 + x)^k := by
  -- Binomial estimate (1+x)^k ≥ 1 + kx + k(k-1)/2 x^2 for x ≥ 0, by induction on k.
  induction k with
  | zero => simp
  | succ k ih =>
    -- The cubic remainder term is nonnegative.
    have h1 := aux_nonneg_t2_8_1d k
    have hpos : 0 ≤ (k:ℝ) * ((k:ℝ) - 1) / 2 * x^3 :=
      mul_nonneg (div_nonneg h1 (by norm_num)) (pow_nonneg hx 3)
    have hx1 : 0 ≤ 1 + x := by linarith
    -- Multiply the induction hypothesis by (1 + x).
    have h2 := mul_le_mul_of_nonneg_right ih hx1
    -- Rewrite only the power (1+x)^(k+1) as (1+x)^k * (1+x).
    rw [pow_succ (1 + x) k]
    push_cast
    -- The difference between the two sides is exactly the nonnegative cubic term.
    nlinarith [h2, hpos]

theorem core_t2_8_1d (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : 2 ≤ k)
    (h : (1 + x)^k = (k:ℝ)) : (k:ℝ) * x^2 ≤ 2 := by
  -- Apply the binomial estimate to (1+x)^k = k.
  have hb := binom_est_t2_8_1d x hx k
  rw [h] at hb
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  -- Rearrange: k(k-1)/2 · x^2 ≤ k - 1 - kx.
  have hx0 : (k:ℝ) * ((k:ℝ) - 1) / 2 * x^2 ≤ (k:ℝ) - 1 - k * x := by
    nlinarith [hb]
  have hx1 : 0 ≤ (k:ℝ) * x := mul_nonneg (by linarith) hx
  -- Hence x^2 · k(k-1) ≤ 2(k-1).
  have h3 : x^2 * ((k:ℝ) * ((k:ℝ) - 1)) ≤ 2 * ((k:ℝ) - 1) := by
    nlinarith [hx0, hx1]
  have h4 : (0:ℝ) < (k:ℝ) - 1 := by linarith
  -- Cancel the factor k - 1 to get k x^2 ≤ 2.
  have h5 : (k:ℝ) * x^2 * ((k:ℝ) - 1) ≤ 2 * ((k:ℝ) - 1) := by
    nlinarith [h3]
  exact le_of_mul_le_mul_right h5 h4

theorem key_bound_t2_8_1d (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ) + 1) * (((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1)^2 ≤ 2 := by
  have hn0 : ((n:ℝ) + 1) ≠ 0 := by positivity
  -- Step 1: (m^(1/m))^m = m, where m = n + 1.
  have hpow : (((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)))^(n+1) = (n:ℝ) + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have e : 1 / ((n:ℝ) + 1) * (((n+1:ℕ)):ℝ) = 1 := by
      push_cast
      field_simp
    rw [e, Real.rpow_one] <;> norm_num
  -- Step 2: the root is at least 1, so x = a - 1 is nonnegative.
  have hbase : (1:ℝ) ≤ (n:ℝ) + 1 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have ha1 : 1 ≤ ((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) :=
    Real.one_le_rpow hbase (by positivity)
  have ha0 : 0 ≤ ((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1 := by linarith
  -- Step 3: (1 + x)^(n+1) = n + 1, so the core estimate applies.
  have hcore := core_t2_8_1d
    (((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1) (n+1) ha0 (by omega)
    (by
      have e1 : 1 + (((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1) = ((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) := by
        ring
      rw [e1, hpow] <;> norm_num)
  push_cast at hcore
  linarith

theorem t2_8_1d : Lim (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1))) 1 := by
  unfold Lim
  intro ε hε
  -- Choose N larger than 1 and than 2/ε^2.
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 / ε^2))
  refine ⟨N, fun n hn => ?_⟩
  show |((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1| < ε
  have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN1 : 1 < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 / ε^2 < (N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  -- n is at least 2 here.
  have hn2 : (1:ℝ) < (n:ℝ) := by linarith
  have hn3 : 1 < n := by exact_mod_cast hn2
  have hkey := key_bound_t2_8_1d n (by omega)
  -- Step 4: m ε^2 > 2 whenever m > 2/ε^2.
  have hε2 : 0 < ε^2 := by positivity
  have hm2 : 2 / ε^2 < (n:ℝ) + 1 := by linarith
  have e2 : 2 / ε^2 * ε^2 = 2 := by field_simp
  have h2 : 2 < ((n:ℝ) + 1) * ε^2 := by
    nlinarith [mul_lt_mul_of_pos_right hm2 hε2]
  have hm0 : 0 < (n:ℝ) + 1 := by linarith
  -- Step 5: x^2 < ε^2 since m x^2 ≤ 2 < m ε^2.
  have hx2 : (((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1)^2 < ε^2 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hm0.le]
  -- Step 6: x ≥ 0 and x^2 < ε^2 give x < ε.
  have hx0 : 0 ≤ ((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) - 1 := by
    have : (1:ℝ) ≤ ((n:ℝ) + 1)^(1 / ((n:ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    linarith
  rw [abs_of_nonneg hx0]
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul hc hc hε.le hx0, hx2]
end P_t2_8_1d
alias t2_8_1d := P_t2_8_1d.t2_8_1d

/- 2.9.5a: Increasing bounded sequences converge to their supremum -/
namespace P_t2_9_5a
theorem t2_9_5a (a : ℕ → ℝ) (hmono : ∀ n, a n ≤ a (n + 1)) (hbdd : ∃ M, ∀ n, a n ≤ M) : Lim a (sSup (Set.range a)) := by
  -- The range is nonempty.
  have hnonempty : (Set.range a).Nonempty := ⟨a 0, ⟨0, rfl⟩⟩
  -- The range is bounded above.
  obtain ⟨M, hM⟩ := hbdd
  have hub : BddAbove (Set.range a) := by
    refine ⟨M, ?_⟩
    rintro x ⟨n, rfl⟩
    exact hM n
  -- The sequence is nondecreasing over any pair of ordered indices.
  have hmono_all : ∀ m n, m ≤ n → a m ≤ a n := by
    intro m n hmn
    induction n with
    | zero =>
        have hm : m = 0 := by omega
        subst m
        exact le_rfl
    | succ n ih =>
        by_cases hle : m ≤ n
        · exact le_trans (ih hle) (hmono n)
        · have heq : m = n + 1 := by omega
          subst m
          exact le_rfl
  -- Choose an index whose value is within ε of the supremum from below.
  intro ε hε
  have hnot : ¬ (∀ n, a n ≤ sSup (Set.range a) - ε) := by
    intro hall
    have hs : sSup (Set.range a) ≤ sSup (Set.range a) - ε := by
      apply csSup_le hnonempty
      rintro x ⟨n, rfl⟩
      exact hall n
    linarith
  push_neg at hnot
  obtain ⟨N, hN⟩ := hnot
  -- Every later term remains above that chosen value.
  refine ⟨N, ?_⟩
  intro n hn
  have hlower : sSup (Set.range a) - ε < a n :=
    lt_of_lt_of_le hN (hmono_all N n hn)
  -- Every term is at most the supremum.
  have hupper : a n ≤ sSup (Set.range a) :=
    le_csSup hub ⟨n, rfl⟩
  -- The two bounds imply the required absolute-value estimate.
  rw [abs_lt]
  constructor <;> linarith
end P_t2_9_5a
alias t2_9_5a := P_t2_9_5a.t2_9_5a

/- 2.9.5b: Decreasing bounded sequences converge to their infimum -/
namespace P_t2_9_5b
theorem t2_9_5b (a : ℕ → ℝ) (hmono : ∀ n, a (n + 1) ≤ a n) (hbdd : ∃ m, ∀ n, m ≤ a n) : Lim a (sInf (Set.range a)) := by
  -- Introduce the negated sequence b n = -a n as a genuine function with a defining equation.
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ n, b n = -a n := ⟨fun n => -a n, fun n => rfl⟩
  rcases hbdd with ⟨m, hm⟩
  -- The negated sequence is increasing, since the original is decreasing.
  have hinc : ∀ n, b n ≤ b (n + 1) := by
    intro n
    simp only [hb]
    linarith [hmono n]
  -- The negated sequence is bounded above by -m.
  have hbupper : ∀ n, b n ≤ -m := by
    intro n
    simp only [hb]
    linarith [hm n]
  -- Both ranges are nonempty.
  have hSne : (Set.range a).Nonempty := ⟨a 0, ⟨0, rfl⟩⟩
  have hTne : (Set.range b).Nonempty := ⟨b 0, ⟨0, rfl⟩⟩
  -- The original range is bounded below by m.
  have hSbound : BddBelow (Set.range a) := by
    refine ⟨m, ?_⟩
    rintro x ⟨n, rfl⟩
    exact hm n
  -- The negated range is bounded above by -m.
  have hTbound : BddAbove (Set.range b) := by
    refine ⟨-m, ?_⟩
    rintro x ⟨n, rfl⟩
    exact hbupper n
  -- The supremum of the negated range is at most -(infimum of a).
  have hTupper : sSup (Set.range b) ≤ -sInf (Set.range a) := by
    apply csSup_le hTne
    rintro x ⟨n, rfl⟩
    have hle : sInf (Set.range a) ≤ a n := csInf_le hSbound ⟨n, rfl⟩
    rw [hb]
    linarith
  -- Minus the supremum of the negated range is at most the infimum of a.
  have hTlower : -sSup (Set.range b) ≤ sInf (Set.range a) := by
    apply le_csInf hSne
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    have hle : b n ≤ sSup (Set.range b) := le_csSup hTbound ⟨n, rfl⟩
    rw [hb] at hle
    linarith
  -- The supremum of the negated range equals -(infimum of a).
  have hs : sSup (Set.range b) = -sInf (Set.range a) :=
    le_antisymm hTupper (by linarith)
  -- The increasing bounded sequence b converges to its supremum.
  have hconv : Lim b (sSup (Set.range b)) :=
    t2_9_5a b hinc ⟨-m, hbupper⟩
  -- Transfer the convergence back to a, using |b n - sSup b| = |a n - sInf a|.
  intro ε hε
  obtain ⟨N, hN⟩ := hconv ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hkey : b n - sSup (Set.range b) = -(a n - sInf (Set.range a)) := by
    rw [hs, hb]
    ring
  have hN' := hN n hn
  rw [hkey, abs_neg] at hN'
  exact hN'
end P_t2_9_5b
alias t2_9_5b := P_t2_9_5b.t2_9_5b

/- 2.9.6a: Nested intervals -/
namespace P_t2_9_6a
theorem t2_9_6a (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n) (ha : ∀ n, a n ≤ a (n + 1)) (hb : ∀ n, b (n + 1) ≤ b n) : ∃ x, ∀ n, a n ≤ x ∧ x ≤ b n := by
  -- The sequence a is monotone in the index, since each step goes up.
  have hmono : Monotone a := monotone_nat_of_le_succ ha
  -- The sequence b is antitone in the index, since each step goes down.
  have hbdown : Antitone b := antitone_nat_of_succ_le hb
  -- Every term a m lies below every term b n: compare the indices in two cases.
  have hupper : ∀ n m, a m ≤ b n := by
    intro n m
    by_cases hmn : m ≤ n
    · -- If m ≤ n, then a m ≤ a n ≤ b n.
      exact le_trans (hmono hmn) (hab n)
    · -- If n ≤ m, then a m ≤ b m ≤ b n.
      have hnm : n ≤ m := by omega
      exact le_trans (hab m) (hbdown hnm)
  -- The range of a is bounded above, for instance by b 0.
  have hbound : BddAbove (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro y ⟨m, rfl⟩
    exact hupper 0 m
  -- Take x to be the supremum of the range of a.
  refine ⟨sSup (Set.range a), fun n => ⟨?_, ?_⟩⟩
  · -- a n is at most the supremum, since it belongs to the range.
    exact le_csSup hbound ⟨n, rfl⟩
  · -- The supremum is at most b n, because b n bounds every a m.
    exact csSup_le (Set.range_nonempty a) (by
      rintro y ⟨m, rfl⟩
      exact hupper n m)
end P_t2_9_6a
alias t2_9_6a := P_t2_9_6a.t2_9_6a

/- 2.9.6b: Nested intervals whose length tends to zero -/
namespace P_t2_9_6b
theorem t2_9_6b (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n) (ha : ∀ n, a n ≤ a (n + 1)) (hb : ∀ n, b (n + 1) ≤ b n) (hl : Lim (fun n => b n - a n) 0) : ∃! x, ∀ n, a n ≤ x ∧ x ≤ b n := by
  -- The nested intervals have a common point x, by the earlier theorem.
  obtain ⟨x, hx⟩ := t2_9_6a a b hab ha hb
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hxy
  -- Since y ≠ x, we get x ≠ y, which gives a positive distance |x - y|.
  have hne : x ≠ y := fun h => hxy h.symm
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Since the interval lengths tend to zero, some index N has length below |x - y|.
  obtain ⟨N, hN⟩ := hl |x - y| hpos
  -- The length at index N is strictly less than |x - y|.
  have hlen : |b N - a N| < |x - y| := by
    have h := hN N le_rfl
    simp only [sub_zero] at h
    exact h
  -- The interval length at N is nonnegative.
  have hnonneg : 0 ≤ b N - a N := sub_nonneg.mpr (hab N)
  -- So the absolute value equals the ordinary length.
  have hlen' : b N - a N < |x - y| := by
    rw [abs_of_nonneg hnonneg] at hlen
    exact hlen
  rcases hx N with ⟨hax, hxb⟩
  rcases hy N with ⟨hay, hyb⟩
  -- Both x and y lie in [a N, b N], so their distance is at most the length b N - a N.
  have hbound : |x - y| ≤ b N - a N := by
    apply abs_le.mpr
    constructor <;> linarith
  -- This contradicts the strict inequality b N - a N < |x - y|.
  linarith
end P_t2_9_6b
alias t2_9_6b := P_t2_9_6b.t2_9_6b

/- 2.9.8a: Increasing unbounded sequences tend to infinity -/
namespace P_t2_9_8a
theorem t2_9_8a (a : ℕ → ℝ) (hmono : ∀ n, a n ≤ a (n + 1)) (h : ¬ ∃ M, ∀ n, a n ≤ M) : LimTop a := by
  unfold LimTop
  intro M
  -- Some term of the sequence lies above M, otherwise M would be an upper bound.
  have hex : ∃ n, M < a n := by
    by_contra hn
    push_neg at hn
    exact h ⟨M, hn⟩
  obtain ⟨N, hN⟩ := hex
  -- The sequence never decreases, so every term from index N on is at least a N.
  have hstep : ∀ k, a N ≤ a (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : a (N + k) ≤ a (N + k + 1) := hmono (N + k)
      rw [show N + (k + 1) = N + k + 1 by omega]
      exact le_trans ih hk
  -- Take the threshold index N; any later index n is N + k for some k.
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact lt_of_lt_of_le hN (hstep k)
end P_t2_9_8a
alias t2_9_8a := P_t2_9_8a.t2_9_8a

/- 2.9.8b: Decreasing unbounded sequences tend to minus infinity -/
namespace P_t2_9_8b
theorem t2_9_8b (a : ℕ → ℝ) (hmono : ∀ n, a (n + 1) ≤ a n) (h : ¬ ∃ m, ∀ n, m ≤ a n) : LimBot a := by
  intro M
  -- There is an index where the sequence is below M.
  have hex : ∃ N, a N < M := by
    by_contra hno
    -- Otherwise, M is a lower bound for every term.
    have hlow : ∀ n, M ≤ a n := by
      intro n
      by_contra hn
      have hlt : a n < M := by
        linarith
      exact hno ⟨n, hlt⟩
    exact h ⟨M, hlow⟩
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, ?_⟩
  intro n hn
  -- Every later term is at most the term at index N.
  have hstep : ∀ k, a (N + k) ≤ a N := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hidx : N + (k + 1) = (N + k) + 1 := by
          omega
        calc
          a (N + (k + 1)) = a ((N + k) + 1) := by rw [hidx]
          _ ≤ a (N + k) := hmono (N + k)
          _ ≤ a N := ih
  -- Express n as N plus a natural-number difference.
  have hrepr : n = N + (n - N) := by
    omega
  rw [hrepr]
  exact lt_of_le_of_lt (hstep (n - N)) hN
end P_t2_9_8b
alias t2_9_8b := P_t2_9_8b.t2_9_8b

/- 2.10.1a: (1 + 1/n)^n is strictly increasing -/
namespace P_t2_10_1a
theorem t2_10_1a (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  -- Basic positivity and nonzero facts about n, n+1 and n+2.
  have hN : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hN2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hNpos
  have hn1 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hN1
  have hn2 : (n : ℝ) + 2 ≠ 0 := ne_of_gt hN2
  have hm0 : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := mul_ne_zero hn0 hn2
  -- Write the base 1 + 1/n as the product of b = 1 + 1/(n+1) and c = 1 + 1/(n(n+2)).
  have hfactor : 1 + 1 / (n : ℝ) = (1 + 1 / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
    field_simp <;> ring
  -- The product c * (1 - 1/(n+1)^2) equals 1, so 1 - 1/(n+1)^2 is the reciprocal of c.
  have hcu : (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) * (1 - 1 / ((n : ℝ) + 1) ^ 2) = 1 := by
    field_simp <;> ring
  -- The number 1/(n+1)^2 is less than 1, so Bernoulli's inequality applies to it.
  have hx : 1 / ((n : ℝ) + 1) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  -- The quantity n/(n+1)^2 is less than 1, so the linear Bernoulli bound is positive.
  have hL : (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    nlinarith
  -- Bernoulli's inequality gives a lower bound for (1 - 1/(n+1)^2)^n.
  have hbern' : 1 - (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) ≤ (1 - 1 / ((n : ℝ) + 1) ^ 2) ^ n := by
    have hbern := t2_7_1 n (-(1 / ((n : ℝ) + 1) ^ 2)) (by linarith)
    have e : (1 + -(1 / ((n : ℝ) + 1) ^ 2)) = 1 - 1 / ((n : ℝ) + 1) ^ 2 := by ring
    rw [e] at hbern
    linarith
  -- The product of c^n and (1 - 1/(n+1)^2)^n is exactly 1.
  have hcn : (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n * (1 - 1 / ((n : ℝ) + 1) ^ 2) ^ n = 1 := by
    rw [← mul_pow, hcu, one_pow]
  -- Positivity of c^n.
  have hcpos : 0 < (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n := by
    positivity
  -- Hence c^n times the linear lower bound is at most 1.
  have hkey : (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n * (1 - (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hbern' hcpos.le
    linarith
  -- The product b times the linear lower bound is strictly greater than 1.
  have hbL : 1 < (1 + 1 / ((n : ℝ) + 1)) * (1 - (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have e : (1 + 1 / ((n : ℝ) + 1)) * (1 - (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2))
        = ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + (n : ℝ) + 1) / ((n : ℝ) + 1) ^ 3 := by
      field_simp <;> ring
    rw [e, one_lt_div (by positivity)]
    nlinarith
  -- Therefore c^n < b, since b times the bound exceeds 1 while c^n times the bound is at most 1.
  have hcb : (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n < 1 + 1 / ((n : ℝ) + 1) := by
    by_contra hcon
    push_neg at hcon
    have hLpos : 0 < 1 - (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by linarith
    have h := mul_le_mul_of_nonneg_right hcon hLpos.le
    linarith
  -- Split the base 1 + 1/n as b * c, so its n-th power is b^n * c^n.
  have hfac' : (1 + 1 / (n : ℝ)) ^ n
      = (1 + 1 / ((n : ℝ) + 1)) ^ n * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n := by
    rw [← mul_pow, hfactor]
  -- b^n is positive.
  have hbpow : 0 < (1 + 1 / ((n : ℝ) + 1)) ^ n := by
    positivity
  -- Multiply the bound c^n < b by the positive factor b^n to finish.
  rw [hfac', pow_succ]
  exact mul_lt_mul_of_pos_left hcb hbpow
end P_t2_10_1a
alias t2_10_1a := P_t2_10_1a.t2_10_1a

/- 2.10.1b: (1 + 1/n)^(n+1) is strictly decreasing -/
namespace P_t2_10_1b
theorem t2_10_1b (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  -- The real number n is at least 1, so it is positive.
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) := by linarith
  have hx1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hx2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  -- The ratio identity: 1 + 1/n = (1 + 1/(n+1)) * (1 + 1/(n(n+2))).
  have hmul : 1 + 1 / (n : ℝ) = (1 + 1 / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
    have h1 : (n : ℝ) ≠ 0 := ne_of_gt hx
    have h2 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hx1
    have h3 : (n : ℝ) + 2 ≠ 0 := ne_of_gt hx2
    field_simp <;> ring
  -- Key inequality: 1/(n+1) < (n+1) * q, where q = 1/(n(n+2)).
  -- The difference (n+1)q - 1/(n+1) equals 1/(n(n+2)(n+1)), which is positive.
  have hlt : 1 / ((n : ℝ) + 1) < ((n : ℝ) + 1) * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
    have h1 : (n : ℝ) ≠ 0 := ne_of_gt hx
    have h2 : (n : ℝ) + 1 ≠ 0 := ne_of_gt hx1
    have h3 : (n : ℝ) + 2 ≠ 0 := ne_of_gt hx2
    have e : ((n : ℝ) + 1) * (1 / ((n : ℝ) * ((n : ℝ) + 2))) - 1 / ((n : ℝ) + 1)
        = 1 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
      field_simp <;> ring
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
      apply div_pos one_pos
      exact mul_pos (mul_pos hx hx2) hx1
    linarith
  -- Bernoulli's inequality with q = 1/(n(n+2)) > 0, so q > -1.
  have hq0 : (0 : ℝ) < 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    apply div_pos one_pos
    exact mul_pos hx hx2
  have hbern := t2_7_1 (n + 1) (1 / ((n : ℝ) * ((n : ℝ) + 2))) (by linarith)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  rw [hcast] at hbern
  -- Hence A < C^(n+1), where C = 1 + q.
  have hstrict : 1 + 1 / ((n : ℝ) + 1)
      < (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) := by
    linarith
  -- A is positive.
  have hA : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
  -- Splitting B^(n+1) as A^(n+1) * C^(n+1).
  have hB : (1 + 1 / (n : ℝ)) ^ (n + 1)
      = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) := by
    rw [hmul, mul_pow]
  -- Multiplying the strict inequality by A^(n+1) > 0.
  have hpow : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) + 1))
      < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) :=
    mul_lt_mul_of_pos_left hstrict (pow_pos hA _)
  -- Chain the steps together.
  calc (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2)
      = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) + 1)) := by ring
    _ < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) := hpow
    _ = (1 + 1 / (n : ℝ)) ^ (n + 1) := hB.symm
end P_t2_10_1b
alias t2_10_1b := P_t2_10_1b.t2_10_1b

/- 2.10.1c: Both sequences have the same limit -/
namespace P_t2_10_1c
theorem t2_10_1c : ∃ e : ℝ, Lim (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) e ∧ Lim (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2)) e := by
  -- Introduce the first sequence A as an opaque function with its defining equation.
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ n, A n = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) :=
    ⟨fun n => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1), fun n => rfl⟩
  -- Introduce the second sequence B as an opaque function with its defining equation.
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ n, B n = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) :=
    ⟨fun n => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2), fun n => rfl⟩
  -- The first sequence is positive.
  have hApos : ∀ n, 0 < A n := by
    intro n
    rw [hA n]
    positivity
  -- The first sequence is increasing, from the given inequality at index n+1.
  have hAmono : ∀ n, A n ≤ A (n + 1) := by
    intro n
    have h := t2_10_1a (n + 1) (by omega)
    have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [hA n, hA (n + 1), e]
    rw [e] at h
    exact h.le
  -- The second sequence is decreasing, from the given inequality at index n+1.
  have hBlt : ∀ n, B (n + 1) < B n := by
    intro n
    have h := t2_10_1b (n + 1) (by omega)
    have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    have e3 : n + 1 + 1 = n + 2 := by omega
    rw [hB (n + 1), hB n, e]
    rw [e] at h
    rw [e3] at h
    exact h
  -- The second sequence is bounded above by 4, its value at 0.
  have hBbound : ∀ n, B n ≤ 4 := by
    intro n
    induction n with
    | zero =>
        rw [hB 0]
        norm_num
    | succ k ih =>
        have h := hBlt k
        linarith
  -- Each second term is the first term times (1 + 1/(n+1)).
  have hpow : ∀ n, B n = A n * (1 + 1 / ((n : ℝ) + 1)) := by
    intro n
    rw [hA n, hB n]
    rw [show n + 2 = n + 1 + 1 from rfl, pow_succ (1 + 1 / ((n : ℝ) + 1)) (n + 1)]
  -- Hence the first term is at most the second term.
  have hAB : ∀ n, A n ≤ B n := by
    intro n
    rw [hpow n]
    have hb : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [mul_nonneg (hApos n).le hb]
  -- The first sequence is bounded above by 4.
  have hAbound : ∀ n, A n ≤ 4 := by
    intro n
    linarith [hAB n, hBbound n]
  -- The first sequence converges to its supremum, by the monotone convergence theorem.
  have hAlim : Lim A (sSup (Set.range A)) :=
    t2_9_5a A hAmono ⟨4, hAbound⟩
  -- The gap between the sequences is the first term divided by n+1.
  have hgap : ∀ n, B n - A n = A n / ((n : ℝ) + 1) := by
    intro n
    rw [hpow n]
    ring
  -- The gap is at most 4/(n+1).
  have hgapbound : ∀ n, |B n - A n| ≤ 4 / ((n : ℝ) + 1) := by
    intro n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hnn : 0 ≤ B n - A n := sub_nonneg.mpr (hAB n)
    rw [abs_of_nonneg hnn, hgap n]
    have h4 := hAbound n
    gcongr
  -- The second sequence converges to the same supremum.
  have hBlim : Lim B (sSup (Set.range A)) := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hAlim (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 / ε)
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have h1 : |A n - sSup (Set.range A)| < ε / 2 := hN₁ n hn₁
    have hN₂' : 8 / ε < (N₂ : ℝ) := hN₂
    have hn₂' : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
    have hprod : 8 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂'
    have hprod' : (N₂ : ℝ) * ε ≤ (n : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hn₂' hε.le
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hsmall : 4 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hd]
      nlinarith [hprod, hprod', hε]
    have htri := abs_sub_le (B n) (A n) (sSup (Set.range A))
    have hgb := hgapbound n
    linarith
  -- Both sequences converge to the same real number, sSup of the range of A.
  refine ⟨sSup (Set.range A), ?_, ?_⟩
  · have e1 : (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) = A := by
      funext n
      exact (hA n).symm
    rw [e1]
    exact hAlim
  · have e2 : (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2)) = B := by
      funext n
      exact (hB n).symm
    rw [e2]
    exact hBlim
end P_t2_10_1c
alias t2_10_1c := P_t2_10_1c.t2_10_1c

/- 2.10.3: Bounds for Euler's number -/
namespace P_t2_10_3
lemma nat_step_mono {a : ℕ → ℝ} (hstep : ∀ k : ℕ, a k ≤ a (k + 1))
    (n m : ℕ) (hnm : n ≤ m) : a n ≤ a m := by
  -- For every d, the value at n is at most the value at n + d.
  have haux : ∀ d : ℕ, a n ≤ a (n + d) := by
    intro d
    induction d with
    | zero =>
        exact le_of_eq (congrArg a (Nat.add_zero n)).symm
    | succ d ih =>
        show a n ≤ a (n + d + 1)
        exact le_trans ih (hstep (n + d))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact haux d

lemma nat_step_anti {a : ℕ → ℝ} (hstep : ∀ k : ℕ, a (k + 1) ≤ a k)
    (n m : ℕ) (hnm : n ≤ m) : a m ≤ a n := by
  -- For every d, the value at n + d is at most the value at n.
  have haux : ∀ d : ℕ, a (n + d) ≤ a n := by
    intro d
    induction d with
    | zero =>
        exact le_of_eq (congrArg a (Nat.add_zero n))
    | succ d ih =>
        show a (n + d + 1) ≤ a n
        exact le_trans (hstep (n + d)) ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact haux d

lemma lim_lower_tail {a : ℕ → ℝ} {l : ℝ} (hlim : Lim a l) (n : ℕ)
    (htail : ∀ m : ℕ, n ≤ m → a n ≤ a m) : a n ≤ l := by
  by_contra h
  have hlt : l < a n := lt_of_not_ge h
  let ε : ℝ := (a n - l) / 2
  have hε : ε > 0 := by
    dsimp [ε]
    linarith
  obtain ⟨N, hN⟩ := hlim ε hε
  let m : ℕ := max N n
  have hmN : m ≥ N := le_max_left N n
  have hmn : n ≤ m := le_max_right N n
  have htail' := htail m hmn
  have hclose := hN m hmN
  have hupper := (abs_lt.mp hclose).2
  dsimp [ε] at hupper
  linarith

lemma lim_upper_tail {a : ℕ → ℝ} {l : ℝ} (hlim : Lim a l) (n : ℕ)
    (htail : ∀ m : ℕ, n ≤ m → a m ≤ a n) : l ≤ a n := by
  by_contra h
  have hlt : a n < l := lt_of_not_ge h
  let ε : ℝ := (l - a n) / 2
  have hε : ε > 0 := by
    dsimp [ε]
    linarith
  obtain ⟨N, hN⟩ := hlim ε hε
  let m : ℕ := max N n
  have hmN : m ≥ N := le_max_left N n
  have hmn : n ≤ m := le_max_right N n
  have htail' := htail m hmn
  have hclose := hN m hmN
  have hlower := (abs_lt.mp hclose).1
  dsimp [ε] at hlower
  linarith

lemma lim_unique {a : ℕ → ℝ} {x y : ℝ} (hx : Lim a x) (hy : Lim a y) :
    x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · let ε : ℝ := (y - x) / 3
    have hε : ε > 0 := by
      dsimp [ε]
      linarith
    obtain ⟨N₁, hN₁⟩ := hx ε hε
    obtain ⟨N₂, hN₂⟩ := hy ε hε
    let m : ℕ := max N₁ N₂
    have hm₁ : m ≥ N₁ := le_max_left N₁ N₂
    have hm₂ : m ≥ N₂ := le_max_right N₁ N₂
    have h₁ := hN₁ m hm₁
    have h₂ := hN₂ m hm₂
    have h₁u := (abs_lt.mp h₁).2
    have h₂l := (abs_lt.mp h₂).1
    dsimp [ε] at h₁u h₂l
    linarith
  · let ε : ℝ := (x - y) / 3
    have hε : ε > 0 := by
      dsimp [ε]
      linarith
    obtain ⟨N₁, hN₁⟩ := hx ε hε
    obtain ⟨N₂, hN₂⟩ := hy ε hε
    let m : ℕ := max N₁ N₂
    have hm₁ : m ≥ N₁ := le_max_left N₁ N₂
    have hm₂ : m ≥ N₂ := le_max_right N₁ N₂
    have h₁ := hN₁ m hm₁
    have h₂ := hN₂ m hm₂
    have h₁l := (abs_lt.mp h₁).1
    have h₂u := (abs_lt.mp h₂).2
    dsimp [ε] at h₁l h₂u
    linarith

lemma t2_10_3_bstep (k : ℕ) :
    (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) ≤ (1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 1) := by
  -- The sequence b increases from index k to index k + 1 (from the earlier bound).
  have h := t2_10_1a (k + 1) (by omega)
  have h2 : (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) < (1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 1) := by
    exact_mod_cast h
  exact h2.le

lemma t2_10_3_cstep (k : ℕ) :
    (1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 2) ≤ (1 + 1 / ((k : ℝ) + 1)) ^ (k + 2) := by
  -- The sequence c decreases from index k to index k + 1 (from the earlier bound).
  have h := t2_10_1b (k + 1) (by omega)
  have h2 : (1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 2) < (1 + 1 / ((k : ℝ) + 1)) ^ (k + 2) := by
    exact_mod_cast h
  exact h2.le

theorem t2_10_3 (e : ℝ) (he : Lim (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) e) (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < e ∧ e < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  -- Step 1: the second sequence c also converges to e, since both limits equal the same number.
  obtain ⟨e₀, he₀, hc₀⟩ := t2_10_1c
  have he₀eq : e₀ = e := lim_unique he₀ he
  have hc : Lim (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2)) e := by
    rw [← he₀eq]
    exact hc₀

  -- Step 2: the sequence b is nondecreasing from index n onward, so its limit e is at least b n.
  have hbTail : ∀ m : ℕ, n ≤ m →
      (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)) n ≤
        (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)) m := by
    intro m hm
    exact nat_step_mono (a := fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1))
      (fun k => t2_10_3_bstep k) n m hm
  have hbn : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ e :=
    lim_lower_tail he n hbTail

  -- Step 3: the left bound, using the earlier inequality (1 + 1/n)^n < b n.
  have hleft : (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) :=
    t2_10_1a n hn
  have hlow : (1 + 1 / (n : ℝ)) ^ n < e := lt_of_lt_of_le hleft hbn

  -- Step 4: the sequence c is nonincreasing from index n onward, so e is at most c n.
  have hcTail : ∀ m : ℕ, n ≤ m →
      (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 2)) m ≤
        (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 2)) n := by
    intro m hm
    exact nat_step_anti (a := fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (k + 2))
      (fun k => t2_10_3_cstep k) n m hm
  have hcn : e ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) :=
    lim_upper_tail hc n hcTail

  -- Step 5: the right bound, using the earlier inequality c n < (1 + 1/n)^(n+1).
  have hright : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) < (1 + 1 / (n : ℝ)) ^ (n + 1) :=
    t2_10_1b n hn
  have hup : e < (1 + 1 / (n : ℝ)) ^ (n + 1) := lt_of_le_of_lt hcn hright

  -- Step 6: combine both bounds.
  exact ⟨hlow, hup⟩
end P_t2_10_3
alias t2_10_3 := P_t2_10_3.t2_10_3

/- 2.11.3: Index sequences of subsequences -/
namespace P_t2_11_3
theorem t2_11_3 (k : ℕ → ℕ) (hk : ∀ n, k n < k (n + 1)) (n : ℕ) : n ≤ k n := by
  induction n with
  | zero =>
      omega
  | succ n ih =>
      -- The next index value is strictly larger.
      have hnext : k n < k (n + 1) := hk n
      omega
end P_t2_11_3
alias t2_11_3 := P_t2_11_3.t2_11_3

/- 2.11.2: Subsequences have the same limit -/
namespace P_t2_11_2
theorem t2_11_2 (a : ℕ → ℝ) (l : ℝ) (k : ℕ → ℕ) (hk : StrictMono k) (h : Lim a l) : Lim (fun n => a (k n)) l := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn
  -- Strict monotonicity makes each successive value of k larger.
  have hks : ∀ m, k m < k (m + 1) := by
    intro m
    exact hk (Nat.lt_succ_self m)
  -- The values of k are at least their indices.
  have hkn : n ≤ k n := t2_11_3 k hks n
  -- Thus k n is in the range where the original sequence is close to l.
  have hNk : N ≤ k n := le_trans hn hkn
  exact hN (k n) hNk
end P_t2_11_2
alias t2_11_2 := P_t2_11_2.t2_11_2

/- 2.11.5: Every sequence has a monotone subsequence -/
namespace P_t2_11_5
theorem t2_11_5 (a : ℕ → ℝ) : ∃ k : ℕ → ℕ, StrictMono k ∧ ((∀ n, a (k n) ≤ a (k (n + 1))) ∨ (∀ n, a (k (n + 1)) ≤ a (k n))) := by
  classical
  let peak : ℕ → Prop := fun n => ∀ m, n ≤ m → a m ≤ a n
  by_cases hInf : ∀ N, ∃ n, N ≤ n ∧ peak n
  · -- Choose peaks successively farther out.
    let pick : ℕ → ℕ := fun N => Classical.choose (hInf N)
    -- Each chosen index is beyond the requested bound and is a peak.
    have hpick (N : ℕ) : N ≤ pick N ∧ peak (pick N) :=
      Classical.choose_spec (hInf N)
    -- The sequence consists of successively chosen peaks.
    let k : ℕ → ℕ := Nat.rec (pick 0) (fun _ prev => pick (prev + 1))
    -- Each successive index is strictly larger.
    have hs (n : ℕ) : k n < k (n + 1) := by
      change k n < pick (k n + 1)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hpick (k n + 1)).1
    -- Every index in the sequence is a peak.
    have hpeak (n : ℕ) : peak (k n) := by
      induction n with
      | zero =>
          change peak (pick 0)
          exact (hpick 0).2
      | succ n ih =>
          change peak (pick (k n + 1))
          exact (hpick (k n + 1)).2
    refine ⟨k, strictMono_nat_of_lt_succ hs, Or.inr ?_⟩
    intro n
    exact hpeak n (k (n + 1)) (Nat.le_of_lt (hs n))
  · -- Beyond some index, there are no peaks.
    push_neg at hInf
    rcases hInf with ⟨N, hN⟩
    -- A non-peak has a later term with a strictly larger value.
    have hnext (n : ℕ) (hn : ¬ peak n) : ∃ m, n < m ∧ a n < a m := by
      have hex : ∃ m, ¬ (n ≤ m → a m ≤ a n) := not_forall.mp hn
      rcases hex with ⟨m, hm⟩
      have hnm : n ≤ m := by
        by_contra h
        exact hm (fun hnm => False.elim (h hnm))
      have ha : a n < a m := lt_of_not_ge (fun hle => hm (fun _ => hle))
      have hlt : n < m := by
        by_contra hlt
        have heq : n = m := by omega
        subst m
        exact (lt_irrefl (a n)) ha
      exact ⟨m, hlt, ha⟩
    -- Choose a larger-valued next term whenever the current index is at least N.
    let pick : ℕ → ℕ := fun n =>
      if hn : N ≤ n then Classical.choose (hnext n (hN n hn)) else n + 1
    -- The chosen next term increases both the index and the value.
    have hpick (n : ℕ) (hn : N ≤ n) :
        n < pick n ∧ a n < a (pick n) := by
      simp only [pick, dif_pos hn]
      exact Classical.choose_spec (hnext n (hN n hn))
    -- Start at N and repeatedly choose a larger-valued term.
    let k : ℕ → ℕ := Nat.rec N (fun _ prev => pick prev)
    -- All indices in the sequence remain at least N.
    have hbound (n : ℕ) : N ≤ k n := by
      induction n with
      | zero =>
          change N ≤ N
          omega
      | succ n ih =>
          change N ≤ pick (k n)
          exact le_trans ih (Nat.le_of_lt (hpick (k n) ih).1)
    -- Each successive index is strictly larger.
    have hs (n : ℕ) : k n < k (n + 1) := by
      change k n < pick (k n)
      exact (hpick (k n) (hbound n)).1
    -- The values along the sequence are strictly increasing.
    have hval (n : ℕ) : a (k n) < a (k (n + 1)) := by
      change a (k n) < a (pick (k n))
      exact (hpick (k n) (hbound n)).2
    refine ⟨k, strictMono_nat_of_lt_succ hs, Or.inl ?_⟩
    intro n
    exact le_of_lt (hval n)
end P_t2_11_5
alias t2_11_5 := P_t2_11_5.t2_11_5

/- 2.11.6: Bolzano–Weierstrass theorem -/
namespace P_t2_11_6
theorem t2_11_6 (a : ℕ → ℝ) (h : BddSeq a) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ l, Lim (fun n => a (k n)) l := by
  -- Choose a strictly increasing index sequence along which the values are monotone.
  obtain ⟨k, hk, hmono⟩ := t2_11_5 a
  -- Choose a uniform bound for the original sequence.
  obtain ⟨K, hK⟩ := h
  -- Name the subsequence.
  let b : ℕ → ℝ := fun n => a (k n)
  -- The subsequence is bounded above by the same bound.
  have hbddUpper : ∃ M : ℝ, ∀ n, b n ≤ M := by
    refine ⟨K, ?_⟩
    intro n
    have habs : |a (k n)| ≤ K := hK (k n)
    exact (abs_le.mp habs).2
  -- The subsequence is bounded below by the negative of the same bound.
  have hbddLower : ∃ m : ℝ, ∀ n, m ≤ b n := by
    refine ⟨-K, ?_⟩
    intro n
    have habs : |a (k n)| ≤ K := hK (k n)
    exact (abs_le.mp habs).1
  -- In the increasing case, the subsequence converges by monotone convergence.
  rcases hmono with hi | hd
  · have hbmono : ∀ n, b n ≤ b (n + 1) := by
      intro n
      simpa [b] using hi n
    refine ⟨k, hk, sSup (Set.range b), ?_⟩
    exact t2_9_5a b hbmono hbddUpper
  -- In the decreasing case, the subsequence converges by monotone convergence.
  · have hbmono : ∀ n, b (n + 1) ≤ b n := by
      intro n
      simpa [b] using hd n
    refine ⟨k, hk, sInf (Set.range b), ?_⟩
    exact t2_9_5b b hbmono hbddLower
end P_t2_11_6
alias t2_11_6 := P_t2_11_6.t2_11_6

/- 2.12.2: Convergent sequences are Cauchy -/
namespace P_t2_12_2
theorem t2_12_2 (a : ℕ → ℝ) (l : ℝ) (h : Lim a l) : Cauchy a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, ?_⟩
  intro m hm n hn
  -- The mth term is within ε / 2 of the limit.
  have hm_lim : |a m - l| < ε / 2 := hN m hm
  -- The nth term is within ε / 2 of the limit.
  have hn_lim : |a n - l| < ε / 2 := hN n hn
  calc
    |a m - a n| = |(a m - l) - (a n - l)| := by congr 1 <;> ring
    _ ≤ |a m - l| + |a n - l| := abs_sub _ _
    _ < ε := by linarith
end P_t2_12_2
alias t2_12_2 := P_t2_12_2.t2_12_2

/- 2.12.3: Cauchy sequences are bounded -/
namespace P_t2_12_3
theorem t2_12_3 (a : ℕ → ℝ) (h : Cauchy a) : BddSeq a := by
  -- Take ε = 1 in the Cauchy condition to get a threshold N after which all terms are within 1 of a N.
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  -- Use the bound: (sum of |a k| for k < N) + |a N| + 1.
  refine ⟨(∑ k ∈ Finset.range N, |a k|) + |a N| + 1, ?_⟩
  intro n
  by_cases hn : n < N
  · -- A term with index below N is at most the sum of all the absolute values in the initial segment.
    have hsum : |a n| ≤ ∑ k ∈ Finset.range N, |a k| := by
      exact Finset.single_le_sum (fun k _ => abs_nonneg (a k))
        (Finset.mem_range.mpr hn)
    linarith [abs_nonneg (a N)]
  · -- For n ≥ N, the Cauchy estimate gives |a n - a N| < 1.
    have hnN : N ≤ n := Nat.le_of_not_gt hn
    have hdiff : |a n - a N| < 1 := hN n hnN N le_rfl
    -- Triangle inequality: |a n| ≤ |a n - a N| + |a N|, proved directly from the sign bounds on each term.
    have habs : |a n| ≤ |a n - a N| + |a N| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (a n - a N), neg_abs_le (a N)]
      · linarith [le_abs_self (a n - a N), le_abs_self (a N)]
    -- The finite sum of absolute values is nonnegative.
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |a k| := by
      positivity
    -- Combine the estimates: |a n| < 1 + |a N| ≤ (sum) + |a N| + 1.
    linarith [abs_nonneg (a N)]
end P_t2_12_3
alias t2_12_3 := P_t2_12_3.t2_12_3

/- 2.12.4: Cauchy sequences converge -/
namespace P_t2_12_4
theorem t2_12_4 (a : ℕ → ℝ) (h : Cauchy a) : ∃ l, Lim a l := by
  -- A Cauchy sequence is bounded.
  have hbdd : BddSeq a := t2_12_3 a h
  -- Choose a convergent subsequence k with limit l.
  obtain ⟨k, hk, l, hl⟩ := t2_11_6 a hbdd
  -- The subsequence indices strictly increase.
  have hkstep : ∀ n, k n < k (n + 1) := by
    intro n
    exact hk (by omega)
  -- Every subsequence index is at least its original index.
  have hindex : ∀ n, n ≤ k n := by
    intro n
    exact t2_11_3 k hkstep n
  -- Show that the original sequence converges to l.
  refine ⟨l, ?_⟩
  unfold Lim
  intro ε hε
  -- Half of the target error.
  have hhalf : ε / 2 > 0 := by
    linarith
  -- Cauchy threshold for error ε/2.
  obtain ⟨Nc, hC⟩ := h (ε / 2) hhalf
  -- Subsequence threshold for error ε/2.
  obtain ⟨Ns, hS⟩ := hl (ε / 2) hhalf
  refine ⟨max Nc Ns, ?_⟩
  intro n hn
  -- The subsequence term with index j = max Ns Nc is close to l.
  have hjS : |a (k (max Ns Nc)) - l| < ε / 2 :=
    hS (max Ns Nc) (le_max_left Ns Nc)
  -- Its original index is at least max Ns Nc, which is at least Nc.
  have hjC : Nc ≤ k (max Ns Nc) := by
    exact le_trans (le_max_right Ns Nc) (hindex (max Ns Nc))
  -- The given index n is also past the Cauchy threshold.
  have hnC : Nc ≤ n := by
    exact le_trans (le_max_left Nc Ns) hn
  -- By the Cauchy property, a n and a (k j) are within ε/2.
  have hclose : |a n - a (k (max Ns Nc))| < ε / 2 :=
    hC n hnC (k (max Ns Nc)) hjC
  -- Triangle inequality: |a n - l| ≤ |a n - a (k j)| + |a (k j) - l|.
  have htri : |a n - l| ≤ |a n - a (k (max Ns Nc))| + |a (k (max Ns Nc)) - l| := by
    have e1 := le_abs_self (a n - a (k (max Ns Nc)))
    have e2 := neg_abs_le (a n - a (k (max Ns Nc)))
    have e3 := le_abs_self (a (k (max Ns Nc)) - l)
    have e4 := neg_abs_le (a (k (max Ns Nc)) - l)
    rw [abs_le]
    constructor <;> linarith
  -- Combine the two half-error bounds to get the full ε bound.
  linarith
end P_t2_12_4
alias t2_12_4 := P_t2_12_4.t2_12_4

/- 2.12.5: A sequence converges exactly when it is Cauchy -/
namespace P_t2_12_5
theorem t2_12_5 (a : ℕ → ℝ) : (∃ l, Lim a l) ↔ Cauchy a := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := h
    -- A convergent sequence is Cauchy.
    have hC : Cauchy a := t2_12_2 a l hl
    exact hC
  · intro h
    -- A Cauchy sequence has a limit.
    have hL : ∃ l, Lim a l := t2_12_4 a h
    exact hL
end P_t2_12_5
alias t2_12_5 := P_t2_12_5.t2_12_5

/- 2.13.5: The integers are countable -/
namespace P_t2_13_5
theorem t2_13_5 : ∃ f : ℕ → ℤ, Function.Bijective f := by
  refine ⟨fun n => if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 : ℕ) + 1), ?_⟩
  constructor
  · intro a b hab
    by_cases ha : a % 2 = 0
    · by_cases hb : b % 2 = 0
      · simp [ha, hb] at hab
        omega
      · simp [ha, hb] at hab
        omega
    · by_cases hb : b % 2 = 0
      · simp [ha, hb] at hab
        omega
      · simp [ha, hb] at hab
        omega
  · intro z
    by_cases hz : 0 ≤ z
    · have hnat : ((Int.toNat z : ℕ) : ℤ) = z := by
        exact Int.toNat_of_nonneg hz
      refine ⟨2 * Int.toNat z, ?_⟩
      have hn : (2 * Int.toNat z) % 2 = 0 := by omega
      simp [hn]
      omega
    · have hneg : 0 ≤ -z - 1 := by omega
      have hnat : ((Int.toNat (-z - 1) : ℕ) : ℤ) = -z - 1 := by
        exact Int.toNat_of_nonneg hneg
      refine ⟨2 * Int.toNat (-z - 1) + 1, ?_⟩
      have hn : (2 * Int.toNat (-z - 1) + 1) % 2 ≠ 0 := by omega
      simp [hn]
      omega
end P_t2_13_5
alias t2_13_5 := P_t2_13_5.t2_13_5

/- 2.13.7: The real numbers are uncountable -/
namespace P_t2_13_7
theorem t2_13_7 (f : ℕ → ℝ) : ∃ x : ℝ, ∀ n, f n ≠ x := by
  -- Define the interval-endpoint sequence p by recursion, with p 0 = (0, 1).
  obtain ⟨p, hp0, hpstep⟩ : ∃ p : ℕ → ℝ × ℝ, p 0 = (0, 1) ∧
      ∀ n, p (n + 1) = (if f n ≤ (2 * (p n).1 + (p n).2) / 3
        then (((p n).1 + 2 * (p n).2) / 3, (p n).2)
        else ((p n).1, (2 * (p n).1 + (p n).2) / 3)) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℝ × ℝ) (0, 1)
      (fun k q => if f k ≤ (2 * q.1 + q.2) / 3 then ((q.1 + 2 * q.2) / 3, q.2)
        else (q.1, (2 * q.1 + q.2) / 3)) n, rfl, fun n => rfl⟩

  -- In the left case, the first endpoint moves to (a + 2b)/3 and the second stays b.
  have hL : ∀ n, f n ≤ (2 * (p n).1 + (p n).2) / 3 →
      (p (n + 1)).1 = ((p n).1 + 2 * (p n).2) / 3 ∧ (p (n + 1)).2 = (p n).2 := by
    intro n h
    have e := hpstep n
    rw [if_pos h] at e
    have f1 : (p (n + 1)).1 = ((p n).1 + 2 * (p n).2) / 3 := by simp [e]
    have f2 : (p (n + 1)).2 = (p n).2 := by simp [e]
    exact ⟨f1, f2⟩

  -- In the right case, the first endpoint stays a and the second moves to (2a + b)/3.
  have hR : ∀ n, ¬ f n ≤ (2 * (p n).1 + (p n).2) / 3 →
      (p (n + 1)).1 = (p n).1 ∧ (p (n + 1)).2 = (2 * (p n).1 + (p n).2) / 3 := by
    intro n h
    have e := hpstep n
    rw [if_neg h] at e
    have f1 : (p (n + 1)).1 = (p n).1 := by simp [e]
    have f2 : (p (n + 1)).2 = (2 * (p n).1 + (p n).2) / 3 := by simp [e]
    exact ⟨f1, f2⟩

  -- Every interval has strictly ordered endpoints (induction on n).
  have hp : ∀ n, (p n).1 < (p n).2 := by
    intro n
    induction n with
    | zero =>
        rw [hp0]
        norm_num
    | succ n ih =>
        by_cases h : f n ≤ (2 * (p n).1 + (p n).2) / 3
        · obtain ⟨h1, h2⟩ := hL n h
          linarith
        · obtain ⟨h1, h2⟩ := hR n h
          linarith

  -- The left endpoints are nondecreasing.
  have ha : ∀ n, (p n).1 ≤ (p (n + 1)).1 := by
    intro n
    by_cases h : f n ≤ (2 * (p n).1 + (p n).2) / 3
    · obtain ⟨h1, _⟩ := hL n h
      linarith [hp n]
    · obtain ⟨h1, _⟩ := hR n h
      linarith [hp n]

  -- The right endpoints are nonincreasing.
  have hb : ∀ n, (p (n + 1)).2 ≤ (p n).2 := by
    intro n
    by_cases h : f n ≤ (2 * (p n).1 + (p n).2) / 3
    · obtain ⟨_, h2⟩ := hL n h
      linarith [hp n]
    · obtain ⟨_, h2⟩ := hR n h
      linarith [hp n]

  -- Each interval has left endpoint at most right endpoint.
  have hab : ∀ n, (p n).1 ≤ (p n).2 := fun n => le_of_lt (hp n)

  -- The value f n lies outside the next interval.
  have hout : ∀ n, f n < (p (n + 1)).1 ∨ (p (n + 1)).2 < f n := by
    intro n
    by_cases h : f n ≤ (2 * (p n).1 + (p n).2) / 3
    · obtain ⟨h1, _⟩ := hL n h
      left
      linarith [hp n]
    · obtain ⟨_, h2⟩ := hR n h
      right
      have h' := not_le.mp h
      linarith

  -- The nested closed intervals have a common point x.
  obtain ⟨x, hx⟩ := t2_9_6a (fun n => (p n).1) (fun n => (p n).2) hab ha hb
  have hx' : ∀ n, (p n).1 ≤ x ∧ x ≤ (p n).2 := hx
  refine ⟨x, ?_⟩
  intro n hfx
  rcases hout n with h | h
  · -- f n equals x, but x is at least the left endpoint of the next interval.
    have := (hx' (n + 1)).1
    linarith
  · -- f n equals x, but x is at most the right endpoint of the next interval.
    have := (hx' (n + 1)).2
    linarith
end P_t2_13_7
alias t2_13_7 := P_t2_13_7.t2_13_7

/- 2.7.4: Steps for the inequality of the means -/
namespace P_t2_7_4
theorem t2_7_4 (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (A : ℕ → ℝ) (hA : A = fun m => (∑ i ∈ Finset.range m, a i) / m) : (n : ℝ) * A n = ((n : ℝ) - 1) * A (n - 1) + a (n - 1) ∧ A (n - 1) ^ (n - 1) * a (n - 1) ≤ A n ^ n := by
  -- Write n = m + 1 with m ≥ 1.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm1 : m + 1 - 1 = m := by omega
  -- The definition of A in a convenient form.
  have hA' : ∀ k : ℕ, A k = (∑ i ∈ Finset.range k, a i) / (k : ℝ) := fun k => by rw [hA]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
  -- The sum of the first m terms is positive.
  have hS : 0 < ∑ i ∈ Finset.range m, a i :=
    Finset.sum_pos (fun i _ => ha i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- The sum of the first m + 1 terms splits off the last term.
  have hsucc : ∑ i ∈ Finset.range (m + 1), a i = ∑ i ∈ Finset.range m, a i + a m :=
    Finset.sum_range_succ _ _
  -- Both averages A m and A (m+1) are positive.
  have hAm : 0 < A m := by
    rw [hA' m]
    exact div_pos hS hmR
  have hAn : 0 < A (m + 1) := by
    rw [hA' (m + 1), hsucc]
    exact div_pos (by linarith [ha m]) (by positivity)
  have hAm0 : A m ≠ 0 := hAm.ne'
  -- The recurrence: (m+1) A(m+1) = m A(m) + a m.
  have hfirst : ((m : ℝ) + 1) * A (m + 1) = (m : ℝ) * A m + a m := by
    rw [hA' (m + 1), hA' m, hsucc]
    push_cast
    field_simp <;> ring
  -- The quotient q = A(m+1) / A m is positive and q * A m = A(m+1).
  have hq_pos : 0 < A (m + 1) / A m := div_pos hAn hAm
  have hq : A (m + 1) / A m * A m = A (m + 1) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hAm0, mul_one]
  -- The linear expression in Bernoulli's inequality equals a m / A m.
  have hlin : 1 + ((m : ℝ) + 1) * (A (m + 1) / A m - 1) = a m / A m := by
    rw [eq_div_iff hAm0]
    linear_combination ((m : ℝ) + 1) * hq + hfirst
  -- Bernoulli's inequality gives a m / A m ≤ q ^ (m+1).
  have hpow : a m / A m ≤ (A (m + 1) / A m) ^ (m + 1) := by
    have ht := t2_7_2 (m + 1) (A (m + 1) / A m) hq_pos
    push_cast at ht
    linarith [ht, hlin]
  -- Clear the denominator: a m ≤ q ^ (m+1) * A m.
  have hdiv : a m ≤ (A (m + 1) / A m) ^ (m + 1) * A m :=
    (div_le_iff₀ hAm).mp hpow
  -- Multiply by the nonnegative power A m ^ m.
  have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt (pow_pos hAm m))
  -- The powers of the quotient combine to A(m+1) ^ (m+1).
  have hid : (A (m + 1) / A m) ^ (m + 1) * A m * A m ^ m = A (m + 1) ^ (m + 1) := by
    rw [div_pow]
    field_simp <;> ring
  -- Reorder the factors to get the inequality of the means.
  have hfinal : A m ^ m * a m ≤ A (m + 1) ^ (m + 1) := by
    have h1 : A m ^ m * a m = a m * A m ^ m := by ring
    rw [h1, ← hid]
    exact hmul
  refine ⟨?_, ?_⟩
  · rw [hm1]
    push_cast
    linear_combination hfirst
  · rw [hm1]
    exact hfinal
end P_t2_7_4
alias t2_7_4 := P_t2_7_4.t2_7_4

/- 2.7.5b: The inequality of the arithmetic and the geometric mean, with roots -/
namespace P_t2_7_5b
theorem t2_7_5b (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ) (h : ∀ i, 0 < a i) : (∏ i ∈ Finset.range n, a i) ^ (1 / (n : ℝ)) ≤ (∑ i ∈ Finset.range n, a i) / n := by
  -- The natural number n is positive as a real number.
  have hnR : 0 < (n : ℝ) := by
    have hn0 : 0 < n := by omega
    exact_mod_cast hn0
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  -- Every factor in the product is positive, so the product is positive.
  have hprod : 0 < ∏ i ∈ Finset.range n, a i :=
    Finset.prod_pos (fun i _ => h i)
  -- The index 0 lies in range n, so the sum is over a nonempty set of positive terms.
  have hsum : 0 < ∑ i ∈ Finset.range n, a i :=
    Finset.sum_pos (fun i _ => h i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- The arithmetic mean is positive.
  have havg : 0 < (∑ i ∈ Finset.range n, a i) / (n : ℝ) :=
    div_pos hsum hnR
  -- AM-GM without roots: the product is at most the n-th power of the mean.
  have hbase :
      (∏ i ∈ Finset.range n, a i) ≤
        ((∑ i ∈ Finset.range n, a i) / n) ^ n :=
    t2_7_5 n hn a h
  -- Raising both sides to the positive power 1/n preserves the inequality.
  have hroot :
      (∏ i ∈ Finset.range n, a i) ^ (1 / (n : ℝ)) ≤
        (((∑ i ∈ Finset.range n, a i) / n) ^ n) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hprod) hbase (by positivity)
  -- The power 1/n undoes the n-th power of the mean.
  have hrootavg :
      (((∑ i ∈ Finset.range n, a i) / n) ^ n) ^ (1 / (n : ℝ)) =
        (∑ i ∈ Finset.range n, a i) / n := by
    -- Rewrite the natural power as a real power with exponent (n : ℝ).
    rw [← Real.rpow_natCast ((∑ i ∈ Finset.range n, a i) / n) n]
    -- Combine the two real powers into one exponent (n : ℝ) * (1 / n).
    rw [← Real.rpow_mul (le_of_lt havg)]
    -- Show that this exponent equals 1.
    have hexp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  -- Chain the two facts together.
  calc
    (∏ i ∈ Finset.range n, a i) ^ (1 / (n : ℝ)) ≤
        (((∑ i ∈ Finset.range n, a i) / n) ^ n) ^ (1 / (n : ℝ)) := hroot
    _ = (∑ i ∈ Finset.range n, a i) / n := hrootavg
end P_t2_7_5b
alias t2_7_5b := P_t2_7_5b.t2_7_5b

/- 2.9.9: Monotone sequences have a finite or infinite limit -/
namespace P_t2_9_9
theorem t2_9_9 (a : ℕ → ℝ) (h : (∀ n, a n ≤ a (n + 1)) ∨ ∀ n, a (n + 1) ≤ a n) : (∃ L : Pt, SeqLim a L) ∧ ((∃ l : ℝ, Lim a l) ↔ BddSeq a) := by
  refine ⟨?_, ?_⟩
  · rcases h with hinc | hdec
    · by_cases hb : ∃ M : ℝ, ∀ n, a n ≤ M
      · obtain ⟨M, hM⟩ := hb
        -- The bounded increasing sequence converges to its supremum.
        have hlim : Lim a (sSup (Set.range a)) :=
          t2_9_5a a hinc ⟨M, hM⟩
        refine ⟨Pt.fin (sSup (Set.range a)), ?_⟩
        simpa [SeqLim, Near, Lim] using hlim
      · -- An increasing sequence not bounded above tends to positive infinity.
        have htop : LimTop a := t2_9_8a a hinc hb
        refine ⟨Pt.top, ?_⟩
        intro ε hε
        obtain ⟨N, hN⟩ := htop (1 / ε)
        refine ⟨N, ?_⟩
        intro n hn
        change 1 / ε < a n
        exact hN n hn
    · by_cases hb : ∃ m : ℝ, ∀ n, m ≤ a n
      · obtain ⟨m, hm⟩ := hb
        -- The bounded below decreasing sequence converges to its infimum.
        have hlim : Lim a (sInf (Set.range a)) :=
          t2_9_5b a hdec ⟨m, hm⟩
        refine ⟨Pt.fin (sInf (Set.range a)), ?_⟩
        simpa [SeqLim, Near, Lim] using hlim
      · -- A decreasing sequence not bounded below tends to negative infinity.
        have hbot : LimBot a := t2_9_8b a hdec hb
        refine ⟨Pt.bot, ?_⟩
        intro ε hε
        obtain ⟨N, hN⟩ := hbot (-(1 / ε))
        refine ⟨N, ?_⟩
        intro n hn
        change a n < -(1 / ε)
        exact hN n hn
  · constructor
    · rintro ⟨l, hl⟩
      exact t2_4_4 a l hl
    · intro hb
      rcases h with hinc | hdec
      · -- Boundedness supplies an upper bound for the increasing sequence.
        have hup : ∃ M : ℝ, ∀ n, a n ≤ M := by
          rcases hb with ⟨K, hK⟩
          refine ⟨K, ?_⟩
          intro n
          exact le_trans (le_abs_self (a n)) (hK n)
        -- The increasing sequence then converges to its supremum.
        have hlim : Lim a (sSup (Set.range a)) :=
          t2_9_5a a hinc hup
        exact ⟨sSup (Set.range a), hlim⟩
      · -- Boundedness supplies a lower bound for the decreasing sequence.
        have hlo : ∃ m : ℝ, ∀ n, m ≤ a n := by
          rcases hb with ⟨K, hK⟩
          refine ⟨-K, ?_⟩
          intro n
          exact le_trans (neg_le_neg (hK n)) (neg_abs_le (a n))
        -- The decreasing sequence then converges to its infimum.
        have hlim : Lim a (sInf (Set.range a)) :=
          t2_9_5b a hdec hlo
        exact ⟨sInf (Set.range a), hlim⟩
end P_t2_9_9
alias t2_9_9 := P_t2_9_9.t2_9_9

/- 2.10.1d: (1 + 1/n)^n is smaller than (1 + 1/n)^(n+1) -/
namespace P_t2_10_1d
theorem t2_10_1d (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  let a : ℝ := 1 + 1 / (n : ℝ)
  -- The cast of n is positive.
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  -- The added fraction is positive.
  have hfrac : (0 : ℝ) < 1 / (n : ℝ) := by
    exact div_pos one_pos hn0
  -- The base of the powers is greater than one.
  have ha : 1 < a := by
    dsimp [a]
    linarith
  change a ^ n < a ^ (n + 1)
  calc
    a ^ n < a ^ n * a := by
      nlinarith [mul_pos (pow_pos (by linarith : (0 : ℝ) < a) n)
        (sub_pos.mpr ha)]
    _ = a ^ (n + 1) := by rw [pow_succ]
end P_t2_10_1d
alias t2_10_1d := P_t2_10_1d.t2_10_1d

/- 2.11.4a: Generalised limits: uniqueness and subsequences -/
namespace P_t2_11_4a
theorem t2114_fin_fin (l m : ℝ) (hlm : l ≠ m) :
    ∃ ε > 0, ∀ x, x ∈ Near (Pt.fin l) ε → x ∈ Near (Pt.fin m) ε → False := by
  -- the distance |l - m| is positive, so half of it is a valid radius
  have hpos : 0 < |l - m| := abs_pos.mpr (sub_ne_zero.mpr hlm)
  refine ⟨|l - m| / 2, by linarith, ?_⟩
  intro x hx hy
  have hx' : |x - l| < |l - m| / 2 := hx
  have hy' : |x - m| < |l - m| / 2 := hy
  -- triangle inequality: |l - m| ≤ |l - x| + |x - m|
  have h1 := abs_sub_le l x m
  have hc : |l - x| = |x - l| := abs_sub_comm l x
  -- the two distances are each below half of |l - m|, so their sum is too
  linarith

theorem t2114_fin_top (l : ℝ) :
    ∃ ε > 0, ∀ x, x ∈ Near (Pt.fin l) ε → x ∈ Near Pt.top ε → False := by
  have hpos : (0:ℝ) < |l| + 2 := by positivity
  have hd : (|l| + 2 : ℝ) ≠ 0 := hpos.ne'
  -- reciprocal of the reciprocal
  have hrec : 1 / (1 / (|l| + 2)) = |l| + 2 := by
    first | exact one_div_one_div _ | field_simp
  -- the radius is below 1
  have hlt1 : 1 / (|l| + 2) < (1:ℝ) := by
    rw [div_lt_one hpos]
    linarith [abs_nonneg l]
  refine ⟨1 / (|l| + 2), one_div_pos.mpr hpos, ?_⟩
  intro x hx hy
  have hx' : |x - l| < 1 / (|l| + 2) := hx
  have hy' : 1 / (1 / (|l| + 2)) < x := hy
  rw [hrec] at hy'
  -- x < l + 1 ≤ |l| + 1, but x > |l| + 2: contradiction
  have h1 := (abs_lt.mp hx').2
  have h2 := le_abs_self l
  linarith

theorem t2114_fin_bot (l : ℝ) :
    ∃ ε > 0, ∀ x, x ∈ Near (Pt.fin l) ε → x ∈ Near Pt.bot ε → False := by
  have hpos : (0:ℝ) < |l| + 2 := by positivity
  have hd : (|l| + 2 : ℝ) ≠ 0 := hpos.ne'
  have hrec : 1 / (1 / (|l| + 2)) = |l| + 2 := by
    first | exact one_div_one_div _ | field_simp
  have hlt1 : 1 / (|l| + 2) < (1:ℝ) := by
    rw [div_lt_one hpos]
    linarith [abs_nonneg l]
  refine ⟨1 / (|l| + 2), one_div_pos.mpr hpos, ?_⟩
  intro x hx hy
  have hx' : |x - l| < 1 / (|l| + 2) := hx
  have hy' : x < -(1 / (1 / (|l| + 2))) := hy
  rw [hrec] at hy'
  -- x > l - 1 ≥ -|l| - 1, but x < -|l| - 2: contradiction
  have h1 := (abs_lt.mp hx').1
  have h2 := neg_abs_le l
  linarith

theorem t2114_top_bot :
    ∃ ε > 0, ∀ x, x ∈ Near Pt.top ε → x ∈ Near Pt.bot ε → False := by
  refine ⟨1, one_pos, ?_⟩
  intro x hx hy
  -- with ε = 1 we need 1 < x < -1: contradiction
  have hx' : 1 / (1:ℝ) < x := hx
  have hy' : x < -(1 / (1:ℝ)) := hy
  norm_num at hx' hy'
  linarith

theorem t2114_near_disjoint (L M : Pt) (h : L ≠ M) :
    ∃ ε > 0, ∀ x, x ∈ Near L ε → x ∈ Near M ε → False := by
  cases L with
  | fin l =>
    cases M with
    | fin m => exact t2114_fin_fin l m (fun e => h (congrArg Pt.fin e))
    | top => exact t2114_fin_top l
    | bot => exact t2114_fin_bot l
  | top =>
    cases M with
    | fin m =>
      obtain ⟨ε, hε, H⟩ := t2114_fin_top m
      exact ⟨ε, hε, fun x hx hy => H x hy hx⟩
    | top => exact (h rfl).elim
    | bot => exact t2114_top_bot
  | bot =>
    cases M with
    | fin m =>
      obtain ⟨ε, hε, H⟩ := t2114_fin_bot m
      exact ⟨ε, hε, fun x hx hy => H x hy hx⟩
    | top =>
      obtain ⟨ε, hε, H⟩ := t2114_top_bot
      exact ⟨ε, hε, fun x hx hy => H x hy hx⟩
    | bot => exact (h rfl).elim

theorem t2_11_4a (a : ℕ → ℝ) (L M : Pt) (hL : SeqLim a L) : (SeqLim a M → L = M) ∧ ∀ k : ℕ → ℕ, StrictMono k → SeqLim (fun n => a (k n)) L := by
  constructor
  · -- if the limits differ, the two neighbourhoods are disjoint, but the tail of the sequence lies in both
    intro hM
    by_contra hne
    obtain ⟨ε, hε, hdis⟩ := t2114_near_disjoint L M (fun heq => hne heq)
    obtain ⟨N1, hN1⟩ := hL ε hε
    obtain ⟨N2, hN2⟩ := hM ε hε
    exact hdis (a (N1 + N2)) (hN1 (N1 + N2) (by omega)) (hN2 (N1 + N2) (by omega))
  · -- a subsequence of a strictly increasing index map has index at least n, so its tail is in the neighbourhood
    intro k hk
    unfold SeqLim
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    have hkn : ∀ n, k n < k (n + 1) := fun n => hk (show n < n + 1 by omega)
    refine ⟨N, fun n hn => hN (k n) ?_⟩
    exact le_trans hn (t2_11_3 k hkn n)
end P_t2_11_4a
alias t2_11_4a := P_t2_11_4a.t2_11_4a

/- 2.11.4: A sequence without limit has two subsequences with different limits -/
namespace P_t2_11_4
theorem exists_strictMono_seq_of_unbounded_pred (P : ℕ → Prop)
    (h : ∀ N, ∃ n, N ≤ n ∧ P n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, P (k n) := by
  classical
  let k : ℕ → ℕ := fun n =>
    Nat.rec (Classical.choose (h 0))
      (fun _ prev => Classical.choose (h (prev + 1))) n
  -- Every selected index satisfies the predicate.
  have hkP : ∀ n, P (k n) := by
    intro n
    induction n with
    | zero =>
        have hp : P (Classical.choose (h 0)) :=
          (Classical.choose_spec (h 0)).2
        simpa [k] using hp
    | succ n ih =>
        have hp : P (Classical.choose (h (k n + 1))) :=
          (Classical.choose_spec (h (k n + 1))).2
        simpa [k] using hp
  -- Each selected index is larger than the previous one.
  have hkstep : ∀ n, k n < k (n + 1) := by
    intro n
    have hs := (Classical.choose_spec (h (k n + 1))).1
    have hle : k n + 1 ≤ k (n + 1) := by
      simpa [k] using hs
    omega
  refine ⟨k, strictMono_nat_of_lt_succ hkstep, hkP⟩

theorem t2_11_4 (a : ℕ → ℝ) : (¬ ∃ L : Pt, SeqLim a L) ↔ ∃ L M : Pt, L ≠ M ∧ ∃ k m : ℕ → ℕ, StrictMono k ∧ StrictMono m ∧ SeqLim (fun n => a (k n)) L ∧ SeqLim (fun n => a (m n)) M := by
  constructor
  · intro hNo
    -- A monotone subsequence of the original sequence has a limit.
    obtain ⟨k, hk, hdir⟩ := t2_11_5 a
    obtain ⟨L, hL⟩ := (t2_9_9 (fun n => a (k n)) hdir).1
    -- Failure to converge to this limit gives a neighborhood missed arbitrarily far out.
    have hnot : ¬ SeqLim a L := by
      intro hs
      exact hNo ⟨L, hs⟩
    change ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, a n ∈ Near L ε) at hnot
    push_neg at hnot
    rcases hnot with ⟨ε, hε, hbad⟩
    -- Choose increasingly indexed terms outside that neighborhood.
    obtain ⟨r, hr, hrbad⟩ :=
      exists_strictMono_seq_of_unbounded_pred
        (fun n => a n ∉ Near L ε) hbad
    -- A monotone subsequence of the missed terms has a limit as well.
    let b : ℕ → ℝ := fun n => a (r n)
    obtain ⟨q, hq, hqdir⟩ := t2_11_5 b
    let d : ℕ → ℝ := fun n => b (q n)
    obtain ⟨M, hM⟩ := (t2_9_9 d hqdir).1
    -- This limit cannot equal the limit whose neighborhood was avoided.
    have hML : M ≠ L := by
      intro hEq
      subst M
      obtain ⟨N, hN⟩ := hM ε hε
      have hmem : d N ∈ Near L ε := hN N le_rfl
      exact hrbad (q N) (by simpa [d, b] using hmem)
    -- The composed indices remain strictly increasing and preserve the limit.
    have hm : StrictMono (fun n => r (q n)) := hr.comp hq
    have hMseq : SeqLim (fun n => a (r (q n))) M := by
      simpa [d, b] using hM
    exact ⟨L, M, Ne.symm hML, k, (fun n => r (q n)), hk, hm, hL, hMseq⟩
  · rintro ⟨L, M, hLM, k, m, hk, hm, hkL, hmM⟩ hExists
    rcases hExists with ⟨P, hP⟩
    -- Convergence of the original sequence transfers to each subsequence.
    have hkP : SeqLim (fun n => a (k n)) P :=
      (t2_11_4a a P L hP).2 k hk
    have hmP : SeqLim (fun n => a (m n)) P :=
      (t2_11_4a a P M hP).2 m hm
    -- Uniqueness of limits forces both subsequence limits to equal P.
    have hLP : L = P :=
      (t2_11_4a (fun n => a (k n)) L P hkL).1 hkP
    have hMP : M = P :=
      (t2_11_4a (fun n => a (m n)) M P hmM).1 hmP
    exact hLM (hLP.trans hMP.symm)
end P_t2_11_4
alias t2_11_4 := P_t2_11_4.t2_11_4

/- 2.13.6a: The natural numbers can be mapped onto the rational numbers -/
namespace P_t2_13_6a
theorem t2_13_6a : ∃ f : ℕ → ℚ, Function.Surjective f := by
  obtain ⟨g, hg⟩ := t2_13_5
  refine ⟨fun n => (g (Nat.unpair n).1 : ℚ) / (((Nat.unpair n).2 + 1 : ℕ) : ℚ), ?_⟩
  intro q
  obtain ⟨i, hi⟩ := hg.surjective q.num
  refine ⟨Nat.pair i (q.den - 1), ?_⟩
  simp only [Nat.unpair_pair]
  rw [hi]
  have hden : 0 < q.den := q.den_pos
  have hsub : q.den - 1 + 1 = q.den := by omega
  rw [hsub]
  exact q.num_div_den
end P_t2_13_6a
alias t2_13_6a := P_t2_13_6a.t2_13_6a

/- 2.13.6: The rational numbers are countable -/
namespace P_t2_13_6
theorem t2_13_6 : ∃ f : ℕ → ℚ, Function.Bijective f := by
  classical
  -- Take the surjection g from the earlier theorem.
  obtain ⟨g, hg⟩ := t2_13_6a
  -- S is the set of indices where a value appears for the first time.
  let S : Set ℕ := {n | ∀ m < n, g m ≠ g n}

  -- Every rational value q has a least index n, and that index lies in S.
  have hleast : ∀ q : ℚ, ∃ n, n ∈ S ∧ g n = q := by
    intro q
    obtain ⟨j, hj⟩ := hg q
    have hex : ∃ n, g n = q := ⟨j, hj⟩
    have hS : Nat.find hex ∈ S := by
      show ∀ m < Nat.find hex, g m ≠ g (Nat.find hex)
      intro m hm hEq
      exact Nat.find_min hex hm (hEq.trans (Nat.find_spec hex))
    exact ⟨Nat.find hex, hS, Nat.find_spec hex⟩

  -- g is injective on S: two equal values in S must have the same index.
  have hginjS : ∀ n m : ℕ, n ∈ S → m ∈ S → g n = g m → n = m := by
    intro n m hn hm hEq
    have hn' : ∀ k < n, g k ≠ g n := hn
    have hm' : ∀ k < m, g k ≠ g m := hm
    rcases lt_trichotomy n m with h | h | h
    · exact absurd hEq (hm' n h)
    · exact h
    · exact absurd hEq.symm (hn' m h)

  -- The image of S under g is all of ℚ, so S must be infinite.
  have hSinf : S.Infinite := by
    intro hfin
    have himg : (g '' S).Finite := hfin.image g
    have hall : g '' S = Set.univ := by
      ext q
      constructor
      · intro _
        trivial
      · intro _
        obtain ⟨n, hn, hq⟩ := hleast q
        exact ⟨n, hn, hq⟩
    have hQ : (Set.univ : Set ℚ).Finite := by
      rw [← hall]
      exact himg
    exact Set.infinite_univ hQ

  -- An infinite subset of ℕ is order-isomorphic to ℕ.
  haveI : Infinite S := hSinf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat S

  refine ⟨fun k => g (e k), ?_, ?_⟩

  -- Injectivity: e is injective and g is injective on S.
  · intro k l hkl
    have h1 : (e k : ℕ) = (e l : ℕ) := hginjS (e k) (e l) (e k).2 (e l).2 hkl
    exact e.injective (Subtype.ext h1)

  -- Surjectivity: every q is reached through its least index in S.
  · intro q
    obtain ⟨n, hn, hq⟩ := hleast q
    obtain ⟨k, hk⟩ := e.surjective ⟨n, hn⟩
    refine ⟨k, ?_⟩
    show g (e k) = q
    rw [hk]
    exact hq
end P_t2_13_6
alias t2_13_6 := P_t2_13_6.t2_13_6

