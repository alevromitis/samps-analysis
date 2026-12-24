import AnalysisProofs.I.Definitions
import AnalysisProofs.I.Sequences

/-! # Limits and continuity -/

open Course
set_option linter.all false

/- 3.2.1: Continuous functions keep their sign locally -/
namespace P_t3_2_1
theorem t3_2_1 (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (h : ContAt X f x₀) : (0 < f x₀ → ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → 0 < f x) ∧ (f x₀ < 0 → ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → f x < 0) := by
  constructor
  · intro hpos
    -- Half the positive value at the point is a positive tolerance.
    have heps : 0 < f x₀ / 2 := by linarith
    obtain ⟨δ, hδ, hbound⟩ := h (f x₀ / 2) heps
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- Continuity bounds the change in value by less than half the point value.
    have hv : |f x - f x₀| < f x₀ / 2 := hbound x hx hdist
    -- The lower bound on the change implies the function remains positive.
    have hlow : -(f x₀ / 2) < f x - f x₀ := (abs_lt.mp hv).1
    linarith
  · intro hneg
    -- Half the magnitude of the negative value gives a positive tolerance.
    have heps : 0 < -(f x₀) / 2 := by linarith
    obtain ⟨δ, hδ, hbound⟩ := h (-(f x₀) / 2) heps
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- Continuity bounds the change in value by less than half its magnitude.
    have hv : |f x - f x₀| < -(f x₀) / 2 := hbound x hx hdist
    -- The upper bound on the change implies the function remains negative.
    have hupp : f x - f x₀ < -(f x₀) / 2 := (abs_lt.mp hv).2
    linarith
end P_t3_2_1
alias t3_2_1 := P_t3_2_1.t3_2_1

/- 3.2.2: Local bounds for continuous functions -/
namespace P_t3_2_2
theorem t3_2_2 (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (h : ContAt X f x₀) : (∀ M, f x₀ < M → ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → f x < M) ∧ (∀ m, m < f x₀ → ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → m < f x) := by
  constructor
  · intro M hM
    -- The distance from the value at the point to the upper bound is positive.
    have heps : 0 < M - f x₀ := by
      linarith
    -- Continuity keeps nearby function values within this distance.
    obtain ⟨δ, hδ, hbound⟩ := h (M - f x₀) heps
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- The upper side of the absolute-value bound gives the desired estimate.
    have hdiff : f x - f x₀ < M - f x₀ :=
      (abs_lt.mp (hbound x hx hdist)).2
    linarith
  · intro m hm
    -- The distance from the value at the point to the lower bound is positive.
    have heps : 0 < f x₀ - m := by
      linarith
    -- Continuity keeps nearby function values within this distance.
    obtain ⟨δ, hδ, hbound⟩ := h (f x₀ - m) heps
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- The lower side of the absolute-value bound gives the desired estimate.
    have hdiff : -(f x₀ - m) < f x - f x₀ :=
      (abs_lt.mp (hbound x hx hdist)).1
    linarith
end P_t3_2_2
alias t3_2_2 := P_t3_2_2.t3_2_2

/- 3.3.1: Continuity through sequences -/
namespace P_t3_3_1
theorem t3_3_1 (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ContAt X f x₀ ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ X) → Lim x x₀ → Lim (fun n => f (x n)) (f x₀) := by
  constructor
  · intro hcont x hxX hxlim
    intro ε hε
    -- Continuity supplies a distance δ that keeps the function values within ε.
    obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
    -- Convergence of the sequence puts every late term within distance δ of x₀.
    obtain ⟨N, hN⟩ := hxlim δ hδpos
    refine ⟨N, ?_⟩
    intro n hn
    exact hδ (x n) (hxX n) (hN n hn)
  · intro hseq
    by_contra hnot
    -- Failure of continuity gives one error size ε and bad points arbitrarily close to x₀.
    have hbad : ∃ ε > 0, ∀ δ > 0, ∃ y ∈ X,
        |y - x₀| < δ ∧ ε ≤ |f y - f x₀| := by
      unfold ContAt at hnot
      push_neg at hnot
      exact hnot
    obtain ⟨ε, hε, hδ⟩ := hbad
    classical
    -- For each index n, choose a bad point within distance 1/(n+1) of x₀.
    let x : ℕ → ℝ := fun n =>
      Classical.choose (hδ (1 / (n + 1 : ℝ)) (by positivity))
    -- Each chosen point lies in X, is within 1/(n+1) of x₀, and has error at least ε.
    have hxspec (n : ℕ) :
        x n ∈ X ∧ |x n - x₀| < 1 / (n + 1 : ℝ) ∧
          ε ≤ |f (x n) - f x₀| := by
      dsimp [x]
      exact Classical.choose_spec (hδ (1 / (n + 1 : ℝ)) (by positivity))
    -- The chosen points converge to x₀, since 1/(n+1) becomes arbitrarily small.
    have hxlim : Lim x x₀ := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, ?_⟩
      intro n hn
      -- For n ≥ N we have N + 1 ≤ n + 1, so 1/(n+1) ≤ 1/(N+1).
      have hden : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by
        have h2 : N + 1 ≤ n + 1 := by omega
        exact_mod_cast h2
      have hfrac : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith
      -- Chain the bounds: |x n - x₀| < 1/(n+1) ≤ 1/(N+1) < η.
      exact lt_of_lt_of_le (hxspec n).2.1 (le_trans hfrac (le_of_lt hN))
    -- The sequence hypothesis forces the function values f(x n) to converge to f x₀.
    have hflim : Lim (fun n => f (x n)) (f x₀) :=
      hseq x (fun n => (hxspec n).1) hxlim
    -- Apply convergence with tolerance ε and compare with the bad-point bound at index M.
    obtain ⟨M, hM⟩ := hflim ε hε
    have hsmall : |f (x M) - f x₀| < ε := hM M le_rfl
    have hlarge : ε ≤ |f (x M) - f x₀| := (hxspec M).2.2
    linarith
end P_t3_3_1
alias t3_3_1 := P_t3_3_1.t3_3_1

/- 3.3.2: A test for discontinuity -/
namespace P_t3_3_2
theorem t3_3_2 (X : Set ℝ) (f : ℝ → ℝ) (x₀ l m : ℝ) (x y : ℕ → ℝ) (hx : ∀ n, x n ∈ X) (hy : ∀ n, y n ∈ X) (hx₀ : Lim x x₀) (hy₀ : Lim y x₀) (hl : Lim (fun n => f (x n)) l) (hm : Lim (fun n => f (y n)) m) (hne : l ≠ m) : ¬ ContAt X f x₀ := by
  intro hcont
  -- Continuity gives the sequence-limit property for every sequence in X converging to x₀.
  have hseq :
      ∀ z : ℕ → ℝ, (∀ n, z n ∈ X) → Lim z x₀ →
        Lim (fun n => f (z n)) (f x₀) :=
    (t3_3_1 X f x₀).mp hcont
  -- The function values along x converge to f x₀.
  have hlimx : Lim (fun n => f (x n)) (f x₀) := hseq x hx hx₀
  -- The function values along y converge to f x₀.
  have hlimy : Lim (fun n => f (y n)) (f x₀) := hseq y hy hy₀
  -- Uniqueness of limits identifies l with f x₀.
  have hxl : l = f x₀ := t2_2_6 (fun n => f (x n)) l (f x₀) hl hlimx
  -- Uniqueness of limits identifies m with f x₀.
  have hym : m = f x₀ := t2_2_6 (fun n => f (y n)) m (f x₀) hm hlimy
  -- Therefore l and m are equal, contradicting their assumed inequality.
  have hlm : l = m := hxl.trans hym.symm
  exact hne hlm
end P_t3_3_2
alias t3_3_2 := P_t3_3_2.t3_3_2

/- 3.4.1a: Sum of continuous functions -/
namespace P_t3_4_1a
/-- Triangle inequality for real numbers, proved from the bounds on `a` and `b`. -/
lemma tri_aux (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  -- Each of `a` and `b` is bounded below by minus its absolute value and above by it.
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b]

theorem t3_4_1a (X : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ) (hf : ContAt X f x₀) (hg : ContAt X g x₀) : ContAt X (fun x => f x + g x) x₀ := by
  -- Let ε > 0 be arbitrary.
  intro ε hε
  -- Half of the tolerance is positive.
  have hε2 : 0 < ε / 2 := by
    linarith
  -- Continuity of f and g at x₀ with tolerance ε / 2 gives neighborhoods.
  obtain ⟨δf, hδf, hboundf⟩ := hf (ε / 2) hε2
  obtain ⟨δg, hδg, hboundg⟩ := hg (ε / 2) hε2
  -- The smaller of the two radii works for both functions.
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro x hx hxδ
  -- Show the goal in its unfolded form.
  show |(f x + g x) - (f x₀ + g x₀)| < ε
  -- The distance from x to x₀ is below each of the two radii.
  have hxf : |x - x₀| < δf :=
    lt_of_lt_of_le hxδ (min_le_left δf δg)
  have hxg : |x - x₀| < δg :=
    lt_of_lt_of_le hxδ (min_le_right δf δg)
  -- Each function changes by less than ε / 2.
  have hvalf : |f x - f x₀| < ε / 2 := hboundf x hx hxf
  have hvalg : |g x - g x₀| < ε / 2 := hboundg x hx hxg
  -- Regroup the change of the sum as the sum of the two changes.
  have hregroup : (f x + g x) - (f x₀ + g x₀) = (f x - f x₀) + (g x - g x₀) := by
    ring
  -- Apply the triangle inequality to the two changes.
  have htri : |(f x - f x₀) + (g x - g x₀)| ≤ |f x - f x₀| + |g x - g x₀| :=
    tri_aux _ _
  -- Combine: the change in the sum is below ε / 2 + ε / 2 = ε.
  rw [hregroup]
  linarith
end P_t3_4_1a
alias t3_4_1a := P_t3_4_1a.t3_4_1a

/- 3.4.1b: Product of continuous functions -/
namespace P_t3_4_1b
theorem t3_4_1b (X : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ) (hf : ContAt X f x₀) (hg : ContAt X g x₀) : ContAt X (fun x => f x * g x) x₀ := by
  -- It suffices to show that every sequence in X converging to x₀
  -- has its products of function values converging to the product at x₀.
  have hseq :
      ∀ x : ℕ → ℝ, (∀ n, x n ∈ X) → Lim x x₀ →
        Lim (fun n => f (x n) * g (x n)) (f x₀ * g x₀) := by
    intro x hx hxl
    -- The values of f along the sequence converge to f x₀.
    have hfl : Lim (fun n => f (x n)) (f x₀) :=
      (t3_3_1 X f x₀).mp hf x hx hxl
    -- The values of g along the sequence converge to g x₀.
    have hgl : Lim (fun n => g (x n)) (g x₀) :=
      (t3_3_1 X g x₀).mp hg x hx hxl
    -- The product of the two sequences converges to the product of their limits.
    exact t2_6_2 (fun n => f (x n)) (fun n => g (x n))
      (f x₀) (g x₀) hfl hgl
  -- Apply the sequential characterization of continuity to the product function.
  exact (t3_3_1 X (fun x => f x * g x) x₀).mpr hseq
end P_t3_4_1b
alias t3_4_1b := P_t3_4_1b.t3_4_1b

/- 3.4.1c: Quotient of continuous functions -/
namespace P_t3_4_1c
theorem t3_4_1c (X : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X) (hg0 : ∀ x ∈ X, g x ≠ 0) (hf : ContAt X f x₀) (hg : ContAt X g x₀) : ContAt X (fun x => f x / g x) x₀ := by
  -- It suffices to check the quotient along every sequence in the domain.
  apply (t3_3_1 X (fun x => f x / g x) x₀).2
  intro x hx hlim
  -- The numerator sequence converges to its value at the limit point.
  have hfa : Lim (fun n => f (x n)) (f x₀) :=
    (t3_3_1 X f x₀).1 hf x hx hlim
  -- The denominator sequence converges to its value at the limit point.
  have hgb : Lim (fun n => g (x n)) (g x₀) :=
    (t3_3_1 X g x₀).1 hg x hx hlim
  -- The denominators along the sequence are nonzero.
  have hgb0 : ∀ n, g (x n) ≠ 0 := by
    intro n
    exact hg0 (x n) (hx n)
  -- The denominator at the limit point is nonzero.
  have hgx₀ : g x₀ ≠ 0 := hg0 x₀ hx₀
  -- The quotient sequence converges by the quotient limit theorem.
  exact t2_6_5 (fun n => f (x n)) (fun n => g (x n)) (f x₀) (g x₀)
    hgx₀ hgb0 hfa hgb
end P_t3_4_1c
alias t3_4_1c := P_t3_4_1c.t3_4_1c

/- 3.4.2: Composition of continuous functions -/
namespace P_t3_4_2
theorem t3_4_2 (X Y : Set ℝ) (g f : ℝ → ℝ) (x₀ : ℝ) (hXY : ∀ x ∈ X, g x ∈ Y) (hg : ContAt X g x₀) (hf : ContAt Y f (g x₀)) : ContAt X (fun x => f (g x)) x₀ := by
  intro ε hε
  obtain ⟨δf, hδf, hsmallf⟩ := hf ε hε
  obtain ⟨δg, hδg, hsmallg⟩ := hg δf hδf
  refine ⟨δg, hδg, ?_⟩
  intro x hx hdist
  -- Closeness of the inner function gives the input needed for continuity of f.
  have hinner : |g x - g x₀| < δf := hsmallg x hx hdist
  -- Continuity of f then bounds the difference of the composed function.
  have houter : |f (g x) - f (g x₀)| < ε :=
    hsmallf (g x) (hXY x hx) hinner
  exact houter
end P_t3_4_2
alias t3_4_2 := P_t3_4_2.t3_4_2

/- 3.5.2: A sequence converging to the supremum -/
namespace P_t3_5_2
theorem t3_5_2 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) : ∃ a : ℕ → ℝ, (∀ n, a n ∈ A) ∧ Lim a (sSup A) := by
  classical
  -- For each n, pick an element of A within 1/(n+1) of the supremum.
  have happrox : ∀ n : ℕ, ∃ x ∈ A, sSup A - 1 / ((n : ℝ) + 1) < x := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_lt_of_lt_csSup hne (by linarith)
  -- Choose the sequence and its two defining properties.
  choose a hmem hlower using happrox
  -- Every term is at most the supremum.
  have hupper : ∀ n : ℕ, a n ≤ sSup A := fun n => le_csSup hb (hmem n)
  -- The reciprocal bound 1/(n+1) is eventually smaller than any positive tolerance.
  have hsmall : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro n hn
    -- From 1/ε < N we get 1 < N * ε.
    have hNc : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    -- Hence 1 < ε * (n+1) for n ≥ N.
    have hkey : 1 < ε * ((n : ℝ) + 1) := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.2 hnN)]
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
    linarith
  -- The sequence converges to the supremum.
  have hlim : Lim a (sSup A) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have hrecip := hN n hn
    have hl := hlower n
    have hu := hupper n
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨a, hmem, hlim⟩
end P_t3_5_2
alias t3_5_2 := P_t3_5_2.t3_5_2

/- 3.5.1: Bolzano's theorem -/
namespace P_t3_5_1
-- Helper: if f a < 0 < f b, the supremum of {x ∈ [a,b] | f x ≤ 0} is a zero of f in (a,b).
theorem t3_5_1_aux (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : ContOn (Set.Icc a b) f) (hfa : f a < 0) (hfb : 0 < f b) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  -- The set S of points of [a,b] where f is nonpositive.
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {x | x ∈ Set.Icc a b ∧ f x ≤ 0} := ⟨_, rfl⟩
  have memS : ∀ x, x ∈ S ↔ (a ≤ x ∧ x ≤ b ∧ f x ≤ 0) := by
    intro x
    rw [hS]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  -- The left endpoint a belongs to S, since f a < 0.
  have haS : a ∈ S := (memS a).2 ⟨le_rfl, le_of_lt hab, le_of_lt hfa⟩
  -- S is bounded above by b.
  have hbdd : BddAbove S := ⟨b, by
    intro x hx
    exact ((memS x).1 hx).2.1⟩
  -- Let ξ be the supremum of S.
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = sSup S := ⟨_, rfl⟩
  -- Every point of S lies below ξ.
  have h1 : ∀ s ∈ S, s ≤ ξ := by
    intro s hs
    rw [hξdef]
    exact le_csSup hbdd hs
  -- ξ lies below every upper bound of S.
  have h2 : ∀ c : ℝ, (∀ s ∈ S, s ≤ c) → ξ ≤ c := by
    intro c hc
    rw [hξdef]
    exact csSup_le ⟨a, haS⟩ hc
  -- Bounds a ≤ ξ ≤ b.
  have haξ : a ≤ ξ := h1 a haS
  have hξb : ξ ≤ b := h2 b (fun s hs => ((memS s).1 hs).2.1)
  -- Step 1: f ξ is not negative (otherwise points slightly to the right of ξ would lie in S).
  have hnotneg : ¬ f ξ < 0 := by
    intro hneg
    -- ξ < b, because f b > 0 and f ξ < 0.
    have hξb' : ξ < b := by
      rcases lt_or_eq_of_le hξb with h | h
      · exact h
      · exfalso
        rw [h] at hneg
        linarith
    have hc : ContAt (Set.Icc a b) f ξ := hf ξ ⟨haξ, hξb⟩
    obtain ⟨δ, hδ, hprop⟩ := hc (-f ξ) (by linarith)
    -- Pick a point y slightly to the right of ξ, still inside [a,b].
    have hy : ξ < min (ξ + δ / 2) b := lt_min (by linarith) hξb'
    have hyb : min (ξ + δ / 2) b ≤ b := min_le_right _ _
    have hyξ : min (ξ + δ / 2) b ≤ ξ + δ / 2 := min_le_left _ _
    have hyI : min (ξ + δ / 2) b ∈ Set.Icc a b := ⟨by linarith, hyb⟩
    -- Show that y belongs to S, using continuity at ξ.
    have hyS : min (ξ + δ / 2) b ∈ S := by
      have hdist : |min (ξ + δ / 2) b - ξ| < δ :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have hcl := abs_lt.mp (hprop _ hyI hdist)
      exact (memS _).2 ⟨by linarith, hyb, by linarith [hcl.2]⟩
    -- But y > ξ = sup S, a contradiction.
    have hyle := h1 _ hyS
    linarith
  -- Step 2: f ξ is not positive (otherwise points slightly to the left of ξ would all lie above 0 and bound ξ too low).
  have hnotpos : ¬ 0 < f ξ := by
    intro hpos
    -- a < ξ, because f a < 0 < f ξ.
    have haξ' : a < ξ := by
      rcases lt_or_eq_of_le haξ with h | h
      · exact h
      · exfalso
        rw [← h] at hpos
        linarith
    have hc : ContAt (Set.Icc a b) f ξ := hf ξ ⟨haξ, hξb⟩
    obtain ⟨δ, hδ, hprop⟩ := hc (f ξ) hpos
    -- Define x0 = max (ξ - δ/2) a, a point just to the left of ξ inside [a,b].
    obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = max (ξ - δ / 2) a := ⟨_, rfl⟩
    have hx0a : a ≤ x0 := by
      rw [hx0]
      exact le_max_right _ _
    have hx0δ : ξ - δ / 2 ≤ x0 := by
      rw [hx0]
      exact le_max_left _ _
    have hx0ξ : x0 < ξ := by
      rw [hx0]
      exact max_lt (by linarith) haξ'
    -- Every element of S is at most x0, since f > 0 on (ξ - δ, ξ].
    have hle : ∀ s ∈ S, s ≤ x0 := by
      intro s hs
      obtain ⟨hsa, hsb, hsf⟩ := (memS s).1 hs
      by_contra hnot
      have hgt : x0 < s := not_le.mp hnot
      have hsξ := h1 s hs
      have hdist : |s - ξ| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsI : s ∈ Set.Icc a b := ⟨hsa, hsb⟩
      have hcl := abs_lt.mp (hprop s hsI hdist)
      linarith [hcl.1]
    -- Hence ξ = sup S ≤ x0 < ξ, a contradiction.
    have hxle := h2 x0 hle
    linarith
  -- Step 3: combining the two bounds gives f ξ = 0.
  have hξ0 : f ξ = 0 := by
    rcases lt_trichotomy (f ξ) 0 with h | h | h
    · exact absurd h hnotneg
    · exact h
    · exact absurd h hnotpos
  -- Step 4: ξ is strictly inside (a,b), since f a < 0 and f b > 0 are nonzero.
  have haξ' : a < ξ := by
    rcases lt_or_eq_of_le haξ with h | h
    · exact h
    · exfalso
      rw [← h] at hξ0
      linarith
  have hξb' : ξ < b := by
    rcases lt_or_eq_of_le hξb with h | h
    · exact h
    · exfalso
      rw [h] at hξ0
      linarith
  exact ⟨ξ, ⟨haξ', hξb'⟩, hξ0⟩

theorem t3_5_1 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (h : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)) : ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- Case f a < 0 < f b: apply the helper directly.
    exact t3_5_1_aux a b hab f hf h1 h2
  · -- Case f b < 0 < f a: apply the helper to -f, which is continuous too.
    have hg : ContOn (Set.Icc a b) (fun x => -f x) := by
      unfold ContOn ContAt at *
      intro x₀ hx₀ ε hε
      obtain ⟨δ, hδ, hprop⟩ := hf x₀ hx₀ ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x hx hxd
      have hh := hprop x hx hxd
      show |-f x - -f x₀| < ε
      rw [show -f x - -f x₀ = -(f x - f x₀) by ring, abs_neg]
      exact hh
    obtain ⟨ξ, hξ, hξ0⟩ := t3_5_1_aux a b hab (fun x => -f x) hg
      (by show -f a < 0; linarith) (by show 0 < -f b; linarith)
    exact ⟨ξ, hξ, by
      have h0 : -f ξ = 0 := hξ0
      linarith⟩
end P_t3_5_1
alias t3_5_1 := P_t3_5_1.t3_5_1

/- 3.5.4: Intermediate value theorem -/
namespace P_t3_5_4
theorem t3_5_4 (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (η : ℝ) (h : (f a < η ∧ η < f b) ∨ (f b < η ∧ η < f a)) : ∃ ξ ∈ Set.Ioo a b, f ξ = η := by
  -- The shifted function is continuous on the closed interval.
  have hcont : ContOn (Set.Icc a b) (fun x => f x - η) := by
    intro x₀ hx₀ ε hε
    -- Every point of the closed interval lies in I.
    have hx₀I : x₀ ∈ I := hI a ha b hb x₀ hx₀.1 hx₀.2
    -- Continuity of f at this point supplies a radius.
    obtain ⟨δ, hδ, hbound⟩ := hf x₀ hx₀I ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxδ
    -- The interval point x also lies in I.
    have hxI : x ∈ I := hI a ha b hb x hx.1 hx.2
    -- The shift by η cancels in the difference.
    have hdiff : |f x - f x₀| < ε := hbound x hxI hxδ
    change |(f x - η) - (f x₀ - η)| < ε
    have heq : (f x - η) - (f x₀ - η) = f x - f x₀ := by ring
    rw [heq]
    exact hdiff
  -- Shifting by η makes the endpoint values have opposite signs.
  have hsign :
      ((f a - η < 0 ∧ 0 < f b - η) ∨
        (f b - η < 0 ∧ 0 < f a - η)) := by
    rcases h with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  -- Apply the zero-value theorem to the shifted function.
  obtain ⟨ξ, hξ, hzero⟩ :=
    t3_5_1 a b hab (fun x => f x - η) hcont hsign
  -- A zero of the shifted function is a point where f equals η.
  refine ⟨ξ, hξ, ?_⟩
  change f ξ - η = 0 at hzero
  linarith
end P_t3_5_4
alias t3_5_4 := P_t3_5_4.t3_5_4

/- 3.5.5: A continuous function without zeros keeps its sign -/
namespace P_t3_5_5
theorem t3_5_5 (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (h0 : ∀ x ∈ I, f x ≠ 0) : (∀ x ∈ I, 0 < f x) ∨ (∀ x ∈ I, f x < 0) := by
  -- If the interval is empty, both sign conditions hold vacuously.
  by_cases hIn : I.Nonempty
  · -- Choose a point in the interval as a reference for its sign.
    rcases hIn with ⟨a, ha⟩
    -- The value at the reference point is either positive or negative.
    by_cases hapos : 0 < f a
    · -- If the reference value is positive, every value must be positive.
      left
      intro x hx
      -- A nonpositive value would be strictly negative because there are no zeros.
      by_contra hnotpos
      have hfx0 : f x ≠ 0 := h0 x hx
      have hfxneg : f x < 0 :=
        lt_of_le_of_ne (le_of_not_gt hnotpos) hfx0
      -- The interval property and the intermediate value theorem rule out opposite signs.
      rcases lt_trichotomy a x with hax | heq | hxa
      · obtain ⟨ξ, hξ, hzero⟩ :=
          t3_5_4 I hI f hf a x ha hx hax 0
            (Or.inr ⟨hfxneg, hapos⟩)
        have hxiI : ξ ∈ I :=
          hI a ha x hx ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
        exact (h0 ξ hxiI) hzero
      · subst x
        linarith
      · obtain ⟨ξ, hξ, hzero⟩ :=
          t3_5_4 I hI f hf x a hx ha hxa 0
            (Or.inl ⟨hfxneg, hapos⟩)
        have hxiI : ξ ∈ I :=
          hI x hx a ha ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
        exact (h0 ξ hxiI) hzero
    · -- Otherwise, the nonzero reference value is negative.
      have haneg : f a < 0 :=
        lt_of_le_of_ne (le_of_not_gt hapos) (h0 a ha)
      -- If any value were nonnegative, it would be strictly positive.
      right
      intro x hx
      by_contra hnotneg
      have hfx0 : f x ≠ 0 := h0 x hx
      have hfxpos : 0 < f x :=
        lt_of_le_of_ne (le_of_not_gt hnotneg) (Ne.symm hfx0)
      -- The interval property and the intermediate value theorem rule out opposite signs.
      rcases lt_trichotomy a x with hax | heq | hxa
      · obtain ⟨ξ, hξ, hzero⟩ :=
          t3_5_4 I hI f hf a x ha hx hax 0
            (Or.inl ⟨haneg, hfxpos⟩)
        have hxiI : ξ ∈ I :=
          hI a ha x hx ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
        exact (h0 ξ hxiI) hzero
      · subst x
        linarith
      · obtain ⟨ξ, hξ, hzero⟩ :=
          t3_5_4 I hI f hf x a hx ha hxa 0
            (Or.inr ⟨haneg, hfxpos⟩)
        have hxiI : ξ ∈ I :=
          hI x hx a ha ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
        exact (h0 ξ hxiI) hzero
  · -- With no points in the interval, the positive sign condition is vacuous.
    left
    intro x hx
    exact (hIn ⟨x, hx⟩).elim
end P_t3_5_5
alias t3_5_5 := P_t3_5_5.t3_5_5

/- 3.5.6: Existence of n-th roots -/
namespace P_t3_5_6
lemma contAt_pow_real (X : Set ℝ) (n : ℕ) (x₀ : ℝ) :
    ContAt X (fun x : ℝ => x ^ n) x₀ := by
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ => x ^ n) x₀ := by
    fun_prop
  rcases (Metric.continuousAt_iff.mp hcont) ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  have h := hclose hdist
  simpa [Real.dist_eq] using h

lemma le_pow_succ_real (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    x ≤ x ^ (n + 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ]
      have h1 : 1 ≤ x ^ (n + 1) := by linarith
      nlinarith

lemma le_pow_real (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    x ≤ x ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact le_pow_succ_real x hx m

theorem t3_5_6 (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) : ∃ x : ℝ, 0 < x ∧ x ^ n = c := by
  -- The closed interval from zero to c plus one is an interval.
  have hI : IsInterval (Set.Icc (0 : ℝ) (c + 1)) := by
    intro x hx y hy z hxz hzy
    exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
  -- The power function is continuous on this interval.
  have hf : ContOn (Set.Icc (0 : ℝ) (c + 1)) (fun x : ℝ => x ^ n) := by
    intro x hx
    exact contAt_pow_real (Set.Icc (0 : ℝ) (c + 1)) n x
  -- The power at the right endpoint is at least c + 1, hence greater than c.
  have hright : c < (c + 1) ^ n := by
    have h := le_pow_real (c + 1) (by linarith) n (by omega)
    linarith
  -- At zero the power is 0 (since n ≠ 0), which is less than c.
  have hleft : (fun x : ℝ => x ^ n) 0 < c := by
    show (0 : ℝ) ^ n < c
    rw [zero_pow (by omega)]
    exact hc
  -- Both endpoints lie in the interval.
  have ha : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (c + 1) := by
    constructor <;> linarith
  have hb : c + 1 ∈ Set.Icc (0 : ℝ) (c + 1) := by
    constructor <;> linarith
  -- The intermediate value theorem gives a point with value c.
  obtain ⟨ξ, hξ, hξval⟩ :=
    t3_5_4 (Set.Icc (0 : ℝ) (c + 1)) hI (fun x : ℝ => x ^ n) hf
      0 (c + 1) ha hb (by linarith) c (Or.inl ⟨hleft, hright⟩)
  -- This point is positive and has the required power.
  exact ⟨ξ, hξ.1, hξval⟩
end P_t3_5_6
alias t3_5_6 := P_t3_5_6.t3_5_6

/- 3.5.7: Continuous functions on [a, b] are bounded -/
namespace P_t3_5_7
theorem t3_5_7 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : BddOn a b f := by
  -- Assume f is not bounded on [a, b]; derive a contradiction.
  by_contra hnot
  -- For each natural number n, some point of [a, b] has |f z| > n.
  have hx : ∀ n : ℕ, ∃ z ∈ Set.Icc a b, (n : ℝ) < |f z| := by
    intro n
    by_contra hc
    apply hnot
    unfold BddOn
    refine ⟨(n : ℝ), fun z hz => ?_⟩
    by_contra hlt
    exact hc ⟨z, hz, not_le.mp hlt⟩
  -- Choose one such point x n for each n.
  choose x hxmem hxlarge using hx
  -- The chosen points are bounded by |a| + |b|, since they lie in [a, b].
  have hxbdd : BddSeq x := by
    unfold BddSeq
    refine ⟨|a| + |b|, fun n => ?_⟩
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
      abs_nonneg a, abs_nonneg b, (hxmem n).1, (hxmem n).2]
  -- Bolzano-Weierstrass gives a convergent subsequence x (k n) → l.
  obtain ⟨k, hk, l, hlim⟩ := t2_11_6 x hxbdd
  -- The limit l lies in [a, b], because the subsequence stays in [a, b].
  have hlmem : l ∈ Set.Icc a b := by
    constructor
    · by_contra h
      have hla : l < a := not_le.mp h
      obtain ⟨N, hN⟩ := hlim (a - l) (by linarith)
      have h1 : |x (k N) - l| < a - l := hN N le_rfl
      have h2 : a ≤ x (k N) := (hxmem (k N)).1
      have h3 : x (k N) - l < a - l := (abs_lt.mp h1).2
      linarith
    · by_contra h
      have hlb : b < l := not_le.mp h
      obtain ⟨N, hN⟩ := hlim (l - b) (by linarith)
      have h1 : |x (k N) - l| < l - b := hN N le_rfl
      have h2 : x (k N) ≤ b := (hxmem (k N)).2
      have h3 : -(l - b) < x (k N) - l := (abs_lt.mp h1).1
      linarith
  -- Continuity of f at l turns x (k n) → l into f (x (k n)) → f l.
  have hseqcont : Lim (fun n => f (x (k n))) (f l) :=
    (t3_3_1 (Set.Icc a b) f l).mp (hf l hlmem)
      (fun n => x (k n)) (fun n => hxmem (k n)) hlim
  -- A strictly increasing sequence of naturals satisfies n ≤ k n.
  have hkge : ∀ n, n ≤ k n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hstep : k n < k (n + 1) := hk (by omega)
        omega
  -- Pick N so that f (x (k n)) is within 1 of f l for all n ≥ N.
  obtain ⟨N, hN⟩ := hseqcont 1 (by norm_num)
  -- Pick a large index n with n ≥ N and n > |f l| + 1 + N.
  obtain ⟨n, hn⟩ := exists_nat_gt (|f l| + 1 + (N : ℝ))
  have hNn : N ≤ n := by
    have hreal : (N : ℝ) ≤ (n : ℝ) := by
      linarith [abs_nonneg (f l)]
    exact_mod_cast hreal
  -- At this index, |f (x (k n))| is less than |f l| + 1.
  have hnear : |f (x (k n)) - f l| < 1 := hN n hNn
  have hab' := abs_lt.mp hnear
  have hbound : |f (x (k n))| < |f l| + 1 := by
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le (f l), le_abs_self (f l), hab'.1, hab'.2]
  -- But k n ≥ n, so |f (x (k n))| > k n ≥ n, which exceeds |f l| + 1.
  have hA : (n : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hkge n
  have hB : (k n : ℝ) < |f (x (k n))| := hxlarge (k n)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith [abs_nonneg (f l)]
end P_t3_5_7
alias t3_5_7 := P_t3_5_7.t3_5_7

/- 3.5.8: Continuous functions on [a, b] attain maximum and minimum -/
namespace P_t3_5_8
lemma aux_max_attain (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContOn (Set.Icc a b) f) :
    ∃ c ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, f z ≤ f c := by
  -- A continuous function on [a, b] is bounded there.
  obtain ⟨K, hK⟩ := t3_5_7 a b hab f hf
  -- The set of values of f on [a, b].
  let S : Set ℝ := {v | ∃ z, z ∈ Set.Icc a b ∧ f z = v}
  -- The set of values is nonempty, since f a is a value.
  have hne : S.Nonempty := ⟨f a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  -- The bound K caps every value, so S is bounded above.
  have hbound : BddAbove S := by
    refine ⟨K, ?_⟩
    intro v hv
    have hv' : ∃ z, z ∈ Set.Icc a b ∧ f z = v := hv
    obtain ⟨z, hz, hzeq⟩ := hv'
    rw [← hzeq]
    exact le_trans (le_abs_self (f z)) (hK z hz)
  -- Pick a sequence of values converging to the supremum of S.
  obtain ⟨y, hy, hylim⟩ := t3_5_2 S hne hbound
  -- Each term y n comes from some point of [a, b].
  have hyx : ∀ n, ∃ z, z ∈ Set.Icc a b ∧ f z = y n := fun n => hy n
  -- Choose such points x n for every n.
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ n, x n ∈ Set.Icc a b ∧ f (x n) = y n :=
    ⟨fun n => Classical.choose (hyx n), fun n => Classical.choose_spec (hyx n)⟩
  -- The chosen points form a bounded sequence.
  have hxbdd : BddSeq x := by
    refine ⟨max |a| |b|, ?_⟩
    intro n
    obtain ⟨hxI, _⟩ := hx n
    have hxI' : a ≤ x n ∧ x n ≤ b := hxI
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|, hxI'.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, hxI'.2]
  -- A subsequence of the chosen points converges to some c.
  obtain ⟨k, hk, c, hc⟩ := t2_11_6 x hxbdd
  -- The limit c lies in [a, b], since all terms do.
  have hcint : c ∈ Set.Icc a b := by
    constructor
    · by_contra hnot
      have hca : c < a := lt_of_not_ge hnot
      have heps : 0 < (a - c) / 2 := by linarith
      obtain ⟨N, hN⟩ := hc ((a - c) / 2) heps
      have hdist : |x (k N) - c| < (a - c) / 2 := hN N le_rfl
      have hrange : a ≤ x (k N) := ((hx (k N)).1 : x (k N) ∈ Set.Icc a b).1
      have hu := (abs_lt.mp hdist).2
      linarith
    · by_contra hnot
      have hcb : b < c := lt_of_not_ge hnot
      have heps : 0 < (c - b) / 2 := by linarith
      obtain ⟨N, hN⟩ := hc ((c - b) / 2) heps
      have hdist : |x (k N) - c| < (c - b) / 2 := hN N le_rfl
      have hrange : x (k N) ≤ b := ((hx (k N)).1 : x (k N) ∈ Set.Icc a b).2
      have hl := (abs_lt.mp hdist).1
      linarith
  -- Continuity of f at c gives that f of the subsequence converges to f c.
  have hcontseq := (t3_3_1 (Set.Icc a b) f c).mp (hf c hcint)
  have hfclim : Lim (fun n => f (x (k n))) (f c) :=
    hcontseq (fun n => x (k n)) (fun n => (hx (k n)).1) hc
  -- The values f (x (k n)) are the terms y (k n), which converge to sSup S.
  have hsubylim : Lim (fun n => y (k n)) (sSup S) :=
    t2_11_2 y (sSup S) k hk hylim
  have hfylim : Lim (fun n => f (x (k n))) (sSup S) := by
    have heq : (fun n => f (x (k n))) = (fun n => y (k n)) :=
      funext fun n => (hx (k n)).2
    rw [heq]
    exact hsubylim
  -- Uniqueness of limits gives sSup S = f c.
  have hsup : sSup S = f c := t2_2_6 _ _ _ hfylim hfclim
  -- Every value f z is at most sSup S, hence at most f c.
  refine ⟨c, hcint, ?_⟩
  intro z hz
  have hmem : f z ∈ S := ⟨z, hz, rfl⟩
  have hle : f z ≤ sSup S := le_csSup hbound hmem
  rw [hsup] at hle
  exact hle

theorem t3_5_8 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : ∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x₁ ≤ f x ∧ f x ≤ f x₂ := by
  -- Negating a continuous function preserves continuity.
  have hneg : ContOn (Set.Icc a b) (fun x => -f x) := by
    intro x hx ε hε
    obtain ⟨δ, hδ, hcont⟩ := hf x hx ε hε
    refine ⟨δ, hδ, ?_⟩
    intro z hz hdist
    have h2 := hcont z hz hdist
    show |-f z - -f x| < ε
    rw [show -f z - -f x = -(f z - f x) by ring, abs_neg]
    exact h2
  -- A maximum of the negated function gives a minimum of the original.
  obtain ⟨x₁, hx₁, hmin⟩ := aux_max_attain a b hab (fun x => -f x) hneg
  -- The original function also attains its maximum on the interval.
  obtain ⟨x₂, hx₂, hmax⟩ := aux_max_attain a b hab f hf
  refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
  intro x hx
  constructor
  · -- f x₁ is the minimum, since -f x₁ is the maximum of -f.
    have h : -f x ≤ -f x₁ := hmin x hx
    linarith
  · -- f x₂ is the maximum of f.
    exact hmax x hx
end P_t3_5_8
alias t3_5_8 := P_t3_5_8.t3_5_8

/- 3.5.9: The image of [a, b] is a closed interval -/
namespace P_t3_5_9
theorem t3_5_9 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : ∃ m M : ℝ, m ≤ M ∧ f '' Set.Icc a b = Set.Icc m M := by
  -- Step 1: a continuous function on [a, b] attains a minimum at x1 and a maximum at x2.
  rcases t3_5_8 a b hab f hf with ⟨x1, hx1, x2, hx2, hbounds⟩
  -- The first extremal value is no greater than the second.
  have hminmax : f x1 ≤ f x2 := (hbounds x2 hx2).1
  -- The closed interval is an interval in the sense required by the intermediate value theorem.
  have hI : IsInterval (Set.Icc a b) := by
    intro x hx y hy z hxz hzy
    exact Set.mem_Icc.mpr ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩
  -- Step 2: the image is contained in [f x1, f x2], and it contains that whole interval.
  refine ⟨f x1, f x2, hminmax, ?_⟩
  ext y
  constructor
  · -- Every function value lies between the extremal values.
    intro hy
    rcases hy with ⟨x, hx, rfl⟩
    exact Set.mem_Icc.mpr ⟨(hbounds x hx).1, (hbounds x hx).2⟩
  · -- Every value between the extremes is attained on [a, b].
    intro hy
    have hy' : f x1 ≤ y ∧ y ≤ f x2 := Set.mem_Icc.mp hy
    by_cases hleft : y = f x1
    · -- The value f x1 is attained at x1.
      subst y
      exact ⟨x1, hx1, rfl⟩
    by_cases hright : y = f x2
    · -- The value f x2 is attained at x2.
      subst y
      exact ⟨x2, hx2, rfl⟩
    -- Away from the endpoints, the value lies strictly between the extrema.
    have hly : f x1 < y :=
      lt_of_le_of_ne hy'.1 (by
        intro heq
        exact hleft heq.symm)
    have hry : y < f x2 := lt_of_le_of_ne hy'.2 hright
    -- The two extremal points are ordered in one direction or the other.
    rcases lt_trichotomy x1 x2 with hlt | heq | hgt
    · -- If x1 < x2, the intermediate value theorem gives ξ in (x1, x2).
      rcases t3_5_4 (Set.Icc a b) hI f hf x1 x2 hx1 hx2 hlt y
        (Or.inl ⟨hly, hry⟩) with ⟨ξ, hξ, hξeq⟩
      -- The point ξ lies in (x1, x2), hence in [a, b].
      exact ⟨ξ, Set.mem_Icc.mpr ⟨le_trans hx1.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hx2.2⟩, hξeq⟩
    · -- If x1 = x2, then f x1 = f x2, which forces y to equal both bounds, a contradiction.
      rw [heq] at hly
      linarith
    · -- If x2 < x1, the intermediate value theorem gives ξ in (x2, x1).
      rcases t3_5_4 (Set.Icc a b) hI f hf x2 x1 hx2 hx1 hgt y
        (Or.inr ⟨hly, hry⟩) with ⟨ξ, hξ, hξeq⟩
      -- The point ξ lies in (x2, x1), hence in [a, b].
      exact ⟨ξ, Set.mem_Icc.mpr ⟨le_trans hx2.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hx1.2⟩, hξeq⟩
end P_t3_5_9
alias t3_5_9 := P_t3_5_9.t3_5_9

/- 3.6.0a: A middle point has a middle value -/
namespace P_t3_6_0a
lemma t3_6_0a_no_min (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ)
    (hf : ContOn I f) (hinj : Set.InjOn f I) (x y z : ℝ)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z)
    (h1 : f y < f x) (h2 : f y < f z) : False := by
  -- Pick a value η strictly above f y but strictly below both f x and f z.
  obtain ⟨η, hη1, hη2, hη3⟩ : ∃ η, f y < η ∧ η < f x ∧ η < f z := by
    refine ⟨(f y + min (f x) (f z)) / 2, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (f x) (f z), min_le_right (f x) (f z), lt_min h1 h2]
  -- By the intermediate value theorem on [x, y], some ξ in (x, y) has f ξ = η.
  obtain ⟨ξ, hξ, hξval⟩ := t3_5_4 I hI f hf x y hx hy hxy η (Or.inr ⟨hη1, hη2⟩)
  -- By the intermediate value theorem on [y, z], some ζ in (y, z) has f ζ = η.
  obtain ⟨ζ, hζ, hζval⟩ := t3_5_4 I hI f hf y z hy hz hyz η (Or.inl ⟨hη1, hη3⟩)
  rcases hξ with ⟨hξx, hξy⟩
  rcases hζ with ⟨hζy, hζz⟩
  -- Both points lie in I, since I is an interval.
  have hξI : ξ ∈ I := hI x hx y hy ξ (le_of_lt hξx) (le_of_lt hξy)
  have hζI : ζ ∈ I := hI y hy z hz ζ (le_of_lt hζy) (le_of_lt hζz)
  -- Their values agree, so injectivity forces ξ = ζ.
  have hval : f ξ = f ζ := hξval.trans hζval.symm
  -- But ξ < y < ζ, which is a contradiction.
  have hξζ : ξ < ζ := lt_trans hξy hζy
  exact absurd (hinj hξI hζI hval) (ne_of_lt hξζ)

lemma t3_6_0a_no_max (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ)
    (hf : ContOn I f) (hinj : Set.InjOn f I) (x y z : ℝ)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z)
    (h1 : f x < f y) (h2 : f z < f y) : False := by
  -- Pick a value η strictly below f y but strictly above both f x and f z.
  obtain ⟨η, hη1, hη2, hη3⟩ : ∃ η, f x < η ∧ f z < η ∧ η < f y := by
    refine ⟨(max (f x) (f z) + f y) / 2, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left (f x) (f z), le_max_right (f x) (f z), max_lt h1 h2]
  -- By the intermediate value theorem on [x, y], some ξ in (x, y) has f ξ = η.
  obtain ⟨ξ, hξ, hξval⟩ := t3_5_4 I hI f hf x y hx hy hxy η (Or.inl ⟨hη1, hη3⟩)
  -- By the intermediate value theorem on [y, z], some ζ in (y, z) has f ζ = η.
  obtain ⟨ζ, hζ, hζval⟩ := t3_5_4 I hI f hf y z hy hz hyz η (Or.inr ⟨hη2, hη3⟩)
  rcases hξ with ⟨hξx, hξy⟩
  rcases hζ with ⟨hζy, hζz⟩
  -- Both points lie in I, since I is an interval.
  have hξI : ξ ∈ I := hI x hx y hy ξ (le_of_lt hξx) (le_of_lt hξy)
  have hζI : ζ ∈ I := hI y hy z hz ζ (le_of_lt hζy) (le_of_lt hζz)
  -- Their values agree, so injectivity forces ξ = ζ.
  have hval : f ξ = f ζ := hξval.trans hζval.symm
  -- But ξ < y < ζ, which is a contradiction.
  have hξζ : ξ < ζ := lt_trans hξy hζy
  exact absurd (hinj hξI hζI hval) (ne_of_lt hξζ)

theorem t3_6_0a (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (hinj : Set.InjOn f I) (x y z : ℝ) (hx : x ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z) : (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) := by
  -- The middle point y lies in I, because I is an interval containing x and z.
  have hy : y ∈ I := hI x hx z hz y (le_of_lt hxy) (le_of_lt hyz)
  -- Injectivity gives f y ≠ f x, since y ≠ x.
  have hyx : f y ≠ f x := fun h => (ne_of_lt hxy).symm (hinj hy hx h)
  -- Injectivity gives f y ≠ f z, since y ≠ z.
  have hyz' : f y ≠ f z := fun h => (ne_of_lt hyz) (hinj hy hz h)
  -- Split on whether f y lies above or below each endpoint value.
  rcases lt_or_gt_of_ne hyx with hA | hA <;> rcases lt_or_gt_of_ne hyz' with hB | hB
  · -- f y is below both endpoints: impossible.
    exact (t3_6_0a_no_min I hI f hf hinj x y z hx hy hz hxy hyz hA hB).elim
  · -- f z < f y < f x: the second alternative holds.
    exact Or.inr ⟨hB, hA⟩
  · -- f x < f y < f z: the first alternative holds.
    exact Or.inl ⟨hA, hB⟩
  · -- f y is above both endpoints: impossible.
    exact (t3_6_0a_no_max I hI f hf hinj x y z hx hy hz hxy hyz hA hB).elim
end P_t3_6_0a
alias t3_6_0a := P_t3_6_0a.t3_6_0a

/- 3.6.0b: The direction is the same on every pair -/
namespace P_t3_6_0b
theorem t3_6_0b (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (hinj : Set.InjOn f I) (m x y M : ℝ) (hm : m ∈ I) (hM : M ∈ I) (hmx : m ≤ x) (hxy : x < y) (hyM : y ≤ M) : f x < f y ↔ f m < f M := by
  -- The interval contains the two intermediate points.
  have hx : x ∈ I := by
    apply hI m hm M hM x hmx
    exact le_trans (le_of_lt hxy) hyM
  have hy : y ∈ I := by
    apply hI m hm M hM y (le_trans hmx (le_of_lt hxy))
    exact hyM
  -- Compare the first pair of function values.
  have h1 : f x < f y ↔ f m < f y := by
    by_cases hmx' : m < x
    · have ht := t3_6_0a I hI f hf hinj m x y hm hy hmx' hxy
      rcases ht with hleft | hright
      · constructor
        · intro _
          exact lt_trans hleft.1 hleft.2
        · intro _
          exact hleft.2
      · constructor <;> intro h <;> linarith
    · have heq : m = x := le_antisymm hmx (le_of_not_gt hmx')
      subst m
      rfl
  -- Compare the second pair of function values.
  have h2 : f m < f y ↔ f m < f M := by
    by_cases hyM' : y < M
    · have hmy : m < y := lt_of_le_of_lt hmx hxy
      have ht := t3_6_0a I hI f hf hinj m y M hm hM hmy hyM'
      rcases ht with hleft | hright
      · constructor
        · intro _
          exact lt_trans hleft.1 hleft.2
        · intro _
          exact hleft.1
      · constructor <;> intro h <;> linarith
    · have heq : y = M := le_antisymm hyM (le_of_not_gt hyM')
      subst M
      rfl
  exact Iff.trans h1 h2
end P_t3_6_0b
alias t3_6_0b := P_t3_6_0b.t3_6_0b

/- 3.6.1: Continuous injective functions are strictly monotone -/
namespace P_t3_6_1
theorem t3_6_1 (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hf : ContOn I f) (hinj : Set.InjOn f I) : StrictMonoOn f I ∨ StrictAntiOn f I := by
  classical
  -- Pairs with increasing inputs have the same comparison of their function values.
  have hcompare : ∀ x y p q : ℝ, x ∈ I → y ∈ I → p ∈ I → q ∈ I →
      x < y → p < q → (f x < f y ↔ f p < f q) := by
    intro x y p q hx hy hp hq hxy hpq
    let m := min x p
    let M := max y q
    -- The minimum of two points in the interval also belongs to it.
    have hm : m ∈ I := by
      dsimp [m]
      by_cases hxp : x ≤ p
      · rw [min_eq_left hxp]
        exact hx
      · have hpx : p ≤ x := by
          rcases le_total p x with h | h
          · exact h
          · exact False.elim (hxp h)
        rw [min_eq_right hpx]
        exact hp
    -- The maximum of two points in the interval also belongs to it.
    have hM : M ∈ I := by
      dsimp [M]
      by_cases hyq : y ≤ q
      · rw [max_eq_right hyq]
        exact hq
      · have hqy : q ≤ y := by
          rcases le_total q y with h | h
          · exact h
          · exact False.elim (hyq h)
        rw [max_eq_left hqy]
        exact hy
    -- Comparing each pair with the minimum and maximum proves the claim.
    have hxy' := t3_6_0b I hI f hf hinj m x y M hm hM
      (min_le_left x p) hxy (le_max_left y q)
    have hpq' := t3_6_0b I hI f hf hinj m p q M hm hM
      (min_le_right x p) hpq (le_max_right y q)
    exact hxy'.trans hpq'.symm
  -- Decide whether an increasing pair exists.
  by_cases hex : ∃ x y : ℝ, x ∈ I ∧ y ∈ I ∧ x < y ∧ f x < f y
  · -- If one exists, every increasing pair has increasing function values.
    left
    rcases hex with ⟨x, y, hx, hy, hxy, hfxy⟩
    intro a ha b hb hab
    exact (hcompare a b x y ha hb hx hy hab hxy).mpr hfxy
  · -- Otherwise, injectivity forces every increasing pair to have decreasing values.
    right
    intro a ha b hb hab
    have hnot : ¬ f a < f b := by
      intro h
      exact hex ⟨a, b, ha, hb, hab, h⟩
    -- Injectivity makes the values at distinct inputs unequal.
    have hneq : f a ≠ f b := by
      intro heq
      exact (ne_of_lt hab) (hinj ha hb heq)
    -- The weak inequality f b ≤ f a together with f a ≠ f b gives the strict one.
    exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hneq)
end P_t3_6_1
alias t3_6_1 := P_t3_6_1.t3_6_1

/- 3.7.1: Monotone functions whose values fill an interval are continuous -/
namespace P_t3_7_1
lemma monotoneOn_contOn_of_isInterval_image (X : Set ℝ) (f : ℝ → ℝ)
    (hm : MonotoneOn f X) (hI : IsInterval (f '' X)) : ContOn X f := by
  intro x₀ hx₀ ε hε
  -- Find a radius that bounds values from above.
  have hupper :
      ∃ δU > 0, ∀ x ∈ X, |x - x₀| < δU → f x ≤ f x₀ + ε / 2 := by
    by_cases hU : f x₀ + ε / 2 ∈ f '' X
    · rcases hU with ⟨y, hy, hyval⟩
      refine ⟨y - x₀, ?_, ?_⟩
      · have hygt : x₀ < y := by
          by_contra h
          have hle : y ≤ x₀ := le_of_not_gt h
          have hmono := hm hy hx₀ hle
          linarith
        linarith
      · intro x hx hdist
        have hxlt : x < y := by
          have hright := (abs_lt.mp hdist).2
          linarith
        have hmono := hm hx hy (le_of_lt hxlt)
        linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx _
      by_contra hbad
      have hgt : f x₀ + ε / 2 < f x := lt_of_not_ge hbad
      have hmem₀ : f x₀ ∈ f '' X := ⟨x₀, hx₀, rfl⟩
      have hmemx : f x ∈ f '' X := ⟨x, hx, rfl⟩
      have hfill := hI (f x₀) hmem₀ (f x) hmemx (f x₀ + ε / 2) (by linarith) (by linarith)
      exact hU hfill
  -- Find a radius that bounds values from below.
  have hlower :
      ∃ δL > 0, ∀ x ∈ X, |x - x₀| < δL → f x₀ - ε / 2 ≤ f x := by
    by_cases hL : f x₀ - ε / 2 ∈ f '' X
    · rcases hL with ⟨y, hy, hyval⟩
      refine ⟨x₀ - y, ?_, ?_⟩
      · have hylt : y < x₀ := by
          by_contra h
          have hle : x₀ ≤ y := le_of_not_gt h
          have hmono := hm hx₀ hy hle
          linarith
        linarith
      · intro x hx hdist
        have hleft := (abs_lt.mp hdist).1
        have hylt : y < x := by
          linarith
        have hmono := hm hy hx (le_of_lt hylt)
        linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx _
      by_contra hbad
      have hlt : f x < f x₀ - ε / 2 := lt_of_not_ge hbad
      have hmemx : f x ∈ f '' X := ⟨x, hx, rfl⟩
      have hmem₀ : f x₀ ∈ f '' X := ⟨x₀, hx₀, rfl⟩
      have hfill := hI (f x) hmemx (f x₀) hmem₀ (f x₀ - ε / 2) (by linarith) (by linarith)
      exact hL hfill
  -- Use the smaller radius to obtain both bounds.
  rcases hupper with ⟨δU, hδU, hup⟩
  rcases hlower with ⟨δL, hδL, hlo⟩
  refine ⟨min δU δL, lt_min hδU hδL, ?_⟩
  intro x hx hdist
  have hdistU : |x - x₀| < δU := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistL : |x - x₀| < δL := lt_of_lt_of_le hdist (min_le_right _ _)
  have hfu := hup x hx hdistU
  have hfl := hlo x hx hdistL
  rw [abs_lt]
  constructor <;> linarith

lemma antitoneOn_contOn_of_isInterval_image (X : Set ℝ) (f : ℝ → ℝ)
    (hm : AntitoneOn f X) (hI : IsInterval (f '' X)) : ContOn X f := by
  let g : ℝ → ℝ := fun x => -f x
  -- Negating the values gives a monotone function.
  have hg : MonotoneOn g X := by
    intro a ha b hb hab
    dsimp [g]
    have hmono := hm ha hb hab
    linarith
  -- The image after negation is still an interval.
  have hIg : IsInterval (g '' X) := by
    intro a ha b hb z haz hzb
    rcases ha with ⟨x, hx, hax⟩
    rcases hb with ⟨y, hy, hby⟩
    dsimp [g] at hax hby
    subst a
    subst b
    have horder : f y ≤ f x := by
      linarith
    have hfill :=
      hI (f y) ⟨y, hy, rfl⟩ (f x) ⟨x, hx, rfl⟩ (-z) (by linarith) (by linarith)
    rcases hfill with ⟨w, hw, hfw⟩
    refine ⟨w, hw, ?_⟩
    dsimp [g]
    rw [hfw]
    ring
  -- Transfer the bound for the negated function to the original one.
  have hgcont := monotoneOn_contOn_of_isInterval_image X g hg hIg
  intro x₀ hx₀ ε hε
  rcases hgcont x₀ hx₀ ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  have hbound := hclose x hx hdist
  have heq : |g x - g x₀| = |f x - f x₀| := by
    dsimp [g]
    rw [show -f x - -f x₀ = -(f x - f x₀) by ring, abs_neg]
  rw [← heq]
  exact hbound

theorem t3_7_1 (X : Set ℝ) (f : ℝ → ℝ) (hm : MonotoneOn f X ∨ AntitoneOn f X) (hI : IsInterval (f '' X)) : ContOn X f := by
  cases hm with
  | inl hmono => exact monotoneOn_contOn_of_isInterval_image X f hmono hI
  | inr hanti => exact antitoneOn_contOn_of_isInterval_image X f hanti hI
end P_t3_7_1
alias t3_7_1 := P_t3_7_1.t3_7_1

/- 3.7.3: Continuity of monotone functions on an interval -/
namespace P_t3_7_3
theorem t3_7_3 (I : Set ℝ) (hI : IsInterval I) (f : ℝ → ℝ) (hm : MonotoneOn f I ∨ AntitoneOn f I) : ContOn I f ↔ IsInterval (f '' I) := by
  constructor
  · intro hf
    intro x hx y hy z hxz hzy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    by_cases hza : z = f a
    · subst z
      exact ⟨a, ha, rfl⟩
    · by_cases hzb : z = f b
      · subst z
        exact ⟨b, hb, rfl⟩
      · -- The value at the first endpoint is strictly below z.
        have hneqza : f a ≠ z := by
          intro heq
          exact hza heq.symm
        have haz : f a < z := lt_of_le_of_ne hxz hneqza
        -- The value at the second endpoint is strictly above z.
        have hzb' : z < f b := lt_of_le_of_ne hzy hzb
        rcases hm with hmono | hanti
        · -- Monotonicity places a before b.
          have hab : a < b := by
            by_contra hnot
            have hba : b ≤ a := le_of_not_gt hnot
            have hle : f b ≤ f a := hmono hb ha hba
            linarith
          -- The intermediate value theorem supplies a preimage of z.
          obtain ⟨ξ, hξ, hval⟩ :=
            t3_5_4 I hI f hf a b ha hb hab z (Or.inl ⟨haz, hzb'⟩)
          -- The intermediate point belongs to I.
          have hξI : ξ ∈ I :=
            hI a ha b hb ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
          exact ⟨ξ, hξI, hval⟩
        · -- Antitonicity places b before a.
          have hba : b < a := by
            by_contra hnot
            have hab : a ≤ b := le_of_not_gt hnot
            have hle : f b ≤ f a := hanti ha hb hab
            linarith
          -- The intermediate value theorem supplies a preimage of z.
          obtain ⟨ξ, hξ, hval⟩ :=
            t3_5_4 I hI f hf b a hb ha hba z (Or.inr ⟨haz, hzb'⟩)
          -- The intermediate point belongs to I.
          have hξI : ξ ∈ I :=
            hI b hb a ha ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
          exact ⟨ξ, hξI, hval⟩
  · intro hrange
    exact t3_7_1 I f hm hrange
end P_t3_7_3
alias t3_7_3 := P_t3_7_3.t3_7_3

/- 3.7.4: The inverse of a continuous injective function -/
namespace P_t3_7_4
theorem t3_7_4 (I : Set ℝ) (hI : IsInterval I) (f g : ℝ → ℝ) (hf : ContOn I f) (hg : ∀ x ∈ I, g (f x) = x) : ContOn (f '' I) g ∧ ((StrictMonoOn f I ∧ StrictMonoOn g (f '' I)) ∨ (StrictAntiOn f I ∧ StrictAntiOn g (f '' I))) := by
  -- f is injective on I, since g undoes f on I
  have hinj : Set.InjOn f I := by
    intro x hx y hy hxy
    calc
      x = g (f x) := (hg x hx).symm
      _ = g (f y) := congrArg g hxy
      _ = y := hg y hy
  -- a continuous injective function on an interval is strictly monotone (earlier theorem)
  have hbeh := t3_6_1 I hI f hf hinj
  -- the image of the image of I under g is I itself
  have himg : g '' (f '' I) = I := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      rw [hg x hx]
      exact hx
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hg x hx⟩
  -- so the image of f '' I under g is an interval
  have hIg : IsInterval (g '' (f '' I)) := by
    rw [himg]
    exact hI
  rcases hbeh with hm | hm
  · -- f is strictly increasing on I
    -- g is monotone on f '' I
    have hgm : MonotoneOn g (f '' I) := by
      intro a ha b hb hab
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hxy : x ≤ y := by
        by_contra hnot
        have hyx : y < x := lt_of_not_ge hnot
        have : f y < f x := hm hy hx hyx
        linarith
      rcases eq_or_lt_of_le hxy with h | h
      · subst y
        exact le_refl _
      · have hgx : g (f x) = x := hg x hx
        have hgy : g (f y) = y := hg y hy
        rw [hgx, hgy]
        exact le_of_lt h
    -- g is strictly increasing on f '' I
    have hgstrict : StrictMonoOn g (f '' I) := by
      intro a ha b hb hab
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hxy : x < y := by
        by_contra hnot
        have hyx : y ≤ x := le_of_not_gt hnot
        rcases eq_or_lt_of_le hyx with h | h
        · subst y
          exact (lt_irrefl _ hab)
        · have : f y < f x := hm hy hx h
          linarith
      rw [hg x hx, hg y hy]
      exact hxy
    -- g is continuous on f '' I, by the earlier criterion for monotone maps with interval image
    have hcont := t3_7_1 (f '' I) g (Or.inl hgm) hIg
    exact ⟨hcont, Or.inl ⟨hm, hgstrict⟩⟩
  · -- f is strictly decreasing on I
    -- g is antitone on f '' I
    have hga : AntitoneOn g (f '' I) := by
      intro a ha b hb hab
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hyx : y ≤ x := by
        by_contra hnot
        have hxy : x < y := lt_of_not_ge hnot
        have : f y < f x := hm hx hy hxy
        linarith
      rcases eq_or_lt_of_le hyx with h | h
      · subst y
        exact le_refl _
      · rw [hg x hx, hg y hy]
        exact le_of_lt h
    -- g is strictly decreasing on f '' I
    have hgstrict : StrictAntiOn g (f '' I) := by
      intro a ha b hb hab
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hyx : y < x := by
        by_contra hnot
        have hxy : x ≤ y := le_of_not_gt hnot
        rcases eq_or_lt_of_le hxy with h | h
        · subst y
          exact (lt_irrefl _ hab)
        · have : f y < f x := hm hx hy h
          linarith
      rw [hg x hx, hg y hy]
      exact hyx
    -- g is continuous on f '' I, by the earlier criterion for antitone maps with interval image
    have hcont := t3_7_1 (f '' I) g (Or.inr hga) hIg
    exact ⟨hcont, Or.inr ⟨hm, hgstrict⟩⟩
end P_t3_7_4
alias t3_7_4 := P_t3_7_4.t3_7_4

/- 3.8.3: Uniformly continuous functions are continuous -/
namespace P_t3_8_3
theorem t3_8_3 (X : Set ℝ) (f : ℝ → ℝ) (h : UnifContOn X f) : ContOn X f := by
  intro x₀ hx₀
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  exact hbound x hx x₀ hx₀ hdist
end P_t3_8_3
alias t3_8_3 := P_t3_8_3.t3_8_3

/- 3.8.4: Uniform continuity through sequences -/
namespace P_t3_8_4
theorem t3_8_4 (X : Set ℝ) (f : ℝ → ℝ) : UnifContOn X f ↔ ∀ x y : ℕ → ℝ, (∀ n, x n ∈ X) → (∀ n, y n ∈ X) → Lim (fun n => x n - y n) 0 → Lim (fun n => f (x n) - f (y n)) 0 := by
  constructor
  · -- Forward direction: uniform continuity gives the sequential statement.
    intro h x y hx hy hlim
    unfold Lim
    intro ε hε
    -- Take the uniform continuity modulus δ for ε.
    obtain ⟨δ, hδ, hcont⟩ := h ε hε
    -- Since x n - y n → 0, eventually |x n - y n| < δ.
    obtain ⟨N, hN⟩ := hlim δ hδ
    refine ⟨N, fun n hn => ?_⟩
    -- Convert the tail estimate into |x n - y n| < δ.
    have hdist : |x n - y n| < δ := by
      have h0 : |x n - y n - 0| < δ := hN n hn
      rw [sub_zero] at h0
      exact h0
    -- Uniform continuity then gives |f (x n) - f (y n)| < ε.
    have h2 : |f (x n) - f (y n)| < ε := hcont (x n) (hx n) (y n) (hy n) hdist
    show |f (x n) - f (y n) - 0| < ε
    rw [sub_zero]
    exact h2
  · -- Backward direction: if f is not uniformly continuous, build a bad pair of sequences.
    intro hseq
    unfold UnifContOn
    by_contra hnot
    -- Negating the definition gives a fixed ε > 0 that no δ can control.
    push_neg at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    -- For each n, pick points x n, y n with |x n - y n| < 1/(n+1) but |f (x n) - f (y n)| ≥ ε.
    choose x hxX y hyX hxy hfar using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
    -- The sequences satisfy x n - y n → 0.
    have hlim : Lim (fun n => x n - y n) 0 := by
      unfold Lim
      intro η hη
      -- Choose N beyond 1/η.
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun n hn => ?_⟩
      -- For n ≥ N we have 1/η < n + 1.
      have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / η < (n : ℝ) + 1 := by linarith
      -- Hence 1 < η (n + 1).
      have h2 : 1 < η * ((n : ℝ) + 1) := by
        have h3 := (div_lt_iff₀ hη).1 h1
        linarith [mul_comm η ((n : ℝ) + 1)]
      -- Therefore 1/(n+1) < η.
      have hb : 1 / ((n : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity)]
        exact h2
      -- So |x n - y n| < η for all n ≥ N.
      have hxyn : |x n - y n| < η := lt_trans (hxy n) hb
      show |x n - y n - 0| < η
      rw [sub_zero]
      exact hxyn
    -- The sequential hypothesis then forces f (x n) - f (y n) → 0.
    have hout := hseq x y hxX hyX hlim
    obtain ⟨N, hN⟩ := hout ε hε
    -- In particular |f (x N) - f (y N)| < ε.
    have h0 : |f (x N) - f (y N) - 0| < ε := hN N le_rfl
    rw [sub_zero] at h0
    -- This contradicts the choice |f (x N) - f (y N)| ≥ ε.
    have hf := hfar N
    linarith
end P_t3_8_4
alias t3_8_4 := P_t3_8_4.t3_8_4

/- 3.8.6: Continuous functions on [a, b] are uniformly continuous -/
namespace P_t3_8_6
lemma exists_nat_reciprocal_lt (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, (1 : ℝ) / ((n : ℝ) + 1) < c := by
  -- Pick N with 1/c < N, so that N * c > 1.
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNc : 1 < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- For n ≥ N we get c * (n + 1) ≥ c * N > 1, which gives 1/(n+1) < c.
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hn' hc.le, hNc]

theorem t3_8_6 (a b : ℝ) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : UnifContOn (Set.Icc a b) f := by
  unfold UnifContOn
  intro ε hε
  -- Suppose the uniform continuity condition fails for this ε.
  by_contra hno
  push_neg at hno
  -- For each n, there are points x, y in [a, b] at distance < 1/(n+1) with |f x - f y| ≥ ε.
  have hbad : ∀ n : ℕ, ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b,
      |x - y| < (1 : ℝ) / ((n : ℝ) + 1) ∧ ε ≤ |f x - f y| := by
    intro n
    exact hno ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  -- Choose these bad sequences x n, y n.
  choose x hxI y hyI hdist hfun using hbad
  -- The sequence x is bounded, since it lies in [a, b].
  have hbdd : BddSeq x := by
    refine ⟨|a| + |b|, ?_⟩
    intro n
    have h1 : a ≤ x n := (Set.mem_Icc.mp (hxI n)).1
    have h2 : x n ≤ b := (Set.mem_Icc.mp (hxI n)).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  -- Bolzano–Weierstrass: a convergent subsequence x (k n) → l.
  obtain ⟨k, hk, l, hl⟩ := t2_11_6 x hbdd
  -- A strictly increasing k : ℕ → ℕ satisfies n ≤ k n.
  have hkbound : ∀ n, n ≤ k n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have hs : k n < k (n + 1) := hk (Nat.lt_add_one n)
        omega
  -- The limit l is at least a, since the terms are all at least a.
  have hlo : a ≤ l := by
    by_contra h
    push_neg at h
    have he : 0 < (a - l) / 2 := by linarith
    obtain ⟨N, hN⟩ := hl ((a - l) / 2) he
    have hclose : |x (k N) - l| < (a - l) / 2 := hN N le_rfl
    obtain ⟨c1, c2⟩ := abs_lt.mp hclose
    have hxlower : a ≤ x (k N) := (Set.mem_Icc.mp (hxI (k N))).1
    linarith
  -- The limit l is at most b, since the terms are all at most b.
  have hhi : l ≤ b := by
    by_contra h
    push_neg at h
    have he : 0 < (l - b) / 2 := by linarith
    obtain ⟨N, hN⟩ := hl ((l - b) / 2) he
    have hclose : |x (k N) - l| < (l - b) / 2 := hN N le_rfl
    obtain ⟨c1, c2⟩ := abs_lt.mp hclose
    have hxupper : x (k N) ≤ b := (Set.mem_Icc.mp (hxI (k N))).2
    linarith
  -- Hence l lies in [a, b].
  have hlmem : l ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hlo, hhi⟩
  -- Continuity of f at l gives δ with |f t - f l| < ε/3 whenever |t - l| < δ.
  obtain ⟨δ, hδ, hcont⟩ := hf l hlmem (ε / 3) (by linarith)
  -- Terms of the subsequence eventually lie within δ/2 of l.
  obtain ⟨Nlim, hlim⟩ := hl (δ / 2) (by linarith)
  -- Eventually 1/(n+1) < δ/2.
  obtain ⟨Nsmall, hsmall⟩ := exists_nat_reciprocal_lt (δ / 2) (by linarith)
  -- Pick an index M beyond both thresholds.
  obtain ⟨M, hMl, hMs⟩ : ∃ M : ℕ, Nlim ≤ M ∧ Nsmall ≤ M :=
    ⟨max Nlim Nsmall, le_max_left _ _, le_max_right _ _⟩
  -- The term x (k M) is within δ/2 of l (use the index M, since M ≥ Nlim).
  have hxclose : |x (k M) - l| < δ / 2 := hlim M hMl
  -- The points x (k M) and y (k M) are within δ/2 of each other.
  have hsep : |x (k M) - y (k M)| < δ / 2 := by
    have hs : (1 : ℝ) / (((k M : ℕ) : ℝ) + 1) < δ / 2 :=
      hsmall (k M) (le_trans hMs (hkbound M))
    exact lt_trans (hdist (k M)) hs
  -- Hence y (k M) is within δ of l.
  have hyclose : |y (k M) - l| < δ := by
    obtain ⟨h1a, h1b⟩ := abs_lt.mp hxclose
    obtain ⟨h2a, h2b⟩ := abs_lt.mp hsep
    rw [abs_lt]
    constructor <;> linarith
  -- Both f (x (k M)) and f (y (k M)) are within ε/3 of f l.
  have hxcont : |f (x (k M)) - f l| < ε / 3 :=
    hcont (x (k M)) (hxI (k M)) (by linarith)
  have hycont : |f (y (k M)) - f l| < ε / 3 :=
    hcont (y (k M)) (hyI (k M)) hyclose
  -- So f (x (k M)) and f (y (k M)) are within 2ε/3 of each other, hence less than ε apart.
  have hsmallfun : |f (x (k M)) - f (y (k M))| < ε := by
    obtain ⟨c1, c2⟩ := abs_lt.mp hxcont
    obtain ⟨d1, d2⟩ := abs_lt.mp hycont
    rw [abs_lt]
    constructor <;> linarith
  -- But by the choice of x and y, |f (x (k M)) - f (y (k M))| ≥ ε, a contradiction.
  have hbadM : ε ≤ |f (x (k M)) - f (y (k M))| := hfun (k M)
  linarith
end P_t3_8_6
alias t3_8_6 := P_t3_8_6.t3_8_6

/- 3.8.7: Uniform continuity on bounded sets -/
namespace P_t3_8_7
theorem t3_8_7 (f : ℝ → ℝ) (hf : ContOn Set.univ f) (X : Set ℝ) (hb : ∃ K, ∀ x ∈ X, |x| ≤ K) : UnifContOn X f := by
  obtain ⟨K, hK⟩ := hb
  let B : ℝ := |K| + 1

  -- The chosen bound is at least K.
  have hKB : K ≤ B := by
    dsimp [B]
    linarith [le_abs_self K]

  -- The function is continuous on the interval containing X.
  have hcont : ContOn (Set.Icc (-B) B) f := by
    intro x₀ hx₀
    intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ := hf x₀ (Set.mem_univ x₀) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    exact hδprop x (Set.mem_univ x) hdist

  -- Continuity on the bounded interval gives uniform continuity there.
  have hunif : UnifContOn (Set.Icc (-B) B) f :=
    t3_8_6 (-B) B f hcont

  -- Every point of X lies in the chosen interval.
  have hXin : ∀ x ∈ X, x ∈ Set.Icc (-B) B := by
    intro x hx
    have hxbound : |x| ≤ B := le_trans (hK x hx) hKB
    exact abs_le.mp hxbound

  -- Restrict uniform continuity from the interval to X.
  intro ε hε
  obtain ⟨δ, hδ, hδprop⟩ := hunif ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  exact hδprop x (hXin x hx) y (hXin y hy) hxy
end P_t3_8_7
alias t3_8_7 := P_t3_8_7.t3_8_7

/- 3.8.9: Uniformly continuous functions preserve Cauchy sequences -/
namespace P_t3_8_9
theorem t3_8_9 (X : Set ℝ) (f : ℝ → ℝ) (h : UnifContOn X f) (x : ℕ → ℝ) (hx : ∀ n, x n ∈ X) (hc : Cauchy x) : Cauchy (fun n => f (x n)) := by
  intro ε hε
  -- Uniform continuity supplies a distance that makes the function values close.
  obtain ⟨δ, hδpos, hδ⟩ := h ε hε
  -- The Cauchy property makes the sequence terms closer than that distance.
  obtain ⟨N, hN⟩ := hc δ hδpos
  refine ⟨N, ?_⟩
  intro m hm n hn
  -- The images of these sequence terms are within ε.
  exact hδ (x m) (hx m) (x n) (hx n) (hN m hm n hn)
end P_t3_8_9
alias t3_8_9 := P_t3_8_9.t3_8_9

/- 3.9.2: Accumulation points through sequences -/
namespace P_t3_9_2
theorem t3_9_2 (X : Set ℝ) (x₀ : ℝ) : IsAcc X x₀ ↔ ∃ x : ℕ → ℝ, (∀ n, x n ∈ X ∧ x n ≠ x₀) ∧ Lim x x₀ := by
  classical
  constructor
  · intro h
    -- For each index, choose a point within distance 1/(n+1).
    have hsel : ∀ n : ℕ, ∃ y : ℝ, y ∈ X ∧ y ≠ x₀ ∧ |y - x₀| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact h _ hr
    -- Assemble the chosen points into a sequence.
    let x : ℕ → ℝ := fun n => Classical.choose (hsel n)
    -- Each chosen point belongs to the set and differs from x₀.
    have hx : ∀ n, x n ∈ X ∧ x n ≠ x₀ := by
      intro n
      dsimp [x]
      exact ⟨(Classical.choose_spec (hsel n)).1,
        (Classical.choose_spec (hsel n)).2.1⟩
    -- The sequence converges to x₀.
    have hlim : Lim x x₀ := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hmul : (1 : ℝ) < (N : ℝ) * ε := by
        exact (div_lt_iff₀ hε).mp hN
      refine ⟨N, ?_⟩
      intro n hn
      have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hprod : 1 < ε * ((n : ℝ) + 1) := by
        have hle : (N : ℝ) * ε ≤ (n : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hnreal (le_of_lt hε)
        nlinarith
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hinv : 1 / ((n : ℝ) + 1) < ε :=
        (div_lt_iff₀ hden).2 hprod
      have hbound : |x n - x₀| < 1 / ((n : ℝ) + 1) := by
        dsimp [x]
        exact (Classical.choose_spec (hsel n)).2.2
      exact lt_trans hbound hinv
    exact ⟨x, hx, hlim⟩
  · rintro ⟨x, hx, hlim⟩
    -- Use convergence at radius δ to select a sequence point near x₀.
    intro δ hδ
    obtain ⟨N, hN⟩ := hlim δ hδ
    refine ⟨x N, hx N |>.1, hx N |>.2, ?_⟩
    exact hN N le_rfl
end P_t3_9_2
alias t3_9_2 := P_t3_9_2.t3_9_2

/- 3.9.11: Limits of functions through sequences -/
namespace P_t3_9_11
lemma Near_mono (p : Pt) {δ ε : ℝ} (hδ : 0 < δ) (hde : δ ≤ ε) :
    Near p δ ⊆ Near p ε := by
  cases p with
  | fin r =>
      intro x hx
      change |x - r| < δ at hx
      change |x - r| < ε
      linarith
  | top =>
      intro x hx
      change 1 / δ < x at hx
      change 1 / ε < x
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hδ hde) hx
  | bot =>
      intro x hx
      change x < -(1 / δ) at hx
      change x < -(1 / ε)
      have hinv : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ hde
      exact lt_of_lt_of_le hx (neg_le_neg hinv)

theorem t3_9_11 (X : Set ℝ) (f : ℝ → ℝ) (p L : Pt) : GenLim X f p L ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ X ∧ Pt.fin (x n) ≠ p) → SeqLim x p → SeqLim (fun n => f (x n)) L := by
  constructor
  · intro h x hx hxp
    intro ε hε
    obtain ⟨δ, hδ, hfun⟩ := h ε hε
    obtain ⟨N, hN⟩ := hxp δ hδ
    refine ⟨N, ?_⟩
    intro n hn
    exact hfun (x n) (hx n).1 (hx n).2 (hN n hn)
  · intro h ε hε
    by_contra hgen
    have hbad : ∀ δ : ℝ, 0 < δ →
        ∃ y, y ∈ X ∧ Pt.fin y ≠ p ∧ y ∈ Near p δ ∧ f y ∉ Near L ε := by
      intro δ hδ
      by_contra hn
      apply hgen
      refine ⟨δ, hδ, ?_⟩
      intro y hyX hyneq hynear
      by_contra hout
      exact hn ⟨y, hyX, hyneq, hynear, hout⟩
    let x : ℕ → ℝ := fun n =>
      Classical.choose (hbad (1 / ((n : ℝ) + 1)) (by positivity))
    have hprops (n : ℕ) :
        x n ∈ X ∧ Pt.fin (x n) ≠ p ∧
          x n ∈ Near p (1 / ((n : ℝ) + 1)) ∧
          f (x n) ∉ Near L ε := by
      exact Classical.choose_spec (hbad (1 / ((n : ℝ) + 1)) (by positivity))
    have hxp : SeqLim x p := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, ?_⟩
      intro n hn
      have hNat : (N : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have hbound : 1 / η < (n : ℝ) + 1 := by
        linarith
      have hsmall : 1 / ((n : ℝ) + 1) < η := by
        have htmp :=
          one_div_lt_one_div_of_lt (show 0 < 1 / η by positivity) hbound
        rw [show 1 / (1 / η) = η by field_simp [ne_of_gt hη]] at htmp
        exact htmp
      exact Near_mono p (by positivity) (le_of_lt hsmall) (hprops n).2.2.1
    have hresult :=
      h x (by
        intro n
        exact ⟨(hprops n).1, (hprops n).2.1⟩) hxp
    obtain ⟨N, hN⟩ := hresult ε hε
    exact (hprops N).2.2.2 (hN N le_rfl)
end P_t3_9_11
alias t3_9_11 := P_t3_9_11.t3_9_11

/- 3.9.6: A test for non-existence of a limit -/
namespace P_t3_9_6
lemma seqLim_unique (a : ℕ → ℝ) (A B : Pt)
    (hA : SeqLim a A) (hB : SeqLim a B) : A = B := by
  cases A with
  | fin r =>
    cases B with
    | fin s =>
      -- Two finite limits must coincide: otherwise the sequence is eventually too close to both.
      have hrs : r = s := by
        by_contra hne
        have hd : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨N₁, hN₁⟩ := hA (|r - s| / 3) (div_pos hd (by norm_num))
        obtain ⟨N₂, hN₂⟩ := hB (|r - s| / 3) (div_pos hd (by norm_num))
        have h1 : |a (max N₁ N₂) - r| < |r - s| / 3 :=
          hN₁ (max N₁ N₂) (le_max_left _ _)
        have h2 : |a (max N₁ N₂) - s| < |r - s| / 3 :=
          hN₂ (max N₁ N₂) (le_max_right _ _)
        -- triangle inequality: |r - s| ≤ |r - a n| + |a n - s|
        have ht : |r - s| ≤ |r - a (max N₁ N₂)| + |a (max N₁ N₂) - s| :=
          abs_sub_le r (a (max N₁ N₂)) s
        have hr : |r - a (max N₁ N₂)| = |a (max N₁ N₂) - r| :=
          abs_sub_comm r (a (max N₁ N₂))
        linarith
      rw [hrs]
    | top =>
      -- A finite limit r forces a n < r + 1, while +∞ forces a n > |r| + 2.
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA 1 (by norm_num)
      obtain ⟨N₂, hN₂⟩ := hB (1 / (|r| + 2)) (by positivity)
      have h1 : |a (max N₁ N₂) - r| < 1 := hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : 1 / (1 / (|r| + 2)) < a (max N₁ N₂) :=
        hN₂ (max N₁ N₂) (le_max_right _ _)
      have hinv : 1 / (1 / (|r| + 2)) = |r| + 2 := one_div_one_div _
      rw [hinv] at h2
      have h3 : a (max N₁ N₂) - r < 1 := (abs_lt.mp h1).2
      have h4 : r ≤ |r| := le_abs_self r
      linarith
    | bot =>
      -- A finite limit r forces a n > r - 1, while -∞ forces a n < -(|r| + 2).
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA 1 (by norm_num)
      obtain ⟨N₂, hN₂⟩ := hB (1 / (|r| + 2)) (by positivity)
      have h1 : |a (max N₁ N₂) - r| < 1 := hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : a (max N₁ N₂) < -(1 / (1 / (|r| + 2))) :=
        hN₂ (max N₁ N₂) (le_max_right _ _)
      have hinv : 1 / (1 / (|r| + 2)) = |r| + 2 := one_div_one_div _
      rw [hinv] at h2
      have h3 : -1 < a (max N₁ N₂) - r := (abs_lt.mp h1).1
      have h4 : -|r| ≤ r := by
        rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      linarith
  | top =>
    cases B with
    | fin r =>
      -- Symmetric to the finite/infinite case above.
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA (1 / (|r| + 2)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hB 1 (by norm_num)
      have h1 : 1 / (1 / (|r| + 2)) < a (max N₁ N₂) :=
        hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : |a (max N₁ N₂) - r| < 1 := hN₂ (max N₁ N₂) (le_max_right _ _)
      have hinv : 1 / (1 / (|r| + 2)) = |r| + 2 := one_div_one_div _
      rw [hinv] at h1
      have h3 : a (max N₁ N₂) - r < 1 := (abs_lt.mp h2).2
      have h4 : r ≤ |r| := le_abs_self r
      linarith
    | top => rfl
    | bot =>
      -- +∞ forces a n > 1, while -∞ forces a n < -1.
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA 1 (by norm_num)
      obtain ⟨N₂, hN₂⟩ := hB 1 (by norm_num)
      have h1 : 1 / (1 : ℝ) < a (max N₁ N₂) := hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : a (max N₁ N₂) < -(1 / (1 : ℝ)) := hN₂ (max N₁ N₂) (le_max_right _ _)
      norm_num at h1 h2
      linarith
  | bot =>
    cases B with
    | fin r =>
      -- Symmetric to the finite/-∞ case above.
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA (1 / (|r| + 2)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hB 1 (by norm_num)
      have h1 : a (max N₁ N₂) < -(1 / (1 / (|r| + 2))) :=
        hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : |a (max N₁ N₂) - r| < 1 := hN₂ (max N₁ N₂) (le_max_right _ _)
      have hinv : 1 / (1 / (|r| + 2)) = |r| + 2 := one_div_one_div _
      rw [hinv] at h1
      have h3 : -1 < a (max N₁ N₂) - r := (abs_lt.mp h2).1
      have h4 : -|r| ≤ r := by
        rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      linarith
    | top =>
      -- -∞ forces a n < -1, while +∞ forces a n > 1.
      exfalso
      obtain ⟨N₁, hN₁⟩ := hA 1 (by norm_num)
      obtain ⟨N₂, hN₂⟩ := hB 1 (by norm_num)
      have h1 : a (max N₁ N₂) < -(1 / (1 : ℝ)) := hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 : 1 / (1 : ℝ) < a (max N₁ N₂) := hN₂ (max N₁ N₂) (le_max_right _ _)
      norm_num at h1 h2
      linarith
    | bot => rfl

theorem t3_9_6 (X : Set ℝ) (f : ℝ → ℝ) (p K M : Pt) (x y : ℕ → ℝ) (hx : ∀ n, x n ∈ X ∧ Pt.fin (x n) ≠ p) (hy : ∀ n, y n ∈ X ∧ Pt.fin (y n) ≠ p) (hxp : SeqLim x p) (hyp : SeqLim y p) (hK : SeqLim (fun n => f (x n)) K) (hM : SeqLim (fun n => f (y n)) M) (hne : K ≠ M) : ¬ ∃ L, GenLim X f p L := by
  rintro ⟨L, hL⟩
  -- By the sequential characterization, f along x converges to L.
  have hseqK : SeqLim (fun n => f (x n)) L := (t3_9_11 X f p L).mp hL x hx hxp
  -- By the sequential characterization, f along y converges to L.
  have hseqM : SeqLim (fun n => f (y n)) L := (t3_9_11 X f p L).mp hL y hy hyp
  -- Limits along x are unique, so L = K.
  have hLK : L = K := seqLim_unique _ L K hseqK hK
  -- Limits along y are unique, so L = M.
  have hLM : L = M := seqLim_unique _ L M hseqM hM
  -- Hence K = M, contradicting hne.
  have hKM : K = M := hLK.symm.trans hLM
  exact hne hKM
end P_t3_9_6
alias t3_9_6 := P_t3_9_6.t3_9_6

/- 3.9.12: From the limit at infinity to the limit of a sequence -/
namespace P_t3_9_12
theorem t3_9_12 (f : ℝ → ℝ) (L : Pt) (h : GenLim (Set.Ici 1) f .top L) : SeqLim (fun n : ℕ => f ((n : ℝ) + 1)) L := by
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := h ε hε
  -- Choose an index whose value is already beyond the threshold.
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, ?_⟩
  intro n hn
  -- The shifted sequence value lies in the domain.
  have hx : ((n : ℝ) + 1) ∈ Set.Ici 1 := by
    change 1 ≤ (n : ℝ) + 1
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  -- A finite point is distinct from positive infinity.
  have hneq : Pt.fin ((n : ℝ) + 1) ≠ Pt.top := by
    simp
  -- The shifted sequence value is within the required neighborhood of infinity.
  have hnear : ((n : ℝ) + 1) ∈ Near Pt.top δ := by
    change 1 / δ < (n : ℝ) + 1
    have hcast : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hgt : 1 / δ < (N : ℝ) := hN
    linarith
  exact hlim ((n : ℝ) + 1) hx hneq hnear
end P_t3_9_12
alias t3_9_12 := P_t3_9_12.t3_9_12

/- 3.10.2: Isolated points -/
namespace P_t3_10_2
theorem t3_10_2 (X : Set ℝ) (x₀ : ℝ) : (∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → x = x₀) ↔ ¬ IsAcc X x₀ := by
  constructor
  · rintro ⟨δ, hδ, hiso⟩ hacc
    -- An accumulation point supplies a point contradicting isolation.
    have hw := hacc δ hδ
    obtain ⟨x, hx, hne, hlt⟩ := hw
    exact hne (hiso x hx hlt)
  · intro hnotacc
    classical
    by_contra hno
    push_neg at hno
    -- Every positive radius then contains a distinct point of the set.
    have hacc : IsAcc X x₀ := by
      intro δ hδ
      obtain ⟨x, hx, hlt, hne⟩ := hno δ hδ
      exact ⟨x, hx, hne, hlt⟩
    exact hnotacc hacc
end P_t3_10_2
alias t3_10_2 := P_t3_10_2.t3_10_2

/- 3.10.4a: Functions are continuous at isolated points -/
namespace P_t3_10_4a
theorem t3_10_4a (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (h : ¬ IsAcc X x₀) : ContAt X f x₀ := by
  classical
  -- A positive radius separates every point of X from x₀, unless it is x₀.
  have hiso : ∃ r, r > 0 ∧ ∀ x ∈ X, x = x₀ ∨ r ≤ |x - x₀| := by
    by_contra hnot
    apply h
    intro δ hδ
    -- Every positive radius contains a point of X distinct from x₀.
    have hx : ∃ x, x ∈ X ∧ x ≠ x₀ ∧ |x - x₀| < δ := by
      by_contra hno
      -- If no such point exists, this radius separates X from x₀.
      have hall : ∀ x ∈ X, x = x₀ ∨ δ ≤ |x - x₀| := by
        intro x hxX
        by_cases heq : x = x₀
        · exact Or.inl heq
        · right
          by_contra hlt
          exact hno ⟨x, hxX, heq, lt_of_not_ge hlt⟩
      exact hnot ⟨δ, hδ, hall⟩
    rcases hx with ⟨x, hxX, hxne, hxclose⟩
    exact ⟨x, hxX, hxne, hxclose⟩
  intro ε hε
  rcases hiso with ⟨r, hr, hfar⟩
  refine ⟨r, hr, ?_⟩
  intro x hxX hxclose
  rcases hfar x hxX with heq | hdist
  · -- At x₀, the function difference is zero.
    have hval : |f x - f x₀| < ε := by
      simpa [heq] using hε
    exact hval
  · -- The chosen radius rules out any other point of X nearby.
    exact False.elim ((not_lt_of_ge hdist) hxclose)
end P_t3_10_4a
alias t3_10_4a := P_t3_10_4a.t3_10_4a

/- 3.10.4b: Continuity and limits -/
namespace P_t3_10_4b
theorem t3_10_4b (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ContAt X f x₀ ↔ FunLim X f x₀ (f x₀) := by
  unfold ContAt FunLim
  constructor
  · -- Continuity at x₀ gives the limit estimate on X \ {x₀}, because that set is contained in X.
    intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx _ hnear
    exact hbound x hx hnear
  · -- The limit estimate away from x₀, together with the trivial value at x₀, gives continuity.
    intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hnear
    by_cases hxeq : x = x₀
    · -- At x = x₀ the difference |f x - f x₀| is |f x₀ - f x₀| = 0, which is less than ε.
      have h0 : |f x - f x₀| = 0 := by
        rw [hxeq]
        simp
      rw [h0]
      exact hε
    · -- For x ≠ x₀ the limit estimate applies directly.
      exact hbound x hx hxeq hnear
end P_t3_10_4b
alias t3_10_4b := P_t3_10_4b.t3_10_4b

/- 3.10.5: Every function on the integers is continuous -/
namespace P_t3_10_5
lemma int_cast_eq_of_abs_sub_lt_one (a b : ℤ)
    (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  by_contra hne
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h
  rcases lt_or_gt_of_ne hne with hab | hba
  · -- Distinct integers in increasing order differ by at least one.
    have hab' : a + 1 ≤ b := by omega
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab'
    linarith
  · -- Distinct integers in decreasing order differ by at least one.
    have hba' : b + 1 ≤ a := by omega
    have hcast : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba'
    linarith

theorem t3_10_5 (f : ℝ → ℝ) : ContOn (Set.range (fun k : ℤ => (k : ℝ))) f := by
  -- Take an arbitrary point of the set, which is an integer k cast to ℝ.
  intro x₀ hx₀
  obtain ⟨k, rfl⟩ := hx₀
  -- Fix ε > 0.
  intro ε hε
  -- Choose δ = 1/2: any point of the set within 1/2 of k is within 1 of k.
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro x hx hxnear
  -- Points of the set are integers j cast to ℝ.
  rcases hx with ⟨j, hj⟩
  have hj' : x = (j : ℝ) := hj.symm
  have hxnear' : |x - (k : ℝ)| < 1 / 2 := hxnear
  rw [hj'] at hxnear'
  -- The distance between the integers j and k is less than 1.
  have hsmall : |(j : ℝ) - (k : ℝ)| < 1 := by linarith
  -- Two integers less than one apart are equal.
  have heq : j = k := int_cast_eq_of_abs_sub_lt_one j k hsmall
  -- Hence the nearby point x equals k.
  have hxval : x = (k : ℝ) := by rw [hj', heq]
  -- So f x and f k are the same value, and their difference is 0 < ε.
  show |f x - f (k : ℝ)| < ε
  rw [hxval, sub_self, abs_zero]
  exact hε
end P_t3_10_5
alias t3_10_5 := P_t3_10_5.t3_10_5

/- 3.11.5a: One-sided accumulation points, right -/
namespace P_t3_11_5a
theorem t3_11_5a (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L : Pt) (hl : ¬ IsAcc (X ∩ Set.Iio x₀) x₀) : GenLim X f (.fin x₀) L ↔ GenLim (X ∩ Set.Ioi x₀) f (.fin x₀) L := by
  constructor
  · intro h
    dsimp [GenLim] at h ⊢
    intro ε hε
    rcases h ε hε with ⟨δ, hδ, hlim⟩
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hnear
    exact hlim x hx.1 hne hnear
  · intro h
    dsimp [GenLim] at h ⊢
    change ¬ (∀ δ > 0, ∃ x ∈ X ∩ Set.Iio x₀, x ≠ x₀ ∧ |x - x₀| < δ) at hl
    -- A small left-hand neighborhood contains no distinct points of X.
    have hgap : ∃ d, 0 < d ∧ ∀ x, x ∈ X ∩ Set.Iio x₀ → x ≠ x₀ → ¬ |x - x₀| < d := by
      by_contra hn
      apply hl
      intro δ hδ
      by_contra hno
      apply hn
      refine ⟨δ, hδ, ?_⟩
      intro x hx hxne hdist
      exact hno ⟨x, hx, hxne, hdist⟩
    intro ε hε
    rcases h ε hε with ⟨δ, hδ, hlim⟩
    rcases hgap with ⟨d, hd, hnoLeft⟩
    refine ⟨min δ d, lt_min hδ hd, ?_⟩
    intro x hxX hne hnear
    -- The point cannot lie to the left of x₀.
    have hxne : x ≠ x₀ := by
      intro heq
      apply hne
      subst x
      rfl
    have hxright : x ∈ Set.Ioi x₀ := by
      by_contra hnot
      have hle : x ≤ x₀ := le_of_not_gt hnot
      have hlt : x < x₀ := lt_of_le_of_ne hle hxne
      have hdist : |x - x₀| < d := by
        change |x - x₀| < min δ d at hnear
        exact lt_of_lt_of_le hnear (min_le_right δ d)
      exact hnoLeft x ⟨hxX, hlt⟩ hxne hdist
    -- The point therefore belongs to the right-hand restriction.
    have hxRightSet : x ∈ X ∩ Set.Ioi x₀ := ⟨hxX, hxright⟩
    -- Its distance is also within the original limit's radius.
    have hnearLim : x ∈ Near (.fin x₀) δ := by
      change |x - x₀| < δ
      change |x - x₀| < min δ d at hnear
      exact lt_of_lt_of_le hnear (min_le_left δ d)
    exact hlim x hxRightSet hne hnearLim
end P_t3_11_5a
alias t3_11_5a := P_t3_11_5a.t3_11_5a

/- 3.11.5b: One-sided accumulation points, left -/
namespace P_t3_11_5b
theorem t3_11_5b (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L : Pt) (hr : ¬ IsAcc (X ∩ Set.Ioi x₀) x₀) : GenLim X f (.fin x₀) L ↔ GenLim (X ∩ Set.Iio x₀) f (.fin x₀) L := by
  -- A positive radius excludes every point of the right-hand set other than x₀.
  have hgap :
      ∃ d : ℝ, 0 < d ∧
        ∀ x ∈ X ∩ Set.Ioi x₀, x ≠ x₀ → ¬ |x - x₀| < d := by
    by_contra h
    apply hr
    intro d hd
    by_contra hno
    apply h
    refine ⟨d, hd, ?_⟩
    intro x hx hne hdist
    exact hno ⟨x, hx, hne, hdist⟩
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hlim⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hnear
    exact hlim x hx.1 hne hnear
  · intro hleft ε hε
    obtain ⟨δ, hδ, hlim⟩ := hleft ε hε
    obtain ⟨d, hd, hgapd⟩ := hgap
    refine ⟨min δ d, lt_min hδ hd, ?_⟩
    intro x hx hne hnear
    change |x - x₀| < min δ d at hnear
    -- The excluded point condition implies x is not x₀.
    have hxe : x ≠ x₀ := by
      intro heq
      apply hne
      cases heq
      rfl
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have hmem : x ∈ X ∩ Set.Iio x₀ := ⟨hx, hlt⟩
      exact hlim x hmem hne (lt_of_lt_of_le hnear (min_le_left δ d))
    · exact False.elim (hxe heq)
    · have hmem : x ∈ X ∩ Set.Ioi x₀ := ⟨hx, hgt⟩
      have hsmall : |x - x₀| < d :=
        lt_of_lt_of_le hnear (min_le_right δ d)
      exact False.elim (hgapd x hmem hxe hsmall)
end P_t3_11_5b
alias t3_11_5b := P_t3_11_5b.t3_11_5b

/- 3.11.5c: A limit exists exactly when both one-sided limits agree -/
namespace P_t3_11_5c
theorem t3_11_5c (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L : Pt) : GenLim X f (.fin x₀) L ↔ GenLim (X ∩ Set.Iio x₀) f (.fin x₀) L ∧ GenLim (X ∩ Set.Ioi x₀) f (.fin x₀) L := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := h ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x hx hne hnear
      exact hlim x hx.1 hne hnear
    · intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := h ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x hx hne hnear
      exact hlim x hx.1 hne hnear
  · intro h ε hε
    rcases h with ⟨hleft, hright⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := hleft ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := hright ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hx hne hnear
    -- The excluded point condition means x lies strictly on one side of x₀.
    have hxne : x ≠ x₀ := by
      intro heq
      apply hne
      exact congrArg Pt.fin heq
    have hxside : x < x₀ ∨ x₀ < x := lt_or_gt_of_ne hxne
    rcases hxside with hlt | hgt
    · -- On the left, use the left-hand limit with the smaller neighborhood.
      have hnear₁ : x ∈ Near (.fin x₀) δ₁ := by
        change |x - x₀| < δ₁
        change |x - x₀| < min δ₁ δ₂ at hnear
        exact lt_of_lt_of_le hnear (min_le_left _ _)
      exact h₁ x ⟨hx, hlt⟩ hne hnear₁
    · -- On the right, use the right-hand limit with the smaller neighborhood.
      have hnear₂ : x ∈ Near (.fin x₀) δ₂ := by
        change |x - x₀| < δ₂
        change |x - x₀| < min δ₁ δ₂ at hnear
        exact lt_of_lt_of_le hnear (min_le_right _ _)
      exact h₂ x ⟨hx, hgt⟩ hne hnear₂
end P_t3_11_5c
alias t3_11_5c := P_t3_11_5c.t3_11_5c

/- 3.11.6: When a limit does not exist -/
namespace P_t3_11_6
lemma near_fin_top_disjoint (r : ℝ) :
    ∃ ε > 0, ∀ y, y ∈ Near (.fin r) ε → y ∈ Near .top ε → False := by
  -- The chosen radius 1/(|r|+2) is positive.
  have hne : |r| + 2 ≠ 0 := by positivity
  have hepos : 0 < 1 / (|r| + 2) := by positivity
  -- Multiplying the radius by |r|+2 gives 1.
  have he : 1 / (|r| + 2) * (|r| + 2) = 1 := by field_simp
  -- The radius is less than one.
  have hlt : 1 / (|r| + 2) < 1 := by
    nlinarith [mul_nonneg hepos.le (abs_nonneg r)]
  refine ⟨1 / (|r| + 2), hepos, ?_⟩
  intro y hyfin hytop
  -- The finite neighbourhood bounds y from above by r + radius.
  change |y - r| < 1 / (|r| + 2) at hyfin
  -- The top neighbourhood says y is above the reciprocal of the radius, which is |r|+2.
  change 1 / (1 / (|r| + 2)) < y at hytop
  rw [one_div_one_div] at hytop
  have h := (abs_lt.mp hyfin).2
  have hr := le_abs_self r
  linarith

lemma near_fin_bot_disjoint (r : ℝ) :
    ∃ ε > 0, ∀ y, y ∈ Near (.fin r) ε → y ∈ Near .bot ε → False := by
  -- The chosen radius 1/(|r|+2) is positive.
  have hne : |r| + 2 ≠ 0 := by positivity
  have hepos : 0 < 1 / (|r| + 2) := by positivity
  -- Multiplying the radius by |r|+2 gives 1.
  have he : 1 / (|r| + 2) * (|r| + 2) = 1 := by field_simp
  -- The radius is less than one.
  have hlt : 1 / (|r| + 2) < 1 := by
    nlinarith [mul_nonneg hepos.le (abs_nonneg r)]
  refine ⟨1 / (|r| + 2), hepos, ?_⟩
  intro y hyfin hybot
  -- The finite neighbourhood bounds y from below by r - radius.
  change |y - r| < 1 / (|r| + 2) at hyfin
  -- The bottom neighbourhood says y is below minus the reciprocal of the radius, i.e. -(|r|+2).
  change y < -(1 / (1 / (|r| + 2))) at hybot
  rw [one_div_one_div] at hybot
  have h := (abs_lt.mp hyfin).1
  have hr := (abs_le.mp (le_rfl : |r| ≤ |r|)).1
  linarith

lemma near_targets_disjoint (K M : Pt) (hne : K ≠ M) :
    ∃ ε > 0, ∀ y, y ∈ Near K ε → y ∈ Near M ε → False := by
  cases K with
  | fin r =>
    cases M with
    | fin s =>
      -- Distinct finite targets are different real numbers.
      have hrs : r ≠ s := by
        intro h
        apply hne
        rw [h]
      -- The distance between the targets is positive.
      have hpos : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr hrs)
      -- Use radius one third of the distance between the targets.
      refine ⟨|r - s| / 3, div_pos hpos (by norm_num), ?_⟩
      intro y hyr hys
      change |y - r| < |r - s| / 3 at hyr
      change |y - s| < |r - s| / 3 at hys
      -- The triangle inequality bounds the distance between the targets.
      have htri : |r - s| ≤ |r - y| + |y - s| := abs_sub_le r y s
      -- The distance from r to y is the same in either order.
      have hsymm : |r - y| = |y - r| := abs_sub_comm r y
      -- Both distances are less than a third of the target gap, which is impossible.
      linarith
    | top =>
      exact near_fin_top_disjoint r
    | bot =>
      exact near_fin_bot_disjoint r
  | top =>
    cases M with
    | fin r =>
      -- Reverse the finite-versus-top separation.
      obtain ⟨ε, hε, hsep⟩ := near_fin_top_disjoint r
      exact ⟨ε, hε, fun y hytop hyfin => hsep y hyfin hytop⟩
    | top =>
      exact absurd rfl hne
    | bot =>
      -- Top and bottom neighbourhoods at radius one are disjoint.
      refine ⟨1, by norm_num, ?_⟩
      intro y hytop hybot
      change (1:ℝ) / 1 < y at hytop
      change y < -((1:ℝ) / 1) at hybot
      have h1 : (1:ℝ) / 1 = 1 := by norm_num
      linarith
  | bot =>
    cases M with
    | fin r =>
      -- Reverse the finite-versus-bottom separation.
      obtain ⟨ε, hε, hsep⟩ := near_fin_bot_disjoint r
      exact ⟨ε, hε, fun y hybot hyfin => hsep y hyfin hybot⟩
    | top =>
      -- Bottom and top neighbourhoods at radius one are disjoint.
      refine ⟨1, by norm_num, ?_⟩
      intro y hybot hytop
      change y < -((1:ℝ) / 1) at hybot
      change (1:ℝ) / 1 < y at hytop
      have h1 : (1:ℝ) / 1 = 1 := by norm_num
      linarith
    | bot =>
      exact absurd rfl hne

lemma gen_lim_unique (Y : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (hY : IsAcc Y x₀)
    (K M : Pt) (hK : GenLim Y f (.fin x₀) K) (hM : GenLim Y f (.fin x₀) M) : K = M := by
  by_contra hne
  -- Two different targets have disjoint neighbourhoods at some radius ε.
  obtain ⟨ε, hε, hsep⟩ := near_targets_disjoint K M hne
  unfold GenLim at hK hM
  -- The limit conditions give radii δ₁, δ₂ such that values near x₀ on each side lie within ε of K and M.
  obtain ⟨δ₁, hδ₁, h₁⟩ := hK ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hM ε hε
  -- Accumulation at x₀ gives a point of Y, distinct from x₀, within the smaller radius.
  obtain ⟨x, hxY, hxne, hxd⟩ := hY (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  -- That point is within δ₁ of x₀.
  have hxδ₁ : x ∈ Near (.fin x₀) δ₁ := by
    change |x - x₀| < δ₁
    exact lt_of_lt_of_le hxd (min_le_left _ _)
  -- That point is within δ₂ of x₀.
  have hxδ₂ : x ∈ Near (.fin x₀) δ₂ := by
    change |x - x₀| < δ₂
    exact lt_of_lt_of_le hxd (min_le_right _ _)
  -- The point is different from x₀ as a point of Pt.
  have hne' : Pt.fin x ≠ Pt.fin x₀ := by
    intro h
    exact hxne (Pt.fin.inj h)
  -- So f x is within ε of both K and M, which the separation forbids.
  exact hsep (f x) (h₁ x hxY hne' hxδ₁) (h₂ x hxY hne' hxδ₂)

-- The two-sided limit, when it exists, is unique, so the one-sided limits agree with it.

theorem t3_11_6 (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (hl : IsAcc (X ∩ Set.Iio x₀) x₀) (hr : IsAcc (X ∩ Set.Ioi x₀) x₀) : (¬ ∃ L, GenLim X f (.fin x₀) L) ↔ (∃ K M, K ≠ M ∧ GenLim (X ∩ Set.Iio x₀) f (.fin x₀) K ∧ GenLim (X ∩ Set.Ioi x₀) f (.fin x₀) M) ∨ (¬ ∃ K, GenLim (X ∩ Set.Iio x₀) f (.fin x₀) K) ∨ (¬ ∃ M, GenLim (X ∩ Set.Ioi x₀) f (.fin x₀) M) := by
  constructor
  · -- If there is no two-sided limit, then either the one-sided limits fail to exist or they are different.
    intro hno
    by_contra hcon
    -- Each one-sided limit fails to exist only in the excluded cases, so both exist.
    have hB : ∃ K, GenLim (X ∩ Set.Iio x₀) f (.fin x₀) K := by
      by_contra h
      exact hcon (Or.inr (Or.inl h))
    have hC : ∃ M, GenLim (X ∩ Set.Ioi x₀) f (.fin x₀) M := by
      by_contra h
      exact hcon (Or.inr (Or.inr h))
    obtain ⟨K, hK⟩ := hB
    obtain ⟨M, hM⟩ := hC
    -- The two one-sided limits must agree, since otherwise the first case holds.
    have hKM : K = M := by
      by_contra hne
      exact hcon (Or.inl ⟨K, M, hne, hK, hM⟩)
    subst hKM
    -- Equal one-sided limits give a two-sided limit, contradicting the hypothesis.
    exact hno ⟨K, (t3_11_5c X f x₀ K).2 ⟨hK, hM⟩⟩
  · intro h
    rcases h with ⟨K, M, hne, hK, hM⟩ | hB | hC
    · -- If a two-sided limit L exists, both one-sided limits equal L, so K = M, a contradiction.
      rintro ⟨L, hL⟩
      have hsplit := (t3_11_5c X f x₀ L).1 hL
      have e1 : K = L := gen_lim_unique _ f x₀ hl K L hK hsplit.1
      have e2 : M = L := gen_lim_unique _ f x₀ hr M L hM hsplit.2
      exact hne (e1.trans e2.symm)
    · -- A two-sided limit would give a left-hand limit, which is excluded here.
      rintro ⟨L, hL⟩
      exact hB ⟨L, ((t3_11_5c X f x₀ L).1 hL).1⟩
    · -- A two-sided limit would give a right-hand limit, which is excluded here.
      rintro ⟨L, hL⟩
      exact hC ⟨L, ((t3_11_5c X f x₀ L).1 hL).2⟩
end P_t3_11_6
alias t3_11_6 := P_t3_11_6.t3_11_6

/- 3.2.2c: Values of a continuous function stay between two bounds -/
namespace P_t3_2_2c
theorem t3_2_2c (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (h : ContAt X f x₀) (m M : ℝ) (hm : m < f x₀) (hM : f x₀ < M) : ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → m < f x ∧ f x < M := by
  -- Continuity gives a neighborhood where the function stays above the lower bound.
  obtain ⟨δ₁, hδ₁, h₁⟩ := (t3_2_2 X f x₀ h).2 m hm
  -- Continuity gives a neighborhood where the function stays below the upper bound.
  obtain ⟨δ₂, hδ₂, h₂⟩ := (t3_2_2 X f x₀ h).1 M hM
  -- The smaller neighborhood satisfies both bounds.
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx hxδ
  constructor
  · -- The lower bound follows from the first neighborhood.
    apply h₁ x hx
    exact lt_of_lt_of_le hxδ (min_le_left _ _)
  · -- The upper bound follows from the second neighborhood.
    apply h₂ x hx
    exact lt_of_lt_of_le hxδ (min_le_right _ _)
end P_t3_2_2c
alias t3_2_2c := P_t3_2_2c.t3_2_2c

/- 3.5.3: Signs of limits -/
namespace P_t3_5_3
theorem t3_5_3 (a : ℕ → ℝ) (l : ℝ) (h : Lim a l) : ((∀ n, 0 ≤ a n) → 0 ≤ l) ∧ ((∀ n, a n ≤ 0) → l ≤ 0) := by
  constructor
  · intro ha
    exact t2_6_7 a l h ha
  · intro ha
    -- Negating the sequence and its limit preserves convergence.
    have hneg : Lim (fun n => -a n) (-l) := by
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, ?_⟩
      intro n hn
      have heq : -a n - -l = -(a n - l) := by ring
      rw [heq, abs_neg]
      exact hN n hn
    -- Every term of the negated sequence is nonnegative.
    have hnonneg : ∀ n, 0 ≤ -a n := by
      intro n
      linarith [ha n]
    -- The limit of the negated sequence is nonnegative.
    have hlim : 0 ≤ -l := t2_6_7 (fun n => -a n) (-l) hneg hnonneg
    linarith
end P_t3_5_3
alias t3_5_3 := P_t3_5_3.t3_5_3

/- 3.9.5: Limits of functions through sequences, finite or infinite -/
namespace P_t3_9_5
theorem t3_9_5 (X : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L : Pt) : GenLim X f (.fin x₀) L ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ X ∧ x n ≠ x₀) → Lim x x₀ → SeqLim (fun n => f (x n)) L := by
  constructor
  · intro h x hx hxlim ε hε
    -- Use the epsilon-delta condition at the point x₀ to get a radius δ.
    obtain ⟨δ, hδ, hmap⟩ := h ε hε
    -- Convergence of the sequence gives an index N after which x n is within δ of x₀.
    obtain ⟨N, hN⟩ := hxlim δ hδ
    refine ⟨N, ?_⟩
    intro n hn
    have hxX : x n ∈ X := (hx n).1
    have hxne : x n ≠ x₀ := (hx n).2
    -- For n ≥ N, the term x n lies in the δ-neighbourhood of x₀.
    have hnear : x n ∈ Near (.fin x₀) δ := by
      simpa [Near] using hN n hn
    -- The term x n is different from x₀ as a point of Pt.
    have hpoint : Pt.fin (x n) ≠ Pt.fin x₀ := by
      simpa using hxne
    -- Then the δ-condition forces f (x n) to be within ε of L.
    exact hmap (x n) hxX hpoint hnear
  · intro h
    intro ε hε
    by_contra hno
    -- Suppose the δ-condition fails for every δ > 0: then there is a bad point near x₀.
    have hbad : ∀ δ : ℝ, δ > 0 →
        ∃ y, y ∈ X ∧ y ≠ x₀ ∧ y ∈ Near (.fin x₀) δ ∧ f y ∉ Near L ε := by
      intro δ hδ
      by_contra hcon
      have hall : ∀ y, y ∈ X → Pt.fin y ≠ Pt.fin x₀ →
          y ∈ Near (.fin x₀) δ → f y ∈ Near L ε := by
        intro y hy hne hynear
        by_contra hout
        have hyne : y ≠ x₀ := by simpa using hne
        exact hcon ⟨y, hy, hyne, hynear, hout⟩
      exact hno ⟨δ, hδ, hall⟩
    -- Pick, for each n, a bad point within radius 1/(n+1) of x₀.
    have hex : ∀ n : ℕ, ∃ y, y ∈ X ∧ y ≠ x₀ ∧
        y ∈ Near (.fin x₀) (1 / ((n : ℝ) + 1)) ∧ f y ∉ Near L ε :=
      fun n => hbad _ (by positivity)
    choose x hxprop using hex
    -- The chosen points lie in X and differ from x₀.
    have hxseq : ∀ n, x n ∈ X ∧ x n ≠ x₀ := by
      intro n
      exact ⟨(hxprop n).1, (hxprop n).2.1⟩
    -- The chosen points converge to x₀, since their distances shrink to 0.
    have hxlim : Lim x x₀ := by
      intro η hη
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
      have hkprod : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk
      refine ⟨k, ?_⟩
      intro n hn
      have hnreal : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hprod : (k : ℝ) * η ≤ (n : ℝ) * η :=
        mul_le_mul_of_nonneg_right hnreal (le_of_lt hη)
      -- The radius 1/(n+1) is smaller than η once n ≥ k.
      have hfrac : 1 / ((n : ℝ) + 1) < η := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
        nlinarith
      have hsmall : |x n - x₀| < 1 / ((n : ℝ) + 1) := (hxprop n).2.2.1
      exact lt_trans hsmall hfrac
    -- The sequential hypothesis says f (x n) converges to L.
    have hconverges : SeqLim (fun n => f (x n)) L := h x hxseq hxlim
    obtain ⟨M, hM⟩ := hconverges ε hε
    -- So f (x M) is within ε of L, contradicting the choice of x M.
    have hmem : f (x M) ∈ Near L ε := hM M le_rfl
    exact (hxprop M).2.2.2 hmem
end P_t3_9_5
alias t3_9_5 := P_t3_9_5.t3_9_5

