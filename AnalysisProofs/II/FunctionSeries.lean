import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Sequences
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.II.Series

/-! # Uniform convergence and power series -/

open Course
set_option linter.all false

/- II.2.0: The integral of a constant -/
namespace P_tII_2_0
theorem tII_2_0 (a b c : ℝ) (hab : a ≤ b) : Integrable a b (fun _ => c) ∧ integral a b (fun _ => c) = c * (b - a) := by
  -- The constant function is continuous on the interval: |c - c| = 0 < ε.
  have hconst : ContOn (Set.Icc a b) (fun _ : ℝ => c) := by
    intro x₀ hx ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro x hx' hdist
    show |c - c| < ε
    rw [sub_self, abs_zero]
    exact hε
  -- Continuity gives integrability of the constant function.
  have hint : Integrable a b (fun _ : ℝ => c) :=
    t6_1_9 a b hab (fun _ => c) hconst
  by_cases hEq : a = b
  · -- Case a = b: the single-point partition {a} exists, so the index type is nonempty.
    have P₀ : Partition a b :=
      { points := {a}
        left_mem := by simp
        right_mem := by rw [Finset.mem_singleton]; exact hEq.symm
        subset := by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          exact ⟨le_rfl, hab⟩ }
    haveI : Nonempty (Partition a b) := ⟨P₀⟩
    -- Every lower sum is zero, since P.points.erase b is empty when a = b.
    have hsum : ∀ P : Partition a b, lowerSum (fun _ : ℝ => c) P = 0 := by
      intro P
      have hempty : P.points.erase b = ∅ := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_erase] at hx
          have h1 := P.subset x hx.2
          exfalso
          exact hx.1 (le_antisymm h1.2 (by linarith [h1.1]))
        · intro hx
          simp at hx
      simp [lowerSum, hempty]
    -- Hence the lower integral, a supremum of zeros, is zero.
    have hint0 : lowerInt a b (fun _ : ℝ => c) = 0 := by
      unfold lowerInt
      simp only [hsum]
      exact ciSup_const
    constructor
    · exact hint
    · change lowerInt a b (fun _ : ℝ => c) = c * (b - a)
      rw [hint0, ← hEq, sub_self, mul_zero]
  · -- Case a < b: use the fundamental theorem with antiderivative x ↦ c * x.
    have hab' : a < b := lt_of_le_of_ne hab hEq
    -- The antiderivative x ↦ c * x is continuous on the interval.
    have hF : ContOn (Set.Icc a b) (fun x : ℝ => c * x) := by
      intro x₀ hx ε hε
      have hden : 0 < |c| + 1 := by positivity
      refine ⟨ε / (|c| + 1), div_pos hε hden, ?_⟩
      intro x hx' hdist
      have hprod : |x - x₀| * (|c| + 1) < ε :=
        (lt_div_iff₀ hden).mp hdist
      have heq : c * x - c * x₀ = c * (x - x₀) := by ring
      show |c * x - c * x₀| < ε
      rw [heq, abs_mul]
      nlinarith [abs_nonneg c, abs_nonneg (x - x₀)]
    -- Its derivative at each interior point is the constant c.
    have hder :
        ∀ x ∈ Set.Ioo a b,
          HasDer (Set.Icc a b) (fun z : ℝ => c * z) x c := by
      intro x hx
      unfold HasDer FunLim
      intro ε hε
      refine ⟨1, by norm_num, ?_⟩
      intro y hy hyne hdist
      have hq : (c * y - c * x) / (y - x) = c := by
        rw [div_eq_iff (sub_ne_zero.mpr hyne)]
        ring
      show |(c * y - c * x) / (y - x) - c| < ε
      rw [hq, sub_self, abs_zero]
      exact hε
    -- The fundamental theorem evaluates the integral using this antiderivative.
    have hval := t6_5_1 a b hab' (fun _ : ℝ => c) (fun x : ℝ => c * x)
      hint hF hder
    constructor
    · exact hint
    · calc
        integral a b (fun _ : ℝ => c) = c * b - c * a := hval
        _ = c * (b - a) := by ring
end P_tII_2_0
alias tII_2_0 := P_tII_2_0.tII_2_0

/- II.2.1: Uniform limits of continuous functions are continuous -/
namespace P_tII_2_1
theorem tII_2_1 (S : Set ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, ContOn S (F n)) (h : UnifLim S F f) : ContOn S f := by
  intro x₀ hx₀
  intro ε hε
  /- Choose an index N whose function is uniformly within ε/3 of the limit everywhere on S. -/
  have hε3 : 0 < ε / 3 := by linarith
  rcases h (ε / 3) hε3 with ⟨N, hN⟩
  /- Use continuity of F N at the point x₀ to get a radius δ. -/
  have hcont := hF N x₀ hx₀
  rcases hcont (ε / 3) hε3 with ⟨δ, hδ, hδx⟩
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxδ
  /- Uniform convergence controls the error at x and at x₀. -/
  have hu₁ : |F N x - f x| < ε / 3 := hN N le_rfl x hx
  have hu₀ : |F N x₀ - f x₀| < ε / 3 := hN N le_rfl x₀ hx₀
  /- The same error bound holds with the subtraction written in the other order. -/
  have hu₁' : |f x - F N x| < ε / 3 := by
    rw [abs_sub_comm]
    exact hu₁
  /- Continuity of F N controls the change in F N between x and x₀. -/
  have hc : |F N x - F N x₀| < ε / 3 := hδx x hx hxδ
  /- The triangle inequality splits the difference f x - f x₀ into three pieces. -/
  have ht₁ : |f x - f x₀| ≤ |f x - F N x| + |F N x - f x₀| :=
    abs_sub_le (f x) (F N x) (f x₀)
  /- A second triangle inequality splits F N x - f x₀ through F N x₀. -/
  have ht₂ : |F N x - f x₀| ≤ |F N x - F N x₀| + |F N x₀ - f x₀| :=
    abs_sub_le (F N x) (F N x₀) (f x₀)
  /- Adding the three bounds gives a total error below ε. -/
  linarith
end P_tII_2_1
alias tII_2_1 := P_tII_2_1.tII_2_1

/- II.2.2: Cauchy's criterion for uniform convergence -/
namespace P_tII_2_2
theorem tII_2_2 (S : Set ℝ) (F : ℕ → ℝ → ℝ) : (∃ f, UnifLim S F f) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ S, |F m x - F n x| < ε := by
  constructor
  · rintro ⟨f, hf⟩ ε hε
    -- Half the error bound at each point gives the full bound for the difference.
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨N, hN⟩ := hf (ε / 2) hhalf
    refine ⟨N, ?_⟩
    intro m hm n hn x hx
    have hm' : |F m x - f x| < ε / 2 := hN m hm x hx
    have hn' : |F n x - f x| < ε / 2 := hN n hn x hx
    -- Triangle inequality through the limit f x.
    have htri :
        |F m x - F n x| ≤
          |F m x - f x| + |F n x - f x| := by
      calc
        |F m x - F n x| ≤
            |F m x - f x| + |f x - F n x| :=
          abs_sub_le (F m x) (f x) (F n x)
        _ = |F m x - f x| + |F n x - f x| := by
          rw [show f x - F n x = -(F n x - f x) by ring, abs_neg]
    linarith
  · intro h
    classical
    -- Step 1: for each x in S, the sequence n ↦ F n x is Cauchy, hence convergent.
    have pointwise : ∀ x ∈ S, ∃ l : ℝ, Lim (fun n => F n x) l := by
      intro x hx
      -- The uniform Cauchy condition restricts to a Cauchy condition at x.
      have hc : Cauchy (fun n => F n x) := by
        intro δ hδ
        obtain ⟨N, hN⟩ := h δ hδ
        exact ⟨N, fun m hm n hn => hN m hm n hn x hx⟩
      -- A Cauchy real sequence converges.
      obtain ⟨l, hl⟩ := t2_12_4 (fun n => F n x) hc
      exact ⟨l, hl⟩
    -- Step 2: define the candidate limit f, using the pointwise limits on S
    -- and 0 outside S.
    let f : ℝ → ℝ := fun x =>
      if hx : x ∈ S then Classical.choose (pointwise x hx) else 0
    -- Step 3: f x is the limit of F n x for every x in S.
    have hf : ∀ x ∈ S, Lim (fun n => F n x) (f x) := by
      intro x hx
      have hfx : f x = Classical.choose (pointwise x hx) := by
        simp [f, hx]
      rw [hfx]
      exact Classical.choose_spec (pointwise x hx)
    -- Step 4: show F n → f uniformly on S.
    refine ⟨f, ?_⟩
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨N, hN⟩ := h (ε / 2) hhalf
    refine ⟨N, ?_⟩
    intro n hn x hx
    obtain ⟨M, hM⟩ := hf x hx (ε / 2) hhalf
    -- Compare F n x with the late term F (max N M) x, which is close to the limit.
    have hCauchy : |F n x - F (max N M) x| < ε / 2 :=
      hN n hn (max N M) (Nat.le_max_left N M) x hx
    have hLimit : |F (max N M) x - f x| < ε / 2 :=
      hM (max N M) (Nat.le_max_right N M)
    -- Triangle inequality gives the bound |F n x - f x| < ε.
    have htri : |F n x - f x| ≤
        |F n x - F (max N M) x| + |F (max N M) x - f x| :=
      abs_sub_le (F n x) (F (max N M) x) (f x)
    linarith
end P_tII_2_2
alias tII_2_2 := P_tII_2_2.tII_2_2

/- II.2.3: Weierstrass's test -/
namespace P_tII_2_3
lemma sum_range_sub_eq_sum_Ico_aux (a : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    (∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range m, a k) =
      ∑ k ∈ Finset.Ico m n, a k := by
  -- Induction on n starting from m: the difference of partial sums is the block sum.
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    -- Adding the term a n extends the block [m, n) to [m, n+1).
    rw [Finset.sum_Ico_succ_top hmn, Finset.sum_range_succ, ← ih]
    ring

theorem tII_2_3 (S : Set ℝ) (u : ℕ → ℝ → ℝ) (M : ℕ → ℝ) (hM : Conv M) (h : ∀ n, ∀ x ∈ S, |u n x| ≤ M n) : (∀ x ∈ S, AbsConv (fun n => u n x)) ∧ ∃ f, UnifLim S (fun n x => ∑ k ∈ Finset.range n, u k x) f := by
  constructor
  · -- Absolute convergence: |u n x| is dominated by the convergent series M.
    intro x hx
    exact tII_1_9 (fun n => |u n x|) M 0 (fun n _ => ⟨abs_nonneg _, h n x hx⟩) hM
  · -- Uniform convergence: use the Cauchy criterion for uniform convergence.
    refine (tII_2_2 S (fun n x => ∑ k ∈ Finset.range n, u k x)).mpr ?_
    intro ε hε
    -- Cauchy criterion for M gives an index N after which tails of M are small.
    obtain ⟨N, hN⟩ := (tII_1_5 M).mp hM ε hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    show |(∑ k ∈ Finset.range m, u k x) - (∑ k ∈ Finset.range n, u k x)| < ε
    -- Each M k is nonnegative, since it bounds an absolute value.
    have hMk : ∀ k, 0 ≤ M k := fun k => le_trans (abs_nonneg (u k x)) (h k x hx)
    -- Tails of the series in u are bounded by tails of M.
    have htail : ∀ p q, N ≤ p → p ≤ q → |∑ k ∈ Finset.Ico p q, u k x| < ε := by
      intro p q hp hpq
      -- The tail of M is nonnegative, so its absolute value equals itself and is below ε.
      have hsumM : ∑ k ∈ Finset.Ico p q, M k < ε := by
        have hraw := hN p q hp hpq
        rwa [abs_of_nonneg (Finset.sum_nonneg fun k _ => hMk k)] at hraw
      calc |∑ k ∈ Finset.Ico p q, u k x|
          ≤ ∑ k ∈ Finset.Ico p q, |u k x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico p q, M k := Finset.sum_le_sum fun k _ => h k x hx
        _ < ε := hsumM
    rcases le_total m n with hmn | hnm
    · -- Case m ≤ n: the difference of partial sums is minus a tail block.
      have key : (∑ k ∈ Finset.range n, u k x) - (∑ k ∈ Finset.range m, u k x) =
          ∑ k ∈ Finset.Ico m n, u k x :=
        sum_range_sub_eq_sum_Ico_aux (fun k => u k x) m n hmn
      have hdiff : (∑ k ∈ Finset.range m, u k x) - (∑ k ∈ Finset.range n, u k x) =
          -(∑ k ∈ Finset.Ico m n, u k x) := by linarith
      rw [hdiff, abs_neg]
      exact htail m n hm hmn
    · -- Case n ≤ m: symmetric, the difference is a tail block over [n, m).
      have key : (∑ k ∈ Finset.range m, u k x) - (∑ k ∈ Finset.range n, u k x) =
          ∑ k ∈ Finset.Ico n m, u k x :=
        sum_range_sub_eq_sum_Ico_aux (fun k => u k x) n m hnm
      rw [key]
      exact htail n m hn hnm
end P_tII_2_3
alias tII_2_3 := P_tII_2_3.tII_2_3

/- II.2.4c: Darboux sums of close functions are close -/
namespace P_tII_2_4c
theorem tII_2_4c (a b η : ℝ) (f g : ℝ → ℝ) (hf : BddOn a b f) (hg : BddOn a b g) (h : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ η) (P : Partition a b) : upperSum f P ≤ upperSum g P + η * (b - a) ∧ lowerSum g P - η * (b - a) ≤ lowerSum f P := by
  -- Step 1: on each step [x, next x], the sup of f is at most the sup of g plus η, and the inf of g is at most the inf of f plus η.
  have hlocal : ∀ x ∈ P.points.erase b,
      sSup (f '' Set.Icc x (P.next x)) ≤ sSup (g '' Set.Icc x (P.next x)) + η ∧
      sInf (g '' Set.Icc x (P.next x)) - η ≤ sInf (f '' Set.Icc x (P.next x)) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨_, hxP⟩
    rcases t6_0_1 a b P x hx with ⟨_, hlt, hnextb, _⟩
    -- every point of the step lies in [a, b]
    have hbound : ∀ y ∈ Set.Icc x (P.next x), y ∈ Set.Icc a b := by
      intro y hy
      exact ⟨le_trans (P.subset x hxP).1 hy.1, le_trans hy.2 hnextb⟩
    rcases hf with ⟨Kf, hKf⟩
    rcases hg with ⟨Kg, hKg⟩
    -- the images are nonempty
    have hsF : (f '' Set.Icc x (P.next x)).Nonempty :=
      ⟨f x, ⟨x, ⟨le_rfl, le_of_lt hlt⟩, rfl⟩⟩
    have hsG : (g '' Set.Icc x (P.next x)).Nonempty :=
      ⟨g x, ⟨x, ⟨le_rfl, le_of_lt hlt⟩, rfl⟩⟩
    -- the images of f and g are bounded above
    have hbF : BddAbove (f '' Set.Icc x (P.next x)) := by
      refine ⟨Kf, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact (le_abs_self (f y)).trans (hKf y (hbound y hy))
    have hbG : BddAbove (g '' Set.Icc x (P.next x)) := by
      refine ⟨Kg, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact (le_abs_self (g y)).trans (hKg y (hbound y hy))
    -- the images of f and g are bounded below
    have hbFlow : BddBelow (f '' Set.Icc x (P.next x)) := by
      refine ⟨-Kf, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact (abs_le.mp (hKf y (hbound y hy))).1
    have hbGlow : BddBelow (g '' Set.Icc x (P.next x)) := by
      refine ⟨-Kg, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      exact (abs_le.mp (hKg y (hbound y hy))).1
    -- supremum comparison
    have hsup : sSup (f '' Set.Icc x (P.next x)) ≤
        sSup (g '' Set.Icc x (P.next x)) + η := by
      apply csSup_le hsF
      rintro z ⟨y, hy, rfl⟩
      have hgy : g y ≤ sSup (g '' Set.Icc x (P.next x)) :=
        le_csSup hbG ⟨y, hy, rfl⟩
      have hdiff := (abs_le.mp (h y (hbound y hy))).2
      linarith
    -- infimum comparison
    have hinf : sInf (g '' Set.Icc x (P.next x)) - η ≤
        sInf (f '' Set.Icc x (P.next x)) := by
      apply le_csInf hsF
      rintro z ⟨y, hy, rfl⟩
      have hgy : sInf (g '' Set.Icc x (P.next x)) ≤ g y :=
        csInf_le hbGlow ⟨y, hy, rfl⟩
      have hdiff := (abs_le.mp (h y (hbound y hy))).1
      linarith
    exact ⟨hsup, hinf⟩
  -- Step 2: the lengths of the steps add up to b - a
  have hlen : ∑ x ∈ P.points.erase b, (P.next x - x) = b - a :=
    t6_0_2 a b P (fun x => x)
  -- Step 3: the upper sum of (sup g + η) over the steps equals upperSum g + η(b - a)
  have hupperEq :
      ∑ x ∈ P.points.erase b, (sSup (g '' Set.Icc x (P.next x)) + η) * (P.next x - x) =
        upperSum g P + η * (b - a) := by
    unfold upperSum
    rw [← hlen, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  -- Step 4: the lower sum of (inf g - η) over the steps equals lowerSum g - η(b - a)
  have hlowerEq :
      ∑ x ∈ P.points.erase b, (sInf (g '' Set.Icc x (P.next x)) - η) * (P.next x - x) =
        lowerSum g P - η * (b - a) := by
    unfold lowerSum
    rw [← hlen, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  -- Step 5: multiply the local upper inequality by the step lengths and add up
  have hupper : upperSum f P ≤ upperSum g P + η * (b - a) := by
    rw [← hupperEq]
    unfold upperSum
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_right (hlocal x hx).1
      (sub_nonneg.mpr (t6_0_1 a b P x hx).2.1.le)
  -- Step 6: multiply the local lower inequality by the step lengths and add up
  have hlower : lowerSum g P - η * (b - a) ≤ lowerSum f P := by
    rw [← hlowerEq]
    unfold lowerSum
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_right (hlocal x hx).2
      (sub_nonneg.mpr (t6_0_1 a b P x hx).2.1.le)
  exact ⟨hupper, hlower⟩
end P_tII_2_4c
alias tII_2_4c := P_tII_2_4c.tII_2_4c

/- II.2.4a: Uniform limits of integrable functions are integrable -/
namespace P_tII_2_4a
lemma sum_gap_key (a b : ℝ) (P : Partition a b) (k : ℝ → ℝ) :
    upperSum k P - lowerSum k P =
      ∑ x ∈ P.points.erase b,
        (sSup (k '' Set.Icc x (P.next x)) - sInf (k '' Set.Icc x (P.next x))) * (P.next x - x) := by
  -- The gap between the two Darboux sums is the sum of the termwise gaps.
  unfold upperSum lowerSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma darbouxs_gap_bound (a b : ℝ) (hab : a ≤ b) (P : Partition a b)
    (f g : ℝ → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hf : BddOn a b f) (hg : BddOn a b g)
    (hclose : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ η) :
    upperSum f P - lowerSum f P ≤
      upperSum g P - lowerSum g P + 2 * η * (b - a) := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  -- On each subinterval, the oscillation of f is at most that of g plus 2η.
  have hterms :
      ∀ x ∈ P.points.erase b,
        (sSup (f '' Set.Icc x (P.next x)) -
          sInf (f '' Set.Icc x (P.next x))) * (P.next x - x) ≤
        (sSup (g '' Set.Icc x (P.next x)) -
          sInf (g '' Set.Icc x (P.next x))) * (P.next x - x) +
          2 * η * (P.next x - x) := by
    intro x hx
    obtain ⟨_, hxP⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, hxn, hnextb, _⟩ := t6_0_1 a b P x hx
    have hax : a ≤ x := (P.subset x hxP).1
    have hxmem : x ∈ Set.Icc x (P.next x) := ⟨le_refl x, hxn.le⟩
    -- Every point of the subinterval lies in [a, b].
    have hIab : ∀ y ∈ Set.Icc x (P.next x), y ∈ Set.Icc a b := by
      intro y hy
      exact ⟨le_trans hax hy.1, le_trans hy.2 hnextb⟩
    have hAne : (f '' Set.Icc x (P.next x)).Nonempty := ⟨f x, ⟨x, hxmem, rfl⟩⟩
    have hBne : (g '' Set.Icc x (P.next x)).Nonempty := ⟨g x, ⟨x, hxmem, rfl⟩⟩
    -- Boundedness of the images on the subinterval.
    have hAb : BddAbove (f '' Set.Icc x (P.next x)) := by
      refine ⟨Kf, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact (abs_le.mp (hKf z (hIab z hz))).2
    have hAg : BddAbove (g '' Set.Icc x (P.next x)) := by
      refine ⟨Kg, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact (abs_le.mp (hKg z (hIab z hz))).2
    have hBg : BddBelow (g '' Set.Icc x (P.next x)) := by
      refine ⟨-Kg, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact (abs_le.mp (hKg z (hIab z hz))).1
    -- The supremum of f is at most the supremum of g plus η.
    have hsup : sSup (f '' Set.Icc x (P.next x)) ≤
        sSup (g '' Set.Icc x (P.next x)) + η := by
      apply csSup_le hAne
      rintro y ⟨z, hz, rfl⟩
      have hgz : g z ≤ sSup (g '' Set.Icc x (P.next x)) :=
        le_csSup hAg ⟨z, hz, rfl⟩
      have hc := abs_le.mp (hclose z (hIab z hz))
      linarith [hc.2]
    -- The infimum of f is at least the infimum of g minus η.
    have hinf : sInf (g '' Set.Icc x (P.next x)) - η ≤
        sInf (f '' Set.Icc x (P.next x)) := by
      apply le_csInf hAne
      rintro y ⟨z, hz, rfl⟩
      have hgz : sInf (g '' Set.Icc x (P.next x)) ≤ g z :=
        csInf_le hBg ⟨z, hz, rfl⟩
      have hc := abs_le.mp (hclose z (hIab z hz))
      linarith [hc.1]
    -- Hence the oscillation of f is at most that of g plus 2η.
    have hwidth :
        sSup (f '' Set.Icc x (P.next x)) - sInf (f '' Set.Icc x (P.next x)) ≤
          sSup (g '' Set.Icc x (P.next x)) - sInf (g '' Set.Icc x (P.next x)) + 2 * η := by
      linarith
    have hd : 0 ≤ P.next x - x := by linarith
    -- Multiply by the (nonnegative) length of the subinterval.
    have hmul := mul_le_mul_of_nonneg_right hwidth hd
    have e : (sSup (g '' Set.Icc x (P.next x)) - sInf (g '' Set.Icc x (P.next x)) + 2 * η) *
        (P.next x - x) =
        (sSup (g '' Set.Icc x (P.next x)) - sInf (g '' Set.Icc x (P.next x))) *
          (P.next x - x) + 2 * η * (P.next x - x) := by
      ring
    linarith [hmul, e]
  -- Sum the termwise bound over the partition.
  have hsum2 := Finset.sum_le_sum hterms
  -- The lengths of the subintervals telescope to b - a.
  have htel :
      (∑ x ∈ P.points.erase b, (P.next x - x)) = b - a := by
    simpa using (t6_0_2 a b P (fun x : ℝ => x))
  have hB :
      (∑ x ∈ P.points.erase b, 2 * η * (P.next x - x)) = 2 * η * (b - a) := by
    rw [← Finset.mul_sum, htel]
  rw [Finset.sum_add_distrib, hB] at hsum2
  rw [sum_gap_key a b P f, sum_gap_key a b P g]
  linarith [hsum2]

theorem tII_2_4a (a b : ℝ) (hab : a ≤ b) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, Integrable a b (F n)) (h : UnifLim (Set.Icc a b) F f) : Integrable a b f := by
  unfold UnifLim at h
  -- Each F n is bounded on [a, b].
  have hF' : ∀ n, BddOn a b (F n) := fun n => by
    have hn := hF n
    unfold Integrable at hn
    exact hn.1
  -- f is bounded, since it is within 1 of a bounded function F N1.
  have hfb : BddOn a b f := by
    obtain ⟨N1, hN1⟩ := h 1 one_pos
    obtain ⟨K, hK⟩ := hF' N1
    refine ⟨K + 1, ?_⟩
    intro x hx
    have h2 := abs_le.mp (hK x hx)
    have h1 := abs_lt.mp (hN1 N1 le_rfl x hx)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- Reduce integrability of f to small upper-lower gaps for some partition.
  refine (t6_1_7 a b hab f hfb).mpr ?_
  intro ε hε
  -- Choose a tolerance η small enough that 2η(b - a) is below ε/2.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (4 * (b - a + 1)) := ⟨_, rfl⟩
  have hden : 0 < 4 * (b - a + 1) := by linarith
  have hne : 4 * (b - a + 1) ≠ 0 := ne_of_gt hden
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε hden
  have hηmul : η * (4 * (b - a + 1)) = ε := by
    rw [hηdef]
    field_simp
  have hsmall : 2 * η * (b - a) < ε / 2 := by
    nlinarith [hηmul, hη]
  -- Uniform closeness of F N to f for some large N.
  obtain ⟨N, hN⟩ := h η hη
  have hclose : ∀ x ∈ Set.Icc a b, |f x - F N x| ≤ η := by
    intro x hx
    have hx' := hN N le_rfl x hx
    rw [abs_sub_comm]
    exact hx'.le
  -- F N has a partition with small gap.
  obtain ⟨P, hP⟩ := (t6_1_7 a b hab (F N) (hF' N)).mp (hF N) (ε / 2) (half_pos hε)
  refine ⟨P, ?_⟩
  -- Transfer the gap estimate from F N to f.
  have hgap := darbouxs_gap_bound a b hab P f (F N) η hη.le hfb (hF' N) hclose
  linarith [hgap, hP, hsmall]
end P_tII_2_4a
alias tII_2_4a := P_tII_2_4a.tII_2_4a

/- II.2.4b: Integral and uniform limit can be exchanged -/
namespace P_tII_2_4b
theorem tII_2_4b (a b : ℝ) (hab : a ≤ b) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, Integrable a b (F n)) (h : UnifLim (Set.Icc a b) F f) : Lim (fun n => integral a b (F n)) (integral a b f) := by
  unfold Lim
  -- The uniform limit is integrable, so all integrals involved are defined.
  have hf : Integrable a b f := tII_2_4a a b hab F f hF h
  -- Restate the uniform convergence hypothesis in unfolded form.
  have hU : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |F n x - f x| < ε := h
  -- The denominator used to scale the error is positive.
  have hden : 0 < b - a + 1 := by linarith
  intro ε hε
  -- Choose a positive uniform error η whose product with the interval length is below ε.
  have key : ∃ η : ℝ, 0 < η ∧ η * (b - a) < ε := by
    refine ⟨ε / (b - a + 1), div_pos hε hden, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨η, heta, hsmall⟩ := key
  -- Uniform convergence gives an index after which the pointwise error is below η.
  obtain ⟨N, hN⟩ := hU η heta
  refine ⟨N, ?_⟩
  intro n hn
  show |integral a b (F n) - integral a b f| < ε
  -- The scalar multiple -f is integrable, with integral equal to -∫f.
  have hneg : Integrable a b (fun x => (-1 : ℝ) * f x) ∧
      integral a b (fun x => (-1 : ℝ) * f x) = (-1 : ℝ) * integral a b f :=
    t6_4_1b a b (-1 : ℝ) hab f hf
  -- The difference F n - f is integrable, and its integral splits as a sum.
  have hadd : Integrable a b (fun x => F n x + (-1 : ℝ) * f x) ∧
      integral a b (fun x => F n x + (-1 : ℝ) * f x) =
        integral a b (F n) + integral a b (fun x => (-1 : ℝ) * f x) :=
    t6_4_1a a b hab (F n) (fun x => (-1 : ℝ) * f x) (hF n) hneg.1
  -- The integral of the difference equals the difference of the integrals.
  have hlin : integral a b (fun x => F n x + (-1 : ℝ) * f x) =
      integral a b (F n) - integral a b f := by
    rw [hadd.2, hneg.2]
    ring
  -- The integral of an absolute value dominates the absolute value of the integral.
  have habs : Integrable a b (fun x => |F n x + (-1 : ℝ) * f x|) ∧
      |integral a b (fun x => F n x + (-1 : ℝ) * f x)| ≤
        integral a b (fun x => |F n x + (-1 : ℝ) * f x|) :=
    t6_4_8 a b hab (fun x => F n x + (-1 : ℝ) * f x) hadd.1
  -- The constant function η is integrable with integral η * (b - a).
  have hconst : Integrable a b (fun _ => η) ∧
      integral a b (fun _ => η) = η * (b - a) :=
    tII_2_0 a b η hab
  -- Pointwise on the interval, the absolute difference is at most η.
  have hbound : ∀ x ∈ Set.Icc a b, |F n x + (-1 : ℝ) * f x| ≤ η := by
    intro x hx
    have hpoint := hN n hn x hx
    have heq : F n x + (-1 : ℝ) * f x = F n x - f x := by ring
    rw [heq]
    exact le_of_lt hpoint
  -- Monotonicity bounds the integral of the absolute difference by the integral of η.
  have horder : integral a b (fun x => |F n x + (-1 : ℝ) * f x|) ≤
      integral a b (fun _ => η) :=
    t6_4_6 a b hab (fun _ => η) (fun x => |F n x + (-1 : ℝ) * f x|) hconst.1 habs.1 hbound
  -- Chain the estimates together to bound the error of the integral.
  calc |integral a b (F n) - integral a b f|
      = |integral a b (fun x => F n x + (-1 : ℝ) * f x)| := by
        rw [hlin]
    _ ≤ integral a b (fun x => |F n x + (-1 : ℝ) * f x|) := habs.2
    _ ≤ integral a b (fun _ => η) := horder
    _ = η * (b - a) := hconst.2
    _ < ε := hsmall
end P_tII_2_4b
alias tII_2_4b := P_tII_2_4b.tII_2_4b

/- II.2.5a: Integrals of close functions are close -/
namespace P_tII_2_5a
theorem tII_2_5a (a b η : ℝ) (hab : a ≤ b) (u v : ℝ → ℝ) (hu : Integrable a b u) (hv : Integrable a b v) (h : ∀ x ∈ Set.Icc a b, |u x - v x| ≤ η) : |integral a b u - integral a b v| ≤ η * (b - a) := by
  -- Scaling v by -1 preserves integrability and gives its integral.
  have hscale := t6_4_1b a b (-1 : ℝ) hab v hv
  -- Record the integral of the scaled function.
  have hvneg : integral a b (fun x => (-1 : ℝ) * v x) = (-1 : ℝ) * integral a b v := hscale.2
  -- Adding u and the scaled function preserves integrability.
  have hadd := t6_4_1a a b hab u (fun x => (-1 : ℝ) * v x) hu hscale.1
  -- Name the difference function and record its integrability.
  let w : ℝ → ℝ := fun x => u x + (-1 : ℝ) * v x
  have hw : Integrable a b w := by
    simpa [w] using hadd.1
  -- Express the difference of the integrals as the integral of w.
  have hdiff : integral a b u - integral a b v = integral a b w := by
    calc
      integral a b u - integral a b v =
          integral a b u + (-1 : ℝ) * integral a b v := by ring
      _ = integral a b u + integral a b (fun x => (-1 : ℝ) * v x) := by
        rw [← hvneg]
      _ = integral a b w := by
        simpa [w] using hadd.2.symm
  -- The pointwise difference function is bounded by η in absolute value.
  have hwbound : ∀ x ∈ Set.Icc a b, |w x| ≤ η := by
    intro x hx
    simpa [w, sub_eq_add_neg] using h x hx
  -- The absolute value of w is integrable and bounds the absolute integral.
  have habsw := t6_4_8 a b hab w hw
  have hwabs : Integrable a b (fun x => |w x|) := habsw.1
  have habsbound : |integral a b w| ≤ integral a b (fun x => |w x|) := habsw.2
  -- The constant function η is integrable on the interval.
  have hconst := tII_2_0 a b η hab
  -- Compare |w| with the constant function η.
  have hmono : integral a b (fun x => |w x|) ≤ integral a b (fun _ => η) :=
    t6_4_6 a b hab (fun _ => η) (fun x => |w x|) hconst.1 hwabs hwbound
  -- Combine the absolute-integral bound, comparison, and constant integral.
  calc
    |integral a b u - integral a b v| = |integral a b w| := by rw [hdiff]
    _ ≤ integral a b (fun x => |w x|) := habsbound
    _ ≤ integral a b (fun _ => η) := hmono
    _ = η * (b - a) := hconst.2
end P_tII_2_5a
alias tII_2_5a := P_tII_2_5a.tII_2_5a

/- II.2.5b: A function with continuous derivative as an integral -/
namespace P_tII_2_5b
theorem tII_2_5b (a b : ℝ) (hab : a < b) (F f : ℝ → ℝ) (hd : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) F x (f x)) (hc : ContOn (Set.Icc a b) f) (x : ℝ) (hx : x ∈ Set.Icc a b) : Integrable a x f ∧ F x = F a + integral a x f := by
  by_cases hxa : x = a
  · -- The case x = a: the interval is degenerate, so the integral is zero.
    rw [hxa]
    exact ⟨(t6_4_5e a f).1, by rw [(t6_4_5e a f).2, add_zero]⟩
  · -- Since x is in [a,b] and x ≠ a, we have a < x.
    have hax : a < x := lt_of_le_of_ne hx.1 (fun h => hxa h.symm)
    -- Every point of [a,x] lies in [a,b].
    have hsub : Set.Icc a x ⊆ Set.Icc a b := by
      intro y hy
      exact ⟨hy.1, le_trans hy.2 hx.2⟩
    -- f is continuous on [a,x], as a restriction of its continuity on [a,b].
    have hcx : ContOn (Set.Icc a x) f := by
      intro y hy
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a x) hsub f y (f y)).1
        (hc y (hsub hy))
    -- f is integrable on [a,x], since it is continuous there.
    have hix : Integrable a x f := t6_1_9 a x hax.le f hcx
    -- F is continuous on [a,x]: F is differentiable at each point of [a,b], hence continuous there, and this restricts to [a,x].
    have hFx : ContOn (Set.Icc a x) F := by
      intro y hy
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a x) hsub F y (F y)).1
        (t4_1_2 (Set.Icc a b) F y (f y) (hd y (hsub hy)))
    -- F has derivative f on the open interval (a,x), by restriction from [a,b].
    have hdx : ∀ y ∈ Set.Ioo a x, HasDer (Set.Icc a x) F y (f y) := by
      intro y hy
      have hybig : y ∈ Set.Icc a b :=
        ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a x) hsub F y (f y)).2
        (hd y hybig)
    -- The fundamental theorem of calculus gives the integral over [a,x].
    have hFTC : integral a x f = F x - F a :=
      t6_5_1 a x hax f F hix hFx hdx
    -- Rearranging gives the required identity.
    exact ⟨hix, by linarith [hFTC]⟩
end P_tII_2_5b
alias tII_2_5b := P_tII_2_5b.tII_2_5b

/- II.2.5: Derivative and uniform limit can be exchanged -/
namespace P_tII_2_5
theorem hasDer_add_const_aux (I : Set ℝ) (G : ℝ → ℝ) (c x d : ℝ) (h : HasDer I G x d) :
    HasDer I (fun t => c + G t) x d := by
  -- Adding a constant does not change difference quotients, so the derivative is unchanged.
  unfold HasDer FunLim at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hG⟩ := h ε hε
  refine ⟨δ, hδ, fun y hy hne hd => ?_⟩
  have e : (c + G y - (c + G x)) / (y - x) = (G y - G x) / (y - x) := by ring
  show |(c + G y - (c + G x)) / (y - x) - d| < ε
  rw [e]
  exact hG y hy hne hd

theorem tII_2_5 (a b : ℝ) (hab : a < b) (F F' : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hd : ∀ n, ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) (F n) x (F' n x)) (hc : ∀ n, ContOn (Set.Icc a b) (F' n)) (hg : UnifLim (Set.Icc a b) F' g) (l : ℝ) (hl : Lim (fun n => F n a) l) : ∃ f, UnifLim (Set.Icc a b) F f ∧ ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) f x (g x) := by
  -- The uniform limit g of the derivatives F' n is continuous.
  have hcontg : ContOn (Set.Icc a b) g := tII_2_1 (Set.Icc a b) F' g hc hg
  -- g is integrable on [a, b], since it is continuous there.
  have hgint : Integrable a b g := t6_1_9 a b hab.le g hcontg
  -- The length b - a is positive.
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : b - a ≠ 0 := hba.ne'
  -- Multiplying ε / (2(b - a)) by (b - a) gives ε / 2.
  have hwidth : ∀ ε : ℝ, ε / (2 * (b - a)) * (b - a) = ε / 2 := by
    intro ε
    field_simp <;> ring
  refine ⟨fun x => l + integral a x g, ?_, ?_⟩
  · -- Show F n → f uniformly on [a, b].
    intro ε hε
    -- The tolerance η = ε / (2(b - a)) is positive.
    have hηpos : 0 < ε / (2 * (b - a)) := div_pos hε (by linarith)
    -- The initial values F n a converge to l with error ε/2.
    obtain ⟨N0, hN0⟩ := hl (ε / 2) (by linarith)
    -- The derivatives F' n are within η of g for large n.
    obtain ⟨N1, hN1⟩ := hg (ε / (2 * (b - a))) hηpos
    refine ⟨max N0 N1, fun n hn x hx => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_max_left N0 N1) hn
    have hn1 : N1 ≤ n := le_trans (le_max_right N0 N1) hn
    -- The initial error is below ε/2.
    have hbase : |F n a - l| < ε / 2 := hN0 n hn0
    -- Integrating the derivative gives F n x = F n a + ∫_a^x F' n.
    have hstep := tII_2_5b a b hab (F n) (F' n) (hd n) (hc n) x hx
    have hFnInt : Integrable a x (F' n) := hstep.1
    have hFnEq : F n x = F n a + integral a x (F' n) := hstep.2
    have hax : a ≤ x := hx.1
    -- g is continuous on the shorter interval [a, x].
    have hcax : ContOn (Set.Icc a x) g := by
      intro y hy
      have hyab : y ∈ Set.Icc a b := ⟨hy.1, le_trans hy.2 hx.2⟩
      exact (t4_1_0m (Set.Icc a b) (Set.Icc a x)
        (by
          intro y' hy'
          exact ⟨hy'.1, le_trans hy'.2 hx.2⟩)
        g y 0).1 (hcontg y hyab)
    have hgax : Integrable a x g := t6_1_9 a x hax g hcax
    -- On [a, x], F' n is within η of g.
    have hbound : ∀ y ∈ Set.Icc a x, |F' n y - g y| ≤ ε / (2 * (b - a)) := by
      intro y hy
      exact le_of_lt (hN1 n hn1 y ⟨hy.1, le_trans hy.2 hx.2⟩)
    -- Hence the integrals differ by at most η (x - a).
    have hcomp := tII_2_5a a x (ε / (2 * (b - a))) hax (F' n) g hFnInt hgax hbound
    -- Since x - a ≤ b - a, this is at most η (b - a) = ε / 2.
    have hmono : ε / (2 * (b - a)) * (x - a) ≤ ε / (2 * (b - a)) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) hηpos.le
    have hD : |integral a x (F' n) - integral a x g| ≤ ε / 2 := by
      have := hwidth ε
      linarith
    -- Split F n x - f x into the initial error plus the integral error.
    have hfin : |F n x - (l + integral a x g)| < ε := by
      have e : F n x - (l + integral a x g)
          = (F n a - l) + (integral a x (F' n) - integral a x g) := by
        rw [hFnEq]; ring
      rw [e]
      have h1 := abs_add_le (F n a - l) (integral a x (F' n) - integral a x g)
      linarith
    exact hfin
  · -- The derivative of f is g, since f differs from ∫_a^x g by a constant.
    intro x hx
    exact hasDer_add_const_aux (Set.Icc a b) (fun t => integral a t g) l x (g x)
      (t6_5_6b a b hab g hgint x hx (hcontg x hx))
end P_tII_2_5
alias tII_2_5 := P_tII_2_5.tII_2_5

/- II.2.6: Abel's lemma on power series -/
namespace P_tII_2_6
theorem tII_2_6 (c : ℕ → ℝ) (x₁ x : ℝ) (h : Conv (fun n => c n * x₁ ^ n)) (hx : |x| < |x₁|) : AbsConv (fun n => c n * x ^ n) := by
  -- Set up the ratio q = |x| / |x₁| and the sequence u n = c n * x₁ ^ n.
  let q : ℝ := |x| / |x₁|
  let u : ℕ → ℝ := fun n => c n * x₁ ^ n

  -- |x₁| is strictly positive, since |x| is nonnegative and below it.
  have hx₁pos : 0 < |x₁| :=
    lt_of_le_of_lt (abs_nonneg x) hx

  -- The ratio q is nonnegative.
  have hqnonneg : 0 ≤ q := by
    dsimp only [q]
    positivity

  -- The ratio q is strictly less than one, since |x| < |x₁|.
  have hq_lt : q < 1 := by
    dsimp only [q]
    rw [div_lt_iff₀ hx₁pos, one_mul]
    exact hx

  -- Hence |q| < 1, so the geometric series converges.
  have hqabs : |q| < 1 := by
    rw [abs_of_nonneg hqnonneg]
    exact hq_lt

  have hgeom : Conv (fun n => q ^ n) :=
    ⟨1 / (1 - q), tII_1_6a q hqabs⟩

  -- The terms c n * x₁ ^ n of the convergent series tend to zero.
  have hu_lim : Lim u 0 :=
    tII_1_2 (fun n => c n * x₁ ^ n) h

  -- Pick N so that |c n * x₁ ^ n| < 1 for all n ≥ N.
  obtain ⟨N, hN⟩ := hu_lim 1 (by norm_num)

  -- Identity: |c n * x ^ n| = |c n * x₁ ^ n| * q ^ n.
  have hfactor (n : ℕ) :
      |c n * x ^ n| = |c n * x₁ ^ n| * q ^ n := by
    have hpow : |x₁| ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hx₁pos)
    have key : |x₁| ^ n * (|x| ^ n / |x₁| ^ n) = |x| ^ n := by
      field_simp
    dsimp only [q]
    rw [abs_mul, abs_mul, abs_pow, abs_pow, div_pow, mul_assoc, key]

  -- For n ≥ N, the terms |c n * x ^ n| are bounded by q ^ n.
  have hcompare : ∀ n ≥ N, 0 ≤ |c n * x ^ n| ∧ |c n * x ^ n| ≤ q ^ n := by
    intro n hn
    -- The term |c n * x₁ ^ n| is below 1 for n ≥ N.
    have hsmall : |c n * x₁ ^ n| < 1 := by
      have ht : |u n - 0| < 1 := hN n hn
      rw [sub_zero] at ht
      exact ht
    constructor
    · exact abs_nonneg _
    · calc
        |c n * x ^ n| = |c n * x₁ ^ n| * q ^ n := hfactor n
        _ ≤ 1 * q ^ n :=
          mul_le_mul_of_nonneg_right (le_of_lt hsmall) (pow_nonneg hqnonneg n)
        _ = q ^ n := one_mul _

  -- Comparison with the geometric series gives absolute convergence.
  change Conv (fun n => |c n * x ^ n|)
  exact tII_1_9 (fun n => |c n * x ^ n|) (fun n => q ^ n) N hcompare hgeom
end P_tII_2_6
alias tII_2_6 := P_tII_2_6.tII_2_6

/- II.2.7: The radius of convergence exists -/
namespace P_tII_2_7
theorem tII_2_7 (c : ℕ → ℝ) : (∀ x : ℝ, AbsConv (fun n => c n * x ^ n)) ∨ ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, |x| < R → AbsConv (fun n => c n * x ^ n)) ∧ ∀ x : ℝ, R < |x| → ¬ Conv (fun n => c n * x ^ n) := by
  let S : Set ℝ := {r | 0 ≤ r ∧ Conv (fun n => c n * r ^ n)}

  -- The series at zero has partial sums eventually equal to its first term.
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, c k * (0 : ℝ) ^ k) = c 0 := by
    intro n
    induction n with
    | zero =>
        intro hn
        omega
    | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        by_cases h : n = 0
        · subst n
          simp
        · have hn' : 1 ≤ n := by omega
          rw [ih hn', zero_pow h, mul_zero, add_zero]

  -- In particular, the series at zero converges.
  have hzero : Conv (fun n => c n * (0 : ℝ) ^ n) := by
    refine ⟨c 0, ?_⟩
    change Lim (fun n => ∑ k ∈ Finset.range n, c k * (0 : ℝ) ^ k) (c 0)
    intro ε hε
    refine ⟨1, ?_⟩
    intro n hn
    show |(∑ k ∈ Finset.range n, c k * (0 : ℝ) ^ k) - c 0| < ε
    rw [hsum n hn, sub_self, abs_zero]
    exact hε

  -- Thus zero belongs to the set used to define the radius.
  have hzmem : (0 : ℝ) ∈ S := by
    change 0 ≤ (0 : ℝ) ∧ Conv (fun n => c n * (0 : ℝ) ^ n)
    exact ⟨le_rfl, hzero⟩

  by_cases hb : BddAbove S
  · -- In the bounded case, take the supremum of the convergence radii.
    let R : ℝ := sSup S

    -- The supremum is nonnegative because zero belongs to the set.
    have hRnonneg : 0 ≤ R := by
      dsimp [R]
      exact le_csSup hb hzmem

    -- Every point strictly inside the radius gives absolute convergence.
    have hinside : ∀ x : ℝ, |x| < R → AbsConv (fun n => c n * x ^ n) := by
      intro x hx
      have hex : ∃ r, r ∈ S ∧ |x| < r := by
        by_contra h
        have hall : ∀ r ∈ S, r ≤ |x| := by
          intro r hr
          by_contra hle
          exact h ⟨r, hr, not_le.mp hle⟩
        have hR : R ≤ |x| := by
          dsimp [R]
          exact csSup_le ⟨0, hzmem⟩ hall
        exact (not_le_of_gt hx) hR
      rcases hex with ⟨r, hr, hxr⟩
      have hlt : |x| < |r| := by
        simpa [abs_of_nonneg hr.1] using hxr
      exact tII_2_6 c r x hr.2 hlt

    -- Convergence beyond the radius would force a larger member of the set.
    have houtside : ∀ x : ℝ, R < |x| → ¬ Conv (fun n => c n * x ^ n) := by
      intro x hx hconv
      let y : ℝ := (R + |x|) / 2
      have hyR : R < y := by
        dsimp [y]
        linarith
      have hyx : y < |x| := by
        dsimp [y]
        linarith
      have hy0 : 0 ≤ y := by
        dsimp [y]
        linarith
      have hsmall : |y| < |x| := by
        rw [abs_of_nonneg hy0]
        exact hyx
      have hyabs : AbsConv (fun n => c n * y ^ n) :=
        tII_2_6 c x y hconv hsmall
      have hyconv : Conv (fun n => c n * y ^ n) :=
        tII_1_15 _ hyabs
      have hymem : y ∈ S := by
        change 0 ≤ y ∧ Conv (fun n => c n * y ^ n)
        exact ⟨hy0, hyconv⟩
      have hyR' : y ≤ R := by
        dsimp [R]
        exact le_csSup hb hymem
      linarith

    exact Or.inr ⟨R, hRnonneg, hinside, houtside⟩
  · -- If the set is unbounded, a larger convergence point works for every x.
    apply Or.inl
    intro x
    have hlarge : ∀ b : ℝ, ∃ r, r ∈ S ∧ b < r := by
      intro b
      by_contra h
      apply hb
      refine ⟨b, ?_⟩
      intro r hr
      have hn : ¬ b < r := by
        intro hlt
        exact h ⟨r, hr, hlt⟩
      exact le_of_not_gt hn
    obtain ⟨r, hr, hxr⟩ := hlarge |x|
    have hlt : |x| < |r| := by
      simpa [abs_of_nonneg hr.1] using hxr
    exact tII_2_6 c r x hr.2 hlt
end P_tII_2_7
alias tII_2_7 := P_tII_2_7.tII_2_7

/- II.2.8a: The quotients of the terms of a power series -/
namespace P_tII_2_8a
theorem tII_2_8a (c : ℕ → ℝ) (h0 : ∀ n, c n ≠ 0) (R : ℝ) (hR0 : 0 < R) (hR : Lim (fun n => |c n / c (n + 1)|) R) (x : ℝ) (hx : x ≠ 0) : Lim (fun n => |c (n + 1) * x ^ (n + 1) / (c n * x ^ n)|) (|x| / R) := by
  -- The coefficient quotient |c n / c (n+1)| tends to R.
  have hcoeff : Filter.Tendsto (fun n => |c n / c (n + 1)|) Filter.atTop (nhds R) :=
    (tII_1_0 (fun n => |c n / c (n + 1)|) R).mp hR
  -- Each term of the series quotient equals |x| divided by the coefficient quotient.
  have hterm (n : ℕ) :
      |c (n + 1) * x ^ (n + 1) / (c n * x ^ n)| =
        |x| / |c n / c (n + 1)| := by
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
    have hraw :
        c (n + 1) * x ^ (n + 1) / (c n * x ^ n) =
          x * (c (n + 1) / c n) := by
      rw [pow_succ]
      field_simp [h0 n, hxn] <;> ring
    have hratio :
        c (n + 1) / c n = (c n / c (n + 1))⁻¹ := by
      field_simp [h0 n, h0 (n + 1)] <;> ring
    calc
      |c (n + 1) * x ^ (n + 1) / (c n * x ^ n)| =
          |x * (c (n + 1) / c n)| := by rw [hraw]
      _ = |x| / |c n / c (n + 1)| := by
        rw [abs_mul, hratio]
        simp [abs_inv, div_eq_mul_inv]
  -- The constant |x| divided by the convergent quotient tends to |x| / R.
  have hdiv : Filter.Tendsto (fun n => |x| / |c n / c (n + 1)|) Filter.atTop (nhds (|x| / R)) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => |x|) Filter.atTop (nhds |x|) :=
      tendsto_const_nhds
    exact hconst.div hcoeff hR0.ne'
  -- Convert the sequential limit back to the epsilon definition.
  have hlim : Lim (fun n => |x| / |c n / c (n + 1)|) (|x| / R) :=
    (tII_1_0 (fun n => |x| / |c n / c (n + 1)|) (|x| / R)).mpr hdiv
  -- Unfold the goal and use the epsilon-N property of the quotient sequence.
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  show |(|c (n + 1) * x ^ (n + 1) / (c n * x ^ n)|) - |x| / R| < ε
  rw [hterm n]
  exact h1
end P_tII_2_8a
alias tII_2_8a := P_tII_2_8a.tII_2_8a

/- II.2.8: The radius of convergence by quotients -/
namespace P_tII_2_8
theorem tII_2_8 (c : ℕ → ℝ) (h0 : ∀ n, c n ≠ 0) (R : ℝ) (hR0 : 0 < R) (hR : Lim (fun n => |c n / c (n + 1)|) R) : (∀ x : ℝ, |x| < R → AbsConv (fun n => c n * x ^ n)) ∧ ∀ x : ℝ, R < |x| → ¬ Conv (fun n => c n * x ^ n) := by
  -- The absolute series at zero has partial sums equal to its first term from index one onward.
  have hz : AbsConv (fun n => c n * (0 : ℝ) ^ n) := by
    have hsum : ∀ n, (∑ k ∈ Finset.range (n + 1), |c k * (0 : ℝ) ^ k|) = |c 0| := by
      intro n
      induction n with
      | zero =>
          simp
      | succ n ih =>
          change (∑ k ∈ Finset.range ((n + 1) + 1), |c k * (0 : ℝ) ^ k|) = |c 0|
          rw [Finset.sum_range_succ, ih]
          simp
    refine ⟨|c 0|, ?_⟩
    intro ε hε
    refine ⟨1, ?_⟩
    intro n hn
    cases n with
    | zero =>
        omega
    | succ m =>
        have hm := hsum m
        show abs ((∑ k ∈ Finset.range (m + 1), abs (c k * (0 : ℝ) ^ k)) - abs (c 0)) < ε
        rw [hm]
        simpa using hε
  constructor
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact hz
    · -- For nonzero x, the quotient limit gives the ratio-test limit.
      have hlim : Lim (fun n => |(c (n + 1) * x ^ (n + 1)) / (c n * x ^ n)|) (|x| / R) :=
        tII_2_8a c h0 R hR0 hR x hx0
      -- Each term of the power series is nonzero.
      have hterms : ∀ n, c n * x ^ n ≠ 0 := by
        intro n
        exact mul_ne_zero (h0 n) (pow_ne_zero n hx0)
      -- The quotient limit is strictly below one.
      have hq : |x| / R < 1 := by
        apply (div_lt_iff₀ hR0).2
        simpa using hx
      -- Apply the ratio test.
      have htest := tII_1_13 (fun n => c n * x ^ n) hterms (|x| / R) hlim
      exact htest.1 hq
  · intro x hx
    -- Outside the radius, x is nonzero.
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      have hneg : R < 0 := by
        simpa using hx
      linarith
    -- The quotient limit is strictly above one.
    have hq : 1 < |x| / R := by
      apply (lt_div_iff₀ hR0).2
      simpa using hx
    -- Apply the divergence part of the ratio test.
    have hlim : Lim (fun n => |(c (n + 1) * x ^ (n + 1)) / (c n * x ^ n)|) (|x| / R) :=
      tII_2_8a c h0 R hR0 hR x hx0
    have hterms : ∀ n, c n * x ^ n ≠ 0 := by
      intro n
      exact mul_ne_zero (h0 n) (pow_ne_zero n hx0)
    have htest := tII_1_13 (fun n => c n * x ^ n) hterms (|x| / R) hlim
    exact htest.2 hq
end P_tII_2_8
alias tII_2_8 := P_tII_2_8.tII_2_8

/- II.2.8b: The n-th roots of the terms of a power series -/
namespace P_tII_2_8b
theorem tII_2_8b (c : ℕ → ℝ) (l : ℝ) (hl : Lim (fun n : ℕ => |c n| ^ (1 / (n : ℝ))) l) (x : ℝ) : Lim (fun n : ℕ => |c n * x ^ n| ^ (1 / (n : ℝ))) (l * |x|) := by
  unfold Lim at hl ⊢
  -- For n ≥ 1, the n-th root of |x|^n equals |x|.
  have hpow : ∀ n : ℕ, 1 ≤ n → (|x| ^ n) ^ (1 / (n : ℝ)) = |x| := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact ne_of_gt hpos
    have hexp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      field_simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x), hexp, Real.rpow_one]
  -- For n ≥ 1, the n-th root of |c n * x^n| factors as |c n|^(1/n) * |x|.
  have hfactor : ∀ n : ℕ, 1 ≤ n →
      |c n * x ^ n| ^ (1 / (n : ℝ)) = (|c n| ^ (1 / (n : ℝ))) * |x| := by
    intro n hn
    rw [abs_mul, abs_pow, Real.mul_rpow (abs_nonneg (c n)) (pow_nonneg (abs_nonneg x) n),
      hpow n hn]
  intro ε hε
  -- Choose the tolerance ε / (|x| + 1) for the n-th roots of |c n|.
  have hxpos : 0 < |x| + 1 := by positivity
  have hδ : 0 < ε / (|x| + 1) := div_pos hε hxpos
  obtain ⟨N, hN⟩ := hl (ε / (|x| + 1)) hδ
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnear : |(|c n| ^ (1 / (n : ℝ))) - l| < ε / (|x| + 1) :=
    hN n (le_trans (le_max_left N 1) hn)
  -- Multiplying the tolerance back by |x| + 1 gives exactly ε.
  have hδeq : ε / (|x| + 1) * (|x| + 1) = ε := by
    field_simp
  have key := mul_lt_mul_of_pos_right hnear hxpos
  rw [hδeq] at key
  -- Hence the error times |x| is below ε.
  have hprod : |(|c n| ^ (1 / (n : ℝ))) - l| * |x| < ε := by
    nlinarith [key, abs_nonneg ((|c n| ^ (1 / (n : ℝ))) - l), abs_nonneg x]
  -- Rewrite the target term as |a - l| * |x| and conclude.
  dsimp only
  rw [hfactor n hn1]
  have heq : (|c n| ^ (1 / (n : ℝ))) * |x| - l * |x|
      = ((|c n| ^ (1 / (n : ℝ))) - l) * |x| := by
    ring
  rw [heq, abs_mul, abs_of_nonneg (abs_nonneg x)]
  exact hprod
end P_tII_2_8b
alias tII_2_8b := P_tII_2_8b.tII_2_8b

/- II.2.8c: The radius of convergence by n-th roots -/
namespace P_tII_2_8c
theorem tII_2_8c (c : ℕ → ℝ) (l : ℝ) (hl : Lim (fun n : ℕ => |c n| ^ (1 / (n : ℝ))) l) : (l = 0 → ∀ x : ℝ, AbsConv (fun n => c n * x ^ n)) ∧ (0 < l → (∀ x : ℝ, |x| < 1 / l → AbsConv (fun n => c n * x ^ n)) ∧ ∀ x : ℝ, 1 / l < |x| → ¬ Conv (fun n => c n * x ^ n)) := by
  constructor
  · intro hz x
    -- The n-th roots have limit zero.
    have hroot : Lim (fun n : ℕ => |c n * x ^ n| ^ (1 / (n : ℝ))) 0 := by
      simpa [hz] using tII_2_8b c l hl x
    -- The root-test limit is less than one.
    have hlt : (0 : ℝ) < 1 := by norm_num
    -- The series converges absolutely.
    exact (tII_1_14 (fun n : ℕ => c n * x ^ n) 0 hroot).1 hlt
  · intro hlpos
    constructor
    · intro x hx
      -- The root limit for these terms is l times |x|.
      have hroot : Lim (fun n : ℕ => |c n * x ^ n| ^ (1 / (n : ℝ))) (l * |x|) :=
        tII_2_8b c l hl x
      -- The radius inequality gives a root limit less than one.
      have hmul : |x| * l < 1 := (lt_div_iff₀ hlpos).mp hx
      have hlt : l * |x| < 1 := by nlinarith [hmul]
      -- The root test gives absolute convergence.
      exact (tII_1_14 (fun n : ℕ => c n * x ^ n) (l * |x|) hroot).1 hlt
    · intro x hx
      -- The root limit for these terms is l times |x|.
      have hroot : Lim (fun n : ℕ => |c n * x ^ n| ^ (1 / (n : ℝ))) (l * |x|) :=
        tII_2_8b c l hl x
      -- Being outside the radius gives a root limit greater than one.
      have hmul : (1 : ℝ) < |x| * l := (div_lt_iff₀ hlpos).mp hx
      have hgt : (1 : ℝ) < l * |x| := by nlinarith [hmul]
      -- The root test rules out convergence.
      exact (tII_1_14 (fun n : ℕ => c n * x ^ n) (l * |x|) hroot).2 hgt
end P_tII_2_8c
alias tII_2_8c := P_tII_2_8c.tII_2_8c

/- II.2.8d: Power series that converge only at the centre -/
namespace P_tII_2_8d
theorem tII_2_8d (c : ℕ → ℝ) (hl : LimTop (fun n : ℕ => |c n| ^ (1 / (n : ℝ)))) (x : ℝ) (hx : x ≠ 0) : ¬ Conv (fun n => c n * x ^ n) := by
  intro hconv
  -- The terms of a convergent series tend to zero.
  have hlim : Lim (fun n => c n * x ^ n) 0 :=
    tII_1_2 (fun n => c n * x ^ n) hconv
  -- Eventually, the absolute values of the terms are less than one half.
  obtain ⟨Nlim, hsmall⟩ := hlim (1 / 2) (by norm_num)
  -- Eventually, the coefficient roots exceed the reciprocal of |x|.
  obtain ⟨Nroot, hroot⟩ := hl (1 / |x|)
  -- Basic facts about |x|.
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hxne : |x| ≠ 0 := ne_of_gt hxabs
  -- Choose an index that is large enough for both bounds and is positive.
  obtain ⟨n, hnroot, hnlim, hnpos⟩ : ∃ n : ℕ, n ≥ Nroot ∧ n ≥ Nlim ∧ 0 < n :=
    ⟨max Nroot (max Nlim 1), by omega, by omega, by omega⟩
  -- The coefficient root at this index exceeds the reciprocal of |x|.
  have hrootn : 1 / |x| < |c n| ^ (1 / (n : ℝ)) :=
    hroot n hnroot
  -- Raising both sides to the positive index preserves the strict inequality.
  have hpow : (1 / |x|) ^ n < (|c n| ^ (1 / (n : ℝ))) ^ n :=
    pow_lt_pow_left₀ hrootn (le_of_lt (one_div_pos.mpr hxabs)) (by omega)
  -- Raising the coefficient root to the n-th power recovers |c n|.
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnreal : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hrec : (|c n| ^ (1 / (n : ℝ))) ^ n = |c n| := by
    have hexp : (1 / (n : ℝ)) * (n : ℝ) = 1 := by
      field_simp
    calc
      (|c n| ^ (1 / (n : ℝ))) ^ n
          = (|c n| ^ (1 / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = |c n| ^ ((1 / (n : ℝ)) * (n : ℝ)) := by
          rw [Real.rpow_mul (abs_nonneg (c n))]
      _ = |c n| := by
          rw [hexp, Real.rpow_one]
  -- Rewrite the bound so that it reads (1/|x|)^n < |c n|.
  rw [hrec] at hpow
  -- Multiplying by |x|^n turns the reciprocal power into one.
  have hprod : (1 / |x|) ^ n * |x| ^ n = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hxne, one_pow]
  -- Hence the absolute value of the term exceeds one.
  have hterm : 1 < |c n * x ^ n| := by
    calc
      1 = (1 / |x|) ^ n * |x| ^ n := hprod.symm
      _ < |c n| * |x| ^ n :=
          mul_lt_mul_of_pos_right hpow (pow_pos hxabs n)
      _ = |c n * x ^ n| := by rw [abs_mul, abs_pow]
  -- The eventual bound says this term is below one half, a contradiction.
  have hterm_small : |c n * x ^ n - 0| < 1 / 2 := hsmall n hnlim
  rw [sub_zero] at hterm_small
  linarith
end P_tII_2_8d
alias tII_2_8d := P_tII_2_8d.tII_2_8d

/- II.2.9: Power series converge uniformly inside -/
namespace P_tII_2_9
theorem tII_2_9 (c : ℕ → ℝ) (R r : ℝ) (hr : 0 ≤ r) (hrR : r < R) (f : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) : UnifLim (Set.Icc (-r) r) (fun n x => ∑ k ∈ Finset.range n, c k * x ^ k) f := by
  -- Pick a point x₁ = (r + R) / 2 strictly between r and R.
  have hmid : r < (r + R) / 2 ∧ (r + R) / 2 < R := by
    constructor <;> linarith
  -- The point x₁ lies inside the convergence radius, so the series converges there.
  have hx1 : |(r + R) / 2| < R := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hconv : Conv (fun n => c n * ((r + R) / 2) ^ n) :=
    ⟨f ((r + R) / 2), hf _ hx1⟩
  -- Since |r| < |x₁|, the series is absolutely convergent at r.
  have hlt : |r| < |(r + R) / 2| := by
    rw [abs_of_nonneg hr, abs_of_nonneg (by linarith)]
    linarith
  have habs : AbsConv (fun n => c n * r ^ n) :=
    tII_2_6 c ((r + R) / 2) r hconv hlt
  -- The majorant series ∑ |c n * r^n| converges, which is exactly AbsConv.
  have hmajor : Conv (fun n => |c n * r ^ n|) := habs
  -- Each term on the interval is bounded by the majorant term.
  have hbound : ∀ n, ∀ x ∈ Set.Icc (-r) r, |c n * x ^ n| ≤ |c n * r ^ n| := by
    intro n x hx
    have hxabs : |x| ≤ r := abs_le.mpr ⟨hx.1, hx.2⟩
    calc
      |c n * x ^ n| = |c n| * |x| ^ n := by rw [abs_mul, abs_pow]
      _ ≤ |c n| * r ^ n := by gcongr
      _ = |c n * r ^ n| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hr n)]
  -- The Weierstrass-type theorem gives a uniform limit g on the interval.
  obtain ⟨_, g, hg⟩ :=
    tII_2_3 (Set.Icc (-r) r) (fun n x => c n * x ^ n)
      (fun n => |c n * r ^ n|) hmajor hbound
  have hg' : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (-r) r,
      |(∑ k ∈ Finset.range n, c k * x ^ k) - g x| < ε := hg
  -- On the interval, the pointwise limit g agrees with f, by uniqueness of limits.
  have hgf : ∀ x ∈ Set.Icc (-r) r, g x = f x := by
    intro x hx
    have hxR : |x| < R := lt_of_le_of_lt (abs_le.mpr ⟨hx.1, hx.2⟩) hrR
    have hlim : Lim (fun n => ∑ k ∈ Finset.range n, c k * x ^ k) (g x) := by
      intro ε hε
      obtain ⟨N, hN⟩ := hg' ε hε
      exact ⟨N, fun n hn => hN n hn x hx⟩
    have hf' : Lim (fun n => ∑ k ∈ Finset.range n, c k * x ^ k) (f x) := hf x hxR
    exact t2_2_6 _ _ _ hlim hf'
  -- Conclude the uniform convergence of the partial sums to f.
  unfold UnifLim
  intro ε hε
  obtain ⟨N, hN⟩ := hg' ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  have heq := hgf x hx
  rw [← heq]
  exact hN n hn x hx
end P_tII_2_9
alias tII_2_9 := P_tII_2_9.tII_2_9

/- II.2.9c: Sums of power series are continuous -/
namespace P_tII_2_9c
theorem tII_2_9c (c : ℕ → ℝ) (R : ℝ) (f : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) : ContOn (Set.Ioo (-R) R) f := by
  -- Fix a point x₀ in the open interval and show f is continuous there.
  intro x₀ hx₀
  -- The point lies strictly inside the radius of convergence.
  have hx₀R : |x₀| < R := by
    apply abs_lt.mpr
    exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  -- Choose a radius r strictly between |x₀| and R.
  obtain ⟨r, hxr, hrR⟩ := exists_between hx₀R
  -- The chosen radius is nonnegative.
  have hr0 : 0 ≤ r := by
    linarith [abs_nonneg x₀]
  -- The partial sums converge uniformly on the closed interval [-r, r].
  have hunif :
      UnifLim (Set.Icc (-r) r)
        (fun n x => ∑ k ∈ Finset.range n, c k * x ^ k) f :=
    tII_2_9 c R r hr0 hrR f hf
  -- Each partial sum is a polynomial, hence continuous on [-r, r].
  have hpolys :
      ∀ n, ContOn (Set.Icc (-r) r)
        (fun x => ∑ k ∈ Finset.range n, c k * x ^ k) := by
    intro n y hy ε hε
    have hpoly : Continuous (fun x : ℝ => ∑ k ∈ Finset.range n, c k * x ^ k) := by
      fun_prop
    obtain ⟨δ, hδ, hbound⟩ :=
      (Metric.continuousAt_iff.mp hpoly.continuousAt) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro z _hz hzy
    have hdist : dist z y < δ := by
      simpa [Real.dist_eq] using hzy
    have hval := hbound hdist
    simpa [Real.dist_eq] using hval
  -- A uniform limit of continuous functions is continuous on [-r, r].
  have hcont : ContOn (Set.Icc (-r) r) f :=
    tII_2_1 (Set.Icc (-r) r)
      (fun n x => ∑ k ∈ Finset.range n, c k * x ^ k) f hpolys hunif
  -- The point x₀ belongs to [-r, r].
  have hx₀I : x₀ ∈ Set.Icc (-r) r := by
    rw [Set.mem_Icc]
    exact abs_le.mp (le_of_lt hxr)
  -- Now prove the ε-δ condition at x₀ on the open interval.
  intro ε hε
  -- Continuity of f on [-r, r] at x₀ gives a radius δ₀ for the closed interval.
  obtain ⟨δ₀, hδ₀, hnear⟩ := hcont x₀ hx₀I ε hε
  -- There is positive room between |x₀| and r.
  have hroom : 0 < r - |x₀| := sub_pos.mpr hxr
  -- Take δ as the minimum of δ₀ and the room, so nearby points stay in [-r, r].
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ r - |x₀| :=
    ⟨min δ₀ (r - |x₀|), lt_min hδ₀ hroom, min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ, ?_⟩
  intro x _hx hdist
  -- The distance from x to x₀ is below δ₀, so the continuity bound applies.
  have hdist₀ : |x - x₀| < δ₀ := lt_of_lt_of_le hdist hδle.1
  -- By the triangle inequality, |x| ≤ |x - x₀| + |x₀|, which is less than r.
  have htri : |x| ≤ |x - x₀| + |x₀| := by
    have h := abs_add_le (x - x₀) x₀
    simpa using h
  have hxabslt : |x| < r := by
    have h2 : |x - x₀| < r - |x₀| := lt_of_lt_of_le hdist hδle.2
    linarith
  -- Hence x lies in [-r, r].
  have hxI : x ∈ Set.Icc (-r) r := by
    rw [Set.mem_Icc]
    exact abs_le.mp hxabslt.le
  -- Conclude with the continuity bound on [-r, r].
  exact hnear x hxI hdist₀
end P_tII_2_9c
alias tII_2_9c := P_tII_2_9c.tII_2_9c

/- II.2.10a: The series of (n + 1) times powers -/
namespace P_tII_2_10a
theorem tII_2_10a (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : Conv (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) := by
  by_cases hq : q = 0
  · subst q
    -- The partial sums from index 1 onward are all equal to 1.
    have hs : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (0 : ℝ) ^ k) = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          simp
    -- Hence the partial sums converge to 1.
    refine ⟨1, ?_⟩
    unfold SumsTo Lim
    intro ε he
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show |(∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * (0 : ℝ) ^ k) - 1| < ε
    rw [hs m, sub_self, abs_zero]
    exact he
  · -- Positive case: name the terms of the series.
    have hq' : q ≠ 0 := hq
    obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℝ, a = fun n : ℕ => ((n : ℝ) + 1) * q ^ n := ⟨_, rfl⟩
    have hval : ∀ n : ℕ, a n = ((n : ℝ) + 1) * q ^ n := by
      intro n
      rw [ha_def]
    -- Every term is nonzero.
    have ha : ∀ n : ℕ, a n ≠ 0 := by
      intro n
      rw [hval]
      exact mul_ne_zero (by positivity) (pow_ne_zero n hq')
    -- The quotient of consecutive terms equals q + q / (n + 1).
    have hratio : ∀ n : ℕ, a (n + 1) / a n = q + q / ((n : ℝ) + 1) := by
      intro n
      have hx : (n : ℝ) + 1 ≠ 0 := by positivity
      have hp : q ^ n ≠ 0 := pow_ne_zero n hq'
      rw [hval, hval]
      push_cast
      rw [pow_succ]
      field_simp <;> ring
    -- Taking absolute values does not change this nonnegative quotient.
    have hquot : ∀ n : ℕ, |a (n + 1) / a n| = q + q / ((n : ℝ) + 1) := by
      intro n
      rw [hratio n]
      exact abs_of_nonneg (add_nonneg h0 (div_nonneg h0 (by positivity)))
    -- The absolute quotients tend to q.
    have hlim : Lim (fun n : ℕ => |a (n + 1) / a n|) q := by
      intro ε he
      obtain ⟨N, hN⟩ := exists_nat_gt (q / ε)
      refine ⟨N, fun n hn => ?_⟩
      show |(|a (n + 1) / a n|) - q| < ε
      rw [hquot n, show q + q / ((n : ℝ) + 1) - q = q / ((n : ℝ) + 1) by ring]
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlarge : q / ε < (n : ℝ) + 1 := by linarith
      have hnum : q < ((n : ℝ) + 1) * ε := (div_lt_iff₀ he).mp hlarge
      rw [abs_of_nonneg (div_nonneg h0 hden.le), div_lt_iff₀ hden]
      linarith [mul_comm ((n : ℝ) + 1) ε]
    -- The ratio test gives absolute convergence, hence convergence.
    have habs : AbsConv a := (tII_1_13 a ha q hlim).1 h1
    have key : Conv a := tII_1_15 a habs
    rw [ha_def] at key
    exact key
end P_tII_2_10a
alias tII_2_10a := P_tII_2_10a.tII_2_10a

/- II.2.10: The differentiated power series converges too -/
namespace P_tII_2_10
-- Choose a radius r with |x| < r < R and r > 0.

theorem tII_2_10 (c : ℕ → ℝ) (R : ℝ) (h : ∀ x : ℝ, |x| < R → Conv (fun n => c n * x ^ n)) (x : ℝ) (hx : |x| < R) : AbsConv (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n) := by
  obtain ⟨r, hrx, hrR, hrpos⟩ : ∃ r : ℝ, |x| < r ∧ r < R ∧ 0 < r :=
    ⟨(|x| + R) / 2, by linarith [abs_nonneg x], by linarith [abs_nonneg x],
      by linarith [abs_nonneg x]⟩
  -- r is nonzero.
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  -- The series with coefficients c converges at r.
  have hrc : Conv (fun n => c n * r ^ n) := h r (by rw [abs_of_pos hrpos]; exact hrR)
  -- Its terms tend to zero.
  have hctend : Lim (fun n => c n * r ^ n) 0 := tII_1_2 _ hrc
  -- Eventually the absolute values of the terms are at most one.
  obtain ⟨N, hN⟩ := hctend 1 one_pos
  have hN' : ∀ m ≥ N, |c m * r ^ m| ≤ 1 := by
    intro m hm
    have h1 : |c m * r ^ m - 0| < 1 := hN m hm
    rw [sub_zero] at h1
    exact le_of_lt h1
  -- The ratio q = |x| / r lies in [0, 1).
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = |x| / r := ⟨_, rfl⟩
  have hqpos : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (abs_nonneg x) hrpos.le
  have hqone : q < 1 := by
    rw [hq, div_lt_iff₀ hrpos]
    linarith
  -- |x| equals q times r.
  have hx' : |x| = q * r := by
    rw [hq, div_mul_eq_mul_div, mul_div_assoc, div_self hr0, mul_one]
  -- (1/r) times r is one.
  have hr1 : (1 / r) * r = 1 := by
    rw [one_div, inv_mul_cancel₀ hr0]
  -- The absolute value of the differentiated term factors as stated.
  have hkey : ∀ n : ℕ, |((n : ℝ) + 1) * c (n + 1) * x ^ n| = ((n : ℝ) + 1) * |c (n + 1)| * (q ^ n * r ^ n) := by
    intro n
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), hx', mul_pow]
  -- Beyond N, each differentiated term is bounded by (1/r) * ((n+1) q^n).
  have hbound : ∀ n ≥ N, |((n : ℝ) + 1) * c (n + 1) * x ^ n| ≤ (1 / r) * (((n : ℝ) + 1) * q ^ n) := by
    intro n hn
    -- The coefficient bound at index n+1.
    have hc1 : |c (n + 1)| * r ^ (n + 1) ≤ 1 := by
      have h2 := hN' (n + 1) (by omega)
      rwa [abs_mul, abs_of_pos (pow_pos hrpos (n + 1))] at h2
    -- The majorant is nonnegative.
    have hK : 0 ≤ (1 / r) * (((n : ℝ) + 1) * q ^ n) := by
      apply mul_nonneg
      · exact le_of_lt (one_div_pos.mpr hrpos)
      · exact mul_nonneg (by positivity) (pow_nonneg hqpos n)
    -- Rewrite the product so the coefficient bound can be used.
    have heq : ((n : ℝ) + 1) * |c (n + 1)| * (q ^ n * r ^ n)
        = ((1 / r) * (((n : ℝ) + 1) * q ^ n)) * (|c (n + 1)| * r ^ (n + 1)) := by
          linear_combination (-(((n : ℝ) + 1) * q ^ n * |c (n + 1)| * r ^ n)) * hr1
    -- The coefficient bound and the nonnegative majorant give the comparison.
    rw [hkey n, heq]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hc1)]
  -- The zero series sums to zero.
  have hz : SumsTo (fun _ : ℕ => (0 : ℝ)) 0 := by
    intro ε hε
    exact ⟨0, fun n _ => by simpa using hε⟩
  -- The weighted geometric series has a sum s, so its scaled version converges.
  obtain ⟨s, hs⟩ := tII_2_10a q hqpos hqone
  have hlin := tII_1_3 (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) (fun _ : ℕ => (0 : ℝ)) s 0 (1 / r) 0 hs hz
  -- The majorant (1/r) * ((n+1) q^n) converges.
  have hM : Conv (fun n : ℕ => (1 / r) * (((n : ℝ) + 1) * q ^ n)) := by
    refine ⟨(1 / r) * s + 0 * 0, ?_⟩
    have e : (fun n : ℕ => (1 / r) * (((n : ℝ) + 1) * q ^ n))
        = (fun n : ℕ => (1 / r) * (((n : ℝ) + 1) * q ^ n) + 0 * (0 : ℝ)) := by
      funext n
      ring
    rw [e]
    exact hlin
  -- Comparison with the convergent majorant shows the absolute series converges.
  exact tII_1_9 (fun n => |((n : ℝ) + 1) * c (n + 1) * x ^ n|)
    (fun n => (1 / r) * (((n : ℝ) + 1) * q ^ n)) N
    (fun n hn => ⟨abs_nonneg _, hbound n hn⟩) hM
end P_tII_2_10
alias tII_2_10 := P_tII_2_10.tII_2_10

/- II.2.11a: The derivative depends only on nearby points -/
namespace P_tII_2_11a
theorem tII_2_11a (I J : Set ℝ) (f : ℝ → ℝ) (x d r : ℝ) (hr : 0 < r) (hJ : ∀ y ∈ J, |y - x| < r → y ∈ I) (h : HasDer I f x d) : HasDer J f x d := by
  change ∀ ε > 0, ∃ δ > 0, ∀ y ∈ J, y ≠ x → |y - x| < δ →
    |(f y - f x) / (y - x) - d| < ε
  change ∀ ε > 0, ∃ δ > 0, ∀ y ∈ I, y ≠ x → |y - x| < δ →
    |(f y - f x) / (y - x) - d| < ε at h
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := h ε hε
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro y hyJ hyn hdist
  -- The point is within the original limit's radius.
  have hdistδ : |y - x| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  -- The point is also within the radius that transfers membership to I.
  have hdistR : |y - x| < r := lt_of_lt_of_le hdist (min_le_right _ _)
  -- The point therefore belongs to I.
  have hI : y ∈ I := hJ y hyJ hdistR
  exact hlim y hI hyn hdistδ
end P_tII_2_11a
alias tII_2_11a := P_tII_2_11a.tII_2_11a

/- II.2.11b: The derivative is unique -/
namespace P_tII_2_11b
theorem tII_2_11b (a b x : ℝ) (hx : x ∈ Set.Ioo a b) (f : ℝ → ℝ) (d e : ℝ) (hd : HasDer (Set.Ioo a b) f x d) (he : HasDer (Set.Ioo a b) f x e) : d = e := by
  -- Suppose d ≠ e; we derive a contradiction.
  by_contra hne
  -- The gap |d - e| is strictly positive, and ε = |d - e| / 3 is positive too.
  have hpos : 0 < |d - e| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have heps : 0 < |d - e| / 3 := by linarith
  -- Unfold the definitions into their ε-δ form.
  unfold HasDer FunLim at hd he
  rw [Set.mem_Ioo] at hx
  obtain ⟨hxa, hxb⟩ := hx
  -- Get a δ for the derivative d and a δ for the derivative e, both with tolerance ε.
  obtain ⟨δd, hδd, hbd⟩ := hd (|d - e| / 3) heps
  obtain ⟨δe, hδe, hbe⟩ := he (|d - e| / 3) heps
  -- Take δ to be the smallest of δd, δe and b - x, so it is positive.
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δd (min δe (b - x)) := ⟨_, rfl⟩
  have hbx : 0 < b - x := by linarith
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min hδd (lt_min hδe hbx)
  have hδd' : δ ≤ δd := by
    rw [hδdef]
    exact min_le_left _ _
  have hδe' : δ ≤ δe := by
    rw [hδdef]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδb' : δ ≤ b - x := by
    rw [hδdef]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- The point y = x + δ/2 lies in (a, b) and is different from x.
  have hs : 0 < δ / 2 := by linarith
  have hyI : x + δ / 2 ∈ Set.Ioo a b := by
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hyne : x + δ / 2 ≠ x := by
    intro h
    linarith
  -- Its distance from x is δ/2, which is below both δd and δe.
  have hdist : |x + δ / 2 - x| = δ / 2 := by
    rw [show x + δ / 2 - x = δ / 2 by ring]
    exact abs_of_pos hs
  have hyd : |x + δ / 2 - x| < δd := by
    rw [hdist]
    linarith
  have hye : |x + δ / 2 - x| < δe := by
    rw [hdist]
    linarith
  -- The difference quotient at y is within ε of d, and also within ε of e.
  have hbd' : |(f (x + δ / 2) - f x) / (x + δ / 2 - x) - d| < |d - e| / 3 :=
    hbd (x + δ / 2) hyI hyne hyd
  have hbe' : |(f (x + δ / 2) - f x) / (x + δ / 2 - x) - e| < |d - e| / 3 :=
    hbe (x + δ / 2) hyI hyne hye
  -- Triangle inequality: |d - e| ≤ |d - q| + |q - e|, where q is the quotient.
  have hde : |d - e| ≤ |d - (f (x + δ / 2) - f x) / (x + δ / 2 - x)| + |(f (x + δ / 2) - f x) / (x + δ / 2 - x) - e| :=
    abs_sub_le d _ e
  -- Symmetry of the absolute value, so both terms match hbd'.
  have hsym : |d - (f (x + δ / 2) - f x) / (x + δ / 2 - x)| = |(f (x + δ / 2) - f x) / (x + δ / 2 - x) - d| :=
    abs_sub_comm _ _
  -- Combine: |d - e| < 2|d - e|/3, which contradicts |d - e| > 0.
  rw [hsym] at hde
  linarith
end P_tII_2_11b
alias tII_2_11b := P_tII_2_11b.tII_2_11b

/- II.2.11c: The derivative of a partial sum -/
namespace P_tII_2_11c
theorem tII_2_11c_aux (c : ℕ → ℝ) (I : Set ℝ) (n : ℕ) (x : ℝ) :
    HasDerivWithinAt (fun x => ∑ k ∈ Finset.range (n + 1), c k * x ^ k)
      (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * x ^ k) I x := by
  induction n with
  | zero =>
    -- The sum has one term c 0, a constant, so its derivative is 0.
    convert hasDerivWithinAt_const x I (c 0) using 1
    · funext y
      simp
    · simp
  | succ n ih =>
    -- The new summand c (n+1) * x^(n+1) has derivative c (n+1) * ((n+1) * x^n).
    have hnew : HasDerivWithinAt (fun y : ℝ => c (n + 1) * y ^ (n + 1))
        (c (n + 1) * ((↑(n + 1) : ℝ) * x ^ (n + 1 - 1))) I x :=
      ((hasDerivAt_pow (n + 1) x).const_mul (c (n + 1))).hasDerivWithinAt
    -- Adding the old partial sum and the new term gives the new partial sum.
    have h := ih.add hnew
    -- Match the function and the derivative with the new partial sum.
    convert h using 1
    · funext y
      simp [Finset.sum_range_succ]
    · rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem tII_2_11c (c : ℕ → ℝ) (I : Set ℝ) (n : ℕ) (x : ℝ) : HasDer I (fun x => ∑ k ∈ Finset.range (n + 1), c k * x ^ k) x (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * x ^ k) := by
  -- Translate the HasDer statement into a derivative-within statement, then apply the auxiliary lemma.
  exact (t4_1_0w _ _ _ _).2 (tII_2_11c_aux c I n x)
end P_tII_2_11c
alias tII_2_11c := P_tII_2_11c.tII_2_11c

/- II.2.11d: The derivative depends only on the values on the set -/
namespace P_tII_2_11d
theorem tII_2_11d (I : Set ℝ) (f g : ℝ → ℝ) (x d : ℝ) (hx : x ∈ I) (h : ∀ y ∈ I, f y = g y) (hf : HasDer I f x d) : HasDer I g x d := by
  -- Unfold both definitions into the epsilon-delta form for the difference quotients.
  change FunLim I (fun y => (g y - g x) / (y - x)) x d
  change FunLim I (fun y => (f y - f x) / (y - x)) x d at hf
  -- Fix ε > 0 and take the δ that works for f.
  intro ε hε
  obtain ⟨δ, hδpos, hlim⟩ := hf ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro y hy hyne hdist
  -- The f-quotient at y is within ε of d, by the hypothesis on f.
  have hf' := hlim y hy hyne hdist
  -- The g-quotient equals the f-quotient, because f and g agree at y and at x.
  have hquot : (g y - g x) / (y - x) = (f y - f x) / (y - x) := by
    rw [h y hy, h x hx]
  -- Transfer the bound from the f-quotient to the g-quotient.
  show |(g y - g x) / (y - x) - d| < ε
  rw [hquot]
  exact hf'
end P_tII_2_11d
alias tII_2_11d := P_tII_2_11d.tII_2_11d

/- II.2.11e: Derivative of a power series on a closed interval -/
namespace P_tII_2_11e
theorem tII_2_11e (c : ℕ → ℝ) (R r : ℝ) (hr : 0 < r) (hrR : r < R) (f g : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) (hg : ∀ x : ℝ, |x| < R → SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n) (g x)) : ∀ x ∈ Set.Icc (-r) r, HasDer (Set.Icc (-r) r) f x (g x) := by
  -- Partial sums F n (degree n+1) and their derivative polynomials Fp n.
  let F : ℕ → ℝ → ℝ := fun n x => ∑ k ∈ Finset.range (n + 1), c k * x ^ k
  let Fp : ℕ → ℝ → ℝ :=
    fun n x => ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * x ^ k

  -- The interval endpoints are in increasing order.
  have hab : -r < r := by
    linarith

  -- Each partial sum F n has derivative Fp n x at every point x of the interval.
  have hd : ∀ n, ∀ x ∈ Set.Icc (-r) r, HasDer (Set.Icc (-r) r) (F n) x (Fp n x) := by
    intro n x hx
    exact tII_2_11c c (Set.Icc (-r) r) n x

  -- Each derivative polynomial is continuous on the interval.
  have hc : ∀ n, ContOn (Set.Icc (-r) r) (Fp n) := by
    intro n
    unfold ContOn ContAt
    intro x₀ _ ε hε
    have hcont : Continuous (fun z : ℝ =>
        ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * z ^ k) := by
      fun_prop
    obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y _ hdist
    have hdist' : dist y x₀ < δ := by
      rw [Real.dist_eq]
      exact hdist
    have hfin := hbound hdist'
    simpa [Fp, Real.dist_eq] using hfin

  -- The derivative polynomials converge uniformly to g on the interval, by tII_2_9.
  have hgu : UnifLim (Set.Icc (-r) r) Fp g := by
    have h := tII_2_9
      (fun n => ((n : ℝ) + 1) * c (n + 1)) R r (le_of_lt hr) hrR g hg
    exact h

  -- The partial sums F n converge at the left endpoint -r to f (-r).
  have hl : Lim (fun n => F n (-r)) (f (-r)) := by
    have hdomain : |(-r : ℝ)| < R := by
      rw [abs_neg, abs_of_pos hr]
      exact hrR
    have hs : SumsTo (fun n => c n * (-r : ℝ) ^ n) (f (-r)) :=
      hf (-r) hdomain
    change Lim (fun n => ∑ k ∈ Finset.range n, c k * (-r : ℝ) ^ k) (f (-r)) at hs
    intro ε hε
    rcases hs ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    simpa [F] using hN (n + 1) (by omega)

  -- Theorem on uniform limits of derivatives: the limit u has derivative g.
  obtain ⟨u, hu, huder⟩ :=
    tII_2_5 (-r) r hab F Fp g hd hc hgu (f (-r)) hl

  -- At every point of the interval, the partial sums F n converge to f x.
  have hlimf : ∀ x ∈ Set.Icc (-r) r, Lim (fun n => F n x) (f x) := by
    intro x hx
    have hxabs : |x| ≤ r := abs_le.mpr ⟨hx.1, hx.2⟩
    have hxR : |x| < R := lt_of_le_of_lt hxabs hrR
    have hs : SumsTo (fun n => c n * x ^ n) (f x) := hf x hxR
    change Lim (fun n => ∑ k ∈ Finset.range n, c k * x ^ k) (f x) at hs
    intro ε hε
    rcases hs ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    simpa [F] using hN (n + 1) (by omega)

  -- Uniqueness of limits gives u x = f x on the interval.
  have heq : ∀ x ∈ Set.Icc (-r) r, u x = f x := by
    intro x hx
    have hlimu : Lim (fun n => F n x) (u x) := by
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      exact hN n hn x hx
    exact t2_2_6 (fun n => F n x) (u x) (f x) hlimu (hlimf x hx)

  -- Transfer the derivative from u to f, since they agree on the interval.
  intro x hx
  exact tII_2_11d (Set.Icc (-r) r) u f x (g x) hx
    (fun y hy => heq y hy) (huder x hx)
end P_tII_2_11e
alias tII_2_11e := P_tII_2_11e.tII_2_11e

/- II.2.11: Power series are differentiated term by term -/
namespace P_tII_2_11
theorem tII_2_11 (c : ℕ → ℝ) (R : ℝ) (f : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) (x : ℝ) (hx : |x| < R) : ∃ d, SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n) d ∧ HasDer (Set.Ioo (-R) R) f x d := by
  classical
  -- The original power series converges at every point inside its radius.
  have hconv : ∀ y : ℝ, |y| < R → Conv (fun n => c n * y ^ n) := by
    intro y hy
    exact ⟨f y, hf y hy⟩
  -- Choose the sum of the differentiated series at every point inside the radius.
  let g : ℝ → ℝ := fun y =>
    if hy : |y| < R then
      Classical.choose
        (tII_1_15 (fun n => ((n : ℝ) + 1) * c (n + 1) * y ^ n)
          (tII_2_10 c R hconv y hy))
    else 0
  -- The differentiated series sums to this chosen value inside the radius.
  have hg : ∀ y : ℝ, |y| < R →
      SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * y ^ n) (g y) := by
    intro y hy
    simpa [g, hy] using
      Classical.choose_spec
        (tII_1_15 (fun n => ((n : ℝ) + 1) * c (n + 1) * y ^ n)
          (tII_2_10 c R hconv y hy))
  -- Choose an interval around x that remains strictly inside the radius.
  let r : ℝ := (|x| + R) / 2
  -- This interval has positive radius.
  have hrpos : 0 < r := by
    dsimp [r]
    linarith [abs_nonneg x, hx]
  -- Its radius is smaller than the radius of convergence.
  have hrR : r < R := by
    dsimp [r]
    linarith [hx]
  -- The chosen interval contains x.
  have hxr : |x| < r := by
    dsimp [r]
    linarith [hx]
  -- The point x belongs to the closed interval.
  have hxin : x ∈ Set.Icc (-r) r := by
    have hle : |x| ≤ r := le_of_lt hxr
    have hb := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩
  -- The distance from x to either endpoint of the radius-r neighborhood is positive.
  have hrad : 0 < r - |x| := by
    linarith [hxr]
  -- Points sufficiently close to x lie in the closed interval.
  have hJ : ∀ y, y ∈ Set.Ioo (-R) R → |y - x| < r - |x| →
      y ∈ Set.Icc (-r) r := by
    intro y _ hclose
    have habs : |y| ≤ |y - x| + |x| := by
      calc
        |y| = |(y - x) + x| := by congr 1 <;> ring
        _ ≤ |y - x| + |x| := abs_add_le _ _
    have hyabs : |y| < r := by
      linarith
    have hb := abs_le.mp (le_of_lt hyabs)
    exact ⟨by linarith, by linarith⟩
  -- The power-series derivative theorem gives the derivative on the closed interval.
  have hclosed := tII_2_11e c R r hrpos hrR f g hf hg
  have hlocal : HasDer (Set.Icc (-r) r) f x (g x) := hclosed x hxin
  -- Restrict the derivative to the open interval around the original domain.
  have hopen : HasDer (Set.Ioo (-R) R) f x (g x) :=
    tII_2_11a (Set.Icc (-r) r) (Set.Ioo (-R) R) f x (g x)
      (r - |x|) hrad hJ hlocal
  exact ⟨g x, hg x hx, hopen⟩
end P_tII_2_11
alias tII_2_11 := P_tII_2_11.tII_2_11

/- II.2.12: Power series are integrated term by term -/
namespace P_tII_2_12
lemma tII_2_12_contOn_of_continuousOn (X : Set ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f X) :
    ContOn X f := by
  intro x₀ hx₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hf x₀ hx₀) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  have h := hb hx (by rw [Real.dist_eq]; exact hdist)
  rw [Real.dist_eq] at h
  exact h

lemma tII_2_12_deriv_term (c : ℝ) (m : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => c * z ^ (m + 1) / ((m : ℝ) + 1)) (c * y ^ m) y := by
  -- The derivative of c * z^(m+1) / (m+1) is c * y^m.
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_pow (m + 1) y).const_mul c).div_const ((m : ℝ) + 1)
  convert h1 using 1
  rw [eq_div_iff hm1]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

lemma tII_2_12_deriv_sum (c : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    HasDerivAt (fun z : ℝ => ∑ k ∈ Finset.range n, c k * z ^ (k + 1) / ((k : ℝ) + 1))
      (∑ k ∈ Finset.range n, c k * y ^ k) y := by
  -- Induction on n: each partial sum has the expected derivative.
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const y (0 : ℝ)
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (tII_2_12_deriv_term (c m) m y)

theorem tII_2_12 (c : ℕ → ℝ) (R : ℝ) (f : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) (x : ℝ) (hx : 0 < x) (hxR : x < R) : Integrable 0 x f ∧ SumsTo (fun n => c n * x ^ (n + 1) / ((n : ℝ) + 1)) (integral 0 x f) := by
  have h0x : 0 ≤ x := le_of_lt hx

  -- f is continuous on the open interval (-R, R) by the power series theorem.
  have hcont : ContOn (Set.Ioo (-R) R) f := tII_2_9c c R f hf

  -- f is continuous on [0, x], since [0, x] lies inside (-R, R).
  have hfc : ContOn (Set.Icc 0 x) f := by
    intro z hz
    have hzopen : z ∈ Set.Ioo (-R) R := by
      constructor <;> rcases hz with ⟨hz0, hzx⟩ <;> linarith
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hcont z hzopen ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hdist
    apply hb y
    · rcases hy with ⟨hy0, hyx⟩
      constructor <;> linarith
    · exact hdist

  -- A continuous function on [0, x] is integrable there.
  have hIf : Integrable 0 x f := t6_1_9 0 x h0x f hfc

  -- The partial sums of the power series.
  let p : ℕ → ℝ → ℝ := fun n y => ∑ k ∈ Finset.range n, c k * y ^ k
  -- Their antiderivatives, given by the partial sums of the series of integrals.
  let G : ℕ → ℝ → ℝ := fun n y =>
    ∑ k ∈ Finset.range n, c k * y ^ (k + 1) / ((k : ℝ) + 1)

  -- The partial sums converge uniformly on [0, x], since they converge uniformly on [-x, x].
  have huni0 : UnifLim (Set.Icc (-x) x) p f := tII_2_9 c R x h0x hxR f hf
  have huni : UnifLim (Set.Icc 0 x) p f := by
    intro ε hε
    obtain ⟨N, hN⟩ := huni0 ε hε
    refine ⟨N, fun n hn y hy => hN n hn y ⟨by linarith [hy.1], hy.2⟩⟩

  -- Each partial sum is a polynomial, hence continuous and integrable on [0, x].
  have hpcont (n : ℕ) : ContOn (Set.Icc 0 x) (p n) := by
    have hc : Continuous (fun y : ℝ => ∑ k ∈ Finset.range n, c k * y ^ k) := by fun_prop
    exact tII_2_12_contOn_of_continuousOn _ _ hc.continuousOn
  have hpint (n : ℕ) : Integrable 0 x (p n) := t6_1_9 0 x h0x (p n) (hpcont n)

  -- Each antiderivative G n is continuous on [0, x].
  have hGcont (n : ℕ) : ContOn (Set.Icc 0 x) (G n) := by
    have hc : Continuous (fun y : ℝ => ∑ k ∈ Finset.range n,
        c k * y ^ (k + 1) / ((k : ℝ) + 1)) := by fun_prop
    exact tII_2_12_contOn_of_continuousOn _ _ hc.continuousOn

  -- G n has derivative p n at every point of (0, x).
  have hder (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 x) :
      HasDer (Set.Icc 0 x) (G n) y (p n y) :=
    (t4_1_0w (Set.Icc 0 x) (G n) y (p n y)).2
      (tII_2_12_deriv_sum c y n).hasDerivWithinAt

  -- By the fundamental theorem, the integral of p n over [0, x] is the finite sum.
  have hEval (n : ℕ) :
      integral 0 x (p n) =
        ∑ k ∈ Finset.range n, c k * x ^ (k + 1) / ((k : ℝ) + 1) := by
    have h := t6_5_1 0 x hx (p n) (G n) (hpint n) (hGcont n) (hder n)
    rw [h]
    simp [G]

  -- Uniform convergence lets us pass the limit through the integrals.
  have hlim := tII_2_4b 0 x h0x p f hpint huni

  -- Rewriting each integral as the finite sum gives the series limit.
  have hseries : Lim
      (fun n => ∑ k ∈ Finset.range n, c k * x ^ (k + 1) / ((k : ℝ) + 1))
      (integral 0 x f) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro n hn
    simpa only [hEval n] using hN n hn

  exact ⟨hIf, hseries⟩
end P_tII_2_12
alias tII_2_12 := P_tII_2_12.tII_2_12

/- II.2.14: The coefficients of a power series are unique -/
namespace P_tII_2_14
theorem tII_2_14_zero_coeff (R : ℝ) (hR : 0 < R) :
    ∀ k : ℕ, ∀ e : ℕ → ℝ,
      (∀ x : ℝ, |x| < R → SumsTo (fun n => e n * x ^ n) 0) →
      e k = 0 := by
  intro k
  induction k with
  | zero =>
      intro e he
      -- For n ≥ 1, every term with positive power vanishes at 0, so the partial sum is e 0.
      have hsum : ∀ n : ℕ, n ≥ 1 →
          ∑ j ∈ Finset.range n, e j * (0 : ℝ) ^ j = e 0 := by
        intro n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_range_succ']
        simp
      -- Hence the series at x = 0 has sum e 0.
      have hlim : SumsTo (fun n => e n * (0 : ℝ) ^ n) (e 0) := by
        unfold SumsTo Lim
        intro ε hε
        refine ⟨1, ?_⟩
        intro n hn
        have hs : ∑ k ∈ Finset.range n, e k * (0 : ℝ) ^ k = e 0 := hsum n hn
        show |∑ k ∈ Finset.range n, e k * (0 : ℝ) ^ k - e 0| < ε
        rw [hs, sub_self, abs_zero]
        exact hε
      -- The hypothesis at x = 0 also gives sum 0, so uniqueness of sums gives e 0 = 0.
      have hsrc : SumsTo (fun n => e n * (0 : ℝ) ^ n) 0 :=
        he 0 (by rw [abs_zero]; exact hR)
      have huniq := tII_1_1 (fun n => e n * (0 : ℝ) ^ n) 0 (e 0) hsrc hlim
      linarith
  | succ k ih =>
      intro e he
      -- The constant zero function has derivative 0 at every point of the interval.
      have hder0 : ∀ x : ℝ, HasDer (Set.Ioo (-R) R) (fun _ : ℝ => 0) x 0 := by
        intro x
        unfold HasDer FunLim
        intro ε hε
        refine ⟨1, one_pos, ?_⟩
        intro y _ _ _
        simp [hε]
      -- Differentiating the zero series gives a series with sum 0 for the shifted coefficients.
      have hshift : ∀ x : ℝ, |x| < R →
          SumsTo (fun n => ((n : ℝ) + 1) * e (n + 1) * x ^ n) 0 := by
        intro x hx
        obtain ⟨d₀, hs, hd⟩ :=
          tII_2_11 e R (fun _ : ℝ => 0) he x hx
        have hxI : x ∈ Set.Ioo (-R) R :=
          Set.mem_Ioo.mpr (abs_lt.mp hx)
        -- Uniqueness of derivatives forces d₀ = 0.
        have hdval : d₀ = 0 :=
          tII_2_11b (-R) R x hxI (fun _ : ℝ => 0) d₀ 0 hd (hder0 x)
        rw [hdval] at hs
        exact hs
      -- The induction hypothesis applied to the shifted coefficients gives (k+1) * e (k+1) = 0.
      have hcoef : ((k : ℝ) + 1) * e (k + 1) = 0 :=
        ih (fun n => ((n : ℝ) + 1) * e (n + 1)) hshift
      -- Since k + 1 ≠ 0, we conclude e (k+1) = 0.
      have hfac : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
      exact (mul_eq_zero.mp hcoef).resolve_left hfac

theorem tII_2_14 (c d : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (hc : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) (hd : ∀ x : ℝ, |x| < R → SumsTo (fun n => d n * x ^ n) (f x)) : c = d := by
  -- Subtract the two series to obtain a series with sum zero.
  have hseries : ∀ x : ℝ, |x| < R →
      SumsTo (fun n => (c n - d n) * x ^ n) 0 := by
    intro x hx
    have hlin := tII_1_3
      (fun n => c n * x ^ n) (fun n => d n * x ^ n)
      (f x) (f x) (1 : ℝ) (-1 : ℝ) (hc x hx) (hd x hx)
    have hval : (1 : ℝ) * f x + (-1 : ℝ) * f x = 0 := by ring
    have h := hlin
    rw [hval] at h
    have hfun : (fun n => (c n - d n) * x ^ n) =
        (fun n => (1 : ℝ) * (c n * x ^ n) + (-1 : ℝ) * (d n * x ^ n)) := by
      funext n
      ring
    rw [hfun]
    exact h
  -- A zero-sum power series has every coefficient equal to zero.
  have hcoeff : ∀ n : ℕ, c n - d n = 0 := by
    intro n
    exact tII_2_14_zero_coeff R hR n (fun j => c j - d j) hseries
  -- Equality of the coefficients follows.
  funext n
  have hn := hcoeff n
  linarith
end P_tII_2_14
alias tII_2_14 := P_tII_2_14.tII_2_14

/- II.2.13: The coefficients are the Taylor coefficients -/
namespace P_tII_2_13
theorem tII_2_13_aux_sum (c : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), c j * (0 : ℝ) ^ j = c 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp

theorem tII_2_13 (c : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (F : ℕ → ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (F 0 x)) (hF : ∀ k, ∀ x ∈ Set.Ioo (-R) R, HasDer (Set.Ioo (-R) R) (F k) x (F (k + 1) x)) (k : ℕ) : c k = F k 0 / (k.factorial : ℝ) := by
  revert c R hR F hf hF
  induction k with
  | zero =>
      intro c R hR F hf hF
      -- The partial sums of the series at x = 0 are eventually equal to c 0.
      have hconst : SumsTo (fun n => c n * (0 : ℝ) ^ n) (c 0) := by
        unfold SumsTo Lim
        intro ε hε
        refine ⟨1, fun n hn => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        show |(∑ j ∈ Finset.range (m + 1), c j * (0 : ℝ) ^ j) - c 0| < ε
        rw [tII_2_13_aux_sum c m, sub_self, abs_zero]
        exact hε
      -- The hypothesis at x = 0 gives another sum for the same series.
      have hs : SumsTo (fun n => c n * (0 : ℝ) ^ n) (F 0 0) :=
        hf 0 (by simpa using hR)
      -- Uniqueness of the sum gives F 0 0 = c 0, hence c 0 = F 0 0.
      have h : F 0 0 = c 0 := tII_1_1 _ _ _ hs hconst
      have heq : c 0 = F 0 0 := h.symm
      -- Since 0! = 1, the claim at k = 0 follows.
      rw [heq]
      simp
  | succ k ih =>
      intro c R hR F hf hF
      -- Differentiating the series for F 0 gives the series with coefficients (n+1) c(n+1) for F 1.
      have hf' : ∀ x : ℝ, |x| < R → SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n) (F 1 x) := by
        intro x hx
        have hxI : x ∈ Set.Ioo (-R) R := abs_lt.mp hx
        obtain ⟨d, hdS, hdD⟩ := tII_2_11 c R (F 0) hf x hx
        -- The derivative of F 0 at x is F 1 x, by uniqueness of derivatives.
        have heq : d = F 1 x := tII_2_11b (-R) R x hxI (F 0) d (F 1 x) hdD (hF 0 x hxI)
        rw [heq] at hdS
        exact hdS
      -- The shifted functions j ↦ F (j+1) again satisfy the differentiation hypothesis.
      have hG : ∀ j, ∀ x ∈ Set.Ioo (-R) R,
          HasDer (Set.Ioo (-R) R) (fun x => F (j + 1) x) x (F (j + 1 + 1) x) := by
        intro j x hx
        exact hF (j + 1) x hx
      -- The induction hypothesis applied to the new data gives the identity for coefficient k + 1.
      have hstep : ((k : ℝ) + 1) * c (k + 1) = F (k + 1) 0 / (k.factorial : ℝ) :=
        ih (fun n => ((n : ℝ) + 1) * c (n + 1)) R hR (fun j x => F (j + 1) x) hf' hG
      -- Clear the division by k! in the induction hypothesis.
      have hfac0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [eq_div_iff hfac0] at hstep
      -- (k+1)! is nonzero, so the goal can be written without a division.
      have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      -- Expand (k+1)! = (k+1) * k! and clear the division.
      rw [eq_div_iff hfac1, Nat.factorial_succ]
      push_cast
      -- Conclude c (k+1) * ((k+1) * k!) = F (k+1) 0 from the identity above.
      linear_combination hstep
end P_tII_2_13
alias tII_2_13 := P_tII_2_13.tII_2_13

/- II.2.15: Products of power series -/
namespace P_tII_2_15
theorem tII_2_15 (c d : ℕ → ℝ) (R : ℝ) (f g : ℝ → ℝ) (hf : ∀ x : ℝ, |x| < R → SumsTo (fun n => c n * x ^ n) (f x)) (hg : ∀ x : ℝ, |x| < R → SumsTo (fun n => d n * x ^ n) (g x)) (x : ℝ) (hx : |x| < R) : SumsTo (fun n => (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * x ^ n) (f x * g x) := by
  -- The radius is positive, since |x| is nonnegative and below R.
  have hR : 0 < R := by
    have hnonneg : 0 ≤ |x| := abs_nonneg x
    linarith
  -- Choose an intermediate point y = (|x| + R) / 2.
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (|x| + R) / 2 := ⟨_, rfl⟩
  -- The intermediate point is nonnegative.
  have hy_nonneg : 0 ≤ y := by
    have hnonneg : 0 ≤ |x| := abs_nonneg x
    rw [hy]
    linarith
  -- Its absolute value is greater than |x|.
  have hxy : |x| < |y| := by
    rw [abs_of_nonneg hy_nonneg]
    rw [hy]
    linarith
  -- Its absolute value is less than R.
  have hyR : |y| < R := by
    have hnonneg : 0 ≤ |x| := abs_nonneg x
    rw [abs_of_nonneg hy_nonneg]
    rw [hy]
    linarith
  -- The c-series converges at y.
  have hc_conv : Conv (fun n => c n * y ^ n) :=
    ⟨f y, hf y hyR⟩
  -- The d-series converges at y.
  have hd_conv : Conv (fun n => d n * y ^ n) :=
    ⟨g y, hg y hyR⟩
  -- The c-series converges absolutely at x.
  have hc_abs : AbsConv (fun n => c n * x ^ n) :=
    tII_2_6 c y x hc_conv hxy
  -- The d-series converges absolutely at x.
  have hd_abs : AbsConv (fun n => d n * x ^ n) :=
    tII_2_6 d y x hd_conv hxy
  -- The Cauchy product of the two series at x sums to f x times g x.
  have hprod :
      SumsTo
        (fun n => ∑ k ∈ Finset.range (n + 1),
          (c k * x ^ k) * (d (n - k) * x ^ (n - k)))
        (f x * g x) :=
    (tII_1_22 (fun n => c n * x ^ n) (fun n => d n * x ^ n)
      hc_abs hd_abs (f x) (g x) (hf x hx) (hg x hx)).2
  -- Each Cauchy product term equals the stated coefficient times x ^ n.
  have hterm (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1),
        (c k * x ^ k) * (d (n - k) * x ^ (n - k))) =
      (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * x ^ n := by
    calc
      (∑ k ∈ Finset.range (n + 1),
          (c k * x ^ k) * (d (n - k) * x ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1), (c k * d (n - k)) * x ^ n := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : k < n + 1 := Finset.mem_range.mp hk
            have hk_le : k ≤ n := by omega
            -- x ^ k * x ^ (n - k) = x ^ n since k + (n - k) = n.
            have hpow : x ^ k * x ^ (n - k) = x ^ n := by
              rw [← pow_add]
              congr 1
              omega
            rw [show c k * x ^ k * (d (n - k) * x ^ (n - k))
                = c k * d (n - k) * (x ^ k * x ^ (n - k)) by ring, hpow]
      _ = (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * x ^ n := by
            rw [Finset.sum_mul]
  -- Rewrite the Cauchy product sequence into the stated form.
  have hEq :
      (fun n => ∑ k ∈ Finset.range (n + 1),
        (c k * x ^ k) * (d (n - k) * x ^ (n - k))) =
      (fun n => (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * x ^ n) := by
    funext n
    exact hterm n
  rw [hEq] at hprod
  exact hprod
end P_tII_2_15
alias tII_2_15 := P_tII_2_15.tII_2_15

/- II.2.16a: Summation by parts for Abel's theorem -/
namespace P_tII_2_16a
theorem tII_2_16a (c : ℕ → ℝ) (s x : ℝ) (n : ℕ) : ∑ k ∈ Finset.range n, (1 - x) * ((∑ j ∈ Finset.range (k + 1), c j - s) * x ^ k) = ∑ k ∈ Finset.range n, c k * x ^ k - s - (∑ j ∈ Finset.range n, c j - s) * x ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- Expand the outer sum on the left.
      have hL :
          (∑ k ∈ Finset.range (n + 1),
              (1 - x) * ((∑ j ∈ Finset.range (k + 1), c j - s) * x ^ k)) =
            (∑ k ∈ Finset.range n,
                (1 - x) * ((∑ j ∈ Finset.range (k + 1), c j - s) * x ^ k)) +
              (1 - x) * ((∑ j ∈ Finset.range (n + 1), c j - s) * x ^ n) := by
        rw [Finset.sum_range_succ]
      -- Expand the weighted sum on the right.
      have hA :
          (∑ k ∈ Finset.range (n + 1), c k * x ^ k) =
            (∑ k ∈ Finset.range n, c k * x ^ k) + c n * x ^ n := by
        rw [Finset.sum_range_succ]
      -- Expand the partial sum on the right.
      have hB :
          (∑ j ∈ Finset.range (n + 1), c j) =
            (∑ j ∈ Finset.range n, c j) + c n := by
        rw [Finset.sum_range_succ]
      rw [hL, hA, hB, ih, pow_succ]
      ring
end P_tII_2_16a
alias tII_2_16a := P_tII_2_16a.tII_2_16a

/- II.2.16b: The difference to the sum as a series -/
namespace P_tII_2_16b
theorem tII_2_16b (c : ℕ → ℝ) (s x v : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (h : SumsTo c s) (hv : SumsTo (fun n => c n * x ^ n) v) : SumsTo (fun k => (1 - x) * ((∑ j ∈ Finset.range (k + 1), c j - s) * x ^ k)) (v - s) := by
  apply (tII_1_0 _ _).2
  -- The partial sums of c tend to s.
  have hc : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, c k) Filter.atTop (nhds s) :=
    (tII_1_0 _ _).1 h
  -- The weighted partial sums tend to v.
  have hp : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, c k * x ^ k) Filter.atTop (nhds v) :=
    (tII_1_0 _ _).1 hv
  -- Since 0 ≤ x < 1, we have |x| < 1.
  have hx : |x| < 1 := by
    rw [abs_of_nonneg h0]
    exact h1
  -- The powers of x tend to zero.
  have hpowLim : Lim (fun n => x ^ n) 0 := t2_8_1b x hx
  have hpow : Filter.Tendsto (fun n => x ^ n) Filter.atTop (nhds 0) :=
    (tII_1_0 _ _).1 hpowLim
  -- The difference between the partial sums of c and s tends to zero.
  have hdiff : Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, c k) - s) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, c k) - s) Filter.atTop (nhds (s - s)) :=
      hc.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => s) Filter.atTop (nhds s))
    rw [sub_self] at h2
    exact h2
  -- The product of that difference with the powers tends to zero.
  have htail : Filter.Tendsto
      (fun n => ((∑ k ∈ Finset.range n, c k) - s) * x ^ n) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto
        (fun n => ((∑ k ∈ Finset.range n, c k) - s) * x ^ n) Filter.atTop (nhds (0 * 0)) :=
      hdiff.mul hpow
    rw [mul_zero] at h3
    exact h3
  -- The right side of the partial-sum identity tends to v - s.
  have hmain : Filter.Tendsto
      (fun n => (∑ k ∈ Finset.range n, c k * x ^ k) - s -
        ((∑ k ∈ Finset.range n, c k) - s) * x ^ n)
      Filter.atTop (nhds (v - s)) := by
    have hps : Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, c k * x ^ k) - s)
        Filter.atTop (nhds (v - s)) :=
      hp.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => s) Filter.atTop (nhds s))
    have h4 : Filter.Tendsto
        (fun n => (∑ k ∈ Finset.range n, c k * x ^ k) - s -
          ((∑ k ∈ Finset.range n, c k) - s) * x ^ n)
        Filter.atTop (nhds (v - s - 0)) :=
      hps.sub htail
    rw [sub_zero] at h4
    exact h4
  -- The identity rewrites these partial sums as the required series.
  have heq :
      (fun n => ∑ k ∈ Finset.range n,
        (1 - x) * ((∑ j ∈ Finset.range (k + 1), c j - s) * x ^ k)) =
      (fun n => (∑ k ∈ Finset.range n, c k * x ^ k) - s -
        ((∑ k ∈ Finset.range n, c k) - s) * x ^ n) := by
    funext n
    exact tII_2_16a c s x n
  rw [heq]
  exact hmain
end P_tII_2_16b
alias tII_2_16b := P_tII_2_16b.tII_2_16b

/- II.2.16c: Bound for a weighted sum -/
namespace P_tII_2_16c
theorem tII_2_16c (r : ℕ → ℝ) (x K ε w : ℝ) (N : ℕ) (h0 : 0 ≤ x) (h1 : x < 1) (hK : ∀ k, |r k| ≤ K) (hε : 0 ≤ ε) (hN : ∀ k ≥ N, |r k| ≤ ε) (hw : SumsTo (fun k => (1 - x) * (r k * x ^ k)) w) : |w| ≤ (1 - x) * (N * K) + ε := by
  -- The powers of x are at most one.
  have hpow : ∀ n : ℕ, x ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith [mul_nonneg (pow_nonneg h0 n) (sub_nonneg.mpr h1.le)]
  -- The powers of x decrease.
  have hxn1 : ∀ n : ℕ, x ^ (n + 1) ≤ x ^ n := by
    intro n
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg h0 n) (sub_nonneg.mpr h1.le)]
  -- K is nonnegative, since it bounds the absolute value of r 0.
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (r 0)) (hK 0)
  -- The factor 1 - x is nonnegative.
  have hA : 0 ≤ 1 - x := by linarith
  -- Each partial sum is bounded by the finite-stage estimate.
  have hsum : ∀ n : ℕ,
      |∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k)| ≤
        (1 - x) * (((min n N : ℕ) : ℝ) * K) + ε * (1 - x ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        -- The absolute value of the new term, written without nested bars.
        have hTabs : |(1 - x) * (r n * x ^ n)| = (1 - x) * (|r n| * x ^ n) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (pow_nonneg h0 n)]
        -- The triangle inequality for the new partial sum.
        have hadd := abs_add_le
          (∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k))
          ((1 - x) * (r n * x ^ n))
        have hxn := hxn1 n
        by_cases hn : n < N
        · -- Before N, the new term is at most (1 - x) * K.
          have hm1 : min n N = n := Nat.min_eq_left (by omega)
          have hm2 : min (n + 1) N = n + 1 := Nat.min_eq_left (by omega)
          rw [hm1] at ih
          rw [hm2]
          push_cast
          have hK' : |r n| * x ^ n ≤ K := by
            nlinarith [mul_nonneg (abs_nonneg (r n)) (sub_nonneg.mpr (hpow n)), hK n]
          have hT : (1 - x) * (|r n| * x ^ n) ≤ (1 - x) * K :=
            mul_le_mul_of_nonneg_left hK' hA
          have hmono : ε * (1 - x ^ n) ≤ ε * (1 - x ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith [hxn]) hε
          have hexp : (1 - x) * (((n : ℝ) + 1) * K) = (1 - x) * ((n : ℝ) * K) + (1 - x) * K := by
            ring
          linarith [hadd, hTabs, hT, ih, hmono, hexp]
        · -- From N onward, the new term is at most (1 - x) * ε * x ^ n.
          have hnle : N ≤ n := by omega
          have hm1 : min n N = N := Nat.min_eq_right hnle
          have hm2 : min (n + 1) N = N := Nat.min_eq_right (by omega)
          rw [hm1] at ih
          rw [hm2]
          push_cast
          have hT : (1 - x) * (|r n| * x ^ n) ≤ (1 - x) * (ε * x ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hN n hnle) (pow_nonneg h0 n)) hA
          have hexp2 : ε * (1 - x ^ n) + (1 - x) * (ε * x ^ n) = ε * (1 - x ^ (n + 1)) := by
            rw [pow_succ]
            ring
          linarith [hadd, hTabs, hT, ih, hexp2]
  -- Every partial sum is bounded by the claimed constant.
  have hbound : ∀ n : ℕ,
      |∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k)| ≤
        (1 - x) * ((N : ℝ) * K) + ε := by
    intro n
    have hm : ((min n N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.min_le_right n N
    have hmk : ((min n N : ℕ) : ℝ) * K ≤ (N : ℝ) * K :=
      mul_le_mul_of_nonneg_right hm hK0
    have hmain : (1 - x) * (((min n N : ℕ) : ℝ) * K) ≤
        (1 - x) * ((N : ℝ) * K) :=
      mul_le_mul_of_nonneg_left hmk hA
    have htail : ε * (1 - x ^ n) ≤ ε := by
      have : 0 ≤ ε * x ^ n := mul_nonneg hε (pow_nonneg h0 n)
      nlinarith
    linarith [hsum n]
  -- The partial sums converge to w, by the sequence form of the limit.
  have hlim : Filter.Tendsto
      (fun n => ∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k))
      Filter.atTop (nhds w) :=
    (tII_1_0 (fun n => ∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k)) w).mp hw
  -- The absolute values of the partial sums converge to |w|.
  have habs : Filter.Tendsto
      (fun n => |∑ k ∈ Finset.range n, (1 - x) * (r k * x ^ k)|)
      Filter.atTop (nhds |w|) :=
    ((continuous_abs).tendsto w).comp hlim
  -- A limit of numbers bounded by C is bounded by C.
  exact le_of_tendsto habs (Filter.Eventually.of_forall hbound)
end P_tII_2_16c
alias tII_2_16c := P_tII_2_16c.tII_2_16c

/- II.2.16: Abel's limit theorem -/
namespace P_tII_2_16
theorem tII_2_16 (c : ℕ → ℝ) (s : ℝ) (h : SumsTo c s) (f : ℝ → ℝ) (hf : ∀ x : ℝ, 0 ≤ x → x < 1 → SumsTo (fun n => c n * x ^ n) (f x)) : FunLim (Set.Ico 0 1) f 1 s := by
  -- The error r k = (partial sum up to k) - s tends to 0.
  let r : ℕ → ℝ := fun k => (∑ j ∈ Finset.range (k + 1), c j) - s
  have hlim : Lim (fun n => ∑ k ∈ Finset.range n, c k) s := h
  have hr : Lim r 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have h1 := hN (n + 1) (by omega)
    show |(∑ j ∈ Finset.range (n + 1), c j) - s - 0| < ε
    rw [sub_zero]
    exact h1
  -- The errors are bounded by some K, which we may take nonnegative.
  obtain ⟨K, hK⟩ := t2_4_4 r 0 hr
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (r 0)) (hK 0)
  intro ε hε
  -- Choose N so that the errors from N on are at most ε/2.
  obtain ⟨N, hN⟩ := hr (ε / 2) (by linarith)
  have htail : ∀ k ≥ N, |r k| ≤ ε / 2 := by
    intro k hk
    have h2 := hN k hk
    rw [sub_zero] at h2
    exact le_of_lt h2
  -- The choice of δ makes (1 - x) * (N * K + 1) small.
  have hA : 0 ≤ (N : ℝ) * K := mul_nonneg (Nat.cast_nonneg N) hK0
  have hpos : 0 < 2 * ((N : ℝ) * K + 1) := by linarith
  refine ⟨ε / (2 * ((N : ℝ) * K + 1)), div_pos hε hpos, ?_⟩
  intro x hx hne hxclose
  rcases hx with ⟨hx0, hx1⟩
  -- Abel's identity gives the weighted error series with sum f x - s.
  have hsum := tII_2_16b c s x (f x) hx0 hx1 h (hf x hx0 hx1)
  have hweighted : SumsTo (fun k => (1 - x) * (r k * x ^ k)) (f x - s) := hsum
  -- Bound the series by its initial segment and its small tail.
  have hbound := tII_2_16c r x K (ε / 2) (f x - s) N hx0 hx1 hK (by linarith) htail hweighted
  -- Since x < 1, closeness to 1 bounds 1 - x.
  have habs : |x - 1| = 1 - x := by
    rw [abs_of_neg (by linarith : x - 1 < 0)]
    ring
  have hdist : 1 - x < ε / (2 * ((N : ℝ) * K + 1)) := by
    rw [habs] at hxclose
    exact hxclose
  have hleft : 0 ≤ 1 - x := by linarith
  -- Show that δ * (N * K + 1) = ε / 2.
  have hratio : ε / (2 * ((N : ℝ) * K + 1)) * ((N : ℝ) * K + 1) = ε / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hpos.ne' two_ne_zero]
    ring
  -- Hence (1 - x) * (N * K + 1) < ε / 2.
  have hprod : (1 - x) * ((N : ℝ) * K + 1) < ε / 2 := by
    rw [← hratio]
    exact mul_lt_mul_of_pos_right hdist (by linarith)
  -- Increasing N * K by 1 preserves the estimate.
  have hstep : (1 - x) * ((N : ℝ) * K) ≤ (1 - x) * ((N : ℝ) * K + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hleft
  -- Combine the estimates.
  linarith [hbound, hstep, hprod]
end P_tII_2_16
alias tII_2_16 := P_tII_2_16.tII_2_16

/- II.2.17a: Powers over factorials tend to zero -/
namespace P_tII_2_17a
theorem tII_2_17a (y : ℝ) : Lim (fun n => y ^ n / (n.factorial : ℝ)) 0 := by
  by_cases hy : y = 0
  · -- If y = 0, every term from index 1 onward is zero.
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    have hzero : y ^ n / (n.factorial : ℝ) = 0 := by
      rw [hy, zero_pow hn0, zero_div]
    show |y ^ n / (n.factorial : ℝ) - 0| < ε
    rw [hzero, sub_zero, abs_zero]
    exact hε
  · -- No term is zero, since y ≠ 0 and n! ≠ 0.
    have hnonzero : ∀ n : ℕ, y ^ n / (n.factorial : ℝ) ≠ 0 := by
      intro n
      exact div_ne_zero (pow_ne_zero n hy)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    -- The ratio of consecutive absolute terms equals |y| / (n + 1).
    have hratio : ∀ n : ℕ,
        |y ^ (n + 1) / ((n + 1).factorial : ℝ) / (y ^ n / (n.factorial : ℝ))|
          = |y| / ((n : ℝ) + 1) := by
      intro n
      have h1 : (n.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hquot : y ^ (n + 1) / ((n + 1).factorial : ℝ) / (y ^ n / (n.factorial : ℝ))
          = y / ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp [hy, h1, h2]
        <;> ring
      rw [hquot, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    -- The sequence |y| / (n + 1) tends to zero.
    have hsmall : Lim (fun n : ℕ => |y| / ((n : ℝ) + 1)) 0 := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (|y| / ε)
      have hbase : |y| < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      refine ⟨N, fun n hn => ?_⟩
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnonneg : (0 : ℝ) ≤ |y| / ((n : ℝ) + 1) := by positivity
      have hmul : (N : ℝ) * ε ≤ (n : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hNle (le_of_lt hε)
      show |(|y| / ((n : ℝ) + 1)) - 0| < ε
      rw [sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hden]
      nlinarith [hbase, hmul, hε]
    -- The sequence of ratio absolute values tends to zero.
    have hratioLim : Lim (fun n : ℕ =>
        |y ^ (n + 1) / ((n + 1).factorial : ℝ) / (y ^ n / (n.factorial : ℝ))|) 0 := by
      have hfun : (fun n : ℕ =>
          |y ^ (n + 1) / ((n + 1).factorial : ℝ) / (y ^ n / (n.factorial : ℝ))|)
            = (fun n : ℕ => |y| / ((n : ℝ) + 1)) := funext hratio
      rw [hfun]
      exact hsmall
    -- The ratio test gives absolute convergence of the series.
    have habs : AbsConv (fun n : ℕ => y ^ n / (n.factorial : ℝ)) :=
      (tII_1_13 (fun n : ℕ => y ^ n / (n.factorial : ℝ)) hnonzero 0 hratioLim).1
        (by norm_num)
    -- Absolute convergence forces the terms to tend to zero.
    have hterms : Lim (fun n : ℕ => |y ^ n / (n.factorial : ℝ)|) 0 :=
      tII_1_2 (fun n : ℕ => |y ^ n / (n.factorial : ℝ)|) habs
    -- Conclude the limit of the original terms.
    intro ε hε
    obtain ⟨N, hN⟩ := hterms ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h : |(|y ^ n / (n.factorial : ℝ)|) - 0| < ε := hN n hn
    rw [sub_zero, abs_abs] at h
    show |y ^ n / (n.factorial : ℝ) - 0| < ε
    rw [sub_zero]
    exact h
end P_tII_2_17a
alias tII_2_17a := P_tII_2_17a.tII_2_17a

/- II.2.17b: The error of the Taylor polynomial -/
namespace P_tII_2_17b
theorem tII_2_17b (a r M K : ℝ) (hr : 0 < r) (F : ℕ → ℝ → ℝ) (hF : ∀ k, ∀ x ∈ Set.Ioo (a - r) (a + r), HasDer (Set.Ioo (a - r) (a + r)) (F k) x (F (k + 1) x)) (hM : ∀ k, ∀ x ∈ Set.Ioo (a - r) (a + r), |F k x| ≤ M * K ^ k) (x : ℝ) (hx : x ∈ Set.Ioo (a - r) (a + r)) (n : ℕ) : |F 0 x - ∑ k ∈ Finset.range (n + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k| ≤ M * ((K * |x - a|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  by_cases hxa : x = a
  · -- At the center, rewrite x as a; then every term after the zeroth vanishes.
    rw [hxa]
    have hsum : ∑ k ∈ Finset.range (n + 1), F k a / (k.factorial : ℝ) * (a - a) ^ k = F 0 a := by
      rw [Finset.sum_range_succ']
      simp
    -- Both sides of the inequality are zero.
    rw [hsum]
    simp
  · -- The interval contains the center and the chosen point.
    have ha : a ∈ Set.Ioo (a - r) (a + r) := by
      constructor <;> linarith
    -- The interval is closed under points between any two of its points.
    have hI : IsInterval (Set.Ioo (a - r) (a + r)) := by
      intro u hu v hv z huz hzv
      exact ⟨lt_of_lt_of_le hu.1 huz, lt_of_le_of_lt hzv hv.2⟩
    -- Taylor's theorem supplies a point between the center and the given point.
    obtain ⟨ξ, hξ, hEq⟩ :=
      t4_7_4 n (Set.Ioo (a - r) (a + r)) hI F
        (by
          intro k hk y hy
          exact hF k y hy)
        a x ha hx hxa
    -- Every point between the center and x remains in the original interval.
    have hξI : ξ ∈ Set.Ioo (a - r) (a + r) := by
      have hmin : a - r ≤ min a x := le_min (by linarith) (le_of_lt hx.1)
      have hmax : max a x ≤ a + r := max_le (by linarith) (le_of_lt hx.2)
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    -- The derivative bound controls the Taylor remainder at ξ.
    have hbound : |F (n + 1) ξ| ≤ M * K ^ (n + 1) :=
      hM (n + 1) ξ hξI
    -- The factorial in the remainder is positive.
    have hfact : 0 < ((n + 1).factorial : ℝ) := by positivity
    -- The difference is exactly the Taylor remainder term.
    have hdiff :
        F 0 x - ∑ k ∈ Finset.range (n + 1),
          F k a / (k.factorial : ℝ) * (x - a) ^ k =
          F (n + 1) ξ / ((n + 1).factorial : ℝ) * (x - a) ^ (n + 1) := by
      rw [hEq]
      ring
    -- Multiplying the derivative bound by a nonnegative power preserves it.
    have hmul :
        |F (n + 1) ξ| * |x - a| ^ (n + 1) ≤
          (M * K ^ (n + 1)) * |x - a| ^ (n + 1) := by
      exact mul_le_mul_of_nonneg_right hbound (by positivity)
    -- The remainder estimate has the required Taylor-error form.
    calc
      |F 0 x - ∑ k ∈ Finset.range (n + 1),
          F k a / (k.factorial : ℝ) * (x - a) ^ k|
        = (|F (n + 1) ξ| * |x - a| ^ (n + 1)) /
            ((n + 1).factorial : ℝ) := by
              rw [hdiff, abs_mul, abs_div, abs_pow, abs_of_pos hfact]
              ring
      _ ≤ ((M * K ^ (n + 1)) * |x - a| ^ (n + 1)) /
            ((n + 1).factorial : ℝ) :=
              div_le_div_of_nonneg_right hmul (le_of_lt hfact)
      _ = M * ((K * |x - a|) ^ (n + 1) /
            ((n + 1).factorial : ℝ)) := by
              rw [mul_pow]
              ring
end P_tII_2_17b
alias tII_2_17b := P_tII_2_17b.tII_2_17b

/- II.2.17: When the Taylor series represents the function -/
namespace P_tII_2_17
theorem tII_2_17 (a r M K : ℝ) (hr : 0 < r) (F : ℕ → ℝ → ℝ) (hF : ∀ k, ∀ x ∈ Set.Ioo (a - r) (a + r), HasDer (Set.Ioo (a - r) (a + r)) (F k) x (F (k + 1) x)) (hM : ∀ k, ∀ x ∈ Set.Ioo (a - r) (a + r), |F k x| ≤ M * K ^ k) (x : ℝ) (hx : x ∈ Set.Ioo (a - r) (a + r)) : SumsTo (fun k => F k a / (k.factorial : ℝ) * (x - a) ^ k) (F 0 x) := by
  unfold SumsTo Lim
  -- the open interval (a - r, a + r) is an interval
  have hIint : IsInterval (Set.Ioo (a - r) (a + r)) := by
    intro x hx y hy z hxz hzy
    simp only [Set.mem_Ioo] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  -- the point a lies in the interval
  have ha : a ∈ Set.Ioo (a - r) (a + r) := ⟨by linarith, by linarith⟩
  intro ε hε
  by_cases hxa : x = a
  · -- case x = a: after the first term every term vanishes, so the partial sums are eventually F 0 a
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show |∑ k ∈ Finset.range (m + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k - F 0 x| < ε
    have hsum : ∑ k ∈ Finset.range (m + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k = F 0 a := by
      rw [Finset.sum_range_succ']
      simp [hxa]
    rw [hsum, hxa, sub_self, abs_zero]
    exact hε
  · -- case x ≠ a: Taylor's theorem with the Lagrange remainder
    have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |(K * (x - a)) ^ n / (n.factorial : ℝ) - 0| < ε :=
      tII_2_17a (K * (x - a))
    obtain ⟨N, hN⟩ := hlim (ε / (|M| + 1)) (div_pos hε (by positivity))
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show |∑ k ∈ Finset.range (m + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k - F 0 x| < ε
    -- Taylor's theorem gives a point ξ between a and x with the remainder formula
    obtain ⟨ξ, hξ, hFx⟩ := t4_7_4 m (Set.Ioo (a - r) (a + r)) hIint F (fun k _ => hF k) a x ha hx hxa
    -- ξ lies in the interval
    have hξI : ξ ∈ Set.Ioo (a - r) (a + r) := by
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨h1, h2⟩ := hξ
      constructor
      · have : a - r < min a x := lt_min (by linarith) hx1
        linarith
      · have : max a x < a + r := max_lt (by linarith) hx2
        linarith
    -- the derivative bound at ξ
    have hb := hM (m + 1) ξ hξI
    have hfac : (0:ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    -- |F (m+1) ξ| ≤ |M| |K|^(m+1)
    have hFb : |F (m + 1) ξ| ≤ |M| * |K| ^ (m + 1) := by
      calc |F (m + 1) ξ| ≤ M * K ^ (m + 1) := hb
        _ ≤ |M * K ^ (m + 1)| := le_abs_self _
        _ = |M| * |K| ^ (m + 1) := by rw [abs_mul, abs_pow]
    -- size of the remainder term
    have eq1 : |F (m + 1) ξ / ((m + 1).factorial : ℝ) * (x - a) ^ (m + 1)|
        = |F (m + 1) ξ| * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac]
      ring
    -- size of the comparison term
    have eq2 : |(K * (x - a)) ^ (m + 1) / ((m + 1).factorial : ℝ)|
        = |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [abs_div, abs_pow, abs_mul, abs_of_pos hfac, mul_pow]
    -- the comparison term is small for large index, by the choice of N
    have hcomp : |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) < ε / (|M| + 1) := by
      rw [← eq2]
      have := hN (m + 1) (by omega)
      rw [sub_zero] at this
      exact this
    -- the remainder is bounded by |M| times the comparison term
    have hcompnn : 0 ≤ |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
    have h3 : |F (m + 1) ξ| * |x - a| ^ (m + 1) ≤ |M| * |K| ^ (m + 1) * |x - a| ^ (m + 1) :=
      mul_le_mul_of_nonneg_right hFb (by positivity)
    have h4 : |F (m + 1) ξ| * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ)
        ≤ |M| * |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      gcongr
    have hRle : |F (m + 1) ξ / ((m + 1).factorial : ℝ) * (x - a) ^ (m + 1)|
        ≤ |M| * (|K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [eq1]
      calc |F (m + 1) ξ| * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ)
          ≤ |M| * |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := h4
        _ = |M| * (|K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
    -- clear the denominator in the choice of N
    have hM1 : (0:ℝ) < |M| + 1 := by positivity
    have h5 : |K| ^ (m + 1) * |x - a| ^ (m + 1) / ((m + 1).factorial : ℝ) * (|M| + 1) < ε :=
      (lt_div_iff₀ hM1).mp hcomp
    -- express the error as the negative of the remainder and conclude
    have key : (∑ k ∈ Finset.range (m + 1), F k a / (k.factorial : ℝ) * (x - a) ^ k) - F 0 x
        = -(F (m + 1) ξ / ((m + 1).factorial : ℝ) * (x - a) ^ (m + 1)) := by
      rw [hFx]
      ring
    rw [key, abs_neg]
    nlinarith [hRle, h5, hcompnn, abs_nonneg M]
end P_tII_2_17
alias tII_2_17 := P_tII_2_17.tII_2_17

/- II.2.18: The exponential series -/
namespace P_tII_2_18
theorem tII_2_18 (x : ℝ) : SumsTo (fun n => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  let r : ℝ := |x| + 1
  let F : ℕ → ℝ → ℝ := fun _ y => Real.exp y
  -- The chosen radius is positive.
  have hr : 0 < r := by
    dsimp [r]
    positivity
  -- The point x lies inside the interval centered at zero.
  have hx : x ∈ Set.Ioo (0 - r) (0 + r) := by
    constructor
    · dsimp [r]
      linarith [neg_abs_le x]
    · dsimp [r]
      linarith [le_abs_self x]
  -- Each function in the family has the required derivative.
  have hF : ∀ k, ∀ y ∈ Set.Ioo (0 - r) (0 + r),
      HasDer (Set.Ioo (0 - r) (0 + r)) (F k) y (F (k + 1) y) := by
    intro k y hy
    apply (t4_1_0w (Set.Ioo (0 - r) (0 + r)) (F k) y (F (k + 1) y)).2
    simpa [F] using (Real.hasDerivAt_exp y).hasDerivWithinAt
  -- The exponential terms satisfy the required uniform bound.
  have hM : ∀ k, ∀ y ∈ Set.Ioo (0 - r) (0 + r), |F k y| ≤ Real.exp r * (1 : ℝ) ^ k := by
    intro k y hy
    have hyupper : y ≤ r := by
      linarith [hy.2]
    calc
      |F k y| = Real.exp y := by
        simp [F, abs_of_pos (Real.exp_pos y)]
      _ ≤ Real.exp r := Real.exp_le_exp.mpr hyupper
      _ = Real.exp r * (1 : ℝ) ^ k := by simp
  -- Taylor's theorem gives the series with the desired terms.
  have hsum := tII_2_17 0 r (Real.exp r) 1 hr F hF hM x hx
  -- The Taylor terms at zero equal the stated exponential-series terms.
  have hterms :
      (fun k => F k 0 / (k.factorial : ℝ) * (x - 0) ^ k) =
        (fun n => x ^ n / (n.factorial : ℝ)) := by
    funext n
    simp [F, Real.exp_zero, sub_zero]
    ring
  rw [← hterms]
  simpa [F] using hsum
end P_tII_2_18
alias tII_2_18 := P_tII_2_18.tII_2_18

/- II.2.19c: The derivatives of the shifted sine -/
namespace P_tII_2_19c
theorem tII_2_19c (I : Set ℝ) (k : ℕ) (x : ℝ) : HasDer I (fun x => Real.sin (x + k * (Real.pi / 2))) x (Real.sin (x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2))) := by
  -- The shifted sine has derivative cos of its argument at x.
  have hder : HasDerivAt (fun z : ℝ => Real.sin (z + (k : ℝ) * (Real.pi / 2)))
      (Real.cos (x + (k : ℝ) * (Real.pi / 2)) * 1) x :=
    ((hasDerivAt_id' x).add_const ((k : ℝ) * (Real.pi / 2))).sin
  -- The successor shift adds exactly one half-turn of pi to the argument.
  have harg :
      x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        (x + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
    push_cast
    ring
  -- The value sin(x + (k+1)π/2) equals cos(x + kπ/2).
  have hd : Real.sin (x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
      Real.cos (x + (k : ℝ) * (Real.pi / 2)) := by
    rw [harg, Real.sin_add_pi_div_two]
  -- Rewrite the target value using hd.
  rw [hd]
  -- Convert the derivative at the point into a derivative within I.
  refine (t4_1_0w _ _ _ _).mpr ?_
  -- Use the derivative computed above, dropping the factor 1.
  have hder' : HasDerivAt (fun z : ℝ => Real.sin (z + (k : ℝ) * (Real.pi / 2)))
      (Real.cos (x + (k : ℝ) * (Real.pi / 2))) x := by
    simpa using hder
  exact hder'.hasDerivWithinAt
end P_tII_2_19c
alias tII_2_19c := P_tII_2_19c.tII_2_19c

/- II.2.19d: The sine at multiples of a right angle -/
namespace P_tII_2_19d
theorem tII_2_19d (n : ℕ) : Real.sin (((2 * n : ℕ) : ℝ) * (Real.pi / 2)) = 0 ∧ Real.sin (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1) ^ n := by
  constructor
  · -- The first angle is a natural-number multiple of π.
    have hangle : (((2 * n : ℕ) : ℝ) * (Real.pi / 2)) = (n : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hangle, Real.sin_nat_mul_pi]
  · -- The second angle is a natural-number multiple of π plus π/2.
    have hangle :
        (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
          (n : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast
      ring
    rw [hangle, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
end P_tII_2_19d
alias tII_2_19d := P_tII_2_19d.tII_2_19d

/- II.2.19e: Leaving out terms that are zero -/
namespace P_tII_2_19e
theorem tII_2_19e (a : ℕ → ℝ) (s : ℝ) (h : SumsTo a s) : ((∀ n, a (2 * n) = 0) → SumsTo (fun n => a (2 * n + 1)) s) ∧ ((∀ n, a (2 * n + 1) = 0) → SumsTo (fun n => a (2 * n)) s) := by
  have h' : Lim (fun n => ∑ k ∈ Finset.range n, a k) s := h
  -- Two consecutive terms of the original sum, starting at index 2n, add to the sum up to 2n+2.
  have hstep : ∀ n, ∑ k ∈ Finset.range (2 * n + 1 + 1), a k
      = ∑ k ∈ Finset.range (2 * n), a k + a (2 * n) + a (2 * n + 1) := by
    intro n
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  constructor
  · intro heven
    -- Odd-indexed partial sums equal the original partial sums at index 2n, since even terms vanish.
    have hOddSum : ∀ n, ∑ k ∈ Finset.range n, a (2 * k + 1)
        = ∑ k ∈ Finset.range (2 * n), a k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hstep n, heven n]
        ring
    -- Transfer the limit: the subsequence of partial sums at 2n tends to s.
    have hodd' : Lim (fun n => ∑ k ∈ Finset.range n, a (2 * k + 1)) s := by
      intro ε hε
      obtain ⟨N, hN⟩ := h' ε hε
      refine ⟨N, fun n hn => ?_⟩
      show |(∑ k ∈ Finset.range n, a (2 * k + 1)) - s| < ε
      rw [hOddSum n]
      exact hN (2 * n) (by omega)
    exact hodd'
  · intro hodd
    -- Even-indexed partial sums equal the original partial sums at index 2n, since odd terms vanish.
    have hEvenSum : ∀ n, ∑ k ∈ Finset.range n, a (2 * k)
        = ∑ k ∈ Finset.range (2 * n), a k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hstep n, hodd n]
        ring
    -- Transfer the limit: the subsequence of partial sums at 2n tends to s.
    have heven' : Lim (fun n => ∑ k ∈ Finset.range n, a (2 * k)) s := by
      intro ε hε
      obtain ⟨N, hN⟩ := h' ε hε
      refine ⟨N, fun n hn => ?_⟩
      show |(∑ k ∈ Finset.range n, a (2 * k)) - s| < ε
      rw [hEvenSum n]
      exact hN (2 * n) (by omega)
    exact heven'
end P_tII_2_19e
alias tII_2_19e := P_tII_2_19e.tII_2_19e

/- II.2.19a: The sine series -/
namespace P_tII_2_19a
theorem tII_2_19a (x : ℝ) : SumsTo (fun n => (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) (Real.sin x) := by
  -- The point x lies in the interval (-(|x|+1), |x|+1).
  have hx : x ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)) := by
    rw [Set.mem_Ioo]
    constructor
    · have h := neg_abs_le x
      linarith
    · have h := le_abs_self x
      linarith
  -- Each derivative of the k-th function is the (k+1)-th function.
  have hder : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)),
      HasDer (Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)))
        (fun y => Real.sin (y + (k : ℝ) * (Real.pi / 2))) y
        (Real.sin (y + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2))) := by
    intro k y _
    exact tII_2_19c _ k y
  -- All the derivatives are bounded by 1, since |sin| ≤ 1.
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)),
      |Real.sin (y + (k : ℝ) * (Real.pi / 2))| ≤ 1 * 1 ^ k := by
    intro k y _
    rw [one_pow, mul_one]
    exact Real.abs_sin_le_one _
  -- Taylor's theorem at the base point a = 0 gives convergence of the Taylor series to sin x.
  have key := tII_2_17 0 (|x| + 1) 1 1 (by positivity)
    (fun k y => Real.sin (y + (k : ℝ) * (Real.pi / 2))) hder hbound x hx
  -- Simplify the base point: sin(0 + k·π/2) terms and the value sin(x + 0·π/2) = sin x.
  have hsum : SumsTo
      (fun k : ℕ => Real.sin (0 + (k : ℝ) * (Real.pi / 2)) / (k.factorial : ℝ) * (x - 0) ^ k)
      (Real.sin x) := by
    simp only [Nat.cast_zero, zero_mul, add_zero] at key
    exact key
  -- The even-indexed terms vanish because sin(n·π) = 0.
  have heven : ∀ n : ℕ,
      Real.sin (0 + ((2 * n : ℕ) : ℝ) * (Real.pi / 2)) / ((2 * n).factorial : ℝ) * (x - 0) ^ (2 * n) = 0 := by
    intro n
    rw [zero_add, (tII_2_19d n).1, zero_div, zero_mul]
  -- Removing the zero even terms keeps the sum equal to sin x (first part of tII_2_19e).
  have hodd : SumsTo
      (fun n : ℕ => Real.sin (0 + ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) / ((2 * n + 1).factorial : ℝ) * (x - 0) ^ (2 * n + 1))
      (Real.sin x) :=
    (tII_2_19e _ (Real.sin x) hsum).1 heven
  -- The odd-indexed terms equal the terms of the sine series, since sin((2n+1)·π/2) = (-1)^n.
  have hterms : ∀ n : ℕ,
      Real.sin (0 + ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) / ((2 * n + 1).factorial : ℝ) * (x - 0) ^ (2 * n + 1)
        = (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    intro n
    rw [zero_add, (tII_2_19d n).2]
    ring
  -- Replace each odd-indexed term by its sine-series term to finish.
  simpa only [hterms] using hodd
end P_tII_2_19a
alias tII_2_19a := P_tII_2_19a.tII_2_19a

/- II.2.19b: The cosine series -/
namespace P_tII_2_19b
lemma my_cos_nat_pi (n : ℕ) : Real.cos ((n : ℝ) * Real.pi) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    -- cos((m+1)π) = cos(mπ + π) = -cos(mπ) = (-1)^(m+1)
    rw [show ((m + 1 : ℕ) : ℝ) * Real.pi = (m : ℝ) * Real.pi + Real.pi by push_cast; ring,
      Real.cos_add_pi, ih]
    ring

lemma my_hd (c x : ℝ) : HasDerivAt (fun y => Real.cos (y + c)) (-Real.sin (x + c)) x := by
  have h := ((hasDerivAt_id x).add_const c).cos
  simpa using h

theorem tII_2_19b (x : ℝ) : SumsTo (fun n => (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) (Real.cos x) := by
  -- Let F k y = cos(y + k π/2). Each F k has derivative F (k+1), and |F k y| ≤ 1.
  have hF : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)),
      HasDer (Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1))) (fun z => Real.cos (z + (k : ℝ) * (Real.pi / 2)))
        y (Real.cos (y + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2))) := by
    intro k y _
    -- HasDer on an interval is the same as HasDerivWithinAt
    refine (t4_1_0w _ _ _ _).mpr ?_
    -- the derivative of cos(y + kπ/2) is -sin(y + kπ/2) = cos(y + (k+1)π/2)
    have e : y + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (y + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    rw [e, Real.cos_add_pi_div_two]
    exact (my_hd _ y).hasDerivWithinAt
  -- Each |F k y| ≤ 1 * 1^k
  have hM : ∀ k : ℕ, ∀ y ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)),
      |Real.cos (y + (k : ℝ) * (Real.pi / 2))| ≤ 1 * 1 ^ k := by
    intro k y _
    rw [one_pow, mul_one]
    exact Real.abs_cos_le_one _
  -- x lies in the interval (-(|x|+1), |x|+1)
  have hx : x ∈ Set.Ioo (0 - (|x| + 1)) (0 + (|x| + 1)) :=
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  -- Apply the earlier Taylor/derivative theorem with the interval radius |x|+1
  have h : SumsTo (fun k => Real.cos (0 + (k : ℝ) * (Real.pi / 2)) / (k.factorial : ℝ) * (x - 0) ^ k)
      (Real.cos (x + 0 * (Real.pi / 2))) :=
    tII_2_17 0 (|x| + 1) 1 1 (by positivity) (fun k z => Real.cos (z + (k : ℝ) * (Real.pi / 2)))
      hF hM x hx
  have hc : x + 0 * (Real.pi / 2) = x := by ring
  rw [hc] at h
  -- Odd-indexed terms vanish, and even-indexed ones give (-1)^n x^(2n)/(2n)!
  have hT : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n),
      (Real.cos (0 + (k : ℝ) * (Real.pi / 2)) / (k.factorial : ℝ) * (x - 0) ^ k)
      = ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ _ (2 * m + 1),
        Finset.sum_range_succ _ (2 * m), ih, Finset.sum_range_succ _ m]
      -- the even term equals (-1)^m x^(2m)/(2m)!
      have hE : Real.cos (0 + ((2 * m : ℕ) : ℝ) * (Real.pi / 2)) / ((2 * m).factorial : ℝ) * (x - 0) ^ (2 * m)
          = (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
        have c1 : (0 : ℝ) + ((2 * m : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
          push_cast; ring
        rw [c1, my_cos_nat_pi, sub_zero]
        ring
      -- the odd term vanishes since cos((2m+1)π/2) = -sin(mπ) = 0
      have hO : Real.cos (0 + ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)) / ((2 * m + 1).factorial : ℝ) * (x - 0) ^ (2 * m + 1)
          = 0 := by
        have c2 : (0 : ℝ) + ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi + Real.pi / 2 := by
          push_cast; ring
        rw [c2, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
        simp
      rw [hE, hO, add_zero]
  -- Partial sums of the cosine series are the even-indexed partial sums of the Taylor series
  simp only [SumsTo, Lim] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN (2 * n) (by omega)
  rw [hT n] at h2
  exact h2
end P_tII_2_19b
alias tII_2_19b := P_tII_2_19b.tII_2_19b

/- II.2.20a: The derivative of the error of the logarithm series -/
namespace P_tII_2_20a
theorem tII_2_20a (I : Set ℝ) (n : ℕ) (x : ℝ) (hx : -1 < x) : HasDer I (fun t => Real.log (1 + t) - ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (k + 1) / ((k : ℝ) + 1)) x ((-1) ^ n * x ^ n / (1 + x)) := by
  rw [t4_1_0w]
  -- Main claim: the two-sided derivative for every order m and every point y > -1.
  have key : ∀ m : ℕ, ∀ y : ℝ, -1 < y →
      HasDerivAt (fun t : ℝ => Real.log (1 + t) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (k + 1) / ((k : ℝ) + 1))
        ((-1 : ℝ) ^ m * y ^ m / (1 + y)) y := by
    intro m
    induction m with
    | zero =>
      intro y hy
      -- The derivative of log(1 + t) at y is 1 / (1 + y).
      have hne : (1 + y) ≠ 0 := (by linarith : (0:ℝ) < 1 + y).ne'
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + y)) y :=
        ((hasDerivAt_id' y).const_add 1).log hne
      -- The empty sum is zero and the right-hand side simplifies to 1 / (1 + y).
      have e : (-1 : ℝ) ^ 0 * y ^ 0 / (1 + y) = 1 / (1 + y) := by simp
      rw [e]
      simpa using hlog
    | succ j ih =>
      intro y hy
      have hne : (1 + y) ≠ 0 := (by linarith : (0:ℝ) < 1 + y).ne'
      have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
      -- The new term t ↦ (-1)^j t^(j+1)/(j+1) has derivative (-1)^j y^j.
      have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ j * t ^ (j + 1) / ((j : ℝ) + 1))
          ((-1 : ℝ) ^ j * y ^ j) y := by
        have h2 := ((hasDerivAt_pow (j + 1) y).const_mul ((-1 : ℝ) ^ j)).div_const ((j : ℝ) + 1)
        convert h2 using 1
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp <;> ring
      -- Adding the (j+1)-th term to the sum is the same as subtracting the new term from the j-th sum.
      have hfun : (fun t : ℝ => Real.log (1 + t) - ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * t ^ (k + 1) / ((k : ℝ) + 1))
          = (fun t : ℝ => (Real.log (1 + t) - ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * t ^ (k + 1) / ((k : ℝ) + 1))
              - (-1 : ℝ) ^ j * t ^ (j + 1) / ((j : ℝ) + 1)) := by
        funext t
        simp only [Finset.sum_range_succ]
        ring
      -- The derivative values agree by algebra.
      have hval : (-1 : ℝ) ^ j * y ^ j / (1 + y) - (-1 : ℝ) ^ j * y ^ j
          = (-1 : ℝ) ^ (j + 1) * y ^ (j + 1) / (1 + y) := by
        field_simp <;> ring
      -- Subtracting the derivatives gives the derivative of the (j+1)-th partial sum.
      rw [hfun, ← hval]
      exact (ih y hy).sub hterm
  exact (key n x hx).hasDerivWithinAt
end P_tII_2_20a
alias tII_2_20a := P_tII_2_20a.tII_2_20a

/- II.2.20b: The error of the logarithm series on the right -/
namespace P_tII_2_20b
theorem tII_2_20b (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : |Real.log (1 + x) - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)| ≤ x ^ (n + 1) / ((n : ℝ) + 1) := by
  -- Derivative of G t = t^(n+1)/(n+1) is t^n
  have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := by
    intro t
    have h := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
    convert h using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp <;> ring
  -- Derivative of the error R on [0, ∞), from the earlier theorem
  have hRd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun s : ℝ => Real.log (1 + s) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k : ℝ) + 1))
      ((-1 : ℝ) ^ n * t ^ n / (1 + t)) (Set.Ici 0) t :=
    fun t ht => (t4_1_0w _ _ _ _).1 (tII_2_20a _ n t (by linarith))
  -- Continuity of G + R on [0, ∞)
  have hc1 : ContinuousOn
      (fun s : ℝ => s ^ (n + 1) / ((n : ℝ) + 1) + (Real.log (1 + s) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k : ℝ) + 1)))
      (Set.Ici 0) := by
    intro t ht
    exact ((hG t).hasDerivWithinAt.add (hRd t (Set.mem_Ici.mp ht))).continuousWithinAt
  -- Continuity of G - R on [0, ∞)
  have hc2 : ContinuousOn
      (fun s : ℝ => s ^ (n + 1) / ((n : ℝ) + 1) - (Real.log (1 + s) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k : ℝ) + 1)))
      (Set.Ici 0) := by
    intro t ht
    exact ((hG t).hasDerivWithinAt.sub (hRd t (Set.mem_Ici.mp ht))).continuousWithinAt
  -- Key bound: t^n ± (-1)^n t^n/(1+t) ≥ 0 for t ≥ 0
  have key : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t ^ n + (-1 : ℝ) ^ n * t ^ n / (1 + t) ∧ 0 ≤ t ^ n - (-1 : ℝ) ^ n * t ^ n / (1 + t) := by
    intro t ht
    have hp : 0 ≤ t ^ n := pow_nonneg ht n
    have hq0 : 0 ≤ t ^ n / (1 + t) := div_nonneg hp (by linarith)
    have hq1 : t ^ n / (1 + t) ≤ t ^ n := div_le_self hp (by linarith)
    have e : (-1 : ℝ) ^ n * t ^ n / (1 + t) = (-1 : ℝ) ^ n * (t ^ n / (1 + t)) := by ring
    rw [e]
    rcases neg_one_pow_eq_or ℝ n with hc | hc <;> rw [hc] <;> constructor <;> linarith
  -- Monotonicity of G + R on [0, ∞)
  have hd1 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt
        (fun s : ℝ => s ^ (n + 1) / ((n : ℝ) + 1) + (Real.log (1 + s) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k : ℝ) + 1)))
        (t ^ n + (-1 : ℝ) ^ n * t ^ n / (1 + t)) (interior (Set.Ici 0)) t := by
    intro t ht
    rw [interior_Ici] at ht ⊢
    exact ((hG t).hasDerivWithinAt.add (hRd t (Set.mem_Ioi.mp ht).le)).mono Set.Ioi_subset_Ici_self
  have hn1 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ t ^ n + (-1 : ℝ) ^ n * t ^ n / (1 + t) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (key t (Set.mem_Ioi.mp ht).le).1
  have hm1 := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => t ^ n + (-1 : ℝ) ^ n * t ^ n / (1 + t))
    (convex_Ici 0) hc1 hd1 hn1
  -- Monotonicity of G - R on [0, ∞)
  have hd2 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt
        (fun s : ℝ => s ^ (n + 1) / ((n : ℝ) + 1) - (Real.log (1 + s) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * s ^ (k + 1) / ((k : ℝ) + 1)))
        (t ^ n - (-1 : ℝ) ^ n * t ^ n / (1 + t)) (interior (Set.Ici 0)) t := by
    intro t ht
    rw [interior_Ici] at ht ⊢
    exact ((hG t).hasDerivWithinAt.sub (hRd t (Set.mem_Ioi.mp ht).le)).mono Set.Ioi_subset_Ici_self
  have hn2 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ t ^ n - (-1 : ℝ) ^ n * t ^ n / (1 + t) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (key t (Set.mem_Ioi.mp ht).le).2
  have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => t ^ n - (-1 : ℝ) ^ n * t ^ n / (1 + t))
    (convex_Ici 0) hc2 hd2 hn2
  -- Evaluate both functions at 0 and compare with their values at x
  have m1 := hm1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have m2 := hm2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only at m1 m2
  have z1 : (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) + (Real.log (1 + 0) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (0 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) = 0 := by
    simp
  have z2 : (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) - (Real.log (1 + 0) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (0 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) = 0 := by
    simp
  -- Conclude |R x| ≤ G x via abs_le
  apply abs_le.mpr
  constructor <;> linarith
end P_tII_2_20b
alias tII_2_20b := P_tII_2_20b.tII_2_20b

/- II.2.20c: The error of the logarithm series on the left -/
namespace P_tII_2_20c
theorem tII_2_20c (n : ℕ) (x : ℝ) (h₁ : -1 < x) (h₂ : x ≤ 0) : |Real.log (1 + x) - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)| ≤ 1 / (1 + x) * |x| ^ (n + 1) := by
  let I : Set ℝ := Set.Icc x 0
  let R : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (k + 1) / ((k : ℝ) + 1)
  let R' : ℝ → ℝ := fun t => (-1 : ℝ) ^ n * t ^ n / (1 + t)
  let δ : ℝ := |x| + 1
  -- The interval contains every point between its endpoints.
  have hI : IsInterval I := by
    intro u hu v hv z huz hzv
    exact ⟨le_trans hu.1 huz, le_trans hzv hv.2⟩
  -- The left endpoint belongs to the interval.
  have hxmem : x ∈ I := by
    simp [I, h₂]
  -- The point zero belongs to the interval.
  have h0mem : (0 : ℝ) ∈ I := by
    simp [I, h₂]
  -- The denominator at the left endpoint is positive.
  have hxpos : 0 < 1 + x := by
    linarith
  -- The absolute value of x is the negation of x.
  have hx_abs : |x| = -x := abs_of_nonpos h₂
  -- The chosen radius is positive.
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  -- The error coefficient 1/(1+x) is nonnegative.
  have hε : 0 ≤ 1 / (1 + x) := (one_div_pos.mpr hxpos).le
  -- The remainder vanishes at zero.
  have hzero : R 0 = 0 := by
    simp [R]
  -- The remainder has the derivative supplied by the logarithm theorem.
  have hd : ∀ t ∈ I, |t - 0| < δ → HasDer I R t (R' t) := by
    intro t ht _
    have htneg : -1 < t := by
      linarith [ht.1]
    simpa [R, R'] using (tII_2_20a I n t htneg)
  -- The absolute value of (-1)^n is one.
  have h1 : |(-1 : ℝ) ^ n| = 1 := by
    simp
  -- The derivative is bounded by the required power of the distance.
  have hb : ∀ t ∈ I, |t - 0| < δ → |R' t| ≤ 1 / (1 + x) * |t - 0| ^ n := by
    intro t ht _
    -- Positivity of 1 + t on the interval.
    have htpos : 0 < 1 + t := by
      linarith [ht.1]
    have hnum : 0 ≤ |t| ^ n := by
      positivity
    -- Comparing the denominators: 1 + x ≤ 1 + t.
    have hfrac : |t| ^ n / (1 + t) ≤ |t| ^ n / (1 + x) := by
      rw [div_le_div_iff₀ htpos hxpos]
      nlinarith [mul_nonneg hnum (by linarith [ht.1] : (0 : ℝ) ≤ t - x)]
    -- The absolute value of the derivative equals |t|^n / (1 + t).
    have habs : |R' t| = |t| ^ n / (1 + t) := by
      show |(-1 : ℝ) ^ n * t ^ n / (1 + t)| = _
      rw [abs_div, abs_mul, h1, abs_pow, abs_of_pos htpos, one_mul]
    -- Rewriting the right side as a product with 1/(1+x).
    have hrew : |t| ^ n / (1 + x) = 1 / (1 + x) * |t| ^ n := by
      ring
    rw [habs, sub_zero]
    linarith [hfrac, hrew]
  -- The remainder estimate from the interval lemma.
  have hmajor := t4_7_0d I hI R R' 0 δ (1 / (1 + x)) n h0mem hδ hε hd hzero hb
  -- Evaluating the estimate at the left endpoint.
  have hresult := hmajor x hxmem (by
    rw [sub_zero]
    dsimp [δ]
    linarith)
  -- Simplifying the distance to zero and matching the goal.
  rw [sub_zero] at hresult
  exact hresult
end P_tII_2_20c
alias tII_2_20c := P_tII_2_20c.tII_2_20c

/- II.2.20: The logarithm series -/
namespace P_tII_2_20
lemma real_pow_le_one_of_unit (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    x ^ n ≤ 1 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- Multiplying a power in [0, 1] by x ∈ [0, 1] does not increase it.
      have h0 : 0 ≤ x ^ n := pow_nonneg hx0 n
      rw [pow_succ]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx1)]

theorem tII_2_20 (x : ℝ) (h₁ : -1 < x) (h₂ : x ≤ 1) : SumsTo (fun n => (-1) ^ n * x ^ (n + 1) / ((n : ℝ) + 1)) (Real.log (1 + x)) := by
  change ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)) -
      Real.log (1 + x)| < ε
  intro ε heps
  by_cases hx0 : 0 ≤ x
  · -- Choose N with 1/N < ε, so the tail bound 1/(n+1) ≤ 1/N is small.
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hNpos : 0 < (N : ℝ) := by
      have hpos : 0 < 1 / ε := div_pos one_pos heps
      linarith
    -- From 1/ε < N we get 1 < N * ε, hence 1/N < ε.
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ heps).mp hN
    have hsmall : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      linarith [mul_comm (N : ℝ) ε]
    refine ⟨N, fun n hn => ?_⟩
    have hden : 0 < (n : ℝ) + 1 := by positivity
    -- Since N ≤ n, the reciprocal 1/(n+1) is at most 1/N.
    have hNd : (N : ℝ) ≤ (n : ℝ) + 1 := by
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrecip : 1 / ((n : ℝ) + 1) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hNpos hNd
    -- Since 0 ≤ x ≤ 1, the power x^(n+1) is at most 1.
    have hpow : x ^ (n + 1) ≤ 1 :=
      real_pow_le_one_of_unit x hx0 (by linarith) (n + 1)
    have hfrac : x ^ (n + 1) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
    -- Apply the logarithm remainder estimate for x ≥ 0.
    have herr := tII_2_20b n x hx0
    have hbound :
        |(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)) -
          Real.log (1 + x)| ≤ 1 / ((n : ℝ) + 1) := by
      rw [abs_sub_comm]
      exact le_trans herr hfrac
    exact lt_of_le_of_lt hbound (lt_of_le_of_lt hrecip hsmall)
  · -- For -1 < x < 0, use the geometric decay of powers of x.
    have hxneg : x < 0 := lt_of_not_ge hx0
    have hone : 0 < 1 + x := by linarith
    have hr : |x| < 1 := by
      rw [abs_of_neg hxneg]
      linarith
    -- Powers x^k tend to 0 since |x| < 1.
    have hpowlim : Lim (fun k : ℕ => x ^ k) 0 :=
      t2_8_1b x hr
    have htol : 0 < ε * (1 + x) := mul_pos heps hone
    obtain ⟨N, hN⟩ := hpowlim (ε * (1 + x)) htol
    refine ⟨N, fun n hn => ?_⟩
    have hk : n + 1 ≥ N := by omega
    -- The power |x|^(n+1) is small enough to absorb the coefficient.
    have hpower : |x| ^ (n + 1) < ε * (1 + x) := by
      have h : |x ^ (n + 1)| < ε * (1 + x) := by
        simpa using hN (n + 1) hk
      rw [abs_pow] at h
      exact h
    have hcoef : (1 / (1 + x)) * |x| ^ (n + 1) < ε := by
      calc
        _ = |x| ^ (n + 1) / (1 + x) := by ring
        _ < ε := (div_lt_iff₀ hone).2 hpower
    -- Apply the remainder estimate for negative x.
    have herr := tII_2_20c n x h₁ (le_of_lt hxneg)
    have hbound :
        |(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)) -
          Real.log (1 + x)| ≤ (1 / (1 + x)) * |x| ^ (n + 1) := by
      rw [abs_sub_comm]
      exact herr
    exact lt_of_le_of_lt hbound hcoef
end P_tII_2_20
alias tII_2_20 := P_tII_2_20.tII_2_20

/- II.2.21a: The derivative of the error of the arctangent series -/
namespace P_tII_2_21a
theorem tII_2_21a (I : Set ℝ) (n : ℕ) (x : ℝ) : HasDer I (fun t => Real.arctan t - ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) x ((-1) ^ n * x ^ (2 * n) / (1 + x ^ 2)) := by
  rw [t4_1_0w]
  have hglobal : ∀ m : ℕ, ∀ y : ℝ,
      HasDerivAt
        (fun t => Real.arctan t - ∑ k ∈ Finset.range m,
          (-1) ^ k * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        ((-1) ^ m * y ^ (2 * m) / (1 + y ^ 2)) y := by
    intro m
    induction m with
    | zero =>
        intro y
        simpa using (Real.hasDerivAt_arctan y)
    | succ m ih =>
        intro y
        -- Nonvanishing facts for the denominators.
        have hd : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have hd2 : (1 + y ^ 2) ≠ 0 := by positivity
        -- The power z ^ (2m+1) has derivative (2m+1) * y ^ (2m).
        have hpow : HasDerivAt (fun z : ℝ => z ^ (2 * m + 1))
            ((2 * (m : ℝ) + 1) * y ^ (2 * m)) y := by
          have h := hasDerivAt_pow (2 * m + 1) y
          rw [show 2 * m + 1 - 1 = 2 * m by omega] at h
          push_cast at h
          exact h
        -- The new summand (-1)^m z^(2m+1) / (2m+1) has derivative (-1)^m * y^(2m).
        have hterm0 := (hpow.const_mul ((-1 : ℝ) ^ m)).div_const (2 * (m : ℝ) + 1)
        have hval : (-1 : ℝ) ^ m * ((2 * (m : ℝ) + 1) * y ^ (2 * m)) / (2 * (m : ℝ) + 1)
            = (-1 : ℝ) ^ m * y ^ (2 * m) := by
          field_simp <;> ring
        rw [hval] at hterm0
        -- The sum up to m+1 equals the sum up to m minus the new summand.
        have hfun : (fun z : ℝ => Real.arctan z - ∑ k ∈ Finset.range (m + 1),
              (-1) ^ k * z ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
            = (fun z : ℝ => (Real.arctan z - ∑ k ∈ Finset.range m,
              (-1) ^ k * z ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
              - (-1) ^ m * z ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) := by
          funext z
          rw [Finset.sum_range_succ]
          ring
        -- Algebra: the difference of the two derivatives is the next formula.
        have hcalc : (-1 : ℝ) ^ m * y ^ (2 * m) / (1 + y ^ 2) - (-1 : ℝ) ^ m * y ^ (2 * m)
            = (-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1)) / (1 + y ^ 2) := by
          have hs : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by ring
          have hy : y ^ (2 * (m + 1)) = y ^ (2 * m) * y ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
          rw [hs, hy]
          field_simp <;> ring
        -- Subtracting the new summand gives the derivative at step m+1.
        have hnew : HasDerivAt (fun z : ℝ => Real.arctan z - ∑ k ∈ Finset.range (m + 1),
            (-1) ^ k * z ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
            ((-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1)) / (1 + y ^ 2)) y := by
          rw [hfun, ← hcalc]
          exact (ih y).sub hterm0
        exact hnew
  exact (hglobal n x).hasDerivWithinAt
end P_tII_2_21a
alias tII_2_21a := P_tII_2_21a.tII_2_21a

/- II.2.21b: The error of the arctangent series -/
namespace P_tII_2_21b
theorem tII_2_21b (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : |Real.arctan x - ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)| ≤ x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
  -- Name the remainder r and the comparison function g, with their defining equations.
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ → ℝ, r = fun t =>
      Real.arctan t - ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ → ℝ, g = fun y : ℝ => y ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := ⟨_, rfl⟩

  -- The remainder has derivative (-1)^n t^(2n)/(1+t^2) at every real t, by the earlier theorem on the whole line.
  have hr : ∀ t : ℝ, HasDerivAt r ((-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t := by
    intro t
    rw [hr_def]
    exact hasDerivWithinAt_univ.mp ((t4_1_0w Set.univ _ t _).mp (tII_2_21a Set.univ n t))

  -- The comparison function g has derivative t^(2n) at every real t.
  have hg : ∀ t : ℝ, HasDerivAt g (t ^ (2 * n)) t := by
    intro t
    rw [hg_def]
    have hc : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h := (hasDerivAt_pow (2 * n + 1) t).div_const (2 * (n : ℝ) + 1)
    refine h.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    rw [mul_div_right_comm, div_self hc, one_mul]

  -- The remainder's derivative is bounded by t^(2n) for t ≥ 0.
  have hq : ∀ t : ℝ, 0 ≤ t → |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| ≤ t ^ (2 * n) := by
    intro t ht
    have ha : |(-1 : ℝ) ^ n| = 1 := by simp
    have hp : 0 ≤ t ^ (2 * n) := pow_nonneg ht _
    have hd : 0 < 1 + t ^ 2 := by positivity
    rw [abs_div, abs_mul, ha, abs_of_nonneg hp, abs_of_pos hd, one_mul]
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hp (sq_nonneg t)]

  -- The sum g + r has derivative t^(2n) + q(t).
  have hF : ∀ t : ℝ, HasDerivAt (fun s => g s + r s)
      (t ^ (2 * n) + (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t :=
    fun t => (hg t).add (hr t)

  -- The difference g - r has derivative t^(2n) - q(t).
  have hG : ∀ t : ℝ, HasDerivAt (fun s => g s - r s)
      (t ^ (2 * n) - (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t :=
    fun t => (hg t).sub (hr t)

  -- Step 1: g + r is nondecreasing on [0, ∞), since its derivative is nonnegative there.
  have hplus : MonotoneOn (fun s => g s + r s) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t _ => (hF t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [(hF t).deriv]
      linarith [neg_abs_le ((-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)), hq t ht']

  -- Step 2: g - r is nondecreasing on [0, ∞), since its derivative is nonnegative there.
  have hminus : MonotoneOn (fun s => g s - r s) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t _ => (hG t).continuousAt.continuousWithinAt
    · exact fun t _ => (hG t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [(hG t).deriv]
      linarith [le_abs_self ((-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)), hq t ht']

  -- Step 3: both comparison functions vanish at 0.
  have hr0 : r 0 = 0 := by
    rw [hr_def]
    simp
  have hg0 : g 0 = 0 := by
    rw [hg_def]
    simp

  -- Step 4: monotonicity from 0 to x gives the two one-sided bounds.
  have hlo : 0 ≤ g x + r x := by
    have h := hplus (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
    simp only [hr0, hg0, zero_add] at h
    linarith

  have hhi : 0 ≤ g x - r x := by
    have h := hminus (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
    simp only [hr0, hg0, zero_add, sub_zero] at h
    linarith

  -- Step 5: combine the two bounds into |r x| ≤ g x and unfold the definitions.
  have hb : |r x| ≤ g x := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [hr_def, hg_def] at hb
  exact hb
end P_tII_2_21b
alias tII_2_21b := P_tII_2_21b.tII_2_21b

/- II.2.21: The arctangent series -/
namespace P_tII_2_21
lemma pow_le_one_aux (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (m : ℕ) : z ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- Multiplying a power at most one by z ≤ 1 keeps it at most one.
    rw [pow_succ]
    have h1 : z ^ m * z ≤ 1 * z := mul_le_mul_of_nonneg_right ih hz0
    linarith

lemma sum_neg_aux (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1) ^ k * (-x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) =
      -(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  -- Each odd power changes sign under negation, so the whole sum changes sign.
  calc
    (∑ k ∈ Finset.range n, (-1) ^ k * (-x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        = ∑ k ∈ Finset.range n, -((-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
          apply Finset.sum_congr rfl
          intro k _
          have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
          rw [Odd.neg_pow ho]
          ring
    _ = -(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
          rw [Finset.sum_neg_distrib]

lemma series_nonneg_aux (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Lim (fun n => ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (Real.arctan x) := by
  unfold Lim
  intro ε heps
  -- Choose N with 1/ε < N, so that 1/(2n+1) < ε for all n ≥ N.
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  show |(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      - Real.arctan x| < ε
  -- Compare N and n as real numbers.
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  -- The power x^(2n+1) is between 0 and 1.
  have hp : x ^ (2 * n + 1) ≤ 1 := pow_le_one_aux x hx0 hx1 (2 * n + 1)
  -- The error after n terms is at most x^(2n+1)/(2n+1).
  have hrem := tII_2_21b n x hx0
  -- The bound 1/(2n+1) is below ε for large n.
  have hsmall : 1 / (2 * (n : ℝ) + 1) < ε := by
    have hlt : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN hnR
    have hm : 1 < (n : ℝ) * ε := (div_lt_iff₀ heps).mp hlt
    rw [div_lt_iff₀ hden]
    nlinarith
  -- Since x^(2n+1) ≤ 1, the error is at most 1/(2n+1).
  have hbound : x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
    gcongr
  -- Combine the error bound with the smallness of 1/(2n+1).
  rw [abs_sub_comm]
  linarith [hrem, hbound, hsmall]

theorem tII_2_21 (x : ℝ) (hx : |x| ≤ 1) : SumsTo (fun n => (-1) ^ n * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (Real.arctan x) := by
  unfold SumsTo Lim
  by_cases hx0 : 0 ≤ x
  · -- Case 0 ≤ x ≤ 1: use the nonnegative lemma directly.
    have hx1 : x ≤ 1 := by
      rw [abs_of_nonneg hx0] at hx
      exact hx
    exact series_nonneg_aux x hx0 hx1
  · -- Case x < 0: reduce to the case -x using oddness of the partial sums.
    push_neg at hx0
    have hy0 : 0 ≤ -x := by linarith
    have hy1 : -x ≤ 1 := by
      rw [abs_of_neg hx0] at hx
      linarith
    have hpos := series_nonneg_aux (-x) hy0 hy1
    unfold Lim at hpos
    intro ε heps
    obtain ⟨N, hN⟩ := hpos ε heps
    refine ⟨N, ?_⟩
    intro n hn
    -- The partial sums at x are the negatives of those at -x.
    have hs : |(∑ k ∈ Finset.range n, (-1) ^ k * (-x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        - Real.arctan (-x)| < ε := hN n hn
    have hsum : (∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        = -(∑ k ∈ Finset.range n, (-1) ^ k * (-x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
      rw [sum_neg_aux x n, neg_neg]
    -- arctan is odd, so arctan x = -arctan(-x).
    have hatan : Real.arctan x = -Real.arctan (-x) := by
      have h := Real.arctan_neg (-x)
      rw [neg_neg] at h
      exact h
    have key : ∀ a b : ℝ, |-a - -b| = |a - b| := by
      intro a b
      rw [show -a - -b = -(a - b) by ring, abs_neg]
    show |(∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        - Real.arctan x| < ε
    rw [hsum, hatan, key]
    exact hs
end P_tII_2_21
alias tII_2_21 := P_tII_2_21.tII_2_21

/- II.2.22a: Recursion of the binomial coefficients -/
namespace P_tII_2_22a
theorem tII_2_22a (α : ℝ) (n : ℕ) : ((n : ℝ) + 1) * ((∏ k ∈ Finset.range (n + 1), (α - (k : ℝ))) / ((n + 1).factorial : ℝ)) = (α - n) * ((∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ)) := by
  -- Expand the product over range (n+1) and the factorial (n+1)! = (n+1) * n!.
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  -- The factorial n! is nonzero, so the division is well defined.
  have hfact : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  -- The factor n + 1 is nonzero.
  have hn : (n : ℝ) + 1 ≠ 0 := by
    positivity
  -- Clear the denominators; the cancellation of (n + 1) closes the identity.
  -- `<;> ring` is harmless if field_simp already closes the goal.
  field_simp [hfact, hn] <;> ring
end P_tII_2_22a
alias tII_2_22a := P_tII_2_22a.tII_2_22a

/- II.2.22b: The binomial series converges -/
namespace P_tII_2_22b
theorem finiteSupportConv (a : ℕ → ℝ) (N : ℕ)
    (hzero : ∀ n, n ≥ N → a n = 0) : Conv a := by
  -- The partial sums from N on are all equal to the sum of the first N terms.
  refine ⟨∑ k ∈ Finset.range N, a k, ?_⟩
  intro ε hε
  refine ⟨N, ?_⟩
  intro n hn
  -- range N is contained in range n, since N ≤ n.
  have hsub : Finset.range N ⊆ Finset.range n :=
    fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hn)
  -- The extra terms with index in [N, n) vanish, so the two partial sums agree.
  have hs : (∑ k ∈ Finset.range n, a k) = ∑ k ∈ Finset.range N, a k := by
    symm
    apply Finset.sum_subset hsub
    intro k hk hkN
    apply hzero k
    have hkN' : ¬ k < N := fun h => hkN (Finset.mem_range.mpr h)
    omega
  -- The difference of the partial sums is zero, which is less than ε.
  change |(∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range N, a k)| < ε
  rw [hs, sub_self, abs_zero]
  exact hε

theorem tII_2_22b (α x : ℝ) (hx : |x| < 1) : Conv (fun n => (∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ) * x ^ n) := by
  classical
  -- Case x = 0: every term vanishes from index 1 on.
  by_cases hx0 : x = 0
  · apply finiteSupportConv _ 1
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp [hx0, hn0]
  · -- Case α is a natural number m: the product vanishes from index m + 1 on.
    by_cases hα : ∃ m : ℕ, α = (m : ℝ)
    · obtain ⟨m, hm⟩ := hα
      apply finiteSupportConv _ (m + 1)
      intro n hn
      have hm' : m ∈ Finset.range n :=
        Finset.mem_range.mpr (by omega)
      have hp :
          (∏ k ∈ Finset.range n, (α - (k : ℝ))) = 0 :=
        Finset.prod_eq_zero hm' (by simp [hm])
      simp [hp]
    · -- General case: all terms are nonzero.
      let c : ℕ → ℝ :=
        fun n => (∏ k ∈ Finset.range n, (α - (k : ℝ))) /
          (n.factorial : ℝ)
      let a : ℕ → ℝ := fun n => c n * x ^ n
      -- Every term is nonzero.
      have ha0 : ∀ n, a n ≠ 0 := by
        intro n
        dsimp [a, c]
        apply mul_ne_zero
        · apply div_ne_zero
          · apply Finset.prod_ne_zero_iff.mpr
            intro k hk
            have hkα : α ≠ (k : ℝ) := by
              intro he
              exact hα ⟨k, he⟩
            exact sub_ne_zero.mpr hkα
          · exact_mod_cast Nat.factorial_ne_zero n
        · exact pow_ne_zero n hx0
      -- The denominators n + 1 tend to infinity.
      have hden :
          Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1)
            Filter.atTop Filter.atTop := by
        apply Filter.tendsto_atTop.2
        intro b
        filter_upwards [
          (Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop b)
        ] with n hn
        exact le_trans hn (by linarith)
      -- (α + 1) / (n + 1) tends to 0.
      have hsmall :
          Filter.Tendsto (fun n : ℕ => (α + 1) / ((n : ℝ) + 1))
            Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.div_atTop hden)
      -- The factor -1 + (α + 1) / (n + 1) tends to -1.
      have hq :
          Filter.Tendsto
            (fun n : ℕ => -1 + (α + 1) / ((n : ℝ) + 1))
            Filter.atTop (nhds (-1)) := by
        simpa using hsmall.const_add (-1)
      -- The ratio |a (n+1) / a n| tends to |x|.
      have hratio :
          Lim (fun n => |a (n + 1) / a n|) |x| := by
        apply (tII_1_0 _ _).2
        have hmul := hq.mul_const x
        have habs' : Filter.Tendsto
            (fun n : ℕ => |(-1 + (α + 1) / ((n : ℝ) + 1)) * x|)
            Filter.atTop (nhds |-1 * x|) := hmul.abs
        have heq : |-1 * x| = |x| := by simp
        rw [heq] at habs'
        -- Recurrence for the binomial coefficients c (n + 1).
        have hcoef (n : ℕ) :
            c (n + 1) =
              ((α - (n : ℝ)) / ((n : ℝ) + 1)) * c n := by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          calc
            c (n + 1) =
                ((n : ℝ) + 1) * c (n + 1) / ((n : ℝ) + 1) := by
                  field_simp
            _ = ((α - (n : ℝ)) * c n) / ((n : ℝ) + 1) := by
                  dsimp [c]
                  rw [tII_2_22a α n]
            _ = ((α - (n : ℝ)) / ((n : ℝ) + 1)) * c n := by
                  ring
        -- Recurrence for the terms a (n + 1).
        have hrec (n : ℕ) :
            a (n + 1) =
              (((α - (n : ℝ)) / ((n : ℝ) + 1)) * x) * a n := by
          dsimp [a]
          rw [hcoef, pow_succ]
          ring
        -- Rewrite the factor (α - n) / (n + 1) as -1 + (α + 1) / (n + 1).
        have hfactor (n : ℕ) :
            ((α - (n : ℝ)) / ((n : ℝ) + 1)) * x =
              (-1 + (α + 1) / ((n : ℝ) + 1)) * x := by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          congr 1
          field_simp <;> ring
        -- The ratio of consecutive terms, pointwise.
        have hpoint (n : ℕ) :
            |a (n + 1) / a n| =
              |(-1 + (α + 1) / ((n : ℝ) + 1)) * x| := by
          have hraw :
              a (n + 1) / a n =
                ((α - (n : ℝ)) / ((n : ℝ) + 1)) * x := by
            rw [hrec n, mul_div_assoc, div_self (ha0 n), mul_one]
          rw [hraw, hfactor]
        -- Transfer the limit to the ratio sequence.
        refine Filter.Tendsto.congr (fun n => ?_) habs'
        exact (hpoint n).symm
      -- Apply the ratio test: |x| < 1 gives absolute convergence.
      have htest := tII_1_13 a ha0 |x| hratio
      have habsconv : AbsConv a := htest.1 hx
      have hconv : Conv a := tII_1_15 a habsconv
      exact hconv
end P_tII_2_22b
alias tII_2_22b := P_tII_2_22b.tII_2_22b

/- II.2.22c: The differential equation of the binomial series -/
namespace P_tII_2_22c
theorem tII_2_22c (c : ℕ → ℝ) (α x s d : ℝ) (hc : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) = (α - n) * c n) (hs : SumsTo (fun n => c n * x ^ n) s) (hd : SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * x ^ n) d) : (1 + x) * d = α * s := by
  -- Finite identity: (1+x) * (partial sums of the d-series) - α * (partial sums of the s-series) = n * c n * x^n.
  have hfinite : ∀ n : ℕ,
      (1 + x) * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * x ^ k)
        - α * (∑ k ∈ Finset.range n, c k * x ^ k) = (n : ℝ) * c n * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      push_cast
      linear_combination ih + x ^ n * hc n
  -- The terms b n = ((n+1) c(n+1) x^n) tend to zero, since their series converges.
  have hb0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * x ^ n)
      Filter.atTop (nhds 0) :=
    (tII_1_0 (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * x ^ n) 0).mp
      (tII_1_2 (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * x ^ n) ⟨d, hd⟩)
  -- Shifted terms (n+1) c(n+1) x^(n+1) equal x times b n, so they also tend to zero.
  have hshift : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c (n + 1) * x ^ (n + 1))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c (n + 1) * x ^ (n + 1))
        = fun n : ℕ => x * (((n : ℝ) + 1) * c (n + 1) * x ^ n) := by
      funext n
      push_cast
      ring
    rw [heq]
    have h := hb0.const_mul x
    rw [mul_zero] at h
    exact h
  -- Removing the shift: n * c n * x^n tends to zero.
  have hrhs : Filter.Tendsto (fun n : ℕ => (n : ℝ) * c n * x ^ n) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  -- The combined series (1+x) b_k - α a_k converges to (1+x) d - α s.
  have hcomb := tII_1_3 (fun n : ℕ => ((n : ℝ) + 1) * c (n + 1) * x ^ n)
    (fun n : ℕ => c n * x ^ n) d s (1 + x) (-α) hd hs
  have hL : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n,
        ((1 + x) * (((k : ℝ) + 1) * c (k + 1) * x ^ k) + (-α) * (c k * x ^ k)))
      Filter.atTop (nhds ((1 + x) * d + (-α) * s)) :=
    (tII_1_0 (fun n : ℕ => ∑ k ∈ Finset.range n,
        ((1 + x) * (((k : ℝ) + 1) * c (k + 1) * x ^ k) + (-α) * (c k * x ^ k)))
      ((1 + x) * d + (-α) * s)).mp hcomb
  -- The partial sums of the combined series equal n * c n * x^n (by the finite identity).
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n,
        ((1 + x) * (((k : ℝ) + 1) * c (k + 1) * x ^ k) + (-α) * (c k * x ^ k))
        = (n : ℝ) * c n * x ^ n := by
    intro n
    have h1 : ∑ k ∈ Finset.range n,
        ((1 + x) * (((k : ℝ) + 1) * c (k + 1) * x ^ k) + (-α) * (c k * x ^ k))
        = (1 + x) * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * c (k + 1) * x ^ k)
          + (-α) * (∑ k ∈ Finset.range n, c k * x ^ k) := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        rw [ih]
        ring
    rw [h1]
    linear_combination hfinite n
  -- Uniqueness of limits: (1+x) d - α s = 0.
  have hzero := tendsto_nhds_unique (Filter.Tendsto.congr hsum hL) hrhs
  linear_combination hzero
end P_tII_2_22c
alias tII_2_22c := P_tII_2_22c.tII_2_22c

/- II.2.22d: The solution of the differential equation -/
namespace P_tII_2_22d
lemma aux_deriv (α y : ℝ) (hy : -1 < y) :
    HasDerivAt (fun z : ℝ => (1 + z) ^ (-α)) (1 * (-α) * (1 + y) ^ (-α - 1)) y := by
  -- The base 1 + z has derivative 1 at y.
  have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
    simpa using (hasDerivAt_id y).const_add 1
  -- The base is nonzero because y > -1.
  have hpos : (1 + y) ≠ 0 := (by linarith : (0:ℝ) < 1 + y).ne'
  -- Power rule for a real exponent applied to the base.
  exact h1.rpow_const (Or.inl hpos)

lemma aux_const_lt (G : ℝ → ℝ) (lo hi : ℝ)
    (hG : ∀ y, lo < y → y < hi → HasDerivAt G 0 y)
    (a b : ℝ) (h1 : lo < a) (h2 : b < hi) (hab : a < b) : G a = G b := by
  -- G is continuous on [a, b] because it is differentiable inside (lo, hi).
  have hcont : ContinuousOn G (Set.Icc a b) := by
    intro y hy
    exact (hG y (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt
  -- Mean value theorem: some interior point has slope equal to zero.
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope G (fun _ => (0:ℝ)) hab hcont
    (fun y hy => hG y (by linarith [hy.1]) (by linarith [hy.2]))
  have hba : b - a ≠ 0 := (by linarith : (0:ℝ) < b - a).ne'
  have h0 : (G b - G a) / (b - a) = 0 := hceq.symm
  have h3 := (div_eq_zero_iff.mp h0).resolve_right hba
  linarith

lemma aux_const (G : ℝ → ℝ) (lo hi : ℝ)
    (hG : ∀ y, lo < y → y < hi → HasDerivAt G 0 y)
    (a b : ℝ) (ha : lo < a) (ha' : a < hi) (hb : lo < b) (hb' : b < hi) : G a = G b := by
  -- Split on the order of a and b and use the ordered version.
  rcases lt_trichotomy a b with h | h | h
  · exact aux_const_lt G lo hi hG a b ha hb' h
  · rw [h]
  · exact (aux_const_lt G lo hi hG b a hb ha' h).symm

theorem tII_2_22d (α : ℝ) (f f' : ℝ → ℝ) (hd : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDer (Set.Ioo (-1) 1) f x (f' x)) (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (1 + x) * f' x = α * f x) (h0 : f 0 = 1) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : f x = (1 + x) ^ α := by
  -- Derivative of f at each interior point, as an unrestricted derivative.
  have hGd : ∀ y, -1 < y → y < 1 → HasDerivAt (fun z => f z * (1 + z) ^ (-α)) 0 y := by
    intro y h1 h2
    have hfy : HasDerivAt f (f' y) y :=
      ((t4_1_0w (Set.Ioo (-1) 1) f y (f' y)).mp (hd y ⟨h1, h2⟩)).hasDerivAt
        (Ioo_mem_nhds h1 h2)
    -- Product rule for f(z) * (1 + z)^(-α).
    have h2' : HasDerivAt (fun z => f z * (1 + z) ^ (-α))
        (f' y * (1 + y) ^ (-α) + f y * (1 * (-α) * (1 + y) ^ (-α - 1))) y :=
      hfy.mul (aux_deriv α y h1)
    -- The derivative vanishes by the differential equation.
    have hne : (1 + y) ≠ 0 := (by linarith : (0:ℝ) < 1 + y).ne'
    have hq : (1 + y) ^ (-α) = (1 + y) ^ (-α - 1) * (1 + y) := by
      rw [Real.rpow_sub_one hne]
      field_simp
    have hy' : (1 + y) * f' y = α * f y := h y ⟨h1, h2⟩
    have hz : f' y * (1 + y) ^ (-α) + f y * (1 * (-α) * (1 + y) ^ (-α - 1)) = 0 := by
      linear_combination (f' y) * hq + (1 + y) ^ (-α - 1) * hy'
    rw [hz] at h2'
    exact h2'
  -- G is constant on (-1, 1), so G x = G 0.
  have hGx : f x * (1 + x) ^ (-α) = f 0 * (1 + 0) ^ (-α) :=
    aux_const (fun z => f z * (1 + z) ^ (-α)) (-1) 1 hGd x 0 hx.1 hx.2
      (by norm_num) (by norm_num)
  have hGx' : f x * (1 + x) ^ (-α) = 1 := by
    rw [hGx, h0]
    simp
  -- The two powers are reciprocal.
  have hpos : (0:ℝ) < 1 + x := by linarith [hx.1]
  have hpowprod : (1 + x) ^ (-α) * (1 + x) ^ α = 1 := by
    rw [← Real.rpow_add hpos]
    simp
  calc f x = f x * ((1 + x) ^ (-α) * (1 + x) ^ α) := by rw [hpowprod, mul_one]
    _ = (f x * (1 + x) ^ (-α)) * (1 + x) ^ α := by ring
    _ = (1 + x) ^ α := by rw [hGx', one_mul]
end P_tII_2_22d
alias tII_2_22d := P_tII_2_22d.tII_2_22d

/- II.2.22: The binomial series -/
namespace P_tII_2_22
theorem tII_2_22 (α x : ℝ) (hx : |x| < 1) : SumsTo (fun n => (∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ) * x ^ n) ((1 + x) ^ α) := by
  -- Name the coefficients c n = (α)(α-1)...(α-n+1) / n!, keeping them opaque.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ n, c n = (∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ) :=
    ⟨_, fun n => rfl⟩
  -- The recurrence (n+1) c(n+1) = (α - n) c n holds for these coefficients.
  have hcoef : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) = (α - n) * c n := by
    intro n
    rw [hc (n + 1), hc n]
    exact tII_2_22a α n
  -- Rewriting the coefficient series at any point y as the binomial-type series.
  have hfun : ∀ y : ℝ, (fun n : ℕ => c n * y ^ n) =
      (fun n : ℕ => (∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ) * y ^ n) := by
    intro y
    funext n
    rw [hc n]
  -- For each y there is a sum value (trivially 0 when |y| ≥ 1).
  have hex : ∀ y : ℝ, ∃ s : ℝ, (|y| < 1 → SumsTo (fun n => c n * y ^ n) s) := by
    intro y
    by_cases hy : |y| < 1
    · have h2 : ∃ s, SumsTo (fun n => (∏ k ∈ Finset.range n, (α - (k : ℝ))) / (n.factorial : ℝ) * y ^ n) s :=
        tII_2_22b α y hy
      obtain ⟨s, hs⟩ := h2
      exact ⟨s, fun _ => by rw [hfun y]; exact hs⟩
    · exact ⟨0, fun h => absurd h hy⟩
  -- Pass from the pointwise existence to a single function f (Skolem form).
  obtain ⟨f, hf⟩ := Classical.skolem.mp hex
  -- For each y there is a derivative value of the differentiated series (trivially 0 when |y| ≥ 1).
  have hdex : ∀ y : ℝ, ∃ d : ℝ, (|y| < 1 →
      SumsTo (fun n => ((n : ℝ) + 1) * c (n + 1) * y ^ n) d ∧
        HasDer (Set.Ioo (-1 : ℝ) 1) f y d) := by
    intro y
    by_cases hy : |y| < 1
    · obtain ⟨d, hd⟩ := tII_2_11 c 1 f hf y hy
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hy⟩
  -- Pass from the pointwise existence to a single function g (Skolem form).
  obtain ⟨g, hg⟩ := Classical.skolem.mp hdex
  -- On the open interval, f has derivative g.
  have hder : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDer (Set.Ioo (-1 : ℝ) 1) f y (g y) := by
    intro y hy
    have hyabs : |y| < 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
    exact (hg y hyabs).2
  -- On the open interval, (1 + y) g y = α f y.
  have hode : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, (1 + y) * g y = α * f y := by
    intro y hy
    have hyabs : |y| < 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
    exact tII_2_22c c α y (f y) (g y) hcoef (hf y hyabs) (hg y hyabs).1
  -- The coefficient c 0 equals one.
  have hc0 : c 0 = 1 := by
    rw [hc 0]
    simp
  -- The partial sums at zero, from index 1 onward, are all equal to one.
  have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), c k * (0 : ℝ) ^ k) = 1 := by
    intro n
    induction n with
    | zero => simp [hc0]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp
  -- Hence the series at zero sums to one.
  have hsum0 : SumsTo (fun n => c n * (0 : ℝ) ^ n) 1 := by
    unfold SumsTo Lim
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show |(∑ k ∈ Finset.range (m + 1), c k * (0 : ℝ) ^ k) - 1| < ε
    rw [hpart m, sub_self, abs_zero]
    exact hε
  -- Uniqueness of sums gives f 0 = 1.
  have hf0 : SumsTo (fun n => c n * (0 : ℝ) ^ n) (f 0) := hf 0 (by norm_num)
  have hfzero : f 0 = 1 := tII_1_1 (fun n => c n * (0 : ℝ) ^ n) (f 0) 1 hf0 hsum0
  -- The point x lies in the open interval (-1, 1).
  have hxI : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  -- So f x = (1 + x) ^ α.
  have hres : f x = (1 + x) ^ α := tII_2_22d α f g hder hode hfzero x hxI
  -- The coefficient series at x sums to f x, which is (1 + x) ^ α.
  have key : SumsTo (fun n => c n * x ^ n) ((1 + x) ^ α) := by
    rw [← hres]
    exact hf x hx
  -- Translate the coefficient series back to the product form in the statement.
  rw [hfun x] at key
  exact key
end P_tII_2_22
alias tII_2_22 := P_tII_2_22.tII_2_22

