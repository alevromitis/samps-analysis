import AnalysisProofs.II.Definitions
import AnalysisProofs.I.Sequences
import AnalysisProofs.I.Continuity
import AnalysisProofs.II.Space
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

/-! # Limits and continuity in several variables -/

open Course
set_option linter.all false

/- II.5.1: The limit is unique -/
namespace P_tII_5_1
theorem tII_5_1 (n m : ℕ) (S : Set (Rn n)) (f : Rn n → Rn m) (x₀ : Rn n) (hx : AccR S x₀) (L M : Rn m) (hL : LimAt S f x₀ L) (hM : LimAt S f x₀ M) : L = M := by
  by_contra hneq
  -- Distinct limits have positive distance.
  have hd : 0 < ‖L - M‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  let ε : ℝ := ‖L - M‖ / 3
  -- This tolerance is positive.
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  -- Each limit supplies a radius for the same tolerance.
  obtain ⟨δL, hδLpos, hδL⟩ := hL ε hε
  obtain ⟨δM, hδMpos, hδM⟩ := hM ε hε
  -- Accumulation supplies a point close enough for both radii.
  obtain ⟨x, hxS, hxne, hxd⟩ :=
    hx (min δL δM) (by positivity)
  have hxdL : ‖x - x₀‖ < δL :=
    lt_of_lt_of_le hxd (min_le_left δL δM)
  have hxdM : ‖x - x₀‖ < δM :=
    lt_of_lt_of_le hxd (min_le_right δL δM)
  -- Both limit estimates hold at this point.
  have hfxL : ‖f x - L‖ < ε := hδL x hxS hxne hxdL
  have hfxM : ‖f x - M‖ < ε := hδM x hxS hxne hxdM
  -- The triangle inequality bounds the distance between the limits.
  have htri : ‖L - M‖ ≤ ‖L - f x‖ + ‖f x - M‖ := by
    calc
      ‖L - M‖ = ‖(L - f x) + (f x - M)‖ := by congr 1 <;> abel
      _ ≤ ‖L - f x‖ + ‖f x - M‖ := norm_add_le _ _
  -- Reversing a subtraction does not change its norm.
  have hrev : ‖L - f x‖ = ‖f x - L‖ := by
    rw [show L - f x = -(f x - L) by abel, norm_neg]
  -- The triangle bound contradicts the chosen tolerance.
  rw [hrev] at htri
  dsimp [ε] at hfxL hfxM
  linarith
end P_tII_5_1
alias tII_5_1 := P_tII_5_1.tII_5_1

/- II.5.2: Limits through sequences -/
namespace P_tII_5_2
theorem tII_5_2 (n : ℕ) (S : Set (Rn n)) (f : Rn n → ℝ) (x₀ : Rn n) (L : ℝ) : LimAt S f x₀ L ↔ ∀ x : ℕ → Rn n, (∀ k, x k ∈ S ∧ x k ≠ x₀) → SeqTo x x₀ → Lim (fun k => f (x k)) L := by
  constructor
  · -- Forward direction: an ε-δ limit forces the sequence of values to converge.
    intro h x hx hseq
    unfold Lim
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    obtain ⟨N, hN⟩ := hseq δ hδ
    refine ⟨N, fun k hk => ?_⟩
    have hout := hbound (x k) (hx k).1 (hx k).2 (hN k hk)
    simpa [Real.norm_eq_abs] using hout
  · -- Backward direction: argue by contradiction using a sequence approaching x₀.
    intro h
    unfold LimAt
    by_contra hcon
    push_neg at hcon
    -- Negating the limit gives a fixed error ε and, for every δ, a bad point within δ of x₀.
    obtain ⟨ε, hε, hbad⟩ := hcon
    -- For each index k, pick a bad point y with distance below 1/(k+1).
    have hex : ∀ k : ℕ, ∃ y : Rn n, y ∈ S ∧ y ≠ x₀ ∧ ‖y - x₀‖ < 1 / ((k : ℝ) + 1) ∧ ε ≤ ‖f y - L‖ := by
      intro k
      obtain ⟨y, hyS, hyne, hyd, hyf⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨y, hyS, hyne, hyd, hyf⟩
    choose x hxS hxne hxd hxf using hex
    -- The chosen points converge to x₀ since their distances are bounded by 1/(k+1).
    have hseq : SeqTo x x₀ := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun k hk => ?_⟩
      -- Turn k ≥ N into the inequality 1/η < k.
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1 : 1 / η < (k : ℝ) := lt_of_lt_of_le hN hkN
      -- Multiply by η to get 1 < η k.
      have h2 : η * (1 / η) = 1 := by field_simp
      have h3 : η * (1 / η) < η * (k : ℝ) := mul_lt_mul_of_pos_left hk1 hη
      have hηk : 1 < η * (k : ℝ) := by linarith
      -- Hence 1/(k+1) < η.
      have hfrac : 1 / ((k : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith
      exact lt_trans (hxd k) hfrac
    -- The sequence lies in S and avoids x₀.
    have hxS' : ∀ k, x k ∈ S ∧ x k ≠ x₀ := fun k => ⟨hxS k, hxne k⟩
    -- The assumed sequential property gives convergence of the values f(x k) to L.
    have hlim := h x hxS' hseq
    unfold Lim at hlim
    obtain ⟨N, hNlim⟩ := hlim ε hε
    -- At index N the value is within ε of L, contradicting the choice of x N.
    have hout : |f (x N) - L| < ε := hNlim N le_rfl
    have hgood : ‖f (x N) - L‖ < ε := by
      rw [Real.norm_eq_abs]
      exact hout
    exact absurd hgood (not_lt.mpr (hxf N))
end P_tII_5_2
alias tII_5_2 := P_tII_5_2.tII_5_2

/- II.5.3: Limits of sums, products and quotients -/
namespace P_tII_5_3
theorem tII_5_3 (n : ℕ) (S : Set (Rn n)) (f g : Rn n → ℝ) (x₀ : Rn n) (L M : ℝ) (hf : LimAt S f x₀ L) (hg : LimAt S g x₀ M) : LimAt S (fun x => f x + g x) x₀ (L + M) ∧ LimAt S (fun x => f x * g x) x₀ (L * M) ∧ ((∀ x ∈ S, g x ≠ 0) → M ≠ 0 → LimAt S (fun x => f x / g x) x₀ (L / M)) := by
  constructor
  · apply (tII_5_2 n S (fun x => f x + g x) x₀ (L + M)).mpr
    intro x hx hseq
    -- The values of f along the sequence converge to L.
    have hfseq : Lim (fun k => f (x k)) L :=
      (tII_5_2 n S f x₀ L).mp hf x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    -- The values of g along the sequence converge to M.
    have hgseq : Lim (fun k => g (x k)) M :=
      (tII_5_2 n S g x₀ M).mp hg x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    exact t2_6_1 (fun k => f (x k)) (fun k => g (x k)) L M hfseq hgseq
  constructor
  · apply (tII_5_2 n S (fun x => f x * g x) x₀ (L * M)).mpr
    intro x hx hseq
    -- The values of f along the sequence converge to L.
    have hfseq : Lim (fun k => f (x k)) L :=
      (tII_5_2 n S f x₀ L).mp hf x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    -- The values of g along the sequence converge to M.
    have hgseq : Lim (fun k => g (x k)) M :=
      (tII_5_2 n S g x₀ M).mp hg x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    exact t2_6_2 (fun k => f (x k)) (fun k => g (x k)) L M hfseq hgseq
  · intro hgn hM
    apply (tII_5_2 n S (fun x => f x / g x) x₀ (L / M)).mpr
    intro x hx hseq
    -- The values of f along the sequence converge to L.
    have hfseq : Lim (fun k => f (x k)) L :=
      (tII_5_2 n S f x₀ L).mp hf x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    -- The values of g along the sequence converge to M.
    have hgseq : Lim (fun k => g (x k)) M :=
      (tII_5_2 n S g x₀ M).mp hg x
        (fun k => ⟨(hx k).1, (hx k).2⟩) hseq
    -- Every denominator value along the sequence is nonzero.
    have hden : ∀ k, g (x k) ≠ 0 := fun k => hgn (x k) (hx k).1
    exact t2_6_5 (fun k => f (x k)) (fun k => g (x k)) L M hM hden hfseq hgseq
end P_tII_5_3
alias tII_5_3 := P_tII_5_3.tII_5_3

/- II.5.4: Vector functions coordinate by coordinate -/
namespace P_tII_5_4
theorem tII_5_4 (n m : ℕ) (S : Set (Rn n)) (f : Rn n → Rn m) (x₀ : Rn n) (L : Rn m) : LimAt S f x₀ L ↔ ∀ i, LimAt S (fun x => f x i) x₀ (L i) := by
  unfold LimAt
  constructor
  · -- Each coordinate of f tends to the matching coordinate of L, since |(f x - L) i| ≤ ‖f x - L‖.
    intro h i ε hε
    rcases h ε hε with ⟨δ, hδ, hlim⟩
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hdist
    have hsub := (tII_4_1 m (f x) L 0).2.1
    have hcoord := (tII_4_2 m (f x - L)).1 i
    calc
      ‖f x i - L i‖ = |(f x - L) i| := by
        rw [Real.norm_eq_abs, hsub i]
      _ ≤ ‖f x - L‖ := hcoord
      _ < ε := hlim x hx hne hdist
  · intro h ε hε
    by_cases hm : m = 0
    · -- If m = 0, the vector space is trivial, so the norm of f x - L is zero.
      subst hm
      refine ⟨1, by norm_num, ?_⟩
      intro x hx hne hdist
      have hsum0 : ∑ i : Fin 0, |(f x - L) i| = 0 := by simp
      have hup := (tII_4_2 0 (f x - L)).2
      have hnn := norm_nonneg (f x - L)
      linarith
    · -- Choose η = ε / (m + 1), so that m * η < ε.
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / ((m : ℝ) + 1) := ⟨_, rfl⟩
      have hη : 0 < η := by
        rw [hηdef]
        exact div_pos hε (by positivity)
      have hkey : η * ((m : ℝ) + 1) = ε := by
        rw [hηdef]
        field_simp
      -- For each coordinate, pick a radius giving error below η.
      have hex : ∀ i : Fin m, ∃ δ > 0, ∀ x ∈ S, x ≠ x₀ → ‖x - x₀‖ < δ → ‖f x i - L i‖ < η :=
        fun i => h i η hη
      choose d hdpos hcoord using hex
      -- Take the smallest of the finitely many radii; it is still positive.
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) d hne
      -- Within the common radius, every coordinate error is below η.
      have hsmall : ∀ x ∈ S, x ≠ x₀ → ‖x - x₀‖ < d j → ∀ i : Fin m, |(f x - L) i| < η := by
        intro x hx hne' hdist i
        have hsub := (tII_4_1 m (f x) L 0).2.1
        have hdisti : ‖x - x₀‖ < d i := lt_of_lt_of_le hdist (hmin i (Finset.mem_univ i))
        have hval := hcoord i x hx hne' hdisti
        rw [hsub i, ← Real.norm_eq_abs]
        exact hval
      -- Summing m errors, each below η, gives a bound of m * η.
      have hsum : ∀ x ∈ S, x ≠ x₀ → ‖x - x₀‖ < d j →
          ∑ i : Fin m, |(f x - L) i| ≤ (m : ℝ) * η := by
        intro x hx hne' hdist
        calc
          ∑ i : Fin m, |(f x - L) i| ≤ ∑ _i : Fin m, η :=
            Finset.sum_le_sum (fun i _ => le_of_lt (hsmall x hx hne' hdist i))
          _ = (m : ℝ) * η := by simp
      -- The choice of η makes m * η < ε.
      have hbound : (m : ℝ) * η < ε := by
        nlinarith [hkey, hη]
      -- The norm is bounded by the sum of the absolute coordinate errors.
      refine ⟨d j, hdpos j, ?_⟩
      intro x hx hne' hdist
      have hup := (tII_4_2 m (f x - L)).2
      have hs := hsum x hx hne' hdist
      linarith
end P_tII_5_4
alias tII_5_4 := P_tII_5_4.tII_5_4

/- II.5.5: Composition of continuous functions -/
namespace P_tII_5_5
theorem tII_5_5 (n m : ℕ) (S : Set (Rn n)) (T : Set (Rn m)) (f : Rn n → Rn m) (g : Rn m → ℝ) (hST : ∀ x ∈ S, f x ∈ T) (hf : CtsOn S f) (hg : CtsOn T g) : CtsOn S (fun x => g (f x)) := by
  intro x₀ hx₀ ε hε
  -- Continuity of g gives a radius controlling the output.
  have h_outer : ∃ δ > 0, ∀ y ∈ T, ‖y - f x₀‖ < δ → ‖g y - g (f x₀)‖ < ε :=
    hg (f x₀) (hST x₀ hx₀) ε hε
  obtain ⟨δg, hδg_pos, hδg⟩ := h_outer
  -- Continuity of f gives a radius that keeps its output within δg.
  have h_inner : ∃ δ > 0, ∀ x ∈ S, ‖x - x₀‖ < δ → ‖f x - f x₀‖ < δg :=
    hf x₀ hx₀ δg hδg_pos
  obtain ⟨δf, hδf_pos, hδf⟩ := h_inner
  refine ⟨δf, hδf_pos, ?_⟩
  intro x hx hx_dist
  -- The output of f is close enough to apply continuity of g.
  have h_close : ‖f x - f x₀‖ < δg := hδf x hx hx_dist
  exact hδg (f x) (hST x hx) h_close
end P_tII_5_5
alias tII_5_5 := P_tII_5_5.tII_5_5

/- II.5.6: Different limits along two sequences -/
namespace P_tII_5_6
theorem tII_5_6 (n : ℕ) (S : Set (Rn n)) (f : Rn n → ℝ) (x₀ : Rn n) (x y : ℕ → Rn n) (hx : ∀ k, x k ∈ S ∧ x k ≠ x₀) (hy : ∀ k, y k ∈ S ∧ y k ≠ x₀) (hx₀ : SeqTo x x₀) (hy₀ : SeqTo y x₀) (L M : ℝ) (hL : Lim (fun k => f (x k)) L) (hM : Lim (fun k => f (y k)) M) (hLM : L ≠ M) : ¬ ∃ K, LimAt S f x₀ K := by
  intro h
  rcases h with ⟨K, hK⟩
  -- The first sequence has limit K under the assumed pointwise limit.
  have hxK : Lim (fun k => f (x k)) K :=
    (tII_5_2 n S f x₀ K).mp hK x hx hx₀
  -- The second sequence also has limit K.
  have hyK : Lim (fun k => f (y k)) K :=
    (tII_5_2 n S f x₀ K).mp hK y hy hy₀
  -- Uniqueness of limits identifies L and K.
  have hLK : L = K := t2_2_6 (fun k => f (x k)) L K hL hxK
  -- Uniqueness of limits identifies M and K.
  have hMK : M = K := t2_2_6 (fun k => f (y k)) M K hM hyK
  -- Thus L and M must agree, contradicting the hypothesis.
  exact hLM (hLK.trans hMK.symm)
end P_tII_5_6
alias tII_5_6 := P_tII_5_6.tII_5_6

/- II.5.7: Continuous functions on closed bounded sets attain maximum and minimum -/
namespace P_tII_5_7
theorem aux_attainsMax (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A)
    (hb : BddR A) (hne : A.Nonempty) (f : Rn n → ℝ)
    (hf : CtsOn A f) : ∃ q ∈ A, ∀ x ∈ A, f x ≤ f q := by
  -- Step 1: f is bounded above on A. Otherwise pick points with f (x k) > k,
  -- extract a convergent subsequence, and get a contradiction from continuity.
  have hupper : ∃ K : ℝ, ∀ x ∈ A, f x ≤ K := by
    by_contra hn
    have hnot : ∀ K : ℝ, ∃ x, x ∈ A ∧ K < f x := by
      intro K
      by_contra hx
      push_neg at hx
      exact hn ⟨K, hx⟩
    choose x hx using fun k : ℕ => hnot (k : ℝ)
    -- Sequential compactness of A gives a convergent subsequence.
    have hcompact := (tII_4_10 n A).mp ⟨hA, hb⟩
    obtain ⟨φ, hφ, l, hlA, hseq⟩ := hcompact x (fun k => (hx k).1)
    -- Continuity of f at l makes the subsequence values converge to f l.
    have hcontLim : Lim (fun k => f (x (φ k))) (f l) := by
      intro ε heps
      obtain ⟨δ, hδ, hclose⟩ := hf l hlA ε heps
      obtain ⟨N, hN⟩ := hseq δ hδ
      refine ⟨N, ?_⟩
      intro k hk
      exact hclose (x (φ k)) (hx (φ k)).1 (hN k hk)
    -- A strictly increasing index map satisfies k ≤ φ k.
    have hφlb : ∀ k, k ≤ φ k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
          have hstep : φ k < φ (k + 1) := hφ (Nat.lt_add_one k)
          omega
    -- Pick an index k large enough that f l + 1 < k.
    obtain ⟨N, hN⟩ := hcontLim 1 (by norm_num)
    obtain ⟨t, ht⟩ := exists_nat_gt (f l + 1)
    obtain ⟨k, hkN, hkt⟩ : ∃ k : ℕ, k ≥ N ∧ k ≥ t :=
      ⟨max N t, le_max_left _ _, le_max_right _ _⟩
    -- The value at φ k exceeds k.
    have hlarge : (k : ℝ) < f (x (φ k)) :=
      lt_of_le_of_lt (by exact_mod_cast hφlb k) (hx (φ k)).2
    -- The value at φ k is within 1 of f l, hence below f l + 1.
    have hclose' : |f (x (φ k)) - f l| < 1 := hN k hkN
    have hsmall : f (x (φ k)) < f l + 1 := by
      have h2 := (abs_lt.mp hclose').2
      linarith
    have htk : f l + 1 < (k : ℝ) := by
      have : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkt
      linarith
    linarith
  -- Step 2: f(A) is nonempty and bounded above, so its supremum s exists.
  obtain ⟨K, hK⟩ := hupper
  have hneS : (f '' A).Nonempty := by
    rcases hne with ⟨a, ha⟩
    exact ⟨f a, ⟨a, ha, rfl⟩⟩
  have hboundS : BddAbove (f '' A) := by
    refine ⟨K, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hK x hx
  let s : ℝ := sSup (f '' A)
  -- Every value f x is at most s.
  have hsup : ∀ x ∈ A, f x ≤ s := by
    intro x hx
    exact le_csSup hboundS ⟨x, hx, rfl⟩
  -- For each k, some value of f on A lies within 1/(k+1) of s.
  have happrox : ∀ k : ℕ, ∃ x ∈ A, s - 1 / ((k : ℝ) + 1) < f x := by
    intro k
    by_contra h
    push_neg at h
    have hsle : s ≤ s - 1 / ((k : ℝ) + 1) := by
      apply csSup_le hneS
      rintro y ⟨x, hx, rfl⟩
      exact h x hx
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose x hx using happrox
  -- The chosen values f (x k) converge to s.
  have hlim : Lim (fun k => f (x k)) s := by
    intro ε heps
    have hne' : ε ≠ 0 := ne_of_gt heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 1 / ε < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) + 1 := by linarith
      linarith
    have hprod : (1 / ε) * ε < ((k : ℝ) + 1) * ε :=
      mul_lt_mul_of_pos_right hdiv heps
    have hcancel : (1 / ε) * ε = 1 := by
      field_simp
    have hsmall : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hlow : -ε < f (x k) - s := by
      have := (hx k).2
      linarith
    have hhigh : f (x k) - s < ε := by
      have := hsup (x k) (hx k).1
      linarith
    exact abs_lt.mpr ⟨hlow, hhigh⟩
  -- Step 3: a convergent subsequence of the chosen points gives a limit point l in A.
  have hcompact := (tII_4_10 n A).mp ⟨hA, hb⟩
  obtain ⟨φ, hφ, l, hlA, hseq⟩ := hcompact x (fun k => (hx k).1)
  have hcontLim : Lim (fun k => f (x (φ k))) (f l) := by
    intro ε heps
    obtain ⟨δ, hδ, hclose⟩ := hf l hlA ε heps
    obtain ⟨N, hN⟩ := hseq δ hδ
    refine ⟨N, ?_⟩
    intro k hk
    exact hclose (x (φ k)) (hx (φ k)).1 (hN k hk)
  -- The same subsequence of f (x k) also converges to s, so s = f l by uniqueness of limits.
  have hsub : Lim (fun k => f (x (φ k))) s :=
    t2_11_2 (fun k => f (x k)) s φ hφ hlim
  have hsl : s = f l := t2_2_6 _ _ _ hsub hcontLim
  -- Hence f l = s is at least f y for every y in A.
  refine ⟨l, hlA, fun y hy => ?_⟩
  have := hsup y hy
  linarith

theorem tII_5_7 (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A) (hb : BddR A) (hne : A.Nonempty) (f : Rn n → ℝ) (hf : CtsOn A f) : ∃ p ∈ A, ∃ q ∈ A, ∀ x ∈ A, f p ≤ f x ∧ f x ≤ f q := by
  -- The maximum exists for f itself.
  obtain ⟨q, hqA, hq⟩ := aux_attainsMax n A hA hb hne f hf
  -- The function -f is also continuous on A.
  have hneg : CtsOn A (fun x => -f x) := by
    intro x₀ hx₀ ε hε
    obtain ⟨δ, hδ, hcl⟩ := hf x₀ hx₀ ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hd
    have h1 := hcl x hx hd
    have h2 : -f x - -f x₀ = -(f x - f x₀) := by ring
    show ‖-f x - -f x₀‖ < ε
    rw [h2, norm_neg]
    exact h1
  -- Applying the maximum result to -f gives a minimum point for f.
  obtain ⟨p, hpA, hp⟩ := aux_attainsMax n A hA hb hne (fun x => -f x) hneg
  refine ⟨p, hpA, q, hqA, fun x hx => ⟨?_, hq x hx⟩⟩
  have h : -f x ≤ -f p := hp x hx
  linarith
end P_tII_5_7
alias tII_5_7 := P_tII_5_7.tII_5_7

/- II.5.8: Continuous functions on closed bounded sets are uniformly continuous -/
namespace P_tII_5_8
theorem tII_5_8 (n : ℕ) (A : Set (Rn n)) (hA : ClosedR A) (hb : BddR A) (f : Rn n → ℝ) (hf : CtsOn A f) : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ < δ → |f x - f y| < ε := by
  -- Triangle inequality in the form ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖
  have key : ∀ a b c : Rn n, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    intro a b c
    have h := tII_4_4 n (a - b) (b - c)
    rwa [show a - b + (b - c) = a - c by abel] at h
  by_contra hneg
  push_neg at hneg
  -- Suppose not: there is ε > 0 such that for every δ > 0 some pair in A is closer than δ but has f-values at least ε apart
  obtain ⟨ε, hε, hbad⟩ := hneg
  -- Build pairs x k, y k in A with ‖x k - y k‖ < 1/(k+1) and |f (x k) - f (y k)| ≥ ε
  have h : ∀ k : ℕ, ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ < 1 / ((k : ℝ) + 1) ∧ ε ≤ |f x - f y| :=
    fun k => hbad _ (by positivity)
  choose xs hxA ys hyA hd hfd using h
  -- By compactness (tII_4_10), a subsequence of xs converges to some l in A
  obtain ⟨φ, hφ, l, hlA, hl⟩ := (tII_4_10 n A).mp ⟨hA, hb⟩ xs hxA
  -- Along the same subsequence, ys also converges to l
  have hy : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ‖ys (φ k) - l‖ < η := by
    intro η hη
    obtain ⟨N1, hN1⟩ := hl (η / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 2 by linarith)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : N2 ≤ k := le_trans (le_max_right _ _) hk
    -- φ k ≥ k since φ is strictly increasing
    have hφk : k ≤ φ k := hφ.id_le k
    have hN2φ : N2 ≤ φ k := le_trans hk2 hφk
    have h1 : ‖xs (φ k) - l‖ < η / 2 := hN1 k hk1
    -- the distance 1/(φ k + 1) is small
    have hcast : (N2 : ℝ) ≤ ((φ k : ℕ) : ℝ) := by exact_mod_cast hN2φ
    have hle : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) < η / 2 := lt_of_le_of_lt hle hN2
    have h3 : ‖ys (φ k) - xs (φ k)‖ < 1 / (((φ k : ℕ) : ℝ) + 1) := by
      rw [norm_sub_rev]
      exact hd (φ k)
    have h4 := key (ys (φ k)) (xs (φ k)) l
    linarith
  -- Continuity of f at the limit l
  have hc : ∀ ε' > 0, ∃ δ > 0, ∀ x ∈ A, ‖x - l‖ < δ → ‖f x - f l‖ < ε' := hf l hlA
  obtain ⟨δ, hδ, hcδ⟩ := hc (ε / 2) (by linarith)
  -- Both sequences are eventually within δ of l
  obtain ⟨Nx, hNx⟩ := hl δ hδ
  obtain ⟨Ny, hNy⟩ := hy δ hδ
  have hx' : ‖xs (φ (max Nx Ny)) - l‖ < δ := hNx _ (le_max_left _ _)
  have hy' : ‖ys (φ (max Nx Ny)) - l‖ < δ := hNy _ (le_max_right _ _)
  -- Then the f-values are within ε/2 of f l, hence within ε of each other
  have a1 : |f (xs (φ (max Nx Ny))) - f l| < ε / 2 := by
    have := hcδ (xs (φ (max Nx Ny))) (hxA _) hx'
    rwa [Real.norm_eq_abs] at this
  have a2 : |f (ys (φ (max Nx Ny))) - f l| < ε / 2 := by
    have := hcδ (ys (φ (max Nx Ny))) (hyA _) hy'
    rwa [Real.norm_eq_abs] at this
  have t := abs_sub_le (f (xs (φ (max Nx Ny)))) (f l) (f (ys (φ (max Nx Ny))))
  rw [abs_sub_comm (f l) (f (ys (φ (max Nx Ny))))] at t
  -- This contradicts the choice of the pairs, which have |f x - f y| ≥ ε
  have hfin := hfd (φ (max Nx Ny))
  linarith
end P_tII_5_8
alias tII_5_8 := P_tII_5_8.tII_5_8

/- II.5.9: Intermediate values on convex sets -/
namespace P_tII_5_9
theorem tII_5_9 (n : ℕ) (S : Set (Rn n)) (hS : ConvexR S) (f : Rn n → ℝ) (hf : CtsOn S f) (x y : Rn n) (hx : x ∈ S) (hy : y ∈ S) (η : ℝ) (h : f x < η ∧ η < f y) : ∃ z ∈ S, f z = η := by
  let v : Rn n := y - x
  let g : ℝ → ℝ := fun t => f (x + t • v)

  -- The path x + t • v stays in the convex set S for every t in [0, 1].
  have hpath (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      x + t • v ∈ S := by
    exact hS x hx y hy t ht0 ht1

  -- The composed function g is continuous on [0, 1], using the norm estimate along the path.
  have hcont : ContOn (Set.Icc (0 : ℝ) 1) g := by
    intro t ht ε he
    let p : Rn n := x + t • v
    have hp : p ∈ S := hpath t ht.1 ht.2
    obtain ⟨δ, hδpos, hδ⟩ := hf p hp ε he
    have hpos : 0 < ‖v‖ + 1 := by positivity
    have hne : ‖v‖ + 1 ≠ 0 := ne_of_gt hpos
    refine ⟨δ / (‖v‖ + 1), div_pos hδpos hpos, ?_⟩
    intro s hs hdist
    let q : Rn n := x + s • v
    have hq : q ∈ S := hpath s hs.1 hs.2

    -- The difference of the two path points is (s - t) • v.
    have hvec : (x + s • v) - (x + t • v) = (s - t) • v := by
      rw [sub_smul]
      abel
    have hnorm : ‖q - p‖ = |s - t| * ‖v‖ := by
      show ‖(x + s • v) - (x + t • v)‖ = |s - t| * ‖v‖
      rw [hvec, norm_smul, Real.norm_eq_abs]

    -- Since |s - t| < δ / (‖v‖ + 1), we get |s - t| * (‖v‖ + 1) < δ.
    have hcancel : δ / (‖v‖ + 1) * (‖v‖ + 1) = δ := by
      field_simp
    have h1 : |s - t| * (‖v‖ + 1) < δ := by
      calc |s - t| * (‖v‖ + 1) < δ / (‖v‖ + 1) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_right hdist hpos
        _ = δ := hcancel

    -- Hence the distance between the path points is below δ.
    have hqdist : ‖q - p‖ < δ := by
      rw [hnorm]
      nlinarith [abs_nonneg (s - t), norm_nonneg v, h1]

    have hout : ‖f q - f p‖ < ε := hδ q hq hqdist
    rw [Real.norm_eq_abs] at hout
    exact hout

  -- The closed unit interval is an interval.
  have hI : IsInterval (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb z haz hzb
    rcases ha with ⟨ha0, ha1⟩
    rcases hb with ⟨hb0, hb1⟩
    exact ⟨le_trans ha0 haz, le_trans hzb hb1⟩

  -- The endpoint values of the path are g 0 = f x and g 1 = f y.
  have h0 : x + (0 : ℝ) • v = x := by
    simp
  have h1' : x + (1 : ℝ) • v = y := by
    simp [v]
  have hend : g 0 < η ∧ η < g 1 := by
    show f (x + (0 : ℝ) • v) < η ∧ η < f (x + (1 : ℝ) • v)
    rw [h0, h1']
    exact h

  -- Apply the intermediate value theorem on [0, 1] to the path.
  obtain ⟨ξ, hξ, hξeq⟩ :=
    t3_5_4 (Set.Icc (0 : ℝ) 1) hI g hcont 0 1
      ⟨le_refl _, zero_le_one⟩ ⟨zero_le_one, le_refl _⟩
      (by norm_num) η (Or.inl hend)

  -- The point x + ξ • v lies in S and f takes the value η there.
  let z : Rn n := x + ξ • v
  have hz : z ∈ S := hpath ξ (le_of_lt hξ.1) (le_of_lt hξ.2)
  refine ⟨z, hz, ?_⟩
  show f (x + ξ • v) = η
  exact hξeq
end P_tII_5_9
alias tII_5_9 := P_tII_5_9.tII_5_9

/- II.5.10: Intermediate values along a path -/
namespace P_tII_5_10
theorem tII_5_10 (n : ℕ) (S : Set (Rn n)) (γ : ℝ → Rn n) (hγ : CtsOn (Set.Icc (0 : ℝ) 1) γ) (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S) (f : Rn n → ℝ) (hf : CtsOn S f) (η : ℝ) (h : f (γ 0) < η ∧ η < f (γ 1)) : ∃ z ∈ S, f z = η := by
  let g : ℝ → ℝ := fun t => f (γ t)
  -- The closed unit interval contains every point between any two of its points.
  have hI : IsInterval (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy z hxz hzy
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    exact ⟨le_trans hx0 hxz, le_trans hzy hy1⟩
  -- Composing the path with f is continuous on the unit interval.
  have hg : ContOn (Set.Icc (0 : ℝ) 1) g := by
    intro t ht ε hε
    have htS : γ t ∈ S := hS t ht
    obtain ⟨δf, hδf, hclosef⟩ := hf (γ t) htS ε hε
    obtain ⟨δγ, hδγ, hcloseγ⟩ := hγ t ht δf hδf
    refine ⟨δγ, hδγ, ?_⟩
    intro x hx hdist
    have hpath : ‖γ x - γ t‖ < δf := hcloseγ x hx hdist
    have hout : ‖f (γ x) - f (γ t)‖ < ε :=
      hclosef (γ x) (hS x hx) hpath
    simpa only [Real.norm_eq_abs] using hout
  -- The endpoint values of the composed function lie on opposite sides of η.
  have hend : g 0 < η ∧ η < g 1 := by
    simpa [g] using h
  -- The intermediate value theorem on the interval gives a parameter with value η.
  obtain ⟨ξ, hξ, hξeq⟩ :=
    t3_5_4 (Set.Icc (0 : ℝ) 1) hI g hg 0 1
      (by norm_num) (by norm_num) (by norm_num) η
      (Or.inl hend)
  -- This parameter lies in the closed unit interval, so its path value is in S.
  have hξI : ξ ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hξ with ⟨hξ0, hξ1⟩
    exact ⟨le_of_lt hξ0, le_of_lt hξ1⟩
  exact ⟨γ ξ, hS ξ hξI, by simpa [g] using hξeq⟩
end P_tII_5_10
alias tII_5_10 := P_tII_5_10.tII_5_10

/- II.5.11: Squeeze rules for limits -/
namespace P_tII_5_11
theorem tII_5_11 (n : ℕ) (S : Set (Rn n)) (f g h : Rn n → ℝ) (x₀ : Rn n) (L : ℝ) : ((∀ x ∈ S, x ≠ x₀ → g x ≤ f x ∧ f x ≤ h x) → LimAt S g x₀ L → LimAt S h x₀ L → LimAt S f x₀ L) ∧ ((∀ x ∈ S, x ≠ x₀ → |f x| ≤ h x) → LimAt S h x₀ 0 → LimAt S f x₀ 0) := by
  constructor
  · intro hbound hg hh
    unfold LimAt at hg hh ⊢
    intro ε hε
    obtain ⟨δg, hδg, hgδ⟩ := hg ε hε
    obtain ⟨δh, hδh, hhδ⟩ := hh ε hε
    refine ⟨min δg δh, lt_min hδg hδh, ?_⟩
    intro x hx hne hxδ
    have hbounds : g x ≤ f x ∧ f x ≤ h x := hbound x hx hne
    have hδgx : ‖x - x₀‖ < δg := lt_of_lt_of_le hxδ (min_le_left _ _)
    have hδhx : ‖x - x₀‖ < δh := lt_of_lt_of_le hxδ (min_le_right _ _)
    have hgl : |g x - L| < ε := by
      simpa [Real.norm_eq_abs] using hgδ x hx hne hδgx
    have hhl : |h x - L| < ε := by
      simpa [Real.norm_eq_abs] using hhδ x hx hne hδhx
    have hglower : -ε < g x - L := (abs_lt.mp hgl).1
    have hhupper : h x - L < ε := (abs_lt.mp hhl).2
    have hresult : |f x - L| < ε := by
      apply abs_lt.mpr
      constructor <;> linarith
    simpa [Real.norm_eq_abs] using hresult
  · intro hbound hh
    unfold LimAt at hh ⊢
    intro ε hε
    obtain ⟨δ, hδ, hhδ⟩ := hh ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hne hxδ
    have hfx : |f x| ≤ h x := hbound x hx hne
    have hhx : |h x| < ε := by
      simpa [Real.norm_eq_abs] using hhδ x hx hne hxδ
    have hresult : |f x| < ε := by
      have hupper : h x < ε := (abs_lt.mp hhx).2
      linarith
    simpa [Real.norm_eq_abs] using hresult
end P_tII_5_11
alias tII_5_11 := P_tII_5_11.tII_5_11

/- II.5.12: Continuity through limits and sequences -/
namespace P_tII_5_12
theorem tII_5_12 (n : ℕ) (S : Set (Rn n)) (f : Rn n → ℝ) (x₀ : Rn n) (h₀ : x₀ ∈ S) : (CtsAt S f x₀ ↔ LimAt S f x₀ (f x₀)) ∧ (CtsAt S f x₀ ↔ ∀ x : ℕ → Rn n, (∀ k, x k ∈ S) → SeqTo x x₀ → Lim (fun k => f (x k)) (f x₀)) := by
  -- Continuity immediately gives the punctured limit.
  have hfirst : CtsAt S f x₀ ↔ LimAt S f x₀ (f x₀) := by
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, hb⟩ := h ε hε
      exact ⟨δ, hδ, fun x hx _ hdist => hb x hx hdist⟩
    · intro h ε hε
      obtain ⟨δ, hδ, hb⟩ := h ε hε
      refine ⟨δ, hδ, ?_⟩
      intro x hx hdist
      by_cases heq : x = x₀
      · subst x
        simpa using hε
      · exact hb x hx heq hdist
  -- The sequence characterization follows by applying continuity to each term.
  refine ⟨hfirst, ?_⟩
  constructor
  · intro h x hx hto
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    obtain ⟨N, hN⟩ := hto δ hδ
    refine ⟨N, ?_⟩
    intro k hk
    have hout := hb (x k) (hx k) (hN k hk)
    simpa only [Real.norm_eq_abs] using hout
  · intro h
    have hseq :
        ∀ y : ℕ → Rn n, (∀ k, y k ∈ S ∧ y k ≠ x₀) →
          SeqTo y x₀ → Lim (fun k => f (y k)) (f x₀) := by
      intro y hy hto
      apply h y
      · intro k
        exact (hy k).1
      · exact hto
    have hlim : LimAt S f x₀ (f x₀) :=
      (tII_5_2 n S f x₀ (f x₀)).2 hseq
    exact hfirst.mpr hlim
end P_tII_5_12
alias tII_5_12 := P_tII_5_12.tII_5_12

/- II.5.13a: Linear interpolation on one step -/
namespace P_tII_5_13a
theorem tII_5_13a (n : ℕ) (y : ℕ → Rn n) (k : ℕ) (s : ℝ) (h₁ : (k : ℝ) ≤ s) (h₂ : s ≤ k + 1) : y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊) = y k + (s - k) • (y (k + 1) - y k) := by
  -- The point s is nonnegative, since it is at least the natural number k.
  have hs0 : (0 : ℝ) ≤ s := le_trans (Nat.cast_nonneg k) h₁
  by_cases hst : s < (k : ℝ) + 1
  · -- Below the next integer, the floor of s is k.
    have hf : ⌊s⌋₊ = k :=
      (Nat.floor_eq_iff hs0).2 ⟨h₁, hst⟩
    -- Rewriting the floor to k makes both sides identical.
    rw [hf]
  · -- Otherwise s is at least k + 1, so together with s ≤ k + 1 it equals k + 1.
    have hst' : (k : ℝ) + 1 ≤ s := not_lt.mp hst
    have heq : s = (k : ℝ) + 1 := le_antisymm h₂ hst'
    rw [heq]
    -- The floor of k + 1 is k + 1.
    have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 :=
      (Nat.floor_eq_iff (by positivity)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hf]
    -- The left interpolation coefficient is zero.
    have hzero : (k : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = 0 := by
      push_cast
      ring
    -- The right interpolation coefficient is one.
    have hone : (k : ℝ) + 1 - (k : ℝ) = 1 := by
      ring
    rw [hzero, hone]
    -- Zero times a vector vanishes and one times a vector is itself, leaving a telescoping identity.
    simp only [zero_smul, one_smul, zero_add]
    abel
end P_tII_5_13a
alias tII_5_13a := P_tII_5_13a.tII_5_13a

/- II.5.13b: The interpolation of a sequence is continuous -/
namespace P_tII_5_13b
lemma tII_5_13b_affine_diff (n : ℕ) (y : ℕ → Rn n) (j : ℕ)
    (a b : ℝ) (ha₁ : (j : ℝ) ≤ a) (ha₂ : a ≤ (j : ℝ) + 1)
    (hb₁ : (j : ℝ) ≤ b) (hb₂ : b ≤ (j : ℝ) + 1) :
    ‖(y ⌊a⌋₊ + (a - (⌊a⌋₊ : ℝ)) • (y (⌊a⌋₊ + 1) - y ⌊a⌋₊)) -
      (y ⌊b⌋₊ + (b - (⌊b⌋₊ : ℝ)) • (y (⌊b⌋₊ + 1) - y ⌊b⌋₊))‖ =
      |a - b| * ‖y (j + 1) - y j‖ := by
  rw [tII_5_13a n y j a ha₁ ha₂, tII_5_13a n y j b hb₁ hb₂]
  calc
    ‖(y j + (a - j) • (y (j + 1) - y j)) -
        (y j + (b - j) • (y (j + 1) - y j))‖ =
        ‖(a - b) • (y (j + 1) - y j)‖ := by
          congr 1
          module
    _ = |a - b| * ‖y (j + 1) - y j‖ := by
          rw [norm_smul, Real.norm_eq_abs]

theorem tII_5_13b (n : ℕ) (y : ℕ → Rn n) : CtsOn (Set.Ici (0 : ℝ)) (fun s : ℝ => y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊)) := by
  intro s₀ hs₀
  intro ε hε
  let k := ⌊s₀⌋₊
  -- The floor is at most the point, which lies below the next integer.
  have hk₁ : (k : ℝ) ≤ s₀ := Nat.floor_le (Set.mem_Ici.mp hs₀)
  have hk₂ : s₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one s₀
  by_cases hks : (k : ℝ) < s₀
  · -- Away from an integer, nearby points stay in the same unit interval.
    let C := ‖y (k + 1) - y k‖
    let M := C + 1
    let δ := min (min (s₀ - (k : ℝ)) ((k : ℝ) + 1 - s₀)) (ε / M)
    -- The slope bound and the chosen radius are positive.
    have hC : 0 ≤ C := by
      dsimp [C]
      positivity
    have hM : 0 < M := by
      dsimp [M]
      linarith
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- The norm distance is the absolute difference of the inputs.
    have hnear : |x - s₀| < δ := by
      simpa [Real.norm_eq_abs] using hdist
    -- The radius keeps x within the same affine segment.
    have hδ₁ : δ ≤ s₀ - (k : ℝ) := by
      dsimp [δ]
      exact le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ₂ : δ ≤ (k : ℝ) + 1 - s₀ := by
      dsimp [δ]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    have hx₁ : (k : ℝ) ≤ x := by
      rw [abs_lt] at hnear
      linarith
    have hx₂ : x ≤ (k : ℝ) + 1 := by
      rw [abs_lt] at hnear
      linarith
    -- On this segment the interpolation has constant slope.
    have hdiff := tII_5_13b_affine_diff n y k x s₀ hx₁ hx₂ hk₁ (le_of_lt hk₂)
    -- The input distance times the slope is smaller than ε.
    have hstep : |x - s₀| * C < ε := by
      have hdist' : |x - s₀| < ε / M := by
        dsimp [δ] at hnear
        exact lt_of_lt_of_le hnear (min_le_right _ _)
      have hCM : C ≤ M := by
        dsimp [M]
        linarith
      calc
        |x - s₀| * C ≤ |x - s₀| * M :=
          mul_le_mul_of_nonneg_left hCM (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hdist' hM
        _ = ε := by field_simp [ne_of_gt hM]
    rw [hdiff]
    simpa [C] using hstep
  · -- At an integer, use the affine segment on whichever side x lies.
    have hkeq : s₀ = (k : ℝ) := le_antisymm (le_of_not_gt hks) hk₁
    let Cplus := ‖y (k + 1) - y k‖
    let Cminus := ‖y k - y (k - 1)‖
    let M := Cplus + Cminus + 1
    let δ := min 1 (ε / M)
    -- Both adjacent slopes are nonnegative.
    have hCplus : 0 ≤ Cplus := norm_nonneg _
    have hCminus : 0 ≤ Cminus := norm_nonneg _
    have hM : 0 < M := by
      dsimp [M]
      linarith
    have hδ : 0 < δ := lt_min one_pos (div_pos hε hM)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    -- The input distance is less than the chosen radius.
    have hnear : |x - s₀| < δ := by
      simpa [Real.norm_eq_abs] using hdist
    have hsmall : |x - s₀| < 1 := by
      dsimp [δ] at hnear
      exact lt_of_lt_of_le hnear (min_le_left _ _)
    have hdist' : |x - s₀| < ε / M := by
      dsimp [δ] at hnear
      exact lt_of_lt_of_le hnear (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
    by_cases hxk : (k : ℝ) ≤ x
    · -- On the right, both points use the segment beginning at k.
      have hx₂ : x ≤ (k : ℝ) + 1 := by
        linarith
      have hdiff := tII_5_13b_affine_diff n y k x s₀ hxk hx₂
        (le_of_eq hkeq.symm) (by linarith)
      have hstep : |x - s₀| * Cplus < ε := by
        have hCM : Cplus ≤ M := by
          dsimp [M]
          linarith
        calc
          |x - s₀| * Cplus ≤ |x - s₀| * M :=
            mul_le_mul_of_nonneg_left hCM (abs_nonneg _)
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hdist' hM
          _ = ε := by field_simp [ne_of_gt hM]
      rw [hdiff]
      exact hstep
    · -- On the left, both points use the segment ending at k.
      have hxlt : x < (k : ℝ) := not_le.mp hxk
      have hk1 : 1 ≤ k := by
        by_contra h
        have h0 : k = 0 := by omega
        have hkz : (k : ℝ) = 0 := by simp [h0]
        linarith [Set.mem_Ici.mp hx]
      obtain ⟨jj, hj⟩ : ∃ jj, k = jj + 1 := ⟨k - 1, by omega⟩
      have hkj : (k : ℝ) = (jj : ℝ) + 1 := by
        rw [hj]
        norm_num
      have hdiff := tII_5_13b_affine_diff n y jj x s₀
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hyk : jj + 1 = k := by omega
      have hCeq : ‖y (jj + 1) - y jj‖ = Cminus := by
        rw [hyk, show jj = k - 1 by omega]
      have hstep : |x - s₀| * Cminus < ε := by
        have hCM : Cminus ≤ M := by
          dsimp [M]
          linarith
        calc
          |x - s₀| * Cminus ≤ |x - s₀| * M :=
            mul_le_mul_of_nonneg_left hCM (abs_nonneg _)
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hdist' hM
          _ = ε := by field_simp [ne_of_gt hM]
      rw [hdiff, hCeq]
      exact hstep
end P_tII_5_13b
alias tII_5_13b := P_tII_5_13b.tII_5_13b

/- II.5.13c: The interpolation of a null sequence tends to zero -/
namespace P_tII_5_13c
-- Helper: a point on the segment a → b with parameter t in [0, 1] has norm below ε when both endpoints do.
theorem tII_5_13c_aux {n : ℕ} (a b : Rn n) (t ε : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : ‖a‖ < ε) (hb : ‖b‖ < ε) : ‖a + t • (b - a)‖ < ε := by
  -- Rewrite the interpolation as the convex combination (1 - t) • a + t • b.
  have hcomb : a + t • (b - a) = (1 - t) • a + t • b := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hcomb]
  -- The weight 1 - t is nonnegative.
  have h1 : 0 ≤ 1 - t := by linarith
  -- The norm of the combination is at most the weighted sum of the norms.
  have hn : ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
    calc ‖(1 - t) • a + t • b‖ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
      _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1, abs_of_nonneg ht0]
  -- Both norms are below the larger of them, which is below ε.
  have hmax : max ‖a‖ ‖b‖ < ε := max_lt ha hb
  -- The weighted sum is at most the larger norm, since the weights add to one.
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖a‖ ‖b‖) h1,
    mul_le_mul_of_nonneg_left (le_max_right ‖a‖ ‖b‖) ht0]

theorem tII_5_13c (n : ℕ) (y : ℕ → Rn n) (hy : SeqTo y 0) (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ s : ℝ, (M : ℝ) ≤ s → ‖y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊)‖ < ε := by
  -- Choose an index after which every term has norm less than ε.
  obtain ⟨M, hM⟩ := hy ε hε
  refine ⟨M, ?_⟩
  intro s hs
  -- M is nonnegative, so s is nonnegative.
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hs0 : 0 ≤ s := le_trans hM0 hs
  -- The floor index is at least M.
  have hkM : M ≤ ⌊s⌋₊ := Nat.le_floor hs
  -- The floor lies at most s, and s is less than the floor plus one.
  have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have hlt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  -- The fractional part t = s - ⌊s⌋₊ lies in [0, 1).
  have ht0 : 0 ≤ s - (⌊s⌋₊ : ℝ) := by linarith
  have ht1 : s - (⌊s⌋₊ : ℝ) < 1 := by linarith
  -- The next index is also at least M.
  have hk1M : M ≤ ⌊s⌋₊ + 1 := by omega
  -- Both neighboring terms have norm less than ε.
  have hyk : ‖y ⌊s⌋₊‖ < ε := by
    simpa using hM ⌊s⌋₊ hkM
  have hyk1 : ‖y (⌊s⌋₊ + 1)‖ < ε := by
    simpa using hM (⌊s⌋₊ + 1) hk1M
  -- Apply the helper to the segment between the two neighboring terms.
  exact tII_5_13c_aux (y ⌊s⌋₊) (y (⌊s⌋₊ + 1)) (s - (⌊s⌋₊ : ℝ)) ε ht0 ht1.le hyk hyk1
end P_tII_5_13c
alias tII_5_13c := P_tII_5_13c.tII_5_13c

/- II.5.13d: A subsequence with positive components in one direction -/
namespace P_tII_5_13d
theorem tII_5_13d (n : ℕ) (x : ℕ → Rn n) (hx : ∀ k, x k ≠ 0) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Rn n, ∀ k, 0 < dot (x (φ k)) u := by
  let e : ℕ → Rn n := fun k => (‖x k‖⁻¹) • x k
  -- Every normalized vector has norm one.
  have he_norm (k : ℕ) : ‖e k‖ = 1 := by
    have hp : 0 < ‖x k‖ := norm_pos_iff.mpr (hx k)
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    field_simp [ne_of_gt hp]
  -- The normalized sequence is bounded by one.
  obtain ⟨ψ, hψ, l, hseq⟩ :=
    tII_4_7 n e ⟨1, fun k => le_of_eq (he_norm k)⟩
  -- A tail of the subsequence lies close to its limit.
  obtain ⟨N, hN⟩ := hseq (1 / 2) (by norm_num)
  let v : Rn n := e (ψ N)
  -- The fixed vector has norm one.
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    exact he_norm (ψ N)
  -- Each tail vector is within distance one of the fixed vector.
  have hclose (k : ℕ) : ‖e (ψ (k + N)) - v‖ < 1 := by
    have h1 : ‖e (ψ (k + N)) - l‖ < 1 / 2 := hN (k + N) (by omega)
    have h2 : ‖v - l‖ < 1 / 2 := hN N le_rfl
    have hrev : ‖l - v‖ = ‖v - l‖ := norm_sub_rev l v
    have heq : e (ψ (k + N)) - v = (e (ψ (k + N)) - l) + (l - v) := by abel
    rw [heq]
    calc
      ‖(e (ψ (k + N)) - l) + (l - v)‖
          ≤ ‖e (ψ (k + N)) - l‖ + ‖l - v‖ := norm_add_le _ _
      _ < 1 := by
        rw [hrev]
        linarith
  -- The dot product of the fixed vector with itself is one.
  have hv_dot : dot v v = 1 := by
    have h := (tII_4_1 n v v 0).2.2.2.2
    rw [← h]
    simp [hv_norm]
  -- The tail vectors have positive dot product with the fixed vector.
  have htail_dot (k : ℕ) : 0 < dot (e (ψ (k + N))) v := by
    have hde : dot (e (ψ (k + N))) v = dot v v + dot (e (ψ (k + N)) - v) v := by
      have heq : e (ψ (k + N)) = v + (e (ψ (k + N)) - v) := by abel
      calc
        dot (e (ψ (k + N))) v = dot (v + (e (ψ (k + N)) - v)) v := by rw [← heq]
        _ = dot v v + dot (e (ψ (k + N)) - v) v := (tII_4_1d n v _ v 0).2.1
    -- Cauchy-Schwarz bounds the error term by the distance to v.
    have hbound : |dot (e (ψ (k + N)) - v) v| ≤ ‖e (ψ (k + N)) - v‖ := by
      have h := tII_4_3 n (e (ψ (k + N)) - v) v
      rw [hv_norm, mul_one] at h
      exact h
    have habs : |dot (e (ψ (k + N)) - v) v| < 1 :=
      lt_of_le_of_lt hbound (hclose k)
    have hlow : -1 < dot (e (ψ (k + N)) - v) v := (abs_lt.mp habs).1
    rw [hde, hv_dot]
    linarith
  -- Shifting the indices preserves strict monotonicity.
  have hshift : StrictMono (fun k : ℕ => ψ (k + N)) :=
    fun a b hab => hψ (show a + N < b + N by omega)
  -- Recover each original vector from its normalized version.
  have hrep (k : ℕ) :
      x (ψ (k + N)) = ‖x (ψ (k + N))‖ • e (ψ (k + N)) := by
    have hp : 0 < ‖x (ψ (k + N))‖ := norm_pos_iff.mpr (hx (ψ (k + N)))
    show x (ψ (k + N)) = ‖x (ψ (k + N))‖ • (‖x (ψ (k + N))‖⁻¹ • x (ψ (k + N)))
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hp), one_smul]
  refine ⟨fun k => ψ (k + N), hshift, v, ?_⟩
  intro k
  show 0 < dot (x (ψ (k + N))) v
  rw [hrep k, (tII_4_1d n (e (ψ (k + N))) v v ‖x (ψ (k + N))‖).2.2.1]
  exact mul_pos (norm_pos_iff.mpr (hx (ψ (k + N)))) (htail_dot k)
end P_tII_5_13d
alias tII_5_13d := P_tII_5_13d.tII_5_13d

/- II.5.13e: Segments on one side of the origin do not meet it -/
namespace P_tII_5_13e
theorem tII_5_13e (n : ℕ) (p q u : Rn n) (hp : 0 < dot p u) (hq : 0 < dot q u) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : p + t • (q - p) ≠ 0 := by
  -- Addition in the first argument splits the inner product.
  have hadd : dot (p + t • (q - p)) u = dot p u + dot (t • (q - p)) u :=
    (tII_4_1d n p (t • (q - p)) u 1).2.1
  -- Scalar multiplication in the first argument factors out the scalar.
  have hscalar : dot (t • (q - p)) u = t * dot (q - p) u :=
    (tII_4_1d n (q - p) u p t).2.2.1
  -- Subtraction in the second argument gives the difference of inner products.
  have hsub : dot u (q - p) = dot u q - dot u p :=
    (tII_4_1d n u q p 1).2.2.2.2.2
  -- Symmetry converts that difference to one with first argument q - p.
  have hdiff : dot (q - p) u = dot q u - dot p u := by
    calc
      dot (q - p) u = dot u (q - p) :=
        (tII_4_1d n (q - p) u p 1).1
      _ = dot u q - dot u p := hsub
      _ = dot q u - dot p u := by
        rw [(tII_4_1d n u q p 1).1, (tII_4_1d n u p q 1).1]
  -- The inner product is the convex combination of two positive values.
  have hval : dot (p + t • (q - p)) u =
      (1 - t) * dot p u + t * dot q u := by
    calc
      dot (p + t • (q - p)) u = dot p u + dot (t • (q - p)) u := hadd
      _ = dot p u + t * dot (q - p) u := by rw [hscalar]
      _ = dot p u + t * (dot q u - dot p u) := by rw [hdiff]
      _ = (1 - t) * dot p u + t * dot q u := by ring
  -- The convex combination is strictly positive.
  have hpos : 0 < dot (p + t • (q - p)) u := by
    rw [hval]
    by_cases ht : t < 1
    · have hleft : 0 < (1 - t) * dot p u :=
        mul_pos (by linarith) hp
      have hright : 0 ≤ t * dot q u :=
        mul_nonneg h0 (le_of_lt hq)
      linarith
    · have ht1 : t = 1 := by linarith
      simp [ht1, hq]
  -- A zero vector would have inner product zero, contradicting positivity.
  intro heq
  have hz : dot (p + t • (q - p)) u = dot 0 u :=
    congrArg (fun x : Rn n => dot x u) heq
  rw [hz] at hpos
  simpa [dot] using hpos
end P_tII_5_13e
alias tII_5_13e := P_tII_5_13e.tII_5_13e

/- II.5.13f: A curve through the points of a null sequence -/
namespace P_tII_5_13f
theorem tII_5_13f (n : ℕ) (y : ℕ → Rn n) (hy : SeqTo y 0) (h : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → y k + t • (y (k + 1) - y k) ≠ 0) : ∃ r : ℝ → Rn n, CtsOn Set.univ r ∧ r 0 = 0 ∧ (∀ t, t ≠ 0 → r t ≠ 0) ∧ ∀ k : ℕ, r (1 / ((k : ℝ) + 1)) = y k := by
  -- Introduce opaque names for the interpolated curve g, the reparametrisation q, and the curve r.
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Rn n, ∀ s : ℝ,
      g s = y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊) :=
    ⟨fun s => y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊), fun s => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, ∀ t : ℝ, q t = max (1 / |t| - 1) 0 :=
    ⟨fun t => max (1 / |t| - 1) 0, fun t => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ → Rn n, ∀ t : ℝ, r t = if t = 0 then 0 else g (q t) :=
    ⟨fun t => if t = 0 then 0 else g (q t), fun t => rfl⟩

  -- The interpolated curve g is continuous on the nonnegative half-line.
  have hgfun : g = fun s : ℝ => y ⌊s⌋₊ + (s - (⌊s⌋₊ : ℝ)) • (y (⌊s⌋₊ + 1) - y ⌊s⌋₊) :=
    funext hg
  have hgcts : CtsOn (Set.Ici (0 : ℝ)) g := by
    rw [hgfun]
    exact tII_5_13b n y

  -- The reparametrisation q is nonnegative.
  have hqnonneg : ∀ t : ℝ, 0 ≤ q t := by
    intro t
    rw [hq]
    exact le_max_right _ _

  -- r at zero is zero.
  have hr0 : r 0 = 0 := by
    rw [hr]
    simp

  -- The curve r is continuous at 0, using the tail bound tII_5_13c.
  have hrcts0 : CtsAt Set.univ r 0 := by
    intro ε hε
    obtain ⟨M, htail⟩ := tII_5_13c n y hy ε hε
    refine ⟨1 / ((M : ℝ) + 1), by positivity, ?_⟩
    intro t _ hnear
    -- Case t = 0 is trivial.
    by_cases ht : t = 0
    · rw [ht, sub_self, norm_zero]
      exact hε
    · -- Case t ≠ 0: the parameter 1/|t| - 1 is at least M.
      rw [sub_zero, Real.norm_eq_abs] at hnear
      have hpos : 0 < |t| := abs_pos.mpr ht
      have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hinv : (M : ℝ) + 1 < 1 / |t| := by
        rw [lt_div_iff₀ hpos]
        rw [lt_div_iff₀ hMpos] at hnear
        nlinarith [hnear]
      have hle : (M : ℝ) ≤ 1 / |t| - 1 := by linarith
      have hqM : (M : ℝ) ≤ q t := by
        rw [hq]
        exact le_trans hle (le_max_left _ _)
      have hsmall := htail (q t) hqM
      -- Identify r t - r 0 with the interpolation value.
      rw [hr0, hr t, if_neg ht, hg, sub_zero]
      exact hsmall

  -- The curve r is continuous at every point.
  have hrcts : CtsOn Set.univ r := by
    intro t _
    by_cases ht0 : t = 0
    · rw [ht0]
      exact hrcts0
    · -- q is continuous at t, since t ≠ 0.
      have hqfun : q = fun u : ℝ => max (1 / |u| - 1) 0 := funext hq
      have hqcts : ContinuousAt q t := by
        rw [hqfun]
        have h1 : ContinuousAt (fun u : ℝ => (1 : ℝ) / |u|) t :=
          continuousAt_const.div continuous_abs.continuousAt (abs_ne_zero.mpr ht0)
        have h2 : ContinuousAt (fun u : ℝ => (1 : ℝ) / |u| - 1) t :=
          h1.sub continuousAt_const
        exact h2.max continuousAt_const
      intro ε hε
      -- Use continuity of g at q t, then continuity of q at t.
      obtain ⟨δg, hδgpos, hδg⟩ := hgcts (q t) (Set.mem_Ici.mpr (hqnonneg t)) ε hε
      obtain ⟨δq, hδqpos, hδq⟩ := (Metric.continuousAt_iff.mp hqcts) δg hδgpos
      refine ⟨min δq (|t| / 2), lt_min hδqpos (half_pos (abs_pos.mpr ht0)), ?_⟩
      intro u _ hnear
      have hn : ‖u - t‖ < min δq (|t| / 2) := hnear
      -- Points u close to t are nonzero.
      have hu0 : u ≠ 0 := by
        intro hu
        rw [hu, zero_sub, norm_neg, Real.norm_eq_abs] at hn
        have hle2 : min δq (|t| / 2) ≤ |t| / 2 := min_le_right _ _
        have hab : 0 < |t| := abs_pos.mpr ht0
        linarith
      -- Then q u is close to q t.
      have hd : dist u t < δq := by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le hn (min_le_left _ _)
      have hqclose : dist (q u) (q t) < δg := hδq hd
      have hqclose' : ‖q u - q t‖ < δg := by
        rwa [dist_eq_norm] at hqclose
      have hgu := hδg (q u) (Set.mem_Ici.mpr (hqnonneg u)) hqclose'
      rw [hr u, hr t, if_neg hu0, if_neg ht0]
      exact hgu

  -- No nonzero parameter maps to the zero vector.
  have hrne : ∀ t : ℝ, t ≠ 0 → r t ≠ 0 := by
    intro t ht
    have hs : 0 ≤ q t := hqnonneg t
    -- The floor of q t gives a segment containing q t, and the hypothesis h applies there.
    have hθ0 : 0 ≤ q t - (⌊q t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hs)
    have hθ1 : q t - (⌊q t⌋₊ : ℝ) ≤ 1 := by
      linarith [Nat.lt_floor_add_one (q t)]
    rw [hr t, if_neg ht, hg]
    exact h ⌊q t⌋₊ (q t - (⌊q t⌋₊ : ℝ)) hθ0 hθ1

  -- At t = 1/(k+1), q t = k and the curve passes through y k.
  have hvalues : ∀ k : ℕ, r (1 / ((k : ℝ) + 1)) = y k := by
    intro k
    have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinvpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hden
    have hu : (1 / ((k : ℝ) + 1)) ≠ 0 := hinvpos.ne'
    -- q takes the value k at this parameter.
    have hqeq : q (1 / ((k : ℝ) + 1)) = (k : ℝ) := by
      rw [hq, abs_of_pos hinvpos]
      have hval : 1 / (1 / ((k : ℝ) + 1)) - 1 = (k : ℝ) := by
        rw [one_div_one_div]
        ring
      rw [hval]
      exact max_eq_left (Nat.cast_nonneg k)
    -- The interpolation at the integer k equals y k.
    have hfl : ⌊(k : ℝ)⌋₊ = k := by simp
    have hgk : g (k : ℝ) = y k := by
      rw [hg, hfl]
      simp
    rw [hr, if_neg hu, hqeq, hgk]

  refine ⟨r, hrcts, hr0, hrne, hvalues⟩
end P_tII_5_13f
alias tII_5_13f := P_tII_5_13f.tII_5_13f

/- II.5.13: Limits along curves -/
namespace P_tII_5_13
theorem tII_5_13 (n : ℕ) (f : Rn n → ℝ) (x₀ : Rn n) (L : ℝ) : LimAt Set.univ f x₀ L ↔ ∀ r : ℝ → Rn n, CtsOn Set.univ r → r 0 = x₀ → (∀ t, t ≠ 0 → r t ≠ x₀) → LimAt Set.univ (fun t : ℝ => f (r t)) 0 L := by
  constructor
  · -- Forward direction: continuity of the curve at 0 transfers the limit along it.
    intro h r hrcts hr0 hrne
    unfold LimAt at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    -- Continuity of r at 0 gives a radius η that keeps r t within δ of x₀.
    have hct := hrcts 0 (Set.mem_univ 0)
    obtain ⟨η, hη, hnear⟩ := hct δ hδ
    refine ⟨η, hη, fun t _ ht htn => ?_⟩
    -- For small t, the point r t is within δ of x₀.
    have hdist : ‖r t - x₀‖ < δ := by
      have h2 := hnear t (Set.mem_univ t) htn
      rw [hr0] at h2
      exact h2
    -- Hence f (r t) is within ε of L, since r t ≠ x₀ for t ≠ 0.
    exact hbound (r t) (Set.mem_univ _) (hrne t ht) hdist
  · -- Backward direction, by contradiction.
    intro hcurves
    by_contra hnot
    unfold LimAt at hnot
    push_neg at hnot
    obtain ⟨ε, hε, hfail⟩ := hnot
    -- For each k, pick a point x k close to x₀ where f misses L by at least ε.
    have hchoice : ∀ k : ℕ, ∃ x' : Rn n, x' ≠ x₀ ∧ ‖x' - x₀‖ < 1 / ((k : ℝ) + 1) ∧ ε ≤ ‖f x' - L‖ := by
      intro k
      obtain ⟨x', _, h1, h2, h3⟩ := hfail (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨x', h1, h2, h3⟩
    choose x hxne hxd hxf using hchoice
    -- Shift the points so that they are relative to x₀.
    obtain ⟨z, hzdef⟩ : ∃ z : ℕ → Rn n, ∀ k, z k = x k - x₀ := ⟨fun k => x k - x₀, fun k => rfl⟩
    -- Each shifted point is nonzero.
    have hz : ∀ k, z k ≠ 0 := by
      intro k
      rw [hzdef k]
      exact sub_ne_zero.mpr (hxne k)
    -- Extract a subsequence and direction u with all dot products positive.
    obtain ⟨φ, hφ, u, hu⟩ := tII_5_13d n z hz
    -- The shifted sequence tends to 0.
    have hzseq : SeqTo z 0 := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk => ?_⟩
      rw [hzdef k, sub_zero]
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by linarith
      have hrec : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk'
      exact (lt_of_lt_of_le (hxd k) hrec).trans hN
    -- The subsequence still tends to 0.
    obtain ⟨y, hydef⟩ : ∃ y : ℕ → Rn n, ∀ k, y k = z (φ k) := ⟨fun k => z (φ k), fun k => rfl⟩
    have hy : SeqTo y 0 := by
      have hyeq : y = fun k => z (φ k) := funext hydef
      rw [hyeq]
      exact tII_4_15 n z 0 hzseq φ hφ
    -- Points of the sequence have positive dot product with u.
    have hu' : ∀ k, 0 < dot (y k) u := by
      intro k
      rw [hydef k]
      exact hu k
    -- Segments between consecutive points avoid 0.
    have hseg : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → y k + t • (y (k + 1) - y k) ≠ 0 := by
      intro k t ht0 ht1
      exact tII_5_13e n (y k) (y (k + 1)) u (hu' k) (hu' (k + 1)) t ht0 ht1
    -- Build a continuous curve q through the points y k at times 1/(k+1).
    obtain ⟨q, hqcts, hq0, hqne, hqinterp⟩ := tII_5_13f n y hy hseg
    -- Translate the curve to start at x₀.
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ → Rn n, ∀ t, r t = x₀ + q t := ⟨fun t => x₀ + q t, fun t => rfl⟩
    -- The translated curve is continuous.
    have hrcts : CtsOn Set.univ r := by
      intro t _ η hη
      obtain ⟨δ, hδ, hnear⟩ := hqcts t (Set.mem_univ t) η hη
      refine ⟨δ, hδ, fun s _ hs => ?_⟩
      have h3 := hnear s (Set.mem_univ s) hs
      rw [hrdef s, hrdef t]
      have h4 : x₀ + q s - (x₀ + q t) = q s - q t := by abel
      rw [h4]
      exact h3
    -- The curve starts at x₀.
    have hr0 : r 0 = x₀ := by
      rw [hrdef 0, hq0, add_zero]
    -- The curve avoids x₀ away from time 0.
    have hrne : ∀ t, t ≠ 0 → r t ≠ x₀ := by
      intro t ht heq
      rw [hrdef t] at heq
      have hqt : q t = 0 := add_left_cancel (heq.trans (add_zero x₀).symm)
      exact hqne t ht hqt
    -- Apply the hypothesis to this curve.
    have hcurve := hcurves r hrcts hr0 hrne
    obtain ⟨δ, hδ, hnear⟩ := hcurve ε hε
    -- Choose a time t = 1/(N+1) small enough to be within δ.
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have htpos : 0 < 1 / ((N : ℝ) + 1) := by positivity
    have htne : (1 / ((N : ℝ) + 1)) ≠ 0 := ne_of_gt htpos
    have htd : ‖(1 / ((N : ℝ) + 1)) - 0‖ < δ := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos htpos]
      exact hN
    -- At this time the curve equals x (φ N).
    have hlim : ‖f (r (1 / ((N : ℝ) + 1))) - L‖ < ε :=
      hnear (1 / ((N : ℝ) + 1)) (Set.mem_univ _) htne htd
    have hrt : r (1 / ((N : ℝ) + 1)) = x (φ N) := by
      rw [hrdef, hqinterp N, hydef N, hzdef (φ N)]
      abel
    -- But f (x (φ N)) stays at least ε away from L, a contradiction.
    rw [hrt] at hlim
    have hfin := hxf (φ N)
    linarith
end P_tII_5_13
alias tII_5_13 := P_tII_5_13.tII_5_13

/- II.5.14: A bounded function times a null function -/
namespace P_tII_5_14
theorem tII_5_14 (n : ℕ) (S : Set (Rn n)) (f h : Rn n → ℝ) (x₀ : Rn n) (K : ℝ) (hf : ∀ x ∈ S, |f x| ≤ K) (hh : LimAt S h x₀ 0) : LimAt S (fun x => f x * h x) x₀ 0 := by
  intro ε hε
  -- Choose a radius that makes the null function small enough.
  obtain ⟨δ, hδ, hsmall⟩ := hh (ε / (|K| + 1)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro x hx hne hdist
  -- The null function is within the chosen bound at this point.
  have hhx := hsmall x hx hne hdist
  have hhabs : |h x| < ε / (|K| + 1) := by
    simpa [Real.norm_eq_abs] using hhx
  -- The chosen bound implies that the scaled absolute value is below ε.
  have hscaled : |h x| * (|K| + 1) < ε :=
    (lt_div_iff₀ (by positivity : 0 < |K| + 1)).mp hhabs
  -- The bounded factor is no larger than |K|.
  have hfb : |f x| ≤ |K| :=
    le_trans (hf x hx) (le_abs_self K)
  -- Multiplying the bound by |h x| preserves the inequality.
  have hprod : |f x| * |h x| ≤ |K| * |h x| :=
    mul_le_mul_of_nonneg_right hfb (abs_nonneg (h x))
  -- Adding one to |K| only increases the scaled absolute value.
  have hstep : |K| * |h x| ≤ (|K| + 1) * |h x| := by
    nlinarith [abs_nonneg (h x)]
  -- Combine the bounds to control the product.
  have hresult : |f x| * |h x| < ε := by
    nlinarith [hprod, hstep, hscaled]
  simpa [Real.norm_eq_abs, abs_mul] using hresult
end P_tII_5_14
alias tII_5_14 := P_tII_5_14.tII_5_14

