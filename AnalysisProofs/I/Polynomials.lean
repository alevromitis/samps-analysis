import AnalysisProofs.I.Definitions
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-! # Partial fractions -/

open Course
set_option linter.all false

/- 6.7.2a: A quadratic with negative discriminant is irreducible -/
namespace P_t6_7_2a
theorem t6_7_2a (b c : ℝ) (hΔ : b ^ 2 - 4 * c < 0) : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).Monic ∧ (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree = 2 ∧ Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ) := by
  -- Rewrite the square term so the quadratic degree lemmas apply.
  have hq :
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ) =
        Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c := by
    simp
  rw [hq]
  -- The leading coefficient is one, so the polynomial is monic.
  have hmon :
      (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).Monic := by
    unfold Polynomial.Monic
    rw [Polynomial.leadingCoeff_quadratic one_ne_zero]
  -- The quadratic has natural degree two.
  have hdeg :
      (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree = 2 :=
    Polynomial.natDegree_quadratic one_ne_zero
  -- The negative discriminant rules out every real root.
  have hnot :
      ∀ x : ℝ,
        ¬ (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).IsRoot x := by
    intro x hx
    -- Evaluating at a root gives the corresponding quadratic equation.
    have he : x ^ 2 + b * x + c = 0 := by
      have h := hx
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_mul] at h
      linarith
    -- Completing the square contradicts the negative discriminant.
    nlinarith [sq_nonneg (2 * x + b)]
  -- The degree is at least two.
  have h2 :
      2 ≤
        (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree :=
    le_of_eq hdeg.symm
  -- The degree is at most three.
  have h3 :
      (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree ≤ 3 :=
    (le_of_eq hdeg).trans (by norm_num)
  -- The polynomial is nonzero, since its degree is two.
  have hq0 :
      (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ) ≠ 0 := by
    intro hz
    rw [hz] at hdeg
    simp at hdeg
  -- No roots implies that the multiset of roots is zero.
  have hroots :
      (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ).roots = 0 := by
    by_contra hr
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hr
    exact hnot x ((Polynomial.mem_roots hq0).mp hx)
  -- A monic degree-two or three polynomial with no roots is irreducible.
  have hirr :
      Irreducible
        (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℝ) :=
    (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmon h2 h3).2 hroots
  exact ⟨hmon, hdeg, hirr⟩
end P_t6_7_2a
alias t6_7_2a := P_t6_7_2a.t6_7_2a

/- 6.7.2b: Monic irreducible real polynomials -/
namespace P_t6_7_2b
theorem t6_7_2b (q : Polynomial ℝ) (hq : q.Monic) (hi : Irreducible q) : (∃ a : ℝ, q = Polynomial.X - Polynomial.C a) ∨ ∃ b c : ℝ, b ^ 2 - 4 * c < 0 ∧ q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  -- The natural degree of q is at most two, since its degree is at most two.
  have hdeg : q.natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_degree_le.mpr (by exact_mod_cast hi.degree_le_two)
  -- An irreducible polynomial has positive degree.
  have hpos : 0 < q.natDegree := hi.natDegree_pos
  -- So the degree is exactly one or exactly two.
  have hcases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with h1 | h2
  · -- In degree one, a monic polynomial is X + C c for some c.
    have he := Polynomial.Monic.eq_X_add_C hq h1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = q.coeff 0 := ⟨_, rfl⟩
    rw [← hc] at he
    -- Then q = X - C (-c), which is the first disjunct.
    left
    refine ⟨-c, ?_⟩
    rw [he, map_neg, sub_neg_eq_add]
  · -- The leading coefficient of q is one, so the coefficient of X^2 is one.
    have hl : q.leadingCoeff = 1 := hq
    have hcoeff2 : q.coeff 2 = 1 := by
      unfold Polynomial.leadingCoeff at hl
      rw [h2] at hl
      exact hl
    -- Coefficient comparison shows q is a monic quadratic with some b and c.
    have hform : ∃ b c : ℝ, q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
      refine ⟨q.coeff 1, q.coeff 0, ?_⟩
      apply Polynomial.ext
      intro n
      -- Split into small indices (0, 1, 2) and indices at least three.
      rcases Nat.lt_or_ge n 3 with hn | hn
      · -- For n below three, compare the coefficients directly.
        interval_cases n <;> simp [hcoeff2, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
      · -- For n at least three, both sides vanish.
        have hzero : q.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have k1 : n ≠ 0 := by omega
        have k2 : n ≠ 1 := by omega
        have k3 : n ≠ 2 := by omega
        have k1' : (0 : ℕ) ≠ n := by omega
        have k2' : (1 : ℕ) ≠ n := by omega
        have k3' : (2 : ℕ) ≠ n := by omega
        simp [hzero, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow,
          k1, k2, k3, k1', k2', k3']
    obtain ⟨b, c, hform⟩ := hform
    -- Split on the sign of the discriminant.
    by_cases hd : b ^ 2 - 4 * c < 0
    · -- A negative discriminant is the second disjunct.
      exact Or.inr ⟨b, c, hd, hform⟩
    · -- A nonnegative discriminant gives a real square root s.
      have hdisc : 0 ≤ b ^ 2 - 4 * c := not_lt.mp hd
      have hsqrt : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c :=
        Real.sq_sqrt hdisc
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (b ^ 2 - 4 * c) := ⟨_, rfl⟩
      rw [← hs] at hsqrt
      -- The quadratic formula value (-b + s) / 2 is a root of X^2 + bX + c.
      have hval : ((-b + s) / 2) ^ 2 + b * ((-b + s) / 2) + c = 0 := by
        linear_combination (1 / 4 : ℝ) * hsqrt
      have hroot : q.IsRoot ((-b + s) / 2) := by
        show Polynomial.eval ((-b + s) / 2) q = 0
        rw [hform]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        linarith [hval]
      -- An irreducible polynomial with a root has degree one, contradicting degree two.
      have hlinear := Polynomial.degree_eq_one_of_irreducible_of_root hi hroot
      have hn1 : q.natDegree = 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some (by exact_mod_cast hlinear)
      exfalso
      omega
end P_t6_7_2b
alias t6_7_2b := P_t6_7_2b.t6_7_2b

/- 6.7.2: Real polynomials are products of linear and quadratic factors -/
namespace P_t6_7_2
theorem t6_7_2_factor (Q : Polynomial ℝ) (hQ : Q.Monic) (hnu : ¬ IsUnit Q) :
    ∃ q Q₁ : Polynomial ℝ, q.Monic ∧ Irreducible q ∧ Q = q * Q₁ := by
  -- Take an irreducible divisor q0 of Q.
  obtain ⟨q0, hq0irr, hq0dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQ.ne_zero
  have hq0ne : q0 ≠ 0 := hq0irr.ne_zero
  -- Its normalization is monic, still irreducible, and still divides Q.
  have hassoc : Associated (normalize q0) q0 := normalize_associated q0
  obtain ⟨Q₁, hfac⟩ := dvd_trans hassoc.dvd hq0dvd
  exact ⟨normalize q0, Q₁, Polynomial.monic_normalize hq0ne,
    hassoc.symm.irreducible hq0irr, hfac⟩

theorem t6_7_2 (Q : Polynomial ℝ) (hQ : Q.Monic) : ∃ (r : Multiset ℝ) (s : Multiset (ℝ × ℝ)), (∀ p ∈ s, p.1 ^ 2 - 4 * p.2 < 0) ∧ Q = (r.map (fun a => Polynomial.X - Polynomial.C a)).prod * (s.map (fun p => Polynomial.X ^ 2 + Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2)).prod := by
  -- Strong induction on the degree n, for all monic Q of degree n.
  have hmain :
      ∀ n : ℕ, ∀ Q : Polynomial ℝ, Q.Monic → Q.natDegree = n →
        ∃ (r : Multiset ℝ) (s : Multiset (ℝ × ℝ)),
          (∀ p ∈ s, p.1 ^ 2 - 4 * p.2 < 0) ∧
          Q =
            (r.map (fun a => Polynomial.X - Polynomial.C a)).prod *
              (s.map (fun p => Polynomial.X ^ 2 + Polynomial.C p.1 * Polynomial.X +
                Polynomial.C p.2)).prod := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Q hQ hn
        by_cases hzero : n = 0
        · -- Degree 0: Q = 1, so both multisets are empty.
          have hdeg : Q.natDegree = 0 := by rw [hn, hzero]
          have hQone : Q = 1 := hQ.natDegree_eq_zero.mp hdeg
          refine ⟨0, 0, ?_, ?_⟩
          · simp
          · rw [hQone]
            simp
        · -- Positive degree: Q is not a unit.
          have hnu : ¬ IsUnit Q := by
            intro hu
            have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
            omega
          -- Split off an irreducible monic factor q, Q = q * Q₁.
          obtain ⟨q, Q₁, hqm, hqi, hfac⟩ := t6_7_2_factor Q hQ hnu
          -- The cofactor Q₁ is monic.
          have hprod : (q * Q₁).Monic := by
            rw [← hfac]
            exact hQ
          have hQ₁ : Q₁.Monic := Polynomial.Monic.of_mul_monic_left hqm hprod
          -- The degree of q is positive, since q is irreducible.
          have hqpos : 0 < q.natDegree := by
            rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
            · exfalso
              have hq1 : q = 1 := hqm.natDegree_eq_zero.mp h0
              rw [hq1] at hqi
              exact not_irreducible_one hqi
            · exact h0
          -- Degrees add, so Q₁ has smaller degree than Q.
          have hdegeq : Q.natDegree = q.natDegree + Q₁.natDegree := by
            rw [hfac]
            exact Polynomial.natDegree_mul hqm.ne_zero hQ₁.ne_zero
          have hQ₁lt : Q₁.natDegree < n := by
            omega
          -- Apply the induction hypothesis to Q₁.
          obtain ⟨r, s, hs, hrepr⟩ := ih Q₁.natDegree hQ₁lt Q₁ hQ₁ rfl
          -- Case split: q is linear or an irreducible quadratic.
          rcases t6_7_2b q hqm hqi with hlinear | hquadratic
          · -- Linear factor: add its root a to r.
            rcases hlinear with ⟨a, hq⟩
            refine ⟨a ::ₘ r, s, hs, ?_⟩
            rw [hfac, hq, hrepr]
            simp only [Multiset.map_cons, Multiset.prod_cons]
            ring
          · -- Quadratic factor: add (b, c) to s.
            rcases hquadratic with ⟨b, c, hbc, hq⟩
            refine ⟨r, (b, c) ::ₘ s, ?_, ?_⟩
            · intro p hp
              rcases Multiset.mem_cons.mp hp with h | h
              · rw [h]
                exact hbc
              · exact hs p h
            · rw [hfac, hq, hrepr]
              simp only [Multiset.map_cons, Multiset.prod_cons]
              ring
  -- Apply the claim with n = natDegree Q.
  exact hmain Q.natDegree Q hQ rfl
end P_t6_7_2
alias t6_7_2 := P_t6_7_2.t6_7_2

/- 6.7.3c: Removing a multiple of a coprime polynomial -/
namespace P_t6_7_3c
theorem t6_7_3c (q G P : Polynomial ℝ) (hq : q.Monic) (hc : IsCoprime q G) : ∃ L P₁ : Polynomial ℝ, L.degree < q.degree ∧ P = L * G + q * P₁ := by
  -- Obtain a Bézout identity for the coprime polynomials.
  rcases hc with ⟨u, v, huv⟩
  -- Choose the remainder of P * v upon division by q.
  let L : Polynomial ℝ := (P * v) %ₘ q
  -- Choose the quotient needed to complete the Bézout decomposition.
  let P₁ : Polynomial ℝ := P * u + ((P * v) /ₘ q) * G
  -- The remainder has degree less than the degree of the monic divisor.
  have hdeg : L.degree < q.degree := by
    dsimp [L]
    exact Polynomial.degree_modByMonic_lt _ hq
  -- Division by a monic polynomial expresses P * v as remainder plus quotient.
  have hdiv : P * v = L + q * ((P * v) /ₘ q) := by
    simpa [L, add_comm] using (Polynomial.modByMonic_add_div (P * v) q).symm
  -- Use the Bézout identity and division equation to obtain the desired form.
  have hrepr : P = L * G + q * P₁ := by
    calc
      P = P * (u * q + v * G) := by rw [huv]; ring
      _ = P * u * q + (P * v) * G := by ring
      _ = L * G + q * P₁ := by
        rw [hdiv]
        dsimp [P₁]
        ring
  exact ⟨L, P₁, hdeg, hrepr⟩
end P_t6_7_3c
alias t6_7_3c := P_t6_7_3c.t6_7_3c

/- 6.7.3d: Partial fractions exist, without the degree of the remainder -/
namespace P_t6_7_3d
theorem t6_7_3d (q G : Polynomial ℝ) (hq : q.Monic) (hc : IsCoprime q G) (n : ℕ) (P : Polynomial ℝ) : ∃ (A : Fin n → Polynomial ℝ) (R : Polynomial ℝ), (∀ i, (A i).degree < q.degree) ∧ P = (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G + R * q ^ n := by
  induction n generalizing P with
  | zero =>
      -- With no summands, take R = P; the claim reduces to P = P.
      refine ⟨fun i => Fin.elim0 i, P, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · simp
  | succ n ih =>
      -- Split off one step: P = L * G + q * P₁ with deg L < deg q.
      obtain ⟨L, P₁, hL, hP⟩ := t6_7_3c q G P hq hc
      -- Apply the induction hypothesis to P₁.
      obtain ⟨A, R, hA, hIH⟩ := ih P₁
      -- The extended sum equals the old sum times q, plus L.
      have hsum : (∑ i : Fin (n + 1), (Fin.snoc (α := fun _ => Polynomial ℝ) A L : Fin (n + 1) → Polynomial ℝ) i * q ^ (n + 1 - 1 - (i : ℕ))) = (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * q + L := by
        -- Split the last term off the sum, and compare exponents term by term.
        rw [Fin.sum_univ_castSucc, Finset.sum_mul]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        -- The last term has exponent 0, so it is just L.
        rw [show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        -- For each i < n, the exponent goes up by one, which gives a factor of q.
        have hi' := i.isLt
        rw [show n + 1 - 1 - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 by omega, pow_succ]
        ring
      -- Build the new family: the old A's, plus L at the end; R stays the same.
      refine ⟨Fin.snoc (α := fun _ => Polynomial ℝ) A L, R, ?_, ?_⟩
      · -- Each new polynomial has degree below deg q.
        intro i
        induction i using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using hL
        | cast j => simpa [Fin.snoc_castSucc] using hA j
      · -- Substitute the two decompositions and compare using the sum identity.
        rw [hP, hIH, hsum]
        ring
end P_t6_7_3d
alias t6_7_3d := P_t6_7_3d.t6_7_3d

/- 6.7.3e: The degree of the numerator of partial fractions -/
namespace P_t6_7_3e
theorem t6_7_3e_aux (a d K n : ℕ) (ha : a < d) (hK : K + 1 ≤ n) : a + K * d < n * d := by
  -- Scaling the bound K + 1 ≤ n by d gives (K + 1) * d ≤ n * d.
  have hm : (K + 1) * d ≤ n * d := Nat.mul_le_mul hK (le_refl d)
  -- Since a < d, we get a + K * d < (K + 1) * d ≤ n * d.
  nlinarith

theorem t6_7_3e_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (B : WithBot ℕ)
    (hB : B ≠ ⊥) (hf : ∀ i ∈ s, (f i).degree < B) :
    (∑ i ∈ s, f i).degree < B := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    -- The empty sum is zero, whose degree is bottom, below any non-bottom bound.
    rw [Finset.sum_empty, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr hB
  | @insert a s ha ih =>
    intro hf
    -- Split off the new term from the sum.
    rw [Finset.sum_insert ha]
    -- The new term is below the bound.
    have hhead : (f a).degree < B := hf a (Finset.mem_insert_self a s)
    -- The remaining sum is below the bound by induction.
    have hrest : (∑ i ∈ s, f i).degree < B :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    -- The degree of a sum of two terms is at most the larger degree.
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hhead hrest)

theorem t6_7_3e (q : Polynomial ℝ) (hq : q.Monic) (n : ℕ) (A : Fin n → Polynomial ℝ) (h : ∀ i, (A i).degree < q.degree) : (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))).degree < (q ^ n).degree := by
  classical
  -- q is nonzero, so its powers are nonzero.
  have hq0 : q ≠ 0 := hq.ne_zero
  have hnz : q ^ n ≠ 0 := pow_ne_zero n hq0
  -- The degree of q ^ n is not bottom.
  have hB : (q ^ n).degree ≠ ⊥ := by
    intro hdeg
    exact hnz (Polynomial.degree_eq_bot.mp hdeg)
  -- Each summand has degree strictly below the degree of q ^ n.
  have hterms : ∀ i : Fin n, (A i * q ^ (n - 1 - (i : ℕ))).degree < (q ^ n).degree := by
    intro i
    by_cases hA0 : A i = 0
    · -- A zero summand has degree bottom, which is below any non-bottom degree.
      rw [hA0, zero_mul, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr hB
    · -- For a nonzero A i, the natural degree of A i is strictly below that of q.
      have hi : (i : ℕ) < n := i.isLt
      have hdegA : (A i).natDegree < q.natDegree :=
        Polynomial.natDegree_lt_natDegree hA0 (h i)
      have hne1 : A i * q ^ (n - 1 - (i : ℕ)) ≠ 0 :=
        mul_ne_zero hA0 (pow_ne_zero _ hq0)
      -- Compare natural degrees: deg(A i) + (n-1-i) * deg q < n * deg q.
      have hnat : (A i * q ^ (n - 1 - (i : ℕ))).natDegree < (q ^ n).natDegree := by
        rw [Polynomial.natDegree_mul hA0 (pow_ne_zero _ hq0)]
        simp only [Polynomial.natDegree_pow]
        exact t6_7_3e_aux (A i).natDegree q.natDegree (n - 1 - (i : ℕ)) n hdegA (by omega)
      -- Pass from natural degrees back to degrees.
      rw [Polynomial.degree_eq_natDegree hne1, Polynomial.degree_eq_natDegree hnz]
      exact_mod_cast hnat
  -- Summing finitely many terms, each below the bound, keeps the bound.
  have hfin := t6_7_3e_sum Finset.univ
    (fun i : Fin n => A i * q ^ (n - 1 - (i : ℕ))) ((q ^ n).degree) hB
    (fun i _ => hterms i)
  exact hfin
end P_t6_7_3e
alias t6_7_3e := P_t6_7_3e.t6_7_3e

/- 6.7.3f: Partial fractions are unique -/
namespace P_t6_7_3f
theorem t6_7_3f_aux (q G : Polynomial ℝ) (hq : q.Monic) (hc : IsCoprime q G) (n : ℕ) :
    ∀ (A : Fin n → Polynomial ℝ) (R : Polynomial ℝ), (∀ i, (A i).degree < q.degree) →
      (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G + R * q ^ n = 0 → ∀ i, A i = 0 := by
  induction n with
  | zero =>
    intro A R h h0 i
    exact Fin.elim0 i
  | succ n ih =>
    intro A R h h0
    -- Introduce the sum S of the first n coefficients, with the shifted powers.
    obtain ⟨S, hS⟩ : ∃ S : Polynomial ℝ, S = ∑ i : Fin n, A i.castSucc * q ^ (n - 1 - (i : ℕ)) :=
      ⟨_, rfl⟩
    -- The full sum equals q * S plus the last coefficient.
    have hsum : (∑ i : Fin (n + 1), A i * q ^ (n + 1 - 1 - (i : ℕ))) =
        q * S + A (Fin.last n) := by
      rw [hS, Fin.sum_univ_castSucc, Finset.mul_sum]
      have e1 : n + 1 - 1 - (Fin.last n : ℕ) = 0 := by
        rw [Fin.val_last]
        omega
      rw [e1, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) < n := i.isLt
      have e2 : n + 1 - 1 - (i.castSucc : ℕ) = (n - 1 - (i : ℕ)) + 1 := by
        rw [Fin.coe_castSucc]
        omega
      rw [e2, pow_succ]
      ring
    -- Rewrite the hypothesis using this decomposition.
    rw [hsum] at h0
    -- The last coefficient times G equals -q * (S * G + R * q^n).
    have hL : A (Fin.last n) * G = q * (-(S * G + R * q ^ n)) := by
      linear_combination h0
    -- Hence q divides the last coefficient times G.
    have hlastdiv : q ∣ A (Fin.last n) * G := ⟨-(S * G + R * q ^ n), hL⟩
    -- Coprimality gives q ∣ last coefficient.
    have hlastdiv' : q ∣ A (Fin.last n) := hc.dvd_of_dvd_mul_right hlastdiv
    -- Its degree is below deg q, so it must be zero.
    have hlast : A (Fin.last n) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hlastdiv' (h (Fin.last n))
    -- With the last coefficient gone, q * (S * G + R * q^n) = 0.
    have hq0 : q * (S * G + R * q ^ n) = 0 := by
      rw [hlast] at h0
      linear_combination h0
    -- Cancel the nonzero factor q.
    have hsmall : S * G + R * q ^ n = 0 :=
      (mul_eq_zero.mp hq0).resolve_left hq.ne_zero
    -- Rewrite the smaller equation in the form the induction hypothesis expects.
    have hsmall' : (∑ i : Fin n, A i.castSucc * q ^ (n - 1 - (i : ℕ))) * G + R * q ^ n = 0 := by
      rw [← hS]
      exact hsmall
    -- The induction hypothesis kills all the cast-successor coefficients.
    have hrest : ∀ i : Fin n, A i.castSucc = 0 :=
      ih (fun i => A i.castSucc) R (fun i => h i.castSucc) hsmall'
    -- Combine the two cases to conclude for every index.
    intro i
    exact Fin.lastCases (motive := fun j => A j = 0) hlast (fun j => hrest j) i

theorem t6_7_3f (q G : Polynomial ℝ) (hq : q.Monic) (hc : IsCoprime q G) (n : ℕ) (A : Fin n → Polynomial ℝ) (R : Polynomial ℝ) (h : ∀ i, (A i).degree < q.degree) (h0 : (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G + R * q ^ n = 0) : ∀ i, A i = 0 := by
  exact t6_7_3f_aux q G hq hc n A R h h0
end P_t6_7_3f
alias t6_7_3f := P_t6_7_3f.t6_7_3f

/- 6.7.3g: Partial fractions for a power of a polynomial coprime to the rest -/
namespace P_t6_7_3g
theorem t6_7_3g_aux_deg_mul_lt (p r G : Polynomial ℝ) (hG : G ≠ 0)
    (h : p.degree < r.degree) : (p * G).degree < (r * G).degree := by
  -- r is nonzero, since nothing has degree below ⊥.
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at h
  have hrG : r * G ≠ 0 := mul_ne_zero hr0 hG
  by_cases hp : p = 0
  · -- If p = 0, the left side is ⊥, and the right side is not ⊥.
    subst hp
    rw [zero_mul, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (fun h' => hrG (Polynomial.degree_eq_bot.mp h'))
  · -- Otherwise compare natural degrees.
    have hpG : p * G ≠ 0 := mul_ne_zero hp hG
    rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hr0] at h
    have h' : p.natDegree < r.natDegree := by exact_mod_cast h
    have key : (p * G).natDegree < (r * G).natDegree := by
      rw [Polynomial.natDegree_mul hp hG, Polynomial.natDegree_mul hr0 hG]
      omega
    rw [Polynomial.degree_eq_natDegree hpG, Polynomial.degree_eq_natDegree hrG]
    exact_mod_cast key

theorem t6_7_3g (q G P : Polynomial ℝ) (hq : q.Monic) (hG : G ≠ 0) (hc : IsCoprime q G) (n : ℕ) (hdeg : P.degree < (q ^ n * G).degree) : ∃! A : Fin n → Polynomial ℝ, (∀ i, (A i).degree < q.degree) ∧ ∃ R : Polynomial ℝ, R.degree < G.degree ∧ P = (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G + R * q ^ n := by
  -- Existence: decompose P with coefficients of degree below q.degree.
  obtain ⟨A, R, hA, hP⟩ := t6_7_3d q G hq hc n P
  -- The coefficient sum has degree below (q^n).degree.
  have hT : (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))).degree < (q ^ n).degree :=
    t6_7_3e q hq n A hA
  -- Multiplying by G preserves this strict inequality.
  have hTG : ((∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G).degree < (q ^ n * G).degree :=
    t6_7_3g_aux_deg_mul_lt _ _ G hG hT
  -- The difference P - (sum) * G has degree below (q^n * G).degree.
  have hsub : (P - (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G).degree < (q ^ n * G).degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg hTG)
  -- The remainder term R * q^n equals that difference.
  have hRprod : R * q ^ n = P - (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) * G := by
    rw [hP]
    ring
  have hprod : (R * q ^ n).degree < (q ^ n * G).degree := by
    rw [hRprod]
    exact hsub
  -- Hence R.degree < G.degree, since otherwise the degree of R * q^n would be at least that of q^n * G.
  have hR : R.degree < G.degree := by
    by_contra hcon
    push_neg at hcon
    have hle : (q ^ n * G).degree ≤ (R * q ^ n).degree := by
      rw [mul_comm R, Polynomial.degree_mul, Polynomial.degree_mul]
      exact add_le_add le_rfl hcon
    exact (not_lt.mpr hle) hprod
  -- Uniqueness: take any other valid representation B with remainder S.
  refine ⟨A, ⟨hA, R, hR, hP⟩, ?_⟩
  rintro B ⟨hBdeg, S, hS, hBP⟩
  -- The coefficient differences A i - B i have degree below q.degree.
  have hDiff : ∀ i, (A i - B i).degree < q.degree := by
    intro i
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hA i) (hBdeg i))
  -- The coefficient sum of the differences is the difference of the sums.
  have hsum : (∑ i : Fin n, (A i - B i) * q ^ (n - 1 - (i : ℕ))) =
      (∑ i : Fin n, A i * q ^ (n - 1 - (i : ℕ))) - (∑ i : Fin n, B i * q ^ (n - 1 - (i : ℕ))) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  -- The differences give a zero combination, using both representations of P.
  have hzero : (∑ i : Fin n, (A i - B i) * q ^ (n - 1 - (i : ℕ))) * G + (R - S) * q ^ n = 0 := by
    rw [hsum]
    linear_combination hBP - hP
  -- Apply the uniqueness fact for the homogeneous identity.
  have hAB : ∀ i, A i - B i = 0 :=
    t6_7_3f q G hq hc n (fun i => A i - B i) (R - S) hDiff hzero
  -- Conclude that the coefficients agree.
  funext i
  exact (sub_eq_zero.mp (hAB i)).symm
end P_t6_7_3g
alias t6_7_3g := P_t6_7_3g.t6_7_3g

/- 6.7.3a: Partial fractions: splitting off a power of a linear factor -/
namespace P_t6_7_3a
theorem t6_7_3a (P G : Polynomial ℝ) (ρ : ℝ) (n : ℕ) (hG : G.eval ρ ≠ 0) (hdeg : P.degree < ((Polynomial.X - Polynomial.C ρ) ^ n * G).degree) : ∃! A : Fin n → ℝ, ∃ R : Polynomial ℝ, R.degree < G.degree ∧ P = (∑ i : Fin n, Polynomial.C (A i) * (Polynomial.X - Polynomial.C ρ) ^ (n - 1 - (i : ℕ))) * G + R * (Polynomial.X - Polynomial.C ρ) ^ n := by
  -- A degree below 1 means a degree at most 0 (case split on WithBot ℕ).
  have key : ∀ d : WithBot ℕ, d < 1 → d ≤ 0 := by
    intro d hd
    cases d with
    | bot => exact bot_le
    | coe k =>
      have hk : k < 1 := by
        have h1 : ((k : ℕ) : WithBot ℕ) < ((1 : ℕ) : WithBot ℕ) := by
          simpa using hd
        exact WithBot.coe_lt_coe.mp h1
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  -- The linear factor X - C ρ is monic.
  have hq : (Polynomial.X - Polynomial.C ρ).Monic := Polynomial.monic_X_sub_C ρ
  -- The linear factor is irreducible.
  have hirr : Irreducible (Polynomial.X - Polynomial.C ρ) := Polynomial.irreducible_X_sub_C ρ
  -- X - C ρ does not divide G, since G does not vanish at ρ.
  have hnot : ¬ (Polynomial.X - Polynomial.C ρ) ∣ G := by
    intro hdiv
    have h : Polynomial.IsRoot G ρ := Polynomial.dvd_iff_isRoot.1 hdiv
    exact hG h
  -- Irreducibility plus non-divisibility gives coprimality.
  have hc : IsCoprime (Polynomial.X - Polynomial.C ρ) G :=
    (Irreducible.coprime_iff_not_dvd hirr).2 hnot
  -- G is nonzero because its value at ρ is nonzero.
  have hGn : G ≠ 0 := by
    intro hz
    apply hG
    rw [hz]
    simp
  -- Apply the general splitting theorem to get the polynomial coefficients B i.
  obtain ⟨B, hB, hBU⟩ :=
    t6_7_3g (Polynomial.X - Polynomial.C ρ) G P hq hGn hc n hdeg
  rcases hB with ⟨hBdeg, R, hR, hP⟩
  -- Each B i has degree below 1, so it is a constant polynomial.
  have hconst : ∀ i, B i = Polynomial.C ((B i).coeff 0) := by
    intro i
    have hi := hBdeg i
    rw [Polynomial.degree_X_sub_C] at hi
    exact Polynomial.eq_C_of_degree_le_zero (key _ hi)
  -- Replace each constant polynomial B i by its scalar coefficient in the sum.
  have hsum : (∑ i : Fin n, B i * (Polynomial.X - Polynomial.C ρ) ^ (n - 1 - (i : ℕ)))
      = ∑ i : Fin n, Polynomial.C ((B i).coeff 0) * (Polynomial.X - Polynomial.C ρ) ^ (n - 1 - (i : ℕ)) :=
    Finset.sum_congr rfl (fun i _ => by rw [← hconst i])
  refine ⟨fun i => (B i).coeff 0, ⟨R, hR, ?_⟩, ?_⟩
  · -- Existence: the scalar coefficients reproduce P.
    show P = (∑ i : Fin n, Polynomial.C ((B i).coeff 0) * (Polynomial.X - Polynomial.C ρ) ^ (n - 1 - (i : ℕ))) * G + R * (Polynomial.X - Polynomial.C ρ) ^ n
    rw [hsum] at hP
    exact hP
  · -- Uniqueness: any other scalar solution gives constant polynomials equal to B.
    intro A' hA'
    rcases hA' with ⟨R', hR', hP'⟩
    -- Each constant C (A' i) has degree less than the degree of X - C ρ.
    have hAdeg : ∀ i, (Polynomial.C (A' i)).degree < (Polynomial.X - Polynomial.C ρ).degree := by
      intro i
      rw [Polynomial.degree_X_sub_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le zero_lt_one
    -- So the constant family satisfies the uniqueness hypothesis of the splitting theorem.
    have hEq : (fun i => Polynomial.C (A' i)) = B :=
      hBU (fun i => Polynomial.C (A' i)) ⟨hAdeg, R', hR', hP'⟩
    -- Comparing the constants gives A' i equals the coefficient of B i.
    funext i
    show A' i = (B i).coeff 0
    have hci : Polynomial.C (A' i) = B i := congrFun hEq i
    rw [← hci]
    simp
end P_t6_7_3a
alias t6_7_3a := P_t6_7_3a.t6_7_3a

/- 6.7.3b: Partial fractions: splitting off a power of a quadratic factor -/
namespace P_t6_7_3b
theorem t6_7_3b (P G : Polynomial ℝ) (b c : ℝ) (hΔ : b ^ 2 - 4 * c < 0) (k : ℕ) (hG : ¬ (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ∣ G) (hdeg : P.degree < ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k * G).degree) : ∃! A : Fin k → ℝ × ℝ, ∃ R : Polynomial ℝ, R.degree < G.degree ∧ P = (∑ i : Fin k, (Polynomial.C (A i).1 * Polynomial.X + Polynomial.C (A i).2) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ (k - 1 - (i : ℕ))) * G + R * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k := by
  set q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c with hq
  -- The quadratic is monic, irreducible, and of degree two.
  have hqdata := t6_7_2a b c hΔ
  have hqmon : q.Monic := hqdata.1
  have hqirr : Irreducible q := hqdata.2.2
  have hqnat : q.natDegree = 2 := hqdata.2.1
  have hqdeg : q.degree = 2 := by
    norm_num [Polynomial.degree_eq_natDegree hqmon.ne_zero, hqnat]
  -- The quadratic is coprime to G, and G is nonzero.
  have hcop : IsCoprime q G := (Irreducible.coprime_iff_not_dvd hqirr).2 hG
  have hGne : G ≠ 0 := by
    intro h
    apply hG
    rw [h]
    exact dvd_zero q
  -- Apply the polynomial partial-fractions theorem with n = k.
  obtain ⟨B, hB, hBU⟩ := t6_7_3g q G P hqmon hGne hcop k hdeg
  -- Each B i has degree at most one.
  have hle : ∀ i : Fin k, (B i).degree ≤ 1 := by
    intro i
    have hbi : (B i).degree < ((2:ℕ) : WithBot ℕ) := by
      have h := hB.1 i
      rw [hqdeg] at h
      exact_mod_cast h
    by_cases hp : B i = 0
    · simp [hp]
    · have hn : (B i).natDegree < 2 :=
        (Polynomial.natDegree_lt_iff_degree_lt hp).2 hbi
      have h1 : (B i).natDegree ≤ 1 := by omega
      exact Polynomial.degree_le_of_natDegree_le h1
  -- Each B i equals its linear form given by its two coefficients.
  have hrep : ∀ i : Fin k, B i = Polynomial.C ((B i).coeff 1) * Polynomial.X + Polynomial.C ((B i).coeff 0) :=
    fun i => Polynomial.eq_X_add_C_of_degree_le_one (hle i)
  -- Define the coefficient pairs A i = (coeff 1, coeff 0) of B i.
  let A : Fin k → ℝ × ℝ := fun i => ((B i).coeff 1, (B i).coeff 0)
  -- Rewriting each summand with its linear form gives the same sum.
  have hsum : (∑ i : Fin k, B i * q ^ (k - 1 - (i : ℕ))) =
      ∑ i : Fin k, (Polynomial.C (A i).1 * Polynomial.X + Polynomial.C (A i).2) * q ^ (k - 1 - (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun p => p * q ^ (k - 1 - (i : ℕ))) (hrep i)
  -- Existence: the representation from t6_7_3g gives the required R.
  obtain ⟨R, hR, hdec⟩ := hB.2
  refine ⟨A, ⟨R, hR, ?_⟩, ?_⟩
  · rw [← hsum]
    exact hdec
  -- Uniqueness: any other representation gives linear forms that equal B by t6_7_3g.
  · intro A' hA'
    rcases hA' with ⟨R', hR', hEq'⟩
    let B' : Fin k → Polynomial ℝ := fun i => Polynomial.C (A' i).1 * Polynomial.X + Polynomial.C (A' i).2
    -- Each linear form has degree less than two, the degree of q.
    have hB'deg : ∀ i, (B' i).degree < q.degree := by
      intro i
      rw [hqdeg]
      exact Polynomial.degree_linear_lt
    -- By the uniqueness part of t6_7_3g, B' equals B.
    have hB'eq : B' = B :=
      hBU B' ⟨hB'deg, R', hR', hEq'⟩
    -- Compare the coefficients of degree 1 and 0.
    funext i
    have h1 : (A' i).1 = (B i).coeff 1 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 1) (congrFun hB'eq i)
      simpa [B'] using this
    have h0 : (A' i).2 = (B i).coeff 0 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 0) (congrFun hB'eq i)
      simpa [B'] using this
    exact Prod.ext h1 h0
end P_t6_7_3b
alias t6_7_3b := P_t6_7_3b.t6_7_3b

