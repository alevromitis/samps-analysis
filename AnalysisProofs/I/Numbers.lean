import AnalysisProofs.I.Definitions

/-! # Real numbers -/

open Course
set_option linter.all false

/- 1.1.0a: Zero is unique -/
namespace P_t1_1_0a
theorem t1_1_0a (z : ℝ) (h : ∀ a : ℝ, a + z = a) : z = 0 := by
  -- Applying the hypothesis at zero gives the equality we need.
  have hz : 0 + z = 0 := h 0
  -- Commuting the sum and using the additive identity proves the result.
  rw [add_comm, add_zero] at hz
  exact hz
end P_t1_1_0a
alias t1_1_0a := P_t1_1_0a.t1_1_0a

/- 1.1.0b: The opposite is unique -/
namespace P_t1_1_0b
theorem t1_1_0b (a b : ℝ) (h : a + b = 0) : b = -a := by
  -- Commuting the terms gives the same sum in the other order.
  have h' : b + a = 0 := by
    rw [add_comm]
    exact h
  calc
    b = b + 0 := (add_zero b).symm
    _ = b + (a + -a) := congrArg (fun x : ℝ => b + x) (add_neg_cancel a).symm
    _ = (b + a) + -a := (add_assoc b a (-a)).symm
    _ = 0 + -a := congrArg (fun x : ℝ => x + -a) h'
    _ = -a := by rw [add_comm, add_zero]
end P_t1_1_0b
alias t1_1_0b := P_t1_1_0b.t1_1_0b

/- 1.1.0c: The opposite of the opposite -/
namespace P_t1_1_0c
theorem t1_1_0c (a : ℝ) : -(-a) = a := by
  -- The sum of the negative of a and a is zero.
  have h : (-a) + a = 0 := by
    rw [add_comm, add_neg_cancel]
  -- Apply the earlier theorem and reverse its equality.
  exact (t1_1_0b (-a) a h).symm
end P_t1_1_0c
alias t1_1_0c := P_t1_1_0c.t1_1_0c

/- 1.1.0d: One is unique -/
namespace P_t1_1_0d
theorem t1_1_0d (e : ℝ) (h : ∀ a : ℝ, a * e = a) : e = 1 := by
  -- Applying the hypothesis to one gives an equation for one times e.
  have h1 : (1 : ℝ) * e = 1 := h 1
  -- Commutativity and the identity law turn this into e = 1.
  rw [mul_comm, mul_one] at h1
  exact h1
end P_t1_1_0d
alias t1_1_0d := P_t1_1_0d.t1_1_0d

/- 1.1.0e: The inverse is unique -/
namespace P_t1_1_0e
theorem t1_1_0e (a b : ℝ) (ha : a ≠ 0) (h : a * b = 1) : b = a⁻¹ := by
  -- Rewrite b as b multiplied by one.
  have h1 : b = b * 1 := by rw [mul_one]
  -- Replace one with a times its inverse.
  have h2 : b * 1 = b * (a * a⁻¹) := by rw [mul_inv_cancel₀ ha]
  -- Regroup the product.
  have h3 : b * (a * a⁻¹) = (b * a) * a⁻¹ := by rw [mul_assoc]
  -- Exchange the first two factors.
  have h4 : (b * a) * a⁻¹ = (a * b) * a⁻¹ := by rw [mul_comm b a]
  -- Use the given product equation.
  have h5 : (a * b) * a⁻¹ = 1 * a⁻¹ := by rw [h]
  -- Rewrite the final product.
  have h6 : 1 * a⁻¹ = a⁻¹ := by rw [mul_comm, mul_one]
  calc
    b = b * 1 := h1
    _ = b * (a * a⁻¹) := h2
    _ = (b * a) * a⁻¹ := h3
    _ = (a * b) * a⁻¹ := h4
    _ = 1 * a⁻¹ := h5
    _ = a⁻¹ := h6
end P_t1_1_0e
alias t1_1_0e := P_t1_1_0e.t1_1_0e

/- 1.1.1: Zero times a number -/
namespace P_t1_1_1
theorem t1_1_1 (a : ℝ) : 0 * a = 0 := by
  -- Distributing multiplication over zero expresses the product as its own sum.
  have h : 0 * a = 0 * a + 0 * a := by
    calc
      0 * a = (0 + 0) * a := by rw [add_zero]
      _ = 0 * a + 0 * a := by rw [add_mul]
  -- Add the additive opposite to both sides of that equality.
  have h' : (0 * a) + -(0 * a) = (0 * a + 0 * a) + -(0 * a) :=
    congrArg (fun x : ℝ => x + -(0 * a)) h
  -- The left side is zero, while the right side reduces to the product.
  have h'' : 0 = 0 * a := by
    calc
      0 = (0 * a) + -(0 * a) := by rw [add_neg_cancel]
      _ = (0 * a + 0 * a) + -(0 * a) := h'
      _ = 0 * a := by rw [add_assoc, add_neg_cancel, add_zero]
  -- Reverse the equality to obtain the requested result.
  rw [← h'']
end P_t1_1_1
alias t1_1_1 := P_t1_1_1.t1_1_1

/- 1.1.2: Zero has no inverse -/
namespace P_t1_1_2
theorem t1_1_2 : ¬ ∃ b : ℝ, 0 * b = 1 := by
  intro h
  cases h with
  | intro b hb =>
      -- Multiplying zero by b gives zero.
      have hz : (0 : ℝ) * b = 0 := t1_1_1 b
      -- The assumed equation therefore makes zero equal to one.
      have h01 : (0 : ℝ) = 1 := by
        calc
          0 = 0 * b := hz.symm
          _ = 1 := hb
      -- One is not zero.
      exact one_ne_zero h01.symm
end P_t1_1_2
alias t1_1_2 := P_t1_1_2.t1_1_2

/- 1.1.3: A product is zero exactly if a factor is -/
namespace P_t1_1_3
theorem t1_1_3 (a b : ℝ) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hab
    by_cases ha : a = 0
    · exact Or.inl ha
    · -- The inverse of a cancels the nonzero factor.
      have hcancel : a⁻¹ * a = 1 := by
        calc
          a⁻¹ * a = a * a⁻¹ := mul_comm _ _
          _ = 1 := mul_inv_cancel₀ ha
      -- Multiplying zero by a⁻¹ still gives zero.
      have hright : a⁻¹ * 0 = 0 := by
        calc
          a⁻¹ * 0 = 0 * a⁻¹ := mul_comm _ _
          _ = 0 := t1_1_1 (a⁻¹)
      -- Multiplying the given equality by a⁻¹ yields a*b's other factor.
      have hmul : a⁻¹ * (a * b) = a⁻¹ * 0 :=
        congrArg (fun x : ℝ => a⁻¹ * x) hab
      -- The product on the left simplifies to b.
      have hleft : a⁻¹ * (a * b) = b := by
        calc
          a⁻¹ * (a * b) = (a⁻¹ * a) * b := by rw [mul_assoc]
          _ = 1 * b := by rw [hcancel]
          _ = b := by
            calc
              1 * b = b * 1 := mul_comm _ _
              _ = b := mul_one b
      -- Therefore b must be zero.
      have hb : b = 0 := by
        calc
          b = a⁻¹ * (a * b) := hleft.symm
          _ = a⁻¹ * 0 := hmul
          _ = 0 := hright
      exact Or.inr hb
  · intro hab
    cases hab with
    | inl ha =>
        rw [ha]
        exact t1_1_1 b
    | inr hb =>
        rw [hb]
        calc
          a * 0 = 0 * a := mul_comm _ _
          _ = 0 := t1_1_1 a
end P_t1_1_3
alias t1_1_3 := P_t1_1_3.t1_1_3

/- 1.1.0f: The inverse of the inverse -/
namespace P_t1_1_0f
theorem t1_1_0f (a : ℝ) (ha : a ≠ 0) : (a⁻¹)⁻¹ = a := by
  -- The product of a and its inverse is one.
  have hprod : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  -- The inverse of a is nonzero, since a times it would otherwise be zero, not one.
  have hinv_ne : a⁻¹ ≠ 0 := by
    intro hz
    -- Substituting zero for the inverse gives a * 0 = 0.
    have hzprod : a * a⁻¹ = 0 := by
      rw [hz]
      calc
        a * 0 = 0 * a := mul_comm _ _
        _ = 0 := t1_1_1 a
    rw [hprod] at hzprod
    exact one_ne_zero hzprod
  -- Reversing the product gives one as well.
  have hrev : a⁻¹ * a = 1 := by
    calc
      a⁻¹ * a = a * a⁻¹ := mul_comm _ _
      _ = 1 := hprod
  -- Applying the uniqueness of inverses to a⁻¹ and a gives a = (a⁻¹)⁻¹, so we flip it.
  exact (t1_1_0e (a⁻¹) a hinv_ne hrev).symm
end P_t1_1_0f
alias t1_1_0f := P_t1_1_0f.t1_1_0f

/- 1.1.4: Signs in products -/
namespace P_t1_1_4
theorem t1_1_4 (a b : ℝ) : (-a) * b = -(a * b) ∧ a * (-b) = -(a * b) := by
  -- The sum of the two products is zero.
  have h₁ : a * b + (-a) * b = 0 := by
    calc
      a * b + (-a) * b = (a + -a) * b := by rw [add_mul]
      _ = 0 * b := by rw [add_neg_cancel]
      _ = 0 := t1_1_1 b
  -- The first product is therefore the additive inverse of a * b.
  have h₂ : (-a) * b = -(a * b) := t1_1_0b (a * b) ((-a) * b) h₁
  -- The sum of the products with the second factor negated is zero.
  have h₃ : a * b + a * (-b) = 0 := by
    calc
      a * b + a * (-b) = b * a + (-b) * a := by
        rw [mul_comm a b, mul_comm a (-b)]
      _ = (b + -b) * a := by rw [add_mul]
      _ = 0 * a := by rw [add_neg_cancel]
      _ = 0 := t1_1_1 a
  -- The second product is also the additive inverse of a * b.
  have h₄ : a * (-b) = -(a * b) := t1_1_0b (a * b) (a * (-b)) h₃
  exact ⟨h₂, h₄⟩
end P_t1_1_4
alias t1_1_4 := P_t1_1_4.t1_1_4

/- 1.1.5: Minus one times a number -/
namespace P_t1_1_5
theorem t1_1_5 (b : ℝ) : (-1) * b = -b := by
  -- Multiplication by one on the left follows from commutativity and mul_one.
  have h : (1 : ℝ) * b = b := by
    calc
      1 * b = b * 1 := mul_comm 1 b
      _ = b := mul_one b
  -- Apply the given negation identity, then use h.
  calc
    (-1) * b = -(1 * b) := (t1_1_4 1 b).1
    _ = -b := congrArg Neg.neg h
end P_t1_1_5
alias t1_1_5 := P_t1_1_5.t1_1_5

/- 1.2.2: A product of positive numbers is positive -/
namespace P_t1_2_2
theorem t1_2_2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  -- Multiplying the positive inequality by b preserves its direction.
  have h : 0 * b < a * b := mul_lt_mul_of_pos_right ha hb
  rw [t1_1_1 b] at h
  exact h
end P_t1_2_2
alias t1_2_2 := P_t1_2_2.t1_2_2

/- 1.2.3: A sum of positive numbers is positive -/
namespace P_t1_2_3
theorem t1_2_3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  -- Adding b to both sides of 0 < a preserves the inequality.
  have h : 0 + b < a + b := add_lt_add_left ha b
  -- The left side of this inequality is b.
  rw [add_comm (0 : ℝ) b, add_zero] at h
  -- Combining 0 < b with b < a + b proves the result.
  exact lt_trans hb h
end P_t1_2_3
alias t1_2_3 := P_t1_2_3.t1_2_3

/- 1.2.4: Signs of opposites -/
namespace P_t1_2_4
theorem t1_2_4 (a : ℝ) : (0 < a → -a < 0) ∧ (a < 0 → 0 < -a) := by
  constructor
  · intro ha
    -- Adding the opposite of a preserves the strict inequality.
    have h : 0 + -a < a + -a := add_lt_add_left ha (-a)
    -- The left side is -a and the right side is zero.
    have hz : 0 + -a = -a := by
      rw [add_comm, add_zero]
    rw [hz, add_neg_cancel] at h
    exact h
  · intro ha
    -- Adding the opposite of a preserves the strict inequality.
    have h : a + -a < 0 + -a := add_lt_add_left ha (-a)
    -- The left side is zero and the right side is -a.
    have hz : 0 + -a = -a := by
      rw [add_comm, add_zero]
    rw [add_neg_cancel, hz] at h
    exact h
end P_t1_2_4
alias t1_2_4 := P_t1_2_4.t1_2_4

/- 1.2.5: A product of negative numbers is positive -/
namespace P_t1_2_5
-- Negating a negative number gives a positive number, so -a > 0 and -b > 0.

theorem t1_2_5 (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  -- Negating each negative number gives a positive number.
  have hna : 0 < -a := (t1_2_4 a).2 ha
  have hnb : 0 < -b := (t1_2_4 b).2 hb
  -- Multiplying the positive number -a by the positive number -b gives a positive product in the form 0 * (-b) < (-a) * (-b).
  have hm : 0 * (-b) < (-a) * (-b) :=
    mul_lt_mul_of_pos_right hna hnb
  -- The left side 0 * (-b) equals zero.
  have hz : 0 * (-b) = 0 := t1_1_1 (-b)
  rw [hz] at hm
  -- The product (-a) * (-b) equals a * b.
  have heq : (-a) * (-b) = a * b := by
    have h1 : (-a) * (-b) = -(a * (-b)) := (t1_1_4 a (-b)).1
    have h2 : a * (-b) = -(a * b) := (t1_1_4 a b).2
    calc
      (-a) * (-b) = -(a * (-b)) := h1
      _ = -(-(a * b)) := congrArg Neg.neg h2
      _ = a * b := t1_1_0c (a * b)
  -- Rewriting (-a) * (-b) into a * b in the positive inequality gives 0 < a * b.
  rw [heq] at hm
  exact hm
end P_t1_2_5
alias t1_2_5 := P_t1_2_5.t1_2_5

/- 1.2.6: Squares are not negative -/
namespace P_t1_2_6
theorem t1_2_6 (a : ℝ) : 0 ≤ a ^ 2 ∧ (a ≠ 0 → 0 < a ^ 2) := by
  -- Split according to whether a is negative, zero, or positive.
  cases lt_trichotomy a 0 with
  | inl hneg =>
      -- The product of two negative copies of a is positive.
      have hprod : 0 < a * a := t1_2_5 a a hneg hneg
      -- Express the square as a product.
      have hsquare : a ^ 2 = a * a := pow_two a
      constructor
      · rw [hsquare]
        exact le_of_lt hprod
      · intro _
        rw [hsquare]
        exact hprod
  | inr hrest =>
      cases hrest with
      | inl hzero =>
          -- Replace a by zero, since a = 0 in this case.
          subst hzero
          -- Express zero squared as a product.
          have hsquare : (0 : ℝ) ^ 2 = 0 * 0 := pow_two 0
          -- The product of zero with zero is zero.
          have hmul : (0 : ℝ) * 0 = 0 := t1_1_1 0
          -- Therefore zero squared equals zero.
          have hz : (0 : ℝ) ^ 2 = 0 := hsquare.trans hmul
          constructor
          · -- Zero squared is not negative, since it equals zero.
            exact le_of_eq hz.symm
          · -- The hypothesis 0 ≠ 0 is false, so the implication holds vacuously.
            intro hne
            exact False.elim (hne rfl)
      | inr hpos =>
          -- The product of two positive copies of a is positive.
          have hprod : 0 < a * a := t1_2_2 a a hpos hpos
          -- Express the square as a product.
          have hsquare : a ^ 2 = a * a := pow_two a
          constructor
          · rw [hsquare]
            exact le_of_lt hprod
          · intro _
            rw [hsquare]
            exact hprod
end P_t1_2_6
alias t1_2_6 := P_t1_2_6.t1_2_6

/- 1.2.7: One is positive -/
namespace P_t1_2_7
theorem t1_2_7 : (0 : ℝ) < 1 := by
  -- The square of one is positive because one is nonzero.
  have h : (0 : ℝ) < (1 : ℝ) ^ 2 :=
    (t1_2_6 (1 : ℝ)).2 one_ne_zero
  -- The square of one equals one.
  have hpow : (1 : ℝ) ^ 2 = 1 := by
    exact one_pow 2
  -- Replacing the square with one proves the result.
  rw [hpow] at h
  exact h
end P_t1_2_7
alias t1_2_7 := P_t1_2_7.t1_2_7

/- 1.2.8: Multiplying an inequality by a negative number -/
namespace P_t1_2_8
theorem aux_add_cancel_helper (p q : ℝ) (h : -p < -q) : q < p := by
  -- Adding p + q to both sides of -p < -q gives an inequality between q-type and p-type terms.
  have e1 : -p + (p + q) = q := by
    rw [← add_assoc, add_comm (-p) p, add_neg_cancel, zero_add]
  -- The right-hand side -q + (p + q) simplifies to p.
  have e2 : -q + (p + q) = p := by
    rw [add_comm p q, ← add_assoc, add_comm (-q) q, add_neg_cancel, zero_add]
  -- Add p + q to both sides of the hypothesis.
  have h2 : -p + (p + q) < -q + (p + q) := add_lt_add_left h (p + q)
  -- Rewrite both sides to q and p.
  rw [e1, e2] at h2
  exact h2

theorem t1_2_8 (a b c : ℝ) (hab : a < b) (hc : c < 0) : b * c < a * c := by
  -- The negation of c is positive.
  have hnegc : 0 < -c := (t1_2_4 c).2 hc
  -- Multiplying the strict inequality a < b by the positive number -c preserves it.
  have hmul : a * (-c) < b * (-c) := mul_lt_mul_of_pos_right hab hnegc
  -- Rewrite the products with -c as negatives: -(a*c) < -(b*c).
  have hneg : -(a * c) < -(b * c) := by
    rw [← (t1_1_4 a c).2, ← (t1_1_4 b c).2]
    exact hmul
  -- Cancel the negatives to conclude b*c < a*c.
  exact aux_add_cancel_helper (a * c) (b * c) hneg
end P_t1_2_8
alias t1_2_8 := P_t1_2_8.t1_2_8

/- 1.3.2: The natural numbers are the smallest inductive set -/
namespace P_t1_3_2
theorem t1_3_2 : IsInductive NatR ∧ ∀ E : Set ℝ, IsInductive E → NatR ⊆ E := by
  constructor
  · -- NatR contains 1 and is closed under adding 1.
    constructor
    · -- Every inductive set contains 1.
      change ∀ E : Set ℝ, IsInductive E → (1 : ℝ) ∈ E
      intro E hE
      exact hE.1
    · -- Every inductive set contains x + 1 whenever it contains x.
      intro x hx
      change ∀ E : Set ℝ, IsInductive E → x + 1 ∈ E
      intro E hE
      exact hE.2 x (hx E hE)
  · -- NatR is contained in every inductive set.
    intro E hE x hx
    exact hx E hE
end P_t1_3_2
alias t1_3_2 := P_t1_3_2.t1_3_2

/- 1.3.4: Principle of induction for sets -/
namespace P_t1_3_4
theorem t1_3_4 (A : Set ℝ) (hA : A ⊆ NatR) (h1 : (1 : ℝ) ∈ A) (hs : ∀ n ∈ A, n + 1 ∈ A) : A = NatR := by
  -- A is inductive.
  have hInd : IsInductive A := by
    exact ⟨h1, hs⟩
  -- Every element of NatR belongs to A.
  have hNat : NatR ⊆ A := (t1_3_2).2 A hInd
  -- The two sets contain one another.
  ext x
  constructor
  · intro hx
    exact hA hx
  · intro hx
    exact hNat hx
end P_t1_3_4
alias t1_3_4 := P_t1_3_4.t1_3_4

/- 1.3.5: Principle of induction for statements -/
namespace P_t1_3_5
theorem t1_3_5 (p : ℝ → Prop) (h1 : p 1) (hs : ∀ n ∈ NatR, p n → p (n + 1)) : ∀ n ∈ NatR, p n := by
  let A : Set ℝ := {n | n ∈ NatR ∧ p n}
  -- Every element of A is in NatR.
  have hA : A ⊆ NatR := by
    intro n hn
    change n ∈ NatR ∧ p n at hn
    exact hn.1
  -- The number 1 belongs to A.
  have hNat : IsInductive NatR := t1_3_2.1
  have h1A : (1 : ℝ) ∈ A := by
    change (1 : ℝ) ∈ NatR ∧ p 1
    exact ⟨hNat.1, h1⟩
  -- Successors of elements of A also belong to A.
  have hsA : ∀ n ∈ A, n + 1 ∈ A := by
    intro n hn
    change n ∈ NatR ∧ p n at hn
    change n + 1 ∈ NatR ∧ p (n + 1)
    exact ⟨hNat.2 n hn.1, hs n hn.1 hn.2⟩
  -- By the characterization theorem, A equals NatR.
  have hEq : A = NatR := t1_3_4 A hA h1A hsA
  -- Membership in NatR therefore gives the desired property.
  intro n hn
  have hnA : n ∈ A := by
    rw [hEq]
    exact hn
  change n ∈ NatR ∧ p n at hnA
  exact hnA.2
end P_t1_3_5
alias t1_3_5 := P_t1_3_5.t1_3_5

/- 1.3.7: Sums and products of natural numbers -/
namespace P_t1_3_7
theorem t1_3_7 (m n : ℝ) (hm : m ∈ NatR) (hn : n ∈ NatR) : m + n ∈ NatR ∧ m * n ∈ NatR := by
  -- Unpack the facts that 1 is in NatR and NatR is closed under adding 1.
  obtain ⟨h1N, hstepN⟩ : IsInductive NatR := t1_3_2.1
  -- Adding any natural number k to the fixed natural number m stays in NatR (induction on k).
  have hsumAll : ∀ k ∈ NatR, m + k ∈ NatR := by
    intro k hk
    refine t1_3_5 (fun k : ℝ => m + k ∈ NatR) ?_ ?_ k hk
    · -- Base case: m + 1 is in NatR, since NatR is closed under adding 1.
      show m + 1 ∈ NatR
      exact hstepN m hm
    · -- Inductive step: if m + k is in NatR, then m + (k + 1) = (m + k) + 1 is too.
      intro k hk ih
      have ih' : m + k ∈ NatR := ih
      show m + (k + 1) ∈ NatR
      have he : m + (k + 1) = (m + k) + 1 := by ring
      rw [he]
      exact hstepN (m + k) ih'
  -- The sum m + n belongs to NatR.
  have hsum : m + n ∈ NatR := hsumAll n hn
  -- Multiplying m by any natural number k stays in NatR (induction on k).
  have hprodAll : ∀ k ∈ NatR, m * k ∈ NatR := by
    intro k hk
    refine t1_3_5 (fun k : ℝ => m * k ∈ NatR) ?_ ?_ k hk
    · -- Base case: m * 1 = m is in NatR.
      show m * 1 ∈ NatR
      rw [mul_one]
      exact hm
    · -- Inductive step: m * (k + 1) = m + m * k, which is in NatR by the sum result.
      intro k hk ih
      have ih' : m * k ∈ NatR := ih
      show m * (k + 1) ∈ NatR
      have hadd : m + m * k ∈ NatR := hsumAll (m * k) ih'
      have he : m * (k + 1) = m + m * k := by ring
      rw [he]
      exact hadd
  -- The product m * n belongs to NatR.
  have hprod : m * n ∈ NatR := hprodAll n hn
  -- Conclude with both the sum and the product.
  exact ⟨hsum, hprod⟩
end P_t1_3_7
alias t1_3_7 := P_t1_3_7.t1_3_7

/- 1.3.8: Natural numbers are at least 1 -/
namespace P_t1_3_8
theorem t1_3_8 (n : ℝ) (hn : n ∈ NatR) : 1 ≤ n ∧ 0 < n := by
  -- The set of reals at least 1 is inductive.
  have hind : IsInductive {x : ℝ | 1 ≤ x} := by
    constructor
    · change 1 ≤ (1 : ℝ)
      norm_num
    · intro x hx
      change 1 ≤ x at hx
      change 1 ≤ x + 1
      linarith
  -- Membership in NatR places n in every inductive set.
  have hmem : n ∈ {x : ℝ | 1 ≤ x} := hn _ hind
  -- Thus n is at least 1, and in particular positive.
  change 1 ≤ n at hmem
  exact ⟨hmem, by linarith⟩
end P_t1_3_8
alias t1_3_8 := P_t1_3_8.t1_3_8

/- 1.3.10: Every natural number is 1 + k -/
namespace P_t1_3_10
theorem t1_3_10 (n : ℝ) (hn : n ∈ NatR) : ∃ k, (k = 0 ∨ k ∈ NatR) ∧ n = 1 + k := by
  let p : ℝ → Prop := fun x => ∃ k, (k = 0 ∨ k ∈ NatR) ∧ x = 1 + k
  -- The property holds for 1, using k = 0.
  have hbase : p 1 := by
    dsimp [p]
    refine ⟨0, Or.inl rfl, ?_⟩
    ring
  -- If the property holds for x, it holds for x + 1, using k + 1.
  have hstep : ∀ x ∈ NatR, p x → p (x + 1) := by
    intro x hx hp
    dsimp [p] at hp ⊢
    obtain ⟨k, hk, hxk⟩ := hp
    refine ⟨k + 1, ?_, ?_⟩
    · rcases hk with hk | hk
      · -- If k = 0, then k + 1 = 1, which is in NatR by the first fact of t1_3_2.
        subst hk
        right
        simpa using (t1_3_2).1.1
      · -- If k is in NatR, then k + 1 is in NatR by inductiveness of NatR.
        right
        exact (t1_3_2).1.2 k hk
    · -- Algebra: x + 1 = 1 + (k + 1) once x = 1 + k.
      rw [hxk]
      ring
  -- Induction over NatR gives the property for n.
  have hresult : p n := t1_3_5 p hbase hstep n hn
  dsimp [p] at hresult
  exact hresult
end P_t1_3_10
alias t1_3_10 := P_t1_3_10.t1_3_10

/- 1.3.11: Natural numbers above 1 -/
namespace P_t1_3_11
theorem t1_3_11 (m : ℝ) (hm : m ∈ NatR) (h : 1 < m) : ∃ k ∈ NatR, m = 1 + k := by
  obtain ⟨k, hk, hm_eq⟩ := t1_3_10 m hm
  rcases hk with hk0 | hkN
  · linarith
  · exact ⟨k, hkN, hm_eq⟩
end P_t1_3_11
alias t1_3_11 := P_t1_3_11.t1_3_11

/- 1.3.12: Differences of natural numbers -/
namespace P_t1_3_12
theorem t1_3_12 (n : ℝ) (hn : n ∈ NatR) : ∀ m ∈ NatR, n < m → ∃ k ∈ NatR, m = n + k := by
  -- Induction on n, using the statement P(n) : ∀ m ∈ NatR, n < m → ∃ k ∈ NatR, m = n + k.
  refine t1_3_5 (fun n : ℝ => ∀ m ∈ NatR, n < m → ∃ k ∈ NatR, m = n + k) ?_ ?_ n hn
  · -- Base case: if 1 < m, then m = 1 + k for some natural k.
    show ∀ m ∈ NatR, 1 < m → ∃ k ∈ NatR, m = 1 + k
    intro m hm hlt
    obtain ⟨k, hk, hmk⟩ := t1_3_11 m hm hlt
    exact ⟨k, hk, hmk⟩
  · -- Step: assuming the claim for n, prove it for n + 1.
    intro n hn ih
    show ∀ m ∈ NatR, n + 1 < m → ∃ k ∈ NatR, m = (n + 1) + k
    intro m hm hlt
    -- Every natural number is at least 1.
    have hn1 : 1 ≤ n := (t1_3_8 n hn).1
    -- Since m > n + 1 ≥ 2, we have m > 1.
    have h1m : 1 < m := by linarith
    -- Write m = 1 + k with k a natural number.
    obtain ⟨k, hk, hmk⟩ := t1_3_11 m hm h1m
    -- From n + 1 < m = 1 + k we get n < k.
    have hnk : n < k := by linarith
    -- Restate the induction hypothesis in the explicit form.
    have ih' : ∀ m ∈ NatR, n < m → ∃ k ∈ NatR, m = n + k := ih
    -- Apply the induction hypothesis to k: k = n + j with j natural.
    obtain ⟨j, hj, hkj⟩ := ih' k hk hnk
    -- Then m = 1 + k = 1 + (n + j) = (n + 1) + j, so j is the required witness.
    refine ⟨j, hj, ?_⟩
    rw [hmk, hkj]
    ring
end P_t1_3_12
alias t1_3_12 := P_t1_3_12.t1_3_12

/- 1.3.13: No natural number between n and n + 1 -/
namespace P_t1_3_13
theorem t1_3_13 (n : ℝ) (hn : n ∈ NatR) : ¬ ∃ m ∈ NatR, n < m ∧ m < n + 1 := by
  rintro ⟨m, hm, hnm, hmupper⟩
  -- The difference between these natural numbers is also in `NatR`.
  have hdecomp : ∃ k ∈ NatR, m = n + k := by
    exact t1_3_12 n hn m hm hnm
  rcases hdecomp with ⟨k, hk, hEq⟩
  -- Every element of `NatR` is at least one.
  have hkle : 1 ≤ k := (t1_3_8 k hk).1
  -- Thus `m` is at least `n + 1`.
  have hmlower : n + 1 ≤ m := by
    rw [hEq]
    linarith
  linarith
end P_t1_3_13
alias t1_3_13 := P_t1_3_13.t1_3_13

/- 1.3.14: The next natural number -/
namespace P_t1_3_14
theorem t1_3_14 (m n : ℝ) (hm : m ∈ NatR) (hn : n ∈ NatR) (h : n < m) : n + 1 ≤ m := by
  -- The next natural number cannot lie below m.
  have hnot : ¬ m < n + 1 := by
    intro hmn
    exact (t1_3_13 n hn) ⟨m, hm, h, hmn⟩
  -- Therefore m is at least n + 1.
  linarith
end P_t1_3_14
alias t1_3_14 := P_t1_3_14.t1_3_14

/- 1.3.16: Well-ordering of the natural numbers -/
namespace P_t1_3_16
theorem t1_3_16 (A : Set ℝ) (hA : A ⊆ NatR) (hne : A.Nonempty) : ∃ m ∈ A, ∀ a ∈ A, m ≤ a := by
  by_contra hno
  -- The number 1 is strictly below every element of A.
  have hbase : ∀ a ∈ A, (1 : ℝ) < a := by
    intro a ha
    have hle : (1 : ℝ) ≤ a := (t1_3_8 a (hA ha)).1
    by_contra hnot
    have hle' : a ≤ 1 := not_lt.mp hnot
    have heq : a = 1 := by linarith
    have hmem : (1 : ℝ) ∈ A := by
      rw [heq] at ha
      exact ha
    have hleast : ∀ b ∈ A, (1 : ℝ) ≤ b := by
      intro b hb
      exact (t1_3_8 b (hA hb)).1
    exact hno ⟨1, hmem, hleast⟩
  -- If n is strictly below every element of A, then so is n + 1.
  have hstep : ∀ n ∈ NatR, (∀ a ∈ A, n < a) → ∀ a ∈ A, n + 1 < a := by
    intro n hn ih a ha
    -- Since n < a and both are natural numbers, n + 1 ≤ a.
    have hle : n + 1 ≤ a := t1_3_14 a n (hA ha) hn (ih a ha)
    -- If n + 1 were equal to a, then n + 1 would be the least element of A.
    have hne' : n + 1 ≠ a := by
      intro heq
      apply hno
      refine ⟨n + 1, ?_, ?_⟩
      · rw [heq]
        exact ha
      · intro b hb
        exact t1_3_14 b n (hA hb) hn (ih b hb)
    exact lt_of_le_of_ne hle hne'
  -- By induction, every natural number is strictly below every element of A.
  have hall : ∀ n ∈ NatR, ∀ a ∈ A, n < a :=
    t1_3_5 (fun n => ∀ a ∈ A, n < a) hbase hstep
  -- An element of A is itself a natural number, contradicting strict inequality.
  obtain ⟨a, ha⟩ := hne
  have hcontra : a < a := hall a (hA ha) a ha
  exact lt_irrefl a hcontra
end P_t1_3_16
alias t1_3_16 := P_t1_3_16.t1_3_16

/- 1.3.0: The course's natural numbers and Lean's -/
namespace P_t1_3_0
theorem t1_3_0 (x : ℝ) : x ∈ NatR ↔ ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) := by
  constructor
  · intro hx
    let E : Set ℝ := {y | ∃ n : ℕ, 1 ≤ n ∧ y = (n : ℝ)}
    -- The positive natural-number casts form an inductive set.
    have hE : IsInductive E := by
      constructor
      · change ∃ n : ℕ, 1 ≤ n ∧ (1 : ℝ) = (n : ℝ)
        exact ⟨1, by norm_num, by norm_num⟩
      · intro y hy
        change ∃ n : ℕ, 1 ≤ n ∧ y = (n : ℝ) at hy
        rcases hy with ⟨n, hn, hy⟩
        refine ⟨n + 1, by omega, ?_⟩
        rw [hy]
        simp
    -- Membership in NatR gives membership in every inductive set.
    have hxE : x ∈ E := hx E hE
    change ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) at hxE
    exact hxE
  · rintro ⟨n, hn, hx⟩
    -- Every positive natural-number cast belongs to NatR.
    have hcast : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ∈ NatR := by
      intro n
      induction n with
      | zero =>
          intro hn
          omega
      | succ n ih =>
          intro hn
          by_cases hzero : n = 0
          · subst n
            simpa using (t1_3_2).1.1
          · have hn' : 1 ≤ n := by omega
            -- The induction hypothesis supplies the preceding cast.
            have hmem : (n : ℝ) ∈ NatR := ih hn'
            -- Inductivity of NatR supplies the next cast.
            have hnext : (n : ℝ) + 1 ∈ NatR := (t1_3_2).1.2 (n : ℝ) hmem
            simpa using hnext
    -- Apply the cast result and rewrite using the given equality.
    have hmem : (n : ℝ) ∈ NatR := hcast n hn
    rw [hx]
    exact hmem
end P_t1_3_0
alias t1_3_0 := P_t1_3_0.t1_3_0

/- 1.3.18: Division with remainder -/
namespace P_t1_3_18
lemma t1_3_18_existsAux (m n : ℕ) (hm : 1 ≤ m) :
    ∃ k r : ℕ, n = k * m + r ∧ r < m := by
  induction n with
  | zero =>
      refine ⟨0, 0, ?_, ?_⟩
      · simp
      · omega
  | succ n ih =>
      obtain ⟨k, r, hrep, hr⟩ := ih
      by_cases hsmall : r + 1 < m
      · refine ⟨k, r + 1, ?_, hsmall⟩
        omega
      · have heq : r + 1 = m := by omega
        have hmul : (k + 1) * m = k * m + m := by ring
        have hrep' : n + 1 = (k + 1) * m + 0 := by
          nlinarith [hrep, hmul, heq]
        refine ⟨k + 1, 0, hrep', ?_⟩
        omega

lemma t1_3_18_uniqueAux (m n k r k' r' : ℕ) (hm : 1 ≤ m)
    (hrep : n = k * m + r) (hr : r < m)
    (hrep' : n = k' * m + r') (hr' : r' < m) :
    (k, r) = (k', r') := by
  -- The quotient coefficients must agree.
  have hk : k = k' := by
    by_contra hne
    by_cases hlt : k < k'
    · have hk1 : k + 1 ≤ k' := Nat.succ_le_of_lt hlt
      have hgap : k * m + m ≤ k' * m := by
        calc
          k * m + m = (k + 1) * m := by ring
          _ ≤ k' * m := Nat.mul_le_mul_right m hk1
      nlinarith [hgap]
    · have hgt : k' < k := by omega
      have hk1 : k' + 1 ≤ k := Nat.succ_le_of_lt hgt
      have hgap : k' * m + m ≤ k * m := by
        calc
          k' * m + m = (k' + 1) * m := by ring
          _ ≤ k * m := Nat.mul_le_mul_right m hk1
      nlinarith [hgap]
  -- With equal coefficients, the remainders must agree.
  have hrEq : r = r' := by
    subst k'
    nlinarith [hrep, hrep']
  exact Prod.ext hk hrEq

theorem t1_3_18 (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) : ∃! p : ℕ × ℕ, n = p.1 * m + p.2 ∧ p.2 < m := by
  -- Obtain a quotient and a remainder for n.
  obtain ⟨k, r, hrep, hr⟩ := t1_3_18_existsAux m n hm
  refine ⟨(k, r), ⟨hrep, hr⟩, ?_⟩
  -- Show that every other such pair is equal to this one.
  intro q hq
  rcases q with ⟨k', r'⟩
  have hpairs : (k, r) = (k', r') :=
    t1_3_18_uniqueAux m n k r k' r' hm hrep hr hq.1 hq.2
  exact hpairs.symm
end P_t1_3_18
alias t1_3_18 := P_t1_3_18.t1_3_18

/- 1.3.19: Even and odd numbers -/
namespace P_t1_3_19
theorem t1_3_19 (n : ℕ) (hn : 1 ≤ n) : ∃! k : ℕ, (n = 2 * k ∧ n ≠ 2 * k + 1) ∨ (n ≠ 2 * k ∧ n = 2 * k + 1) := by
  obtain ⟨p, hp, huniq⟩ := t1_3_18 2 (by omega) n hn
  -- The remainder on division by two is either zero or one.
  have hr : p.2 = 0 ∨ p.2 = 1 := by
    omega
  refine ⟨p.1, ?_, ?_⟩
  · rcases hr with hr | hr
    · left
      constructor <;> omega
    · right
      constructor <;> omega
  · intro k hk
    -- The quotient is determined by which of the two forms holds.
    rcases hk with ⟨he, _⟩ | ⟨_, ho⟩
    · rcases hr with hr | hr <;> omega
    · rcases hr with hr | hr <;> omega
end P_t1_3_19
alias t1_3_19 := P_t1_3_19.t1_3_19

/- 1.4.0: The course's integers and Lean's -/
namespace P_t1_4_0
theorem t1_4_0 (x : ℝ) : x ∈ IntR ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro hx
    change x ∈ NatR ∨ x = 0 ∨ -x ∈ NatR at hx
    rcases hx with hx | hx | hx
    · obtain ⟨n, hn, hxeq⟩ := (t1_3_0 x).mp hx
      exact ⟨(n : ℤ), hxeq⟩
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨n, hn, hxeq⟩ := (t1_3_0 (-x)).mp hx
      have hxeq' : x = -(n : ℝ) := by
        linarith
      exact ⟨-(n : ℤ), by simpa using hxeq'⟩
  · rintro ⟨k, rfl⟩
    change (k : ℝ) ∈ NatR ∨ (k : ℝ) = 0 ∨ -(k : ℝ) ∈ NatR
    rcases lt_trichotomy k 0 with hk | hk | hk
    · -- A negative integer has a positive natural opposite.
      right
      right
      let n : ℕ := (-k).toNat
      have hnrel : (n : ℤ) = -k := by
        dsimp [n]
        exact Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ n := by
        omega
      have heq : -(k : ℝ) = (n : ℝ) := by
        have hh : (n : ℝ) = ((-k : ℤ) : ℝ) := by
          exact_mod_cast hnrel
        simpa using hh.symm
      exact (t1_3_0 (-(k : ℝ))).2 ⟨n, hn, heq⟩
    · -- Zero is an integer.
      right
      left
      simp [hk]
    · -- A positive integer is a natural number at least one.
      left
      let n : ℕ := k.toNat
      have hnrel : (n : ℤ) = k := by
        dsimp [n]
        exact Int.toNat_of_nonneg (by omega)
      have hn : 1 ≤ n := by
        omega
      have heq : (k : ℝ) = (n : ℝ) := by
        exact_mod_cast hnrel.symm
      exact (t1_3_0 (k : ℝ)).2 ⟨n, hn, heq⟩
end P_t1_4_0
alias t1_4_0 := P_t1_4_0.t1_4_0

/- 1.4.1: Sums and products of integers -/
namespace P_t1_4_1
theorem t1_4_1 (x y : ℝ) (hx : x ∈ IntR) (hy : y ∈ IntR) : x + y ∈ IntR ∧ x * y ∈ IntR := by
  -- Represent each real integer as the cast of an integer.
  have hx' : ∃ k : ℤ, x = (k : ℝ) := (t1_4_0 x).mp hx
  have hy' : ∃ l : ℤ, y = (l : ℝ) := (t1_4_0 y).mp hy
  obtain ⟨k, hk⟩ := hx'
  obtain ⟨l, hl⟩ := hy'
  -- The sum is the cast of the sum of the representing integers.
  have hsum : x + y ∈ IntR := by
    apply (t1_4_0 (x + y)).mpr
    refine ⟨k + l, ?_⟩
    rw [hk, hl]
    push_cast
    ring
  -- The product is the cast of the product of the representing integers.
  have hprod : x * y ∈ IntR := by
    apply (t1_4_0 (x * y)).mpr
    refine ⟨k * l, ?_⟩
    rw [hk, hl]
    push_cast
    ring
  exact ⟨hsum, hprod⟩
end P_t1_4_1
alias t1_4_1 := P_t1_4_1.t1_4_1

/- 1.5.2: Cancelling in fractions -/
namespace P_t1_5_2
theorem t1_5_2 (a b k : ℤ) (hb : b ≠ 0) (hk : k ≠ 0) : (a : ℝ) / b = (a * k) / (b * k) := by
  -- The cast of k is nonzero, since k itself is nonzero.
  have hK : (k : ℝ) ≠ 0 := by
    exact_mod_cast hk
  -- Multiplying the cast of k by its inverse gives one.
  have hki : (k : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hK
  -- Rewrite both divisions as multiplications by inverses, then split the inverse of the product.
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  -- Regroup the right-hand side so that the factor k * k⁻¹ appears explicitly.
  have hre : (a : ℝ) * (k : ℝ) * ((b : ℝ)⁻¹ * (k : ℝ)⁻¹)
      = (a : ℝ) * (b : ℝ)⁻¹ * ((k : ℝ) * (k : ℝ)⁻¹) := by
    ring
  -- Replace k * k⁻¹ by one, which leaves the left-hand side unchanged.
  rw [hre, hki, mul_one]
end P_t1_5_2
alias t1_5_2 := P_t1_5_2.t1_5_2

/- 1.5.3: Adding and multiplying fractions -/
namespace P_t1_5_3
theorem t1_5_3 (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) : (a : ℝ) / b + (c : ℝ) / d = (a * d + c * b) / (b * d) ∧ (a : ℝ) / b * ((c : ℝ) / d) = (a * c) / (b * d) := by
  -- The denominators remain nonzero after casting to the reals.
  have hbR : (b : ℝ) ≠ 0 := by
    exact_mod_cast hb
  have hdR : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd
  -- Adding the fractions gives the stated common-denominator form.
  -- field_simp may close the goal on its own, so ring is only run if goals remain.
  have hAdd :
      (a : ℝ) / b + (c : ℝ) / d = (a * d + c * b) / (b * d) := by
    push_cast
    field_simp <;> ring
  -- Multiplying the fractions gives the stated common-denominator form.
  have hMul :
      (a : ℝ) / b * ((c : ℝ) / d) = (a * c) / (b * d) := by
    push_cast
    field_simp <;> ring
  exact ⟨hAdd, hMul⟩
end P_t1_5_3
alias t1_5_3 := P_t1_5_3.t1_5_3

/- 1.5.0: The course's rational numbers and Lean's -/
namespace P_t1_5_0
theorem t1_5_0 (x : ℝ) : x ∈ RatR ↔ ∃ q : ℚ, x = (q : ℝ) := by
  constructor
  · intro hx
    -- Unpack the membership: an integer numerator m and a natural denominator n with x = m / n.
    obtain ⟨m, hm, n, hn, h⟩ := hx
    -- The numerator is an integer k, so m = (k : ℝ).
    obtain ⟨k, hk⟩ := (t1_4_0 m).mp hm
    -- The denominator is a natural number d, so n = (d : ℝ).
    obtain ⟨d, _hd, hdn⟩ := (t1_3_0 n).mp hn
    -- Rewrite x as the real quotient of k and d.
    rw [hk, hdn] at h
    -- Take q to be the rational quotient k / d.
    refine ⟨(k : ℚ) / (d : ℚ), ?_⟩
    -- Casting the rational quotient to ℝ gives the same real quotient k / d.
    rw [h]
    simp [Rat.cast_div]
  · rintro ⟨q, rfl⟩
    -- The numerator of q is an integer, so it lies in IntR.
    have hnum : (q.num : ℝ) ∈ IntR := (t1_4_0 _).2 ⟨q.num, rfl⟩
    -- The denominator of q is a positive natural number, so it lies in NatR.
    have hden : (q.den : ℝ) ∈ NatR :=
      (t1_3_0 _).2 ⟨q.den, by have := q.den_pos; omega, rfl⟩
    -- Unfold the membership goal into the quotient form.
    change ∃ m ∈ IntR, ∃ n ∈ NatR, (q : ℝ) = m / n
    -- Take m = q.num and n = q.den; q equals num / den by the cast lemma.
    exact ⟨(q.num : ℝ), hnum, (q.den : ℝ), hden, Rat.cast_def q⟩
end P_t1_5_0
alias t1_5_0 := P_t1_5_0.t1_5_0

/- 1.5.4: Sums and products of rational numbers -/
namespace P_t1_5_4
theorem t1_5_4 (x y : ℝ) (hx : x ∈ RatR) (hy : y ∈ RatR) : x + y ∈ RatR ∧ x * y ∈ RatR := by
  -- Express each rational real as the coercion of a rational number.
  obtain ⟨a, ha⟩ := (t1_5_0 x).mp hx
  obtain ⟨b, hb⟩ := (t1_5_0 y).mp hy
  constructor
  · -- The sum is the coercion of the sum of the rational witnesses.
    apply (t1_5_0 (x + y)).mpr
    refine ⟨a + b, ?_⟩
    simp [ha, hb]
  · -- The product is the coercion of the product of the rational witnesses.
    apply (t1_5_0 (x * y)).mpr
    refine ⟨a * b, ?_⟩
    simp [ha, hb]
end P_t1_5_4
alias t1_5_4 := P_t1_5_4.t1_5_4

/- 1.5.5: The inverse of a fraction -/
namespace P_t1_5_5
theorem t1_5_5 (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : ((a : ℝ) / b)⁻¹ = (b : ℝ) / a := by
  have ha' : (a : ℝ) ≠ 0 := by
    exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by
    exact_mod_cast hb
  field_simp [ha', hb'] <;> ring
end P_t1_5_5
alias t1_5_5 := P_t1_5_5.t1_5_5

/- 1.5.6: The rational numbers are the smallest field in the real line -/
namespace P_t1_5_6
theorem t1_5_6 : (NatR ⊆ RatR ∧ (0 : ℝ) ∈ RatR ∧ (∀ x ∈ RatR, -x ∈ RatR) ∧ ∀ x ∈ RatR, x ≠ 0 → x⁻¹ ∈ RatR) ∧ ∀ K : Set ℝ, NatR ⊆ K → (0 : ℝ) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K ∧ x * y ∈ K) → (∀ x ∈ K, -x ∈ K) → (∀ x ∈ K, x ≠ 0 → x⁻¹ ∈ K) → RatR ⊆ K := by
  -- Every element of NatR is a rational number.
  have hNatRat : NatR ⊆ RatR := by
    intro x hx
    -- The set of positive integer reals is inductive.
    have hE : IsInductive {x : ℝ | ∃ n : ℕ, x = (n + 1 : ℝ)} := by
      constructor
      · exact ⟨0, by norm_num⟩
      · intro y hy
        rcases hy with ⟨n, rfl⟩
        exact ⟨n + 1, by norm_num⟩
    -- Membership in that inductive set gives a rational representation.
    rcases hx {x : ℝ | ∃ n : ℕ, x = (n + 1 : ℝ)} hE with ⟨n, hn⟩
    apply (t1_5_0 x).2
    refine ⟨(n + 1 : ℚ), ?_⟩
    rw [hn]
    norm_num
  -- Zero is rational: 0 = 0 / 1 with 0 an integer and 1 a natural number.
  have hRatZero : (0 : ℝ) ∈ RatR := by
    change ∃ m ∈ IntR, ∃ n ∈ NatR, (0 : ℝ) = m / n
    exact ⟨0, (t1_4_0 0).2 ⟨0, by simp⟩, 1, t1_3_2.1.1, by norm_num⟩
  refine ⟨⟨hNatRat, hRatZero, ?_, ?_⟩, ?_⟩
  · -- Negating a rational gives a rational.
    intro x hx
    rcases (t1_5_0 x).1 hx with ⟨q, hq⟩
    apply (t1_5_0 (-x)).2
    refine ⟨-q, ?_⟩
    rw [hq]
    simp
  · -- The inverse of a nonzero rational is rational.
    intro x hx _
    rcases (t1_5_0 x).1 hx with ⟨q, hq⟩
    apply (t1_5_0 x⁻¹).2
    refine ⟨q⁻¹, ?_⟩
    rw [hq]
    simp
  · -- Every rational lies in any set closed under the field operations and containing NatR and 0.
    intro K hNK hzero hclosed hneg hinv
    intro x hx
    change ∃ m ∈ IntR, ∃ n ∈ NatR, x = m / n at hx
    rcases hx with ⟨m, hm, n, hn, hxn⟩
    -- The element 1 belongs to K.
    have hone : (1 : ℝ) ∈ K := hNK t1_3_2.1.1
    -- Every natural number, including zero, belongs to K.
    have hnat : ∀ j : ℕ, (j : ℝ) ∈ K := by
      intro j
      induction j with
      | zero =>
          simpa using hzero
      | succ j ih =>
          rw [Nat.cast_succ]
          exact (hclosed (j : ℝ) ih 1 hone).1
    -- Every integer real belongs to K.
    have hint : ∀ k : ℤ, (k : ℝ) ∈ K := by
      intro k
      rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
      · simpa using hnat j
      · simpa using hneg (j : ℝ) (hnat j)
    -- The numerator m belongs to K.
    have hmK : m ∈ K := by
      obtain ⟨k, hmk⟩ := (t1_4_0 m).1 hm
      rw [hmk]
      exact hint k
    -- The denominator n belongs to K and is nonzero.
    have hnK : n ∈ K := hNK hn
    have hnpos : 0 < n := (t1_3_8 n hn).2
    have hnne : n ≠ 0 := hnpos.ne'
    -- The inverse of n belongs to K.
    have hinvN : n⁻¹ ∈ K := hinv n hnK hnne
    -- Therefore m * n⁻¹ = m / n belongs to K.
    rw [hxn, div_eq_mul_inv]
    exact (hclosed m hmK n⁻¹ hinvN).2
end P_t1_5_6
alias t1_5_6 := P_t1_5_6.t1_5_6

/- 1.6.2: Not a bound -/
namespace P_t1_6_2
theorem t1_6_2 (A : Set ℝ) (M m : ℝ) : (M ∉ upperBounds A ↔ ∃ a ∈ A, M < a) ∧ (m ∉ lowerBounds A ↔ ∃ a ∈ A, a < m) := by
  constructor
  · constructor
    · intro h
      change ¬ (∀ a ∈ A, a ≤ M) at h
      push_neg at h
      exact h
    · rintro ⟨a, ha, hlt⟩
      change ¬ (∀ a ∈ A, a ≤ M)
      intro hb
      exact (not_lt_of_ge (hb a ha)) hlt
  · constructor
    · intro h
      change ¬ (∀ a ∈ A, m ≤ a) at h
      push_neg at h
      exact h
    · rintro ⟨a, ha, hlt⟩
      change ¬ (∀ a ∈ A, m ≤ a)
      intro hb
      exact (not_lt_of_ge (hb a ha)) hlt
end P_t1_6_2
alias t1_6_2 := P_t1_6_2.t1_6_2

/- 1.6.3: Larger numbers are upper bounds too -/
namespace P_t1_6_3
theorem t1_6_3 (A : Set ℝ) : (∀ M ∈ upperBounds A, ∀ M', M ≤ M' → M' ∈ upperBounds A) ∧ (∀ m ∈ lowerBounds A, ∀ m', m' ≤ m → m' ∈ lowerBounds A) := by
  constructor
  · intro M hM M' h
    -- An upper bound remains above every element of the set.
    change ∀ a ∈ A, a ≤ M at hM
    change ∀ a ∈ A, a ≤ M'
    intro a ha
    exact le_trans (hM a ha) h
  · intro m hm m' h
    -- A lower bound remains below every element of the set.
    change ∀ a ∈ A, m ≤ a at hm
    change ∀ a ∈ A, m' ≤ a
    intro a ha
    exact le_trans h (hm a ha)
end P_t1_6_3
alias t1_6_3 := P_t1_6_3.t1_6_3

/- 1.6.6: Supremum and maximum -/
namespace P_t1_6_6
theorem t1_6_6 (A : Set ℝ) : (∀ s, IsLUB A s → ((∃ m, IsGreatest A m) ↔ s ∈ A) ∧ ∀ m, IsGreatest A m → s = m) ∧ (∀ t, IsGLB A t → ((∃ m, IsLeast A m) ↔ t ∈ A) ∧ ∀ m, IsLeast A m → t = m) := by
  constructor
  · intro s hs
    rcases hs with ⟨hupper, hlub⟩
    constructor
    · constructor
      · rintro ⟨m, hm⟩
        -- The supremum is no larger than any upper bound, and m is an upper bound.
        have hsm : s ≤ m := hlub hm.2
        -- Every element of A is at most s, so the greatest element m is at most s.
        have hms : m ≤ s := hupper hm.1
        -- Hence s and m are equal.
        have hEq : s = m := le_antisymm hsm hms
        -- So s lies in A, since m does.
        rw [hEq]
        exact hm.1
      · intro hsA
        -- The supremum, being in A, is its greatest element.
        exact ⟨s, ⟨hsA, hupper⟩⟩
    · intro m hm
      -- The supremum is no larger than the greatest element.
      have hsm : s ≤ m := hlub hm.2
      -- The greatest element is at most the supremum.
      have hms : m ≤ s := hupper hm.1
      -- Hence they are equal.
      exact le_antisymm hsm hms
  · intro t ht
    rcases ht with ⟨hlower, hglb⟩
    constructor
    · constructor
      · rintro ⟨m, hm⟩
        -- The infimum is at least every lower bound, and m is a lower bound... so m ≤ t.
        have hmt : m ≤ t := hglb hm.2
        -- Every element of A is at least t, so t ≤ m.
        have htm : t ≤ m := hlower hm.1
        -- Hence t and m are equal.
        have hEq : t = m := le_antisymm htm hmt
        -- So t lies in A, since m does.
        rw [hEq]
        exact hm.1
      · intro htA
        -- The infimum, being in A, is its least element.
        exact ⟨t, ⟨htA, hlower⟩⟩
    · intro m hm
      -- The least element is at most the infimum.
      have hmt : m ≤ t := hglb hm.2
      -- The infimum is at most the least element.
      have htm : t ≤ m := hlower hm.1
      -- Hence they are equal.
      exact le_antisymm htm hmt
end P_t1_6_6
alias t1_6_6 := P_t1_6_6.t1_6_6

/- 1.6.8: Elements close to the supremum and the infimum -/
namespace P_t1_6_8
theorem t1_6_8 (A : Set ℝ) : (∀ s, IsLUB A s → ∀ ε > 0, ∃ a ∈ A, s - ε < a ∧ a ≤ s) ∧ (∀ t, IsGLB A t → ∀ ε > 0, ∃ a ∈ A, t ≤ a ∧ a < t + ε) := by
  constructor
  · intro s hs ε hε
    -- Some element of A lies strictly above s - ε, otherwise s - ε would be an upper bound below s.
    have hex : ∃ a ∈ A, s - ε < a := by
      by_contra hno
      push_neg at hno
      -- s - ε is an upper bound of A, since every a in A satisfies a ≤ s - ε.
      have hbound : s - ε ∈ upperBounds A := by
        intro a ha
        exact hno a ha
      -- Since s is the least upper bound, s ≤ s - ε, which contradicts ε > 0.
      have hle : s ≤ s - ε := hs.2 hbound
      linarith
    rcases hex with ⟨a, ha, hlt⟩
    -- The element a is at most s because s is an upper bound.
    exact ⟨a, ha, hlt, hs.1 ha⟩
  · intro t ht ε hε
    -- Some element of A lies strictly below t + ε, otherwise t + ε would be a lower bound above t.
    have hex : ∃ a ∈ A, a < t + ε := by
      by_contra hno
      push_neg at hno
      -- t + ε is a lower bound of A, since every a in A satisfies t + ε ≤ a.
      have hbound : t + ε ∈ lowerBounds A := by
        intro a ha
        exact hno a ha
      -- Since t is the greatest lower bound, t + ε ≤ t, which contradicts ε > 0.
      have hle : t + ε ≤ t := ht.2 hbound
      linarith
    rcases hex with ⟨a, ha, hlt⟩
    -- The element a is at least t because t is a lower bound.
    exact ⟨a, ha, ht.1 ha, hlt⟩
end P_t1_6_8
alias t1_6_8 := P_t1_6_8.t1_6_8

/- 1.7.1: Existence of the infimum -/
namespace P_t1_7_1
theorem t1_7_1 (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) : ∃ t, IsGLB A t := by
  rcases hb with ⟨b, hb⟩
  -- Introduce the set of negated elements of A, with its membership characterized.
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {x : ℝ | -x ∈ A} := ⟨_, rfl⟩
  have hmemS : ∀ x : ℝ, x ∈ S ↔ -x ∈ A := by
    intro x
    rw [hS]
    rfl
  -- The set of negated elements of A is nonempty.
  have hSne : S.Nonempty := by
    rcases hne with ⟨a, ha⟩
    exact ⟨-a, (hmemS (-a)).mpr (by simpa using ha)⟩
  -- A lower bound for A gives an upper bound for the set of negated elements.
  have hSbd : BddAbove S := by
    refine ⟨-b, ?_⟩
    intro x hx
    have hxA : -x ∈ A := (hmemS x).mp hx
    have hbx : b ≤ -x := hb hxA
    linarith
  -- Completeness gives a least upper bound u of the negated set S.
  obtain ⟨u, hu⟩ := Real.exists_isLUB hSne hSbd
  -- The negation of u is the greatest lower bound of A.
  refine ⟨-u, ?_⟩
  constructor
  · -- Show -u is a lower bound of A.
    intro a ha
    have hmem : -a ∈ S := (hmemS (-a)).mpr (by simpa using ha)
    have hau : -a ≤ u := hu.1 hmem
    linarith
  · -- Show every lower bound c of A satisfies c ≤ -u.
    intro c hc
    -- The negation of c is an upper bound of S.
    have hcUpper : -c ∈ upperBounds S := by
      intro x hx
      have hxA : -x ∈ A := (hmemS x).mp hx
      have hcx : c ≤ -x := hc hxA
      linarith
    -- Since u is the least upper bound, u ≤ -c.
    have huc : u ≤ -c := hu.2 hcUpper
    linarith
end P_t1_7_1
alias t1_7_1 := P_t1_7_1.t1_7_1

/- 1.7.2: Archimedean property -/
namespace P_t1_7_2
theorem t1_7_2 (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  -- Assume, for contradiction, that every natural number is at most x.
  by_contra h
  push_neg at h
  -- The set S of all natural numbers, cast to the reals, is nonempty.
  have hne : (Set.range (fun n : ℕ => (n : ℝ))).Nonempty := by
    exact ⟨((0 : ℕ) : ℝ), ⟨0, rfl⟩⟩
  -- S is bounded above by x, since every natural number is at most x.
  have hb : BddAbove (Set.range (fun n : ℕ => (n : ℝ))) := by
    refine ⟨x, ?_⟩
    rintro y ⟨n, rfl⟩
    exact h n
  -- S therefore has a least upper bound s.
  obtain ⟨s, hs⟩ := Real.exists_isLUB hne hb
  -- Since s - 1 < s, some element a of S satisfies s - 1 < a.
  obtain ⟨a, ha, hlt, _⟩ := (t1_6_8 (Set.range (fun n : ℕ => (n : ℝ)))).1 s hs 1 (by norm_num)
  -- Write a as the cast of some natural number n.
  obtain ⟨n, hn⟩ := ha
  have hn' : (n : ℝ) = a := hn
  -- The number n + 1 also lies in S.
  have hmem : ((n + 1 : ℕ) : ℝ) ∈ Set.range (fun n : ℕ => (n : ℝ)) := ⟨n + 1, rfl⟩
  -- Since s is an upper bound of S, n + 1 ≤ s.
  have hup : ((n + 1 : ℕ) : ℝ) ≤ s := hs.1 hmem
  have hup' : (n : ℝ) + 1 ≤ s := by
    push_cast at hup
    exact hup
  -- But s - 1 < a = n gives n + 1 > s, a contradiction.
  linarith
end P_t1_7_2
alias t1_7_2 := P_t1_7_2.t1_7_2

/- 1.7.3: Integers below any number -/
namespace P_t1_7_3
theorem t1_7_3 (x : ℝ) : ∃ k : ℤ, (k : ℝ) < x := by
  -- Apply the Archimedean-style fact to -x to get a natural number above -x.
  obtain ⟨n, hn⟩ := t1_7_2 (-x)
  -- Then -n - 1 is below -n, and -n < x, so the real number -n - 1 is below x.
  have h : -(n : ℝ) - 1 < x := by
    linarith
  -- Choose the integer -n - 1 as the witness.
  refine ⟨-(n : ℤ) - 1, ?_⟩
  -- The real cast of this integer equals -n - 1 as a real number.
  have hcast : (((-(n : ℤ) - 1 : ℤ)) : ℝ) = -(n : ℝ) - 1 := by
    push_cast <;> ring
  -- Combine the cast identity with the inequality to conclude.
  linarith [hcast, h]
end P_t1_7_3
alias t1_7_3 := P_t1_7_3.t1_7_3

/- 1.7.4: Eudoxus -/
namespace P_t1_7_4
theorem t1_7_4 (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 ≤ n ∧ 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < ε := by
  -- Pick a natural number larger than 1/ε.
  obtain ⟨n, hn⟩ := t1_7_2 (1 / ε)
  -- The reciprocal 1/ε is positive.
  have hbase : 0 < 1 / ε := one_div_pos.mpr hε
  -- Since 0 < 1/ε < n, the real number n is positive.
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  -- So the natural number n is positive.
  have hn0 : 0 < n := by exact_mod_cast hnpos
  -- A positive natural number is at least one.
  have hn_one : 1 ≤ n := by omega
  -- The reciprocal of n is positive.
  have hrecip_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnpos
  -- Taking reciprocals reverses the strict inequality 1/ε < n, giving 1/n < 1/(1/ε).
  have hrecip_lt : 1 / (n : ℝ) < 1 / (1 / ε) := one_div_lt_one_div_of_lt hbase hn
  -- The reciprocal of 1/ε is ε, so 1/n < ε.
  have hrecip_bound : 1 / (n : ℝ) < ε := by
    have h2 : 1 / (1 / ε) = ε := one_div_one_div ε
    linarith
  exact ⟨n, hn_one, hrecip_pos, hrecip_bound⟩
end P_t1_7_4
alias t1_7_4 := P_t1_7_4.t1_7_4

/- 1.7.5: Close elements in a set without maximum -/
namespace P_t1_7_5
theorem t1_7_5 (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) (hm : ¬ ∃ m, IsGreatest A m) (ε : ℝ) (hε : 0 < ε) : ∃ a₁ ∈ A, ∃ a₂ ∈ A, 0 < a₂ - a₁ ∧ a₂ - a₁ < ε := by
  -- The supremum is a least upper bound of the set.
  have hs : IsLUB A (sSup A) := isLUB_csSup hne hb
  -- There is an element of the set within ε below its supremum.
  have hclose := (t1_6_8 A).1 (sSup A) hs ε hε
  obtain ⟨a₁, ha₁, hlow, h₁le⟩ := hclose
  -- This element cannot be greatest, since the set has no greatest element.
  have hnotgreat : ¬ IsGreatest A a₁ := by
    intro hmax
    exact hm ⟨a₁, hmax⟩
  -- Some element of the set is strictly greater than a₁.
  have hgreater : ∃ a₂ ∈ A, a₁ < a₂ := by
    by_contra hn
    apply hnotgreat
    constructor
    · exact ha₁
    · intro b hb'
      by_contra hba
      exact hn ⟨b, hb', by linarith⟩
  obtain ⟨a₂, ha₂, hlt⟩ := hgreater
  -- Every element of the set is bounded above by its supremum.
  have ha₂le : a₂ ≤ sSup A := hs.1 ha₂
  -- The strict increase gives a positive difference.
  have hpos : 0 < a₂ - a₁ := by
    linarith
  -- Closeness to the supremum bounds the difference by ε.
  have hsmall : a₂ - a₁ < ε := by
    linarith
  exact ⟨a₁, ha₁, a₂, ha₂, hpos, hsmall⟩
end P_t1_7_5
alias t1_7_5 := P_t1_7_5.t1_7_5

/- 1.7.6: Bounded sets of integers have a maximum -/
namespace P_t1_7_6
theorem t1_7_6 (A : Set ℤ) (hne : A.Nonempty) (hb : ∃ M : ℝ, ∀ k ∈ A, (k : ℝ) ≤ M) : ∃ m ∈ A, ∀ k ∈ A, k ≤ m := by
  classical
  -- Assume, for contradiction, that A has no greatest integer.
  by_contra hmax
  -- The image of A in ℝ is nonempty.
  have hneB : ({x : ℝ | ∃ k ∈ A, (k : ℝ) = x}).Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨(k : ℝ), k, hk, rfl⟩
  -- The given real bound also bounds the image of A in ℝ.
  rcases hb with ⟨M, hM⟩
  have hbb : BddAbove {x : ℝ | ∃ k ∈ A, (k : ℝ) = x} := by
    refine ⟨M, ?_⟩
    intro x hx
    rcases hx with ⟨k, hk, rfl⟩
    exact hM k hk
  -- A greatest real in the image would give a greatest integer in A, contradicting hmax.
  have hng : ¬ ∃ m, IsGreatest {x : ℝ | ∃ k ∈ A, (k : ℝ) = x} m := by
    rintro ⟨m, hm⟩
    obtain ⟨j, hjA, hjEq⟩ : ∃ j ∈ A, (j : ℝ) = m := hm.1
    have hall : ∀ k ∈ A, k ≤ j := by
      intro k hk
      have hkB : (k : ℝ) ∈ {x : ℝ | ∃ k ∈ A, (k : ℝ) = x} := ⟨k, hk, rfl⟩
      have hreal : (k : ℝ) ≤ (j : ℝ) := by
        rw [hjEq]
        exact hm.2 hkB
      exact_mod_cast hreal
    exact hmax ⟨j, hjA, hall⟩
  -- The real-set lemma gives two image points less than 1 apart with positive gap.
  rcases t1_7_5 {x : ℝ | ∃ k ∈ A, (k : ℝ) = x} hneB hbb hng 1 (by norm_num) with
    ⟨x, hx, y, hy, hpos, hlt⟩
  -- Unpack both points as images of integers i and j.
  obtain ⟨i, hiA, hiEq⟩ : ∃ i ∈ A, (i : ℝ) = x := hx
  obtain ⟨j, hjA, hjEq⟩ : ∃ j ∈ A, (j : ℝ) = y := hy
  -- Their difference (as reals) is strictly between 0 and 1.
  have hpos' : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
    rw [hjEq, hiEq]
    exact hpos
  have hlt' : (j : ℝ) - (i : ℝ) < 1 := by
    rw [hjEq, hiEq]
    exact hlt
  -- Transfer the strict bounds back to the integers.
  have hposZ : 0 < j - i := by
    exact_mod_cast hpos'
  have hltZ : j - i < 1 := by
    exact_mod_cast hlt'
  -- No integer lies strictly between 0 and 1, which is a contradiction.
  omega
end P_t1_7_6
alias t1_7_6 := P_t1_7_6.t1_7_6

/- 1.7.8: The integers up to x have a maximum -/
namespace P_t1_7_8
theorem t1_7_8 (x : ℝ) : ∃ m : ℤ, (m : ℝ) ≤ x ∧ ∀ k : ℤ, (k : ℝ) ≤ x → k ≤ m := by
  let A : Set ℤ := {k | (k : ℝ) ≤ x}
  -- There is an integer strictly below x.
  have hbelow : ∃ k : ℤ, (k : ℝ) < x := t1_7_3 x
  rcases hbelow with ⟨k₀, hk₀⟩
  -- The integers in A form a nonempty set.
  have hne : A.Nonempty := by
    refine ⟨k₀, ?_⟩
    change (k₀ : ℝ) ≤ x
    exact le_of_lt hk₀
  -- The set A is bounded above by x.
  have hb : ∃ M : ℝ, ∀ k ∈ A, (k : ℝ) ≤ M := by
    refine ⟨x, ?_⟩
    intro k hk
    change (k : ℝ) ≤ x at hk
    exact hk
  -- A has a greatest integer.
  rcases t1_7_6 A hne hb with ⟨m, hmA, hmax⟩
  refine ⟨m, ?_, ?_⟩
  · -- This greatest integer is at most x.
    change (m : ℝ) ≤ x
    exact hmA
  · -- Every integer at most x belongs to A and is at most m.
    intro k hk
    apply hmax k
    change (k : ℝ) ≤ x
    exact hk
end P_t1_7_8
alias t1_7_8 := P_t1_7_8.t1_7_8

/- 1.7.10: The integer part -/
namespace P_t1_7_10
theorem t1_7_10 (x : ℝ) : ∃! k : ℤ, (k : ℝ) ≤ x ∧ x < (k : ℝ) + 1 := by
  obtain ⟨m, hmle, hmax⟩ := t1_7_8 x
  refine ⟨m, ⟨hmle, ?_⟩, ?_⟩
  · by_contra hn
    have hge : (m : ℝ) + 1 ≤ x := le_of_not_gt hn
    have hnext : ((m + 1 : ℤ) : ℝ) ≤ x := by
      push_cast
      linarith
    have hmnext : m + 1 ≤ m := hmax (m + 1) hnext
    omega
  · intro k hk
    have hkm : k ≤ m := hmax k hk.1
    have hmk : m ≤ k := by
      by_contra hnot
      have hklt : k < m := by omega
      have hk1m : k + 1 ≤ m := by omega
      have hk1mr : (k : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hk1m
      linarith
    exact le_antisymm hkm hmk
end P_t1_7_10
alias t1_7_10 := P_t1_7_10.t1_7_10

/- 1.7.11: An integer in every interval longer than 1 -/
namespace P_t1_7_11
theorem t1_7_11 (a b : ℝ) (h : 1 < b - a) : ∃ k : ℤ, a < (k : ℝ) ∧ (k : ℝ) < b := by
  obtain ⟨k, hk, _⟩ := t1_7_10 a
  /- The integer immediately after k is greater than a. -/
  have ha : a < ((k + 1 : ℤ) : ℝ) := by
    simpa only [Int.cast_add, Int.cast_one] using hk.2
  /- The interval's right endpoint is greater than a + 1. -/
  have hb : a + 1 < b := by
    linarith
  /- The integer immediately after k is at most a + 1. -/
  have hka : ((k + 1 : ℤ) : ℝ) ≤ a + 1 := by
    simpa only [Int.cast_add, Int.cast_one] using
      (show (k : ℝ) + 1 ≤ a + 1 by linarith [hk.1])
  exact ⟨k + 1, ha, lt_of_le_of_lt hka hb⟩
end P_t1_7_11
alias t1_7_11 := P_t1_7_11.t1_7_11

/- 1.7.13: The rational numbers are dense -/
namespace P_t1_7_13
theorem t1_7_13 (a b : ℝ) (hab : a < b) : ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b := by
  -- Choose a reciprocal smaller than the width of the interval.
  have hwidth : 0 < b - a := by linarith
  obtain ⟨n, hn1, hnrecip, hnrecip_lt⟩ := t1_7_4 (b - a) hwidth
  -- The chosen natural number is positive as a real number.
  have hn : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn1
  -- Multiplying the reciprocal bound by n gives an interval of length greater than one.
  have hmul : 1 < (n : ℝ) * (b - a) := by
    have htemp := mul_lt_mul_of_pos_left hnrecip_lt hn
    have hprod : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      field_simp [ne_of_gt hn]
    rw [hprod] at htemp
    exact htemp
  -- The scaled interval therefore contains an integer.
  have hlen : 1 < (n : ℝ) * b - (n : ℝ) * a := by
    nlinarith [mul_sub (n : ℝ) b a]
  obtain ⟨k, hka, hkb⟩ := t1_7_11 ((n : ℝ) * a) ((n : ℝ) * b) hlen
  -- Dividing the integer bounds by n places k/n inside the original interval.
  have hleft : a < (k : ℝ) / (n : ℝ) := by
    apply (lt_div_iff₀ hn).2
    nlinarith
  have hright : (k : ℝ) / (n : ℝ) < b := by
    apply (div_lt_iff₀ hn).2
    nlinarith
  -- The rational quotient casts to the same real quotient.
  have hcast : (((k : ℚ) / (n : ℚ) : ℚ) : ℝ) = (k : ℝ) / (n : ℝ) := by
    simp
  refine ⟨(k : ℚ) / (n : ℚ), ?_, ?_⟩
  · rw [hcast]
    exact hleft
  · rw [hcast]
    exact hright
end P_t1_7_13
alias t1_7_13 := P_t1_7_13.t1_7_13

/- 1.7.14: Infinitely many rational numbers in every interval -/
namespace P_t1_7_14
-- Helper: a rational strictly between a and r, where a < r, exists by t1_7_13.
-- (No helper needed beyond t1_7_13.)

theorem t1_7_14 (a b : ℝ) (hab : a < b) : {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}.Infinite := by
  -- Suppose the set is not infinite, so it is finite; we derive a contradiction.
  by_contra h
  have hfin : {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}.Finite := Set.not_infinite.mp h
  -- Step 1: pick some rational q in the interval; the finite set is therefore nonempty.
  obtain ⟨q, haq, hqb⟩ := t1_7_13 a b hab
  -- Step 2: turn the finite set into a finset F that still contains q.
  have hqF : q ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨haq, hqb⟩
  -- Step 3: a finite nonempty set of rationals has a least element r.
  obtain ⟨r, hrF, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun x : ℚ => x) ⟨q, hqF⟩
  -- Step 4: r itself lies in the interval (a, b).
  have hrS : a < (r : ℝ) ∧ (r : ℝ) < b := (Set.Finite.mem_toFinset hfin).mp hrF
  -- Step 5: there is a rational p with a < p < r, since a < r.
  obtain ⟨p, hap, hpr⟩ := t1_7_13 a (r : ℝ) hrS.1
  -- Step 6: this p lies in the interval too, because p < r < b.
  have hpS : a < (p : ℝ) ∧ (p : ℝ) < b := by
    exact ⟨hap, lt_trans hpr hrS.2⟩
  -- Step 7: so p belongs to the finite set, hence to the finset.
  have hpF : p ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hpS
  -- Step 8: minimality of r gives r ≤ p as rationals.
  have hrp : r ≤ p := hmin p hpF
  -- Step 9: from p < r in the reals we get p < r in the rationals.
  have hpr' : p < r := by exact_mod_cast hpr
  -- Step 10: r ≤ p and p < r contradict each other.
  linarith
end P_t1_7_14
alias t1_7_14 := P_t1_7_14.t1_7_14

/- 1.7.16: Existence of square roots -/
namespace P_t1_7_16
theorem t1_7_16 (a : ℝ) (ha : 0 < a) : ∃! x : ℝ, 0 < x ∧ x ^ 2 = a := by
  -- Name the set of nonnegative candidates S = {y | 0 ≤ y ∧ y^2 ≤ a}.
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {y | 0 ≤ y ∧ y ^ 2 ≤ a} := ⟨_, rfl⟩
  -- Membership in S is characterised by the defining inequalities.
  have hmemS : ∀ y, y ∈ S ↔ (0 ≤ y ∧ y ^ 2 ≤ a) := by
    intro y
    subst hSdef
    exact Iff.rfl
  -- Zero is a candidate, since 0^2 = 0 ≤ a.
  have hzero : (0 : ℝ) ∈ S := by
    rw [hmemS]
    exact ⟨le_refl 0, by nlinarith⟩
  -- The candidate set is nonempty.
  have hS : S.Nonempty := ⟨0, hzero⟩
  -- Every candidate is at most a + 1, so S is bounded above.
  have hb : BddAbove S := by
    refine ⟨a + 1, ?_⟩
    rw [mem_upperBounds]
    intro y hy
    rw [hmemS] at hy
    obtain ⟨hy0, hy2⟩ := hy
    by_contra hc
    push_neg at hc
    have h1 : 1 < y := by linarith
    have h2 : y ≤ y ^ 2 := by
      nlinarith [mul_nonneg hy0 (le_of_lt (sub_pos.mpr h1))]
    linarith
  -- Let x be the supremum of S.
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sSup S := ⟨_, rfl⟩
  -- Every candidate lies below x.
  have hle_x : ∀ y ∈ S, y ≤ x := by
    intro y hy
    rw [hx]
    exact le_csSup hb hy
  -- x is below any upper bound of S.
  have hx_least : ∀ c : ℝ, (∀ y ∈ S, y ≤ c) → x ≤ c := by
    intro c hc
    rw [hx]
    exact csSup_le hS hc
  -- x is nonnegative, since 0 is a candidate.
  have hxnonneg : 0 ≤ x := hle_x 0 hzero
  -- Step 1: x^2 ≤ a, by ruling out x^2 > a.
  have hxsq : x ^ 2 ≤ a := by
    by_contra hnot
    push_neg at hnot
    have hxpos : 0 < x := by nlinarith
    have hxne : x ≠ 0 := hxpos.ne'
    -- Pick a positive k with 2xk = x^2 - a.
    obtain ⟨k, hkpos, hkeq⟩ : ∃ k : ℝ, 0 < k ∧ k * (2 * x) = x ^ 2 - a :=
      ⟨(x ^ 2 - a) / (2 * x), div_pos (by linarith) (by linarith), by field_simp⟩
    -- Then k is less than x/2, so x - k is positive.
    have hk_lt : k < x / 2 := by nlinarith [mul_pos hxpos ha]
    have hxk : 0 < x - k := by linarith
    -- Every candidate is at most x - k.
    have hupper : ∀ y ∈ S, y ≤ x - k := by
      intro y hy
      rw [hmemS] at hy
      obtain ⟨hy0, hy2⟩ := hy
      by_contra hc
      push_neg at hc
      -- Both factors are positive, since y > x - k > 0.
      have h1 : 0 < (y - (x - k)) * (y + (x - k)) :=
        mul_pos (sub_pos.mpr hc) (by linarith)
      nlinarith [sq_nonneg k, hkeq, h1, hy2]
    -- So x ≤ x - k, which contradicts k > 0.
    have := hx_least (x - k) hupper
    linarith
  -- Step 2: a ≤ x^2, by ruling out x^2 < a.
  have hxsq' : a ≤ x ^ 2 := by
    by_contra hnot
    push_neg at hnot
    have hden : 0 < 2 * x + 1 := by linarith
    have hdne : 2 * x + 1 ≠ 0 := hden.ne'
    -- Pick a positive q with q(2x+1) = a - x^2.
    obtain ⟨q, hqpos, hqeq⟩ : ∃ q : ℝ, 0 < q ∧ q * (2 * x + 1) = a - x ^ 2 :=
      ⟨(a - x ^ 2) / (2 * x + 1), div_pos (by linarith) hden, by field_simp⟩
    -- Take a small increment h that is at most 1 and at most q.
    obtain ⟨h, hhpos, hh1, hhq⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h ≤ q :=
      ⟨min 1 q, lt_min one_pos hqpos, min_le_left _ _, min_le_right _ _⟩
    -- The square of h is at most h.
    have e1 : h ^ 2 ≤ h := by nlinarith
    -- Scaling the bound on h by 2x+1.
    have e2 : h * (2 * x + 1) ≤ q * (2 * x + 1) :=
      mul_le_mul_of_nonneg_right hhq hden.le
    -- x + h is still a candidate.
    have hmem : x + h ∈ S := by
      rw [hmemS]
      constructor
      · linarith
      · nlinarith [e1, e2, hqeq]
    -- But then x + h ≤ x, which contradicts h > 0.
    have := hle_x (x + h) hmem
    linarith
  -- Step 3: combine both inequalities to get x^2 = a.
  have hxeq : x ^ 2 = a := le_antisymm hxsq hxsq'
  -- Step 4: x is positive, since its square is a > 0.
  have hxpos : 0 < x := by
    by_contra hc
    push_neg at hc
    have hx0 : x = 0 := le_antisymm hc hxnonneg
    have hsq0 : x ^ 2 = 0 := by rw [hx0]; ring
    linarith
  -- Step 5: uniqueness. If y > 0 and y^2 = a, then (y - x)(y + x) = 0, so y = x.
  refine ⟨x, ⟨hxpos, hxeq⟩, ?_⟩
  intro y hy
  obtain ⟨hypos, hysq⟩ := hy
  have hfac : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
  have hprod : (y - x) * (y + x) = 0 := by
    rw [hfac, hysq, hxeq, sub_self]
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · exfalso
    linarith
end P_t1_7_16
alias t1_7_16 := P_t1_7_16.t1_7_16

/- 1.7.17: No rational number has square 2 -/
namespace P_t1_7_17
theorem t1_7_17 (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  -- The denominator, cast to ℚ, is nonzero.
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  -- The numerator equals q times the denominator.
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff hden).mp (Rat.num_div_den q)
  -- Squaring gives num² = 2 · den² as rationals.
  have hr : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [hnum, mul_pow, h]
  -- The same identity holds in the integers.
  have heq : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hr
  -- The numerator is even: if it were odd, its square would be odd, but 2 · den² is even.
  have hnEven : Even q.num := by
    rcases Int.even_or_odd q.num with he | ⟨m, hm⟩
    · exact he
    · exfalso
      rw [hm] at heq
      have h2 : (2:ℤ) ∣ 1 := ⟨(q.den:ℤ) ^ 2 - 2 * m ^ 2 - 2 * m, by linear_combination heq⟩
      norm_num at h2
  -- Write the numerator as m + m.
  obtain ⟨m, hm⟩ := hnEven
  -- Substituting gives den² = 2m² (cancel the factor 2 from 2·den² = 2·(2m²)).
  have hd2 : (q.den : ℤ) ^ 2 = 2 * m ^ 2 := by
    have h3 : 2 * (q.den : ℤ) ^ 2 = 2 * (2 * m ^ 2) := by
      rw [hm] at heq
      linear_combination (-1 : ℤ) * heq
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h3
  -- The denominator is even: if it were odd, its square would be odd, but 2m² is even.
  have hdEven : Even (q.den : ℤ) := by
    rcases Int.even_or_odd (q.den : ℤ) with he | ⟨j, hj⟩
    · exact he
    · exfalso
      rw [hj] at hd2
      have h2 : (2:ℤ) ∣ 1 := ⟨m ^ 2 - 2 * j ^ 2 - 2 * j, by linear_combination hd2⟩
      norm_num at h2
  -- Write the denominator as j + j.
  obtain ⟨j, hj⟩ := hdEven
  -- Hence 2 divides the absolute value of the numerator.
  have hnz : q.num = 2 * m := by
    rw [hm]
    ring
  have hnNat : 2 ∣ q.num.natAbs := by
    rw [hnz, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (by norm_num) _
  -- Hence 2 also divides the denominator.
  have hdNat : 2 ∣ q.den := by
    have h4 : (2:ℤ) ∣ (q.den : ℤ) := ⟨j, by linarith⟩
    exact_mod_cast h4
  -- So 2 divides the gcd of numerator and denominator.
  have hboth : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnNat hdNat
  -- But the fraction is reduced, so that gcd is 1, a contradiction.
  rw [Nat.Coprime.gcd_eq_one q.reduced] at hboth
  norm_num at hboth
end P_t1_7_17
alias t1_7_17 := P_t1_7_17.t1_7_17

/- 1.7.19: Irrational numbers exist -/
namespace P_t1_7_19
theorem t1_7_19 : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 2 ∧ ∀ q : ℚ, x ≠ (q : ℝ) := by
  obtain ⟨x, hx, _⟩ := t1_7_16 (2 : ℝ) (by norm_num)
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro q hq
  -- The assumed equality makes the rational square equal to two in ℝ.
  have hpow : (q : ℝ) ^ 2 = 2 := by
    rw [← hq]
    exact hx.2
  -- Cast the square equality back to ℚ.
  have hqpow : q ^ 2 = 2 := by
    exact_mod_cast hpow
  exact (t1_7_17 q) hqpow
end P_t1_7_19
alias t1_7_19 := P_t1_7_19.t1_7_19

/- 1.7.20: Rational multiples of irrational numbers -/
namespace P_t1_7_20
theorem t1_7_20 (a : ℝ) (ha : ∀ q : ℚ, a ≠ (q : ℝ)) (q : ℚ) (hq : q ≠ 0) : (∀ r : ℚ, (q : ℝ) * a ≠ (r : ℝ)) ∧ (∀ r : ℚ, a / (q : ℝ) ≠ (r : ℝ)) ∧ ∀ r : ℚ, (q : ℝ) / a ≠ (r : ℝ) := by
  -- The rational q is nonzero as a real number.
  have hqR : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq
  -- a is nonzero, since a = 0 would be the rational 0.
  have ha0 : a ≠ 0 := by
    have h0 := ha 0
    simpa using h0
  constructor
  · -- If q * a = r, then a = r / q is rational.
    intro r h
    have heq : a = (r : ℝ) / (q : ℝ) := by
      rw [eq_div_iff hqR]
      linear_combination h
    exact (ha (r / q)) (by push_cast; exact heq)
  constructor
  · -- If a / q = r, then a = r * q is rational.
    intro r h
    rw [div_eq_iff hqR] at h
    exact (ha (r * q)) (by push_cast; exact h)
  · -- If q / a = r, then r is nonzero, and a = q / r is rational.
    intro r h
    -- The rational r cannot be zero, since q / a = 0 would force q = 0 or a = 0.
    have hr0 : (r : ℝ) ≠ 0 := by
      intro hr0'
      have hz : (q : ℝ) / a = 0 := by
        rw [h]
        exact hr0'
      rw [div_eq_zero_iff] at hz
      rcases hz with h1 | h1
      · exact hqR h1
      · exact ha0 h1
    -- From q / a = r we get q = r * a.
    rw [div_eq_iff ha0] at h
    have heq : a = (q : ℝ) / (r : ℝ) := by
      rw [eq_div_iff hr0]
      linear_combination -h
    exact (ha (q / r)) (by push_cast; exact heq)
end P_t1_7_20
alias t1_7_20 := P_t1_7_20.t1_7_20

/- 1.7.21: The irrational numbers are dense -/
namespace P_t1_7_21
theorem t1_7_21 (a b : ℝ) (hab : a < b) : ∃ ξ : ℝ, a < ξ ∧ ξ < b ∧ ∀ q : ℚ, ξ ≠ (q : ℝ) := by
  -- Choose an irrational square root of two.
  obtain ⟨x, hx, hx2, hxirr⟩ := t1_7_19
  -- Dividing the interval endpoints by this positive number preserves their order.
  have hdiv : a / x < b / x := div_lt_div_of_pos_right hab hx
  -- Find a rational strictly between the divided endpoints.
  obtain ⟨q, hqlo, hqhi⟩ := t1_7_13 (a / x) (b / x) hdiv
  -- A nonzero rational in the divided interval gives an irrational in the original interval.
  have make (r : ℚ) (hrlo : a / x < (r : ℝ)) (hrhi : (r : ℝ) < b / x)
      (hrne : r ≠ 0) :
      ∃ ξ : ℝ, a < ξ ∧ ξ < b ∧ ∀ s : ℚ, ξ ≠ (s : ℝ) := by
    refine ⟨(r : ℝ) * x, ?_, ?_, ?_⟩
    · exact (div_lt_iff₀ hx).mp hrlo
    · exact (lt_div_iff₀ hx).mp hrhi
    · exact (t1_7_20 x hxirr r hrne).1
  -- If the first rational is zero, choose another rational between zero and the upper endpoint.
  by_cases hqzero : q = 0
  · have hpos : 0 < b / x := by
      simpa [hqzero] using hqhi
    obtain ⟨r, hrlo, hrhi⟩ := t1_7_13 0 (b / x) hpos
    -- This replacement rational is nonzero because it is strictly positive.
    have hrne : r ≠ 0 := by
      intro h
      subst r
      norm_num at hrlo
    have ha0 : a / x < 0 := by
      simpa [hqzero] using hqlo
    exact make r (lt_trans ha0 hrlo) hrhi hrne
  · exact make q hqlo hqhi hqzero
end P_t1_7_21
alias t1_7_21 := P_t1_7_21.t1_7_21

/- 1.7.22: Infinitely many irrational numbers in every interval -/
namespace P_t1_7_22
theorem t1_7_22 (a b : ℝ) (hab : a < b) : {ξ : ℝ | a < ξ ∧ ξ < b ∧ ∀ q : ℚ, ξ ≠ (q : ℝ)}.Infinite := by
  -- Step 1: from any point x, produce a larger irrational point below b (when x < b).
  have key : ∀ x : ℝ, ∃ y : ℝ, x < b → (x < y ∧ y < b ∧ ∀ q : ℚ, y ≠ (q : ℝ)) := by
    intro x
    by_cases h : x < b
    · obtain ⟨ξ, h1, h2, h3⟩ := t1_7_21 x b h
      exact ⟨ξ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  -- Step 2: choose such a map g : ℝ → ℝ.
  choose g hg using key
  -- Step 3: pick a starting irrational point in (a, b).
  obtain ⟨ξ0, ha0, hb0, hirr0⟩ := t1_7_21 a b hab
  -- Step 4: every iterate of g starting at ξ0 stays in the set.
  have hiter : ∀ n : ℕ, a < g^[n] ξ0 ∧ g^[n] ξ0 < b ∧ ∀ q : ℚ, g^[n] ξ0 ≠ (q : ℝ) := by
    intro n
    induction n with
    | zero =>
      show a < ξ0 ∧ ξ0 < b ∧ ∀ q : ℚ, ξ0 ≠ (q : ℝ)
      exact ⟨ha0, hb0, hirr0⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := hg _ ih.2.1
      exact ⟨lt_trans ih.1 h1, h2, h3⟩
  -- Step 5: each iterate is strictly larger than the previous one.
  have hlt : ∀ n : ℕ, g^[n] ξ0 < g^[n + 1] ξ0 := by
    intro n
    rw [Function.iterate_succ_apply']
    exact (hg _ (hiter n).2.1).1
  -- Step 6: the sequence is strictly increasing, hence injective.
  have hmono : StrictMono (fun n : ℕ => g^[n] ξ0) := strictMono_nat_of_lt_succ hlt
  -- Step 7: an injective sequence with values in the set gives an infinite set.
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro n
  exact hiter n
end P_t1_7_22
alias t1_7_22 := P_t1_7_22.t1_7_22

/- 1.5.1: Equal fractions -/
namespace P_t1_5_1
theorem t1_5_1 (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) : (a : ℝ) / b = (c : ℝ) / d ↔ (a : ℝ) * d = b * c := by
  -- The denominators remain nonzero after casting to the reals.
  have hbR : (b : ℝ) ≠ 0 := by
    exact_mod_cast hb
  have hdR : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd
  constructor
  · intro h
    -- Clearing the denominators gives the cross-multiplied equality.
    have h' := h
    field_simp [hbR, hdR] at h'
    nlinarith [h']
  · intro h
    -- Clearing the denominators reduces the goal to the given equality.
    field_simp [hbR, hdR]
    nlinarith [h]
end P_t1_5_1
alias t1_5_1 := P_t1_5_1.t1_5_1

/- 1.7.2b: The natural numbers are not bounded above -/
namespace P_t1_7_2b
theorem t1_7_2b : (∀ x : ℝ, ∃ n ∈ NatR, x < n) ∧ ¬ BddAbove NatR := by
  -- Every real number is below a member of `NatR`.
  have hupper : ∀ x : ℝ, ∃ n ∈ NatR, x < n := by
    intro x
    obtain ⟨n, hn⟩ := t1_7_2 x
    refine ⟨(n : ℝ) + 1, ?_, ?_⟩
    · exact (t1_3_0 ((n : ℝ) + 1)).2 ⟨n + 1, by omega, by simp⟩
    · linarith
  constructor
  · exact hupper
  · intro hbounded
    rcases hbounded with ⟨b, hb⟩
    obtain ⟨n, hn⟩ := t1_7_2 b
    -- The number just above `n` belongs to `NatR`.
    have hmem : (n : ℝ) + 1 ∈ NatR := by
      exact (t1_3_0 ((n : ℝ) + 1)).2 ⟨n + 1, by omega, by simp⟩
    -- The proposed upper bound is below that member.
    have hle := hb hmem
    have hlt : b < (n : ℝ) + 1 := by
      linarith
    linarith
end P_t1_7_2b
alias t1_7_2b := P_t1_7_2b.t1_7_2b

/- 1.7.3b: The integers are not bounded below -/
namespace P_t1_7_3b
theorem t1_7_3b : ¬ BddBelow IntR := by
  -- Suppose `IntR` had a lower bound `a`.
  intro h
  obtain ⟨a, ha⟩ := h
  -- Some integer `k` lies strictly below `a`.
  obtain ⟨k, hk⟩ := t1_7_3 a
  -- The real number `(k : ℝ)` belongs to `IntR`, since it is an integer.
  have hmem : (k : ℝ) ∈ IntR := (t1_4_0 (k : ℝ)).2 ⟨k, rfl⟩
  -- Because `a` is a lower bound of `IntR`, it is at most `(k : ℝ)`.
  have hle : a ≤ (k : ℝ) := ha hmem
  -- But `(k : ℝ) < a`, which contradicts `a ≤ (k : ℝ)`.
  linarith
end P_t1_7_3b
alias t1_7_3b := P_t1_7_3b.t1_7_3b

