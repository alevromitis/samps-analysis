import AnalysisProofs.I.Definitions
import AnalysisProofs.I.Sequences
import AnalysisProofs.I.Continuity
import AnalysisProofs.I.Derivatives

/-! # The Riemann integral -/

open Course
set_option linter.all false

/- 6.0.1: The next point of a partition -/
namespace P_t6_0_1
theorem t6_0_1 (a b : ℝ) (P : Partition a b) (x : ℝ) (hx : x ∈ P.points.erase b) : P.next x ∈ P.points ∧ x < P.next x ∧ P.next x ≤ b ∧ ∀ y ∈ P.points, x < y → P.next x ≤ y := by
  -- x is a partition point different from b, so x ≤ b and x < b.
  have hx' := Finset.mem_erase.mp hx
  have hxb : x ≤ b := (P.subset x hx'.2).2
  have hlt : x < b := lt_of_le_of_ne hxb hx'.1
  -- The set of partition points strictly above x contains b, so it is nonempty.
  have hS : ({y : ℝ | y ∈ P.points ∧ x < y}).Nonempty := ⟨b, P.right_mem, hlt⟩
  -- The set is finite, since it is contained in the finite set of partition points.
  have hfin : ({y : ℝ | y ∈ P.points ∧ x < y}).Finite :=
    (P.points.finite_toSet).subset (fun y hy => Finset.mem_coe.mpr hy.1)
  -- The set is bounded below by x.
  have hbdd : BddBelow ({y : ℝ | y ∈ P.points ∧ x < y}) :=
    ⟨x, fun y hy => le_of_lt hy.2⟩
  -- A nonempty finite set contains its infimum, so the next point is a partition point above x.
  have hmem : sInf ({y : ℝ | y ∈ P.points ∧ x < y}) ∈ ({y : ℝ | y ∈ P.points ∧ x < y}) :=
    hS.csInf_mem hfin
  -- The next point is by definition the infimum of this set.
  have hnext : P.next x = sInf ({y : ℝ | y ∈ P.points ∧ x < y}) := rfl
  rw [hnext]
  -- Combine: membership, strict inequality above x, bound by b, and minimality among partition points above x.
  refine ⟨hmem.1, hmem.2, csInf_le hbdd ⟨P.right_mem, hlt⟩, fun y hy hxy => csInf_le hbdd ⟨hy, hxy⟩⟩
end P_t6_0_1
alias t6_0_1 := P_t6_0_1.t6_0_1

/- 6.0.2: Telescoping sums over a partition -/
namespace P_t6_0_2
theorem t6_0_2 (a b : ℝ) (P : Partition a b) (g : ℝ → ℝ) : ∑ x ∈ P.points.erase b, (g (P.next x) - g x) = g b - g a := by
  have main :
      ∀ n, ∀ a b (P : Partition a b) (g : ℝ → ℝ),
        P.points.card = n →
          ∑ x ∈ P.points.erase b, (g (P.next x) - g x) = g b - g a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro a b P g hcard
        -- Case a = b: the partition is just {a}, so both sides are 0.
        by_cases hab : a = b
        · have hp : P.points = {a} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              have h1 := (P.subset x hx).1
              have h2 := (P.subset x hx).2
              apply le_antisymm <;> linarith
            · intro hx
              rw [hx]
              exact P.left_mem
          rw [hp]
          subst hab
          simp
        -- Case a < b: remove the smallest point a and use induction.
        · have hable : a ≤ b := (P.subset b P.right_mem).1
          have hablt : a < b := lt_of_le_of_ne hable hab
          have haerase : a ∈ P.points.erase b :=
            Finset.mem_erase.mpr ⟨hab, P.left_mem⟩
          -- c is the successor of a.
          have hcdata := t6_0_1 a b P a haerase
          have hc_mem : P.next a ∈ P.points := hcdata.1
          have hac : a < P.next a := hcdata.2.1
          have hcb : P.next a ≤ b := hcdata.2.2.1
          -- The partition Q on [c, b] with points P.points \ {a}.
          obtain ⟨Q, hQpts⟩ : ∃ Q : Partition (P.next a) b,
              Q.points = P.points.erase a :=
            ⟨{ points := P.points.erase a
               left_mem := Finset.mem_erase.mpr ⟨hac.ne', hc_mem⟩
               right_mem := Finset.mem_erase.mpr ⟨Ne.symm hab, P.right_mem⟩
               subset := by
                 intro y hy
                 obtain ⟨hya, hyP⟩ := Finset.mem_erase.mp hy
                 have hay : a < y :=
                   lt_of_le_of_ne (P.subset y hyP).1 (Ne.symm hya)
                 exact ⟨hcdata.2.2.2 y hyP hay, (P.subset y hyP).2⟩ }, rfl⟩
          -- Q has fewer points than P, so the induction hypothesis applies to it.
          have hcardQ : Q.points.card < n := by
            have hpos : 0 < P.points.card := Finset.card_pos.mpr ⟨a, P.left_mem⟩
            have hc : (P.points.erase a).card + 1 = P.points.card := by
              rw [Finset.card_erase_of_mem P.left_mem]
              omega
            rw [hQpts]
            omega
          have hQ := ih Q.points.card hcardQ (P.next a) b Q g rfl
          -- Removing a and then b equals removing b and then a.
          have hT : (P.points.erase b).erase a = (P.points.erase a).erase b := by
            ext x
            simp only [Finset.mem_erase]
            tauto
          -- For x other than a and b, the successor in P equals the successor in Q.
          have hnext : ∀ x, x ∈ (P.points.erase b).erase a → P.next x = Q.next x := by
            intro x hx
            obtain ⟨hxa, hxbmem⟩ := Finset.mem_erase.mp hx
            obtain ⟨hxb, hxP⟩ := Finset.mem_erase.mp hxbmem
            have hax : a < x :=
              lt_of_le_of_ne (P.subset x hxP).1 (Ne.symm hxa)
            unfold Partition.next
            congr 1
            ext y
            simp only [Set.mem_setOf_eq, hQpts, Finset.mem_erase]
            constructor
            · rintro ⟨hy, hxy⟩
              have hya : y ≠ a := by
                rintro rfl
                linarith
              exact ⟨⟨hya, hy⟩, hxy⟩
            · rintro ⟨⟨_, hy⟩, hxy⟩
              exact ⟨hy, hxy⟩
          -- The tail sums agree, since the summands agree on the common index set.
          have htail :
              ∑ x ∈ (P.points.erase b).erase a, (g (P.next x) - g x) =
                ∑ x ∈ Q.points.erase b, (g (Q.next x) - g x) := by
            rw [hQpts, hT]
            apply Finset.sum_congr rfl
            intro x hx
            have hx' : x ∈ (P.points.erase b).erase a := by
              rw [hT]
              exact hx
            rw [hnext x hx']
          -- Split off the term for a from the sum over P.
          have hdecomp :
              ∑ x ∈ P.points.erase b, (g (P.next x) - g x) =
                (g (P.next a) - g a) +
                  ∑ x ∈ (P.points.erase b).erase a, (g (P.next x) - g x) :=
            (Finset.add_sum_erase _ _ haerase).symm
          -- Combine the pieces: the sum telescopes to g b - g a.
          rw [hdecomp, htail, hQ]
          ring
  exact main P.points.card a b P g rfl
end P_t6_0_2
alias t6_0_2 := P_t6_0_2.t6_0_2

/- 6.1.1a: Lower sums do not exceed upper sums -/
namespace P_t6_1_1a
theorem t6_1_1a (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (P : Partition a b) : lowerSum f P ≤ upperSum f P := by
  rcases hf with ⟨K, hK⟩
  unfold lowerSum upperSum
  apply Finset.sum_le_sum
  intro x hx
  -- The selected point belongs to the partition.
  have hxP : x ∈ P.points := (Finset.mem_erase.mp hx).2
  -- The next partition point lies to the right and within the interval.
  rcases t6_0_1 a b P x hx with ⟨_, hlt, hnextb, _⟩
  -- The interval from this point to its successor lies in `[a,b]`.
  have hinterval : ∀ y ∈ Set.Icc x (P.next x), y ∈ Set.Icc a b := by
    intro y hy
    have hxlo : a ≤ x := (P.subset x hxP).1
    exact ⟨le_trans hxlo hy.1, le_trans hy.2 hnextb⟩
  -- The function values on this interval are bounded below.
  have hbelow : BddBelow (f '' Set.Icc x (P.next x)) := by
    refine ⟨-K, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hybound := hK y (hinterval y hy)
    exact (abs_le.mp hybound).1
  -- The function values on this interval are bounded above.
  have habove : BddAbove (f '' Set.Icc x (P.next x)) := by
    refine ⟨K, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hybound := hK y (hinterval y hy)
    exact (abs_le.mp hybound).2
  -- The value at the left endpoint belongs to the image.
  have hfx : f x ∈ f '' Set.Icc x (P.next x) := by
    exact ⟨x, ⟨le_rfl, le_of_lt hlt⟩, rfl⟩
  -- The infimum is no larger than this value, and this value is no larger than the supremum.
  have hbounds :
      sInf (f '' Set.Icc x (P.next x)) ≤ sSup (f '' Set.Icc x (P.next x)) := by
    exact le_trans (csInf_le hbelow hfx) (le_csSup habove hfx)
  -- The width of the subinterval is nonnegative.
  have hwidth : 0 ≤ P.next x - x := by
    linarith
  exact mul_le_mul_of_nonneg_right hbounds hwidth
end P_t6_1_1a
alias t6_1_1a := P_t6_1_1a.t6_1_1a

/- 6.0.3: Adding one point changes one step -/
namespace P_t6_0_3
/-- If `m` is a point of `Q` after `x`, and no point of `Q` lies strictly between `x` and `m`, then `m` is the next point after `x`. -/
lemma t6_0_3_next_eq (a b : ℝ) (Q : Partition a b) (x m : ℝ) (hm : m ∈ Q.points) (hxm : x < m)
    (hmin : ∀ w ∈ Q.points, x < w → m ≤ w) : Q.next x = m := by
  unfold Partition.next
  apply le_antisymm
  · apply csInf_le
    · exact ⟨x, fun w hw => le_of_lt hw.2⟩
    · exact ⟨hm, hxm⟩
  · apply le_csInf
    · exact ⟨m, hm, hxm⟩
    · intro w hw
      exact hmin w hw.1 hw.2

theorem t6_0_3 (a b : ℝ) (P : Partition a b) (y : ℝ) (hy : a ≤ y ∧ y ≤ b) (hyP : y ∉ P.points) (F : ℝ → ℝ → ℝ) : ∃ x ∈ P.points.erase b, x < y ∧ y < P.next x ∧ ∑ z ∈ (P.insert y hy).points.erase b, F z ((P.insert y hy).next z) = ∑ z ∈ P.points.erase b, F z (P.next z) - F x (P.next x) + F x y + F y (P.next x) := by
  -- y is neither a nor b, and y ≤ b
  have hyb2 : y ≤ b := hy.2
  have hyb : y ≠ b := fun h => hyP (by rw [h]; exact P.right_mem)
  have hya : a ≠ y := fun h => hyP (by rw [← h]; exact P.left_mem)
  have hayl : a < y := lt_of_le_of_ne hy.1 hya
  -- the points of P strictly below y form a nonempty finite set
  have hSne : (P.points.filter (fun z => z < y)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨P.left_mem, hayl⟩⟩
  -- x is the largest point of P below y
  obtain ⟨x, hxS, hxmax⟩ : ∃ x ∈ P.points.filter (fun z => z < y),
      ∀ z ∈ P.points.filter (fun z => z < y), z ≤ x :=
    ⟨(P.points.filter (fun z => z < y)).max' hSne, Finset.max'_mem _ _,
      fun z hz => Finset.le_max' _ z hz⟩
  obtain ⟨hxP, hxy⟩ := Finset.mem_filter.mp hxS
  have hxmax' : ∀ z ∈ P.points, z < y → z ≤ x :=
    fun z hz hzy => hxmax z (Finset.mem_filter.mpr ⟨hz, hzy⟩)
  -- x is not b, so x lies in P.points.erase b
  have hxb : x ≠ b := by
    intro h
    rw [h] at hxy
    linarith
  have hxmem : x ∈ P.points.erase b := Finset.mem_erase.mpr ⟨hxb, hxP⟩
  -- basic facts about the next point of x in P
  obtain ⟨hnP, hxn, hnb, hnmin⟩ := t6_0_1 a b P x hxmem
  -- y lies strictly before the next point of x
  have hyn : y < P.next x := by
    rcases lt_trichotomy y (P.next x) with h | h | h
    · exact h
    · exfalso
      rw [← h] at hnP
      exact hyP hnP
    · exfalso
      have := hxmax' (P.next x) hnP h
      linarith
  -- the point set of the new partition, and its erasure of b
  have hpts : (P.insert y hy).points = insert y P.points := rfl
  have hE : (P.insert y hy).points.erase b = insert y (P.points.erase b) := by
    rw [hpts]
    exact Finset.erase_insert_of_ne hyb
  -- y is not among the points of P strictly before b
  have hyE : y ∉ P.points.erase b := fun h => hyP (Finset.mem_of_mem_erase h)
  have hy_mem : y ∈ (P.insert y hy).points := by
    rw [hpts]
    exact Finset.mem_insert_self y P.points
  -- the next point of y in the new partition is the old next point of x
  have hnext_y : (P.insert y hy).next y = P.next x := by
    apply t6_0_3_next_eq a b (P.insert y hy) y (P.next x)
    · rw [hpts]
      exact Finset.mem_insert_of_mem hnP
    · exact hyn
    · intro w hw hyw
      have hw1 : w ∈ insert y P.points := hw
      rcases Finset.mem_insert.mp hw1 with h | h
      · linarith
      · exact hnmin w h (by linarith)
  -- for other points z of P below b (other than x), the next point is unchanged
  have hnext_other : ∀ z ∈ P.points.erase b, z ≠ x →
      (P.insert y hy).next z = P.next z := by
    intro z hz hzx
    have hzP : z ∈ P.points := Finset.mem_of_mem_erase hz
    obtain ⟨hnzP, hzn, hnzb, hnzmin⟩ := t6_0_1 a b P z hz
    apply t6_0_3_next_eq a b (P.insert y hy) z (P.next z)
    · rw [hpts]
      exact Finset.mem_insert_of_mem hnzP
    · exact hzn
    · intro w hw hzw
      have hw1 : w ∈ insert y P.points := hw
      rcases Finset.mem_insert.mp hw1 with h | h
      · have hzy : z < y := by linarith
        have hzx' : z < x := lt_of_le_of_ne (hxmax' z hzP hzy) hzx
        have hle : P.next z ≤ x := hnzmin x hxP hzx'
        linarith
      · exact hnzmin w h hzw
  -- the next point of x in the new partition is y
  have hnext_x : (P.insert y hy).next x = y := by
    apply t6_0_3_next_eq a b (P.insert y hy) x y hy_mem hxy
    intro w hw hxw
    have hw1 : w ∈ insert y P.points := hw
    rcases Finset.mem_insert.mp hw1 with h | h
    · linarith
    · rcases le_or_gt y w with hc | hc
      · exact hc
      · exfalso
        have := hxmax' w h hc
        linarith
  -- split off the term for x in the sums over P.points.erase b
  have hsplit1 : ∑ z ∈ P.points.erase b, F z ((P.insert y hy).next z)
      = F x ((P.insert y hy).next x)
        + ∑ z ∈ (P.points.erase b).erase x, F z ((P.insert y hy).next z) :=
    (Finset.add_sum_erase (P.points.erase b) (fun z => F z ((P.insert y hy).next z)) hxmem).symm
  have hsplit2 : ∑ z ∈ P.points.erase b, F z (P.next z)
      = F x (P.next x) + ∑ z ∈ (P.points.erase b).erase x, F z (P.next z) :=
    (Finset.add_sum_erase (P.points.erase b) (fun z => F z (P.next z)) hxmem).symm
  -- the remaining terms agree, since the next points are unchanged there
  have hsame : ∑ z ∈ (P.points.erase b).erase x, F z ((P.insert y hy).next z)
      = ∑ z ∈ (P.points.erase b).erase x, F z (P.next z) :=
    Finset.sum_congr rfl (fun z hz => by
      rw [hnext_other z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)])
  -- expand the sum over the new partition, using that y is new
  refine ⟨x, hxmem, hxy, hyn, ?_⟩
  rw [hE, Finset.sum_insert hyE, hnext_y, hsplit1, hnext_x, hsplit2, hsame]
  ring
end P_t6_0_3
alias t6_0_3 := P_t6_0_3.t6_0_3

/- 6.2.0a: Splitting one step raises the lower sum -/
namespace P_t6_2_0a
theorem t6_2_0a (f : ℝ → ℝ) (M x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hM : ∀ t ∈ Set.Icc x z, |f t| ≤ M) : sInf (f '' Set.Icc x z) * (z - x) ≤ sInf (f '' Set.Icc x y) * (y - x) + sInf (f '' Set.Icc y z) * (z - y) ∧ sInf (f '' Set.Icc x y) * (y - x) + sInf (f '' Set.Icc y z) * (z - y) ≤ sInf (f '' Set.Icc x z) * (z - x) + 2 * M * (z - x) := by
  -- Each image is bounded below by -M, since |f t| ≤ M on [x, z].
  have hA_bdd : BddBelow (f '' Set.Icc x z) := by
    refine ⟨-M, fun r hr => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hr
    exact (abs_le.mp (hM t ht)).1
  have hB_bdd : BddBelow (f '' Set.Icc x y) := by
    refine ⟨-M, fun r hr => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hr
    have ht' : t ∈ Set.Icc x z := ⟨ht.1, le_trans ht.2 hyz⟩
    exact (abs_le.mp (hM t ht')).1
  have hC_bdd : BddBelow (f '' Set.Icc y z) := by
    refine ⟨-M, fun r hr => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hr
    have ht' : t ∈ Set.Icc x z := ⟨le_trans hxy ht.1, ht.2⟩
    exact (abs_le.mp (hM t ht')).1
  -- Each image is nonempty.
  have hA_ne : (f '' Set.Icc x z).Nonempty :=
    ⟨f x, x, ⟨le_refl x, le_trans hxy hyz⟩, rfl⟩
  have hB_ne : (f '' Set.Icc x y).Nonempty :=
    ⟨f x, x, ⟨le_refl x, hxy⟩, rfl⟩
  have hC_ne : (f '' Set.Icc y z).Nonempty :=
    ⟨f y, y, ⟨le_refl y, hyz⟩, rfl⟩
  -- The infimum on [x, z] is at least -M.
  have hA_lo : -M ≤ sInf (f '' Set.Icc x z) := by
    apply le_csInf hA_ne
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact (abs_le.mp (hM t ht)).1
  -- The infimum on [x, y] is at most M, using the point x.
  have hB_hi : sInf (f '' Set.Icc x y) ≤ M := by
    have hx : x ∈ Set.Icc x y := ⟨le_refl x, hxy⟩
    have hx' : x ∈ Set.Icc x z := ⟨le_refl x, le_trans hxy hyz⟩
    exact le_trans (csInf_le hB_bdd ⟨x, hx, rfl⟩) (abs_le.mp (hM x hx')).2
  -- The infimum on [y, z] is at most M, using the point y.
  have hC_hi : sInf (f '' Set.Icc y z) ≤ M := by
    have hy : y ∈ Set.Icc y z := ⟨le_refl y, hyz⟩
    have hy' : y ∈ Set.Icc x z := ⟨hxy, hyz⟩
    exact le_trans (csInf_le hC_bdd ⟨y, hy, rfl⟩) (abs_le.mp (hM y hy')).2
  -- The infimum on [x, z] is at most the infimum on [x, y].
  have hAB : sInf (f '' Set.Icc x z) ≤ sInf (f '' Set.Icc x y) := by
    apply le_csInf hB_ne
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact csInf_le hA_bdd ⟨t, ⟨ht.1, le_trans ht.2 hyz⟩, rfl⟩
  -- The infimum on [x, z] is at most the infimum on [y, z].
  have hAC : sInf (f '' Set.Icc x z) ≤ sInf (f '' Set.Icc y z) := by
    apply le_csInf hC_ne
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact csInf_le hA_bdd ⟨t, ⟨le_trans hxy ht.1, ht.2⟩, rfl⟩
  -- The subinterval lengths are nonnegative and add up to z - x.
  have hy0 : 0 ≤ y - x := by linarith
  have hz0 : 0 ≤ z - y := by linarith
  have hzx0 : 0 ≤ z - x := by linarith
  constructor
  · -- Lower bound: A(z - x) = A(y - x) + A(z - y) ≤ B(y - x) + C(z - y).
    nlinarith [mul_le_mul_of_nonneg_right hAB hy0, mul_le_mul_of_nonneg_right hAC hz0]
  · -- Upper bound: B(y - x) + C(z - y) ≤ M(z - x) and A(z - x) ≥ -M(z - x).
    nlinarith [mul_le_mul_of_nonneg_right hB_hi hy0, mul_le_mul_of_nonneg_right hC_hi hz0,
      mul_le_mul_of_nonneg_right hA_lo hzx0]
end P_t6_2_0a
alias t6_2_0a := P_t6_2_0a.t6_2_0a

/- 6.2.0b: Splitting one step lowers the upper sum -/
namespace P_t6_2_0b
theorem t6_2_0b (f : ℝ → ℝ) (M x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hM : ∀ t ∈ Set.Icc x z, |f t| ≤ M) : sSup (f '' Set.Icc x y) * (y - x) + sSup (f '' Set.Icc y z) * (z - y) ≤ sSup (f '' Set.Icc x z) * (z - x) ∧ sSup (f '' Set.Icc x z) * (z - x) - 2 * M * (z - x) ≤ sSup (f '' Set.Icc x y) * (y - x) + sSup (f '' Set.Icc y z) * (z - y) := by
  -- The right endpoint of the full interval is at least the split point.
  have hxz : x ≤ z := le_trans hxy hyz
  -- Each value of f on [x, z] is at most M.
  have hfM : ∀ t ∈ Set.Icc x z, f t ≤ M := fun t ht =>
    le_trans (le_abs_self (f t)) (hM t ht)
  -- Each value of f on [x, z] is at least -M.
  have hfm : ∀ t ∈ Set.Icc x z, -M ≤ f t := fun t ht =>
    le_trans (neg_le_neg (hM t ht)) (neg_abs_le (f t))
  -- The three images are bounded above.
  have hAub : BddAbove (f '' Set.Icc x z) := ⟨M, fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ht⟩
  have hBub : BddAbove (f '' Set.Icc x y) := ⟨M, fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ⟨ht.1, le_trans ht.2 hyz⟩⟩
  have hCub : BddAbove (f '' Set.Icc y z) := ⟨M, fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ⟨le_trans hxy ht.1, ht.2⟩⟩
  -- The three images are nonempty.
  have hAne : (f '' Set.Icc x z).Nonempty := ⟨f x, x, ⟨le_rfl, hxz⟩, rfl⟩
  have hBne : (f '' Set.Icc x y).Nonempty := ⟨f x, x, ⟨le_rfl, hxy⟩, rfl⟩
  have hCne : (f '' Set.Icc y z).Nonempty := ⟨f y, y, ⟨le_rfl, hyz⟩, rfl⟩
  -- Each supremum is at most M.
  have hAle : sSup (f '' Set.Icc x z) ≤ M := csSup_le hAne (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ht)
  have hBle : sSup (f '' Set.Icc x y) ≤ M := csSup_le hBne (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ⟨ht.1, le_trans ht.2 hyz⟩)
  have hCle : sSup (f '' Set.Icc y z) ≤ M := csSup_le hCne (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact hfM t ⟨le_trans hxy ht.1, ht.2⟩)
  -- Each supremum is at least -M, since it dominates the value at one point.
  have hAge : -M ≤ sSup (f '' Set.Icc x z) :=
    le_trans (hfm x ⟨le_rfl, hxz⟩) (le_csSup hAub ⟨x, ⟨le_rfl, hxz⟩, rfl⟩)
  have hBge : -M ≤ sSup (f '' Set.Icc x y) :=
    le_trans (hfm x ⟨le_rfl, hxz⟩) (le_csSup hBub ⟨x, ⟨le_rfl, hxy⟩, rfl⟩)
  have hCge : -M ≤ sSup (f '' Set.Icc y z) :=
    le_trans (hfm y ⟨hxy, hyz⟩) (le_csSup hCub ⟨y, ⟨le_rfl, hyz⟩, rfl⟩)
  -- The left and right suprema are each at most the full supremum.
  have hBA : sSup (f '' Set.Icc x y) ≤ sSup (f '' Set.Icc x z) := csSup_le hBne (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact le_csSup hAub ⟨t, ⟨ht.1, le_trans ht.2 hyz⟩, rfl⟩)
  have hCA : sSup (f '' Set.Icc y z) ≤ sSup (f '' Set.Icc x z) := csSup_le hCne (fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hq
    exact le_csSup hAub ⟨t, ⟨le_trans hxy ht.1, ht.2⟩, rfl⟩)
  -- Both interval widths are nonnegative.
  have hu : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hv : 0 ≤ z - y := sub_nonneg.mpr hyz
  have hw : 0 ≤ z - x := sub_nonneg.mpr hxz
  constructor
  · -- The split upper sum is at most the full upper sum.
    have h1 : sSup (f '' Set.Icc x y) * (y - x) ≤ sSup (f '' Set.Icc x z) * (y - x) :=
      mul_le_mul_of_nonneg_right hBA hu
    have h2 : sSup (f '' Set.Icc y z) * (z - y) ≤ sSup (f '' Set.Icc x z) * (z - y) :=
      mul_le_mul_of_nonneg_right hCA hv
    -- The two widths add up to the full width.
    have h3 : sSup (f '' Set.Icc x z) * (y - x) + sSup (f '' Set.Icc x z) * (z - y)
        = sSup (f '' Set.Icc x z) * (z - x) := by ring
    nlinarith [h1, h2, h3]
  · -- The full upper sum minus the error is at most the split sum.
    have h1 : -M * (y - x) ≤ sSup (f '' Set.Icc x y) * (y - x) :=
      mul_le_mul_of_nonneg_right hBge hu
    have h2 : -M * (z - y) ≤ sSup (f '' Set.Icc y z) * (z - y) :=
      mul_le_mul_of_nonneg_right hCge hv
    -- The full supremum is at most M, so its contribution is at most M times the width.
    have h3 : sSup (f '' Set.Icc x z) * (z - x) ≤ M * (z - x) :=
      mul_le_mul_of_nonneg_right hAle hw
    -- The two lower bounds together give -M times the full width.
    have h4 : -M * (y - x) + -M * (z - y) = -M * (z - x) := by ring
    nlinarith [h1, h2, h3, h4]
end P_t6_2_0b
alias t6_2_0b := P_t6_2_0b.t6_2_0b

/- 6.2.0: Adding one point changes Darboux sums little -/
namespace P_t6_2_0
theorem t6_2_0 (a b M δ : ℝ) (f : ℝ → ℝ) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (P : Partition a b) (hδ : P.MeshLe δ) (y : ℝ) (hy : a ≤ y ∧ y ≤ b) (hyP : y ∉ P.points) : lowerSum f P ≤ lowerSum f (P.insert y hy) ∧ lowerSum f (P.insert y hy) ≤ lowerSum f P + 2 * M * δ ∧ upperSum f (P.insert y hy) ≤ upperSum f P ∧ upperSum f P - 2 * M * δ ≤ upperSum f (P.insert y hy) := by
  -- The interval of the partition containing y is unique: if two left endpoints both bracket y, they coincide.
  have uniq : ∀ x1 ∈ P.points.erase b, ∀ x2 ∈ P.points.erase b, x1 < y → y < P.next x1 → x2 < y → y < P.next x2 → x1 = x2 := by
    intro x1 u1 x2 u2 h1 h2 h3 h4
    rcases lt_trichotomy x1 x2 with h | h | h
    · -- If x1 < x2, then the next point after x1 is at most x2, which contradicts y < next x1 and x2 < y.
      have hx2P : x2 ∈ P.points := Finset.mem_of_mem_erase u2
      have hn := (t6_0_1 a b P x1 u1).2.2.2 x2 hx2P h
      linarith
    · exact h
    · -- Symmetric case x2 < x1.
      have hx1P : x1 ∈ P.points := Finset.mem_of_mem_erase u1
      have hn := (t6_0_1 a b P x2 u2).2.2.2 x1 hx1P h
      linarith
  -- Find the interval [x, next x] of P that is split by y, using the lower-sum functional.
  obtain ⟨x, hx, hxy, hyx, hsum⟩ :=
    t6_0_3 a b P y hy hyP
      (fun u v => sInf (f '' Set.Icc u v) * (v - u))
  -- Find the split interval for the upper-sum functional; by uniqueness it is the same interval.
  obtain ⟨x2, hx2, hxy2, hyx2, hsum2⟩ :=
    t6_0_3 a b P y hy hyP
      (fun u v => sSup (f '' Set.Icc u v) * (v - u))
  have hx_eq : x2 = x := uniq x2 hx2 x hx hxy2 hyx2 hxy hyx
  rw [hx_eq] at hsum2
  -- The new lower sum equals the old one with the interval [x, next x] replaced by two pieces.
  have hsumL :
      lowerSum f (P.insert y hy) =
        lowerSum f P -
          sInf (f '' Set.Icc x (P.next x)) * (P.next x - x) +
          sInf (f '' Set.Icc x y) * (y - x) +
          sInf (f '' Set.Icc y (P.next x)) * (P.next x - y) := by
    simpa [lowerSum] using hsum
  -- The new upper sum equals the old one with the interval [x, next x] replaced by two pieces.
  have hsumU :
      upperSum f (P.insert y hy) =
        upperSum f P -
          sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) +
          sSup (f '' Set.Icc x y) * (y - x) +
          sSup (f '' Set.Icc y (P.next x)) * (P.next x - y) := by
    simpa [upperSum] using hsum2
  -- Extract the basic facts about x and its successor.
  have hxP : x ∈ P.points := (Finset.mem_erase.mp hx).2
  obtain ⟨hnextP, hxnext, hnextb, _⟩ := t6_0_1 a b P x hx
  -- The function is bounded by M on the split interval [x, next x].
  have hbound : ∀ t ∈ Set.Icc x (P.next x), |f t| ≤ M := by
    intro t ht
    exact hM t ⟨le_trans (P.subset x hxP).1 ht.1, le_trans ht.2 hnextb⟩
  -- M is nonnegative, since |f a| ≤ M and a ∈ [a, b].
  have hMnonneg : 0 ≤ M := by
    have hMa := hM a ⟨le_rfl, le_trans hy.1 hy.2⟩
    exact le_trans (abs_nonneg (f a)) hMa
  -- Splitting [x, next x] at y gives the two-sided lower estimate.
  obtain ⟨hl1, hl2⟩ := t6_2_0a f M x y (P.next x) (le_of_lt hxy) (le_of_lt hyx) hbound
  -- Splitting [x, next x] at y gives the two-sided upper estimate.
  obtain ⟨hu1, hu2⟩ := t6_2_0b f M x y (P.next x) (le_of_lt hxy) (le_of_lt hyx) hbound
  -- The length of [x, next x] is at most the mesh δ.
  have hmesh : P.next x - x ≤ δ := hδ x hx
  -- So the error term on this interval is at most 2Mδ.
  have h2M : 0 ≤ 2 * M := by linarith
  have herr : 2 * M * (P.next x - x) ≤ 2 * M * δ :=
    mul_le_mul_of_nonneg_left hmesh h2M
  -- Refining the partition does not decrease the lower sum.
  have hlower : lowerSum f P ≤ lowerSum f (P.insert y hy) := by
    linarith [hsumL, hl1]
  -- Refining the partition increases the lower sum by at most 2Mδ.
  have hlowerErr : lowerSum f (P.insert y hy) ≤ lowerSum f P + 2 * M * δ := by
    linarith [hsumL, hl2, herr]
  -- Refining the partition does not increase the upper sum.
  have hupper : upperSum f (P.insert y hy) ≤ upperSum f P := by
    linarith [hsumU, hu1]
  -- Refining the partition decreases the upper sum by at most 2Mδ.
  have hupperErr : upperSum f P - 2 * M * δ ≤ upperSum f (P.insert y hy) := by
    linarith [hsumU, hu2, herr]
  exact ⟨hlower, hlowerErr, hupper, hupperErr⟩
end P_t6_2_0
alias t6_2_0 := P_t6_2_0.t6_2_0

/- 6.2.1a: Adding a point does not increase the mesh -/
namespace P_t6_2_1a
theorem t6_2_1a (a b δ : ℝ) (P : Partition a b) (hδ : P.MeshLe δ) (y : ℝ) (hy : a ≤ y ∧ y ≤ b) : (P.insert y hy).MeshLe δ := by
  let R := P.insert y hy
  change ∀ x ∈ R.points.erase b, R.next x - x ≤ δ
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hxne, hxR⟩
  by_cases hxP : x ∈ P.points
  · -- The original successor of x is still a point of the enlarged partition.
    have hxPdel : x ∈ P.points.erase b :=
      Finset.mem_erase.mpr ⟨hxne, hxP⟩
    rcases t6_0_1 a b P x hxPdel with ⟨hnextmem, hnextlt, _, _⟩
    -- The new successor of x is at most the old successor, since the old one is a candidate.
    have hmem : P.next x ∈ {z : ℝ | z ∈ R.points ∧ x < z} :=
      ⟨Finset.mem_insert_of_mem hnextmem, hnextlt⟩
    have hcomp : R.next x ≤ P.next x :=
      csInf_le ⟨x, fun z hz => le_of_lt hz.2⟩ hmem
    -- The old mesh bound at x controls this step.
    have hmesh : P.next x - x ≤ δ := hδ x hxPdel
    linarith
  · -- Otherwise x = y is the newly inserted point.
    have hxy : x = y := by
      rcases Finset.mem_insert.mp hxR with h | h
      · exact h
      · exact (hxP h).elim
    subst x
    have hnotP : y ∉ P.points := hxP
    -- The left endpoint is strictly below y, since y is not an original point.
    have halty : a < y := by
      apply lt_of_le_of_ne hy.1
      intro h
      apply hnotP
      rw [← h]
      exact P.left_mem
    -- Let S be the original points strictly below y; it contains a.
    let S : Finset ℝ := P.points.filter (fun z => z < y)
    have haS : a ∈ S := by
      change a ∈ P.points.filter (fun z => z < y)
      exact Finset.mem_filter.mpr ⟨P.left_mem, halty⟩
    have hSnon : S.Nonempty := ⟨a, haS⟩
    -- Let w be the largest original point strictly below y.
    rcases Finset.exists_max_image S (fun z : ℝ => z) hSnon with
      ⟨w, hwS, hmax⟩
    have hwP : w ∈ P.points := (Finset.mem_filter.mp hwS).1
    have hwy : w < y := (Finset.mem_filter.mp hwS).2
    -- w is not the right endpoint b, because w < y ≤ b.
    have hwne : w ≠ b := by
      intro heq
      rw [heq] at hwy
      linarith [hy.2]
    have hwPdel : w ∈ P.points.erase b :=
      Finset.mem_erase.mpr ⟨hwne, hwP⟩
    rcases t6_0_1 a b P w hwPdel with ⟨hnextmem, hwlt, _, _⟩
    -- The original successor of w lies strictly above y.
    have hylt : y < P.next w := by
      by_contra h
      push_neg at h
      rcases lt_or_eq_of_le h with hlt | heq
      · -- Then P.next w would be in S, so it would be at most w, contradicting w < P.next w.
        have hmem' : P.next w ∈ S := Finset.mem_filter.mpr ⟨hnextmem, hlt⟩
        have hmw : P.next w ≤ w := hmax _ hmem'
        linarith
      · -- P.next w = y would make y an original point, which is false.
        rw [heq] at hnextmem
        exact hnotP hnextmem
    -- The new successor of y is at most the old successor of w.
    have hmem2 : P.next w ∈ {z : ℝ | z ∈ R.points ∧ y < z} :=
      ⟨Finset.mem_insert_of_mem hnextmem, hylt⟩
    have hcomp : R.next y ≤ P.next w :=
      csInf_le ⟨y, fun z hz => le_of_lt hz.2⟩ hmem2
    -- Moving the base point from w up to y only decreases the gap, so the bound at w gives it.
    have hmesh : P.next w - w ≤ δ := hδ w hwPdel
    linarith
end P_t6_2_1a
alias t6_2_1a := P_t6_2_1a.t6_2_1a

/- 6.2.1: Refinements and Darboux sums -/
namespace P_t6_2_1
theorem t6_2_1 (a b M δ : ℝ) (f : ℝ → ℝ) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (P R : Partition a b) (hδ : P.MeshLe δ) (h : P.points ⊆ R.points) : lowerSum f P ≤ lowerSum f R ∧ lowerSum f R ≤ lowerSum f P + 2 * M * (R.points \ P.points).card * δ ∧ upperSum f R ≤ upperSum f P ∧ upperSum f P - 2 * M * (R.points \ P.points).card * δ ≤ upperSum f R := by
  -- Main claim, proved by induction on n = number of points of R missing from Q.
  have key : ∀ n : ℕ, ∀ Q : Partition a b, Q.MeshLe δ → Q.points ⊆ R.points →
      (R.points \ Q.points).card = n →
      (lowerSum f Q ≤ lowerSum f R ∧
        lowerSum f R ≤ lowerSum f Q + 2 * M * ((R.points \ Q.points).card : ℝ) * δ ∧
        upperSum f R ≤ upperSum f Q ∧
        upperSum f Q - 2 * M * ((R.points \ Q.points).card : ℝ) * δ ≤ upperSum f R) := by
    intro n
    induction n with
    | zero =>
      intro Q hQ hsub hcard
      -- If nothing of R is missing from Q, then Q and R have the same points.
      have heq : Q.points = R.points := by
        apply Finset.Subset.antisymm hsub
        intro x hx
        by_contra hxQ
        have hmem : x ∈ R.points \ Q.points := Finset.mem_sdiff.mpr ⟨hx, hxQ⟩
        rw [Finset.card_eq_zero] at hcard
        rw [hcard] at hmem
        simp at hmem
      -- Equal points give equal lower and upper Darboux sums.
      have hL : lowerSum f Q = lowerSum f R := by
        simp only [lowerSum, Partition.next, heq]
      have hU : upperSum f Q = upperSum f R := by
        simp only [upperSum, Partition.next, heq]
      rw [hcard]
      simp [hL, hU]
    | succ n ih =>
      intro Q hQ hsub hcard
      -- Since the count is positive, pick a point y of R that is not in Q.
      have hne : (R.points \ Q.points).Nonempty := by
        apply Finset.card_pos.mp
        rw [hcard]
        exact Nat.succ_pos n
      obtain ⟨y, hy⟩ := hne
      have hyR : y ∈ R.points := (Finset.mem_sdiff.mp hy).1
      have hyQ : y ∉ Q.points := (Finset.mem_sdiff.mp hy).2
      have hyab : a ≤ y ∧ y ≤ b := R.subset y hyR
      have hpts : (Q.insert y hyab).points = insert y Q.points := rfl
      -- The refined partition still has small mesh and lies inside R.
      have hMesh : (Q.insert y hyab).MeshLe δ := t6_2_1a a b δ Q hQ y hyab
      have hsub' : (Q.insert y hyab).points ⊆ R.points := by
        intro z hz
        rw [hpts] at hz
        rcases Finset.mem_insert.mp hz with h1 | h1
        · rw [h1]
          exact hyR
        · exact hsub h1
      -- The missing set shrinks by exactly the point y.
      have hset : R.points \ (Q.insert y hyab).points = (R.points \ Q.points).erase y := by
        rw [hpts]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzR, hz⟩
          refine ⟨?_, hzR, fun hzQ => hz (Or.inr hzQ)⟩
          intro hzy
          exact hz (Or.inl hzy)
        · rintro ⟨hzy, hzR, hzQ⟩
          refine ⟨hzR, ?_⟩
          rintro (h1 | h1)
          · exact hzy h1
          · exact hzQ h1
      have hcard' : (R.points \ (Q.insert y hyab).points).card = n := by
        simp [hset, Finset.card_erase_of_mem hy, hcard]
      -- Apply the induction hypothesis to the refined partition.
      obtain ⟨h1, h2, h3, h4⟩ := ih (Q.insert y hyab) hMesh hsub' hcard'
      rw [hcard'] at h2 h4
      -- One-point refinement estimates from the earlier theorem.
      obtain ⟨a1, a2, a3, a4⟩ := t6_2_0 a b M δ f hM Q hQ y hyab hyQ
      rw [hcard]
      have hid : 2 * M * ((n : ℝ) + 1) * δ = 2 * M * δ + 2 * M * (n : ℝ) * δ := by ring
      push_cast
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact key _ P hδ h rfl
end P_t6_2_1
alias t6_2_1 := P_t6_2_1.t6_2_1

/- 6.1.1b: Refining raises lower sums and lowers upper sums -/
namespace P_t6_1_1b
theorem t6_1_1b (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (P R : Partition a b) (h : P.points ⊆ R.points) : lowerSum f P ≤ lowerSum f R ∧ lowerSum f R ≤ upperSum f R ∧ upperSum f R ≤ upperSum f P := by
  -- The lower sum on R is at most its upper sum, using boundedness before it is unpacked.
  have hsum : lowerSum f R ≤ upperSum f R := t6_1_1a a b f hf R
  obtain ⟨M, hM⟩ := hf
  -- Every step of the partition is at most the length b - a.
  have hmesh : P.MeshLe (b - a) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
    have hbounds := P.subset x hmem
    -- The erased endpoint is strictly before the right endpoint.
    have hxlt : x < b := lt_of_le_of_ne hbounds.2 hne
    -- The right endpoint lies in the successor set, so the set is nonempty.
    have hnonempty : ({y : ℝ | y ∈ P.points ∧ x < y}).Nonempty :=
      ⟨b, ⟨P.right_mem, hxlt⟩⟩
    -- The successor set is bounded below by x.
    have hbdd : BddBelow ({y : ℝ | y ∈ P.points ∧ x < y}) := by
      refine ⟨x, ?_⟩
      intro y hy
      exact le_of_lt hy.2
    -- The infimum of the successor set is at least x.
    have hnextlower : x ≤ P.next x := by
      unfold Partition.next
      apply le_csInf hnonempty
      intro y hy
      exact le_of_lt hy.2
    -- The infimum of the successor set is at most b.
    have hnextupper : P.next x ≤ b := by
      unfold Partition.next
      exact csInf_le hbdd ⟨P.right_mem, hxlt⟩
    -- The step P.next x - x lies between 0 and b - a.
    linarith
  -- Refinement raises the lower sum and lowers the upper sum.
  have hrefine := t6_2_1 a b M (b - a) f hM P R hmesh h
  exact ⟨hrefine.1, hsum, hrefine.2.2.1⟩
end P_t6_1_1b
alias t6_1_1b := P_t6_1_1b.t6_1_1b

/- 6.1.3: Any lower sum is at most any upper sum -/
namespace P_t6_1_3
theorem t6_1_3 (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (P Q : Partition a b) : lowerSum f P ≤ upperSum f Q := by
  -- Put both partitions inside their common refinement.
  let R : Partition a b :=
    { points := P.points ∪ Q.points
      left_mem := Finset.mem_union.mpr (Or.inl P.left_mem)
      right_mem := Finset.mem_union.mpr (Or.inl P.right_mem)
      subset := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact P.subset x hx
        · exact Q.subset x hx }
  -- The first partition is contained in the refinement.
  have hP : P.points ⊆ R.points := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  -- The second partition is contained in the refinement.
  have hQ : Q.points ⊆ R.points := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inr hx)
  -- The lower sum of P is at most the lower sum of the refinement.
  have hp := t6_1_1b a b f hf P R hP
  -- The upper sum of the refinement is at most the upper sum of Q.
  have hq := t6_1_1b a b f hf Q R hQ
  exact le_trans hp.1 (le_trans hp.2.1 hq.2.2)
end P_t6_1_3
alias t6_1_3 := P_t6_1_3.t6_1_3

/- 6.1.7: Riemann's criterion -/
namespace P_t6_1_7
theorem t6_1_7 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : BddOn a b f) : Integrable a b f ↔ ∀ ε > 0, ∃ P : Partition a b, upperSum f P - lowerSum f P < ε := by
  -- The two-point partition {a, b} exists, so the index type of the sups and infs is nonempty.
  have hne : Nonempty (Partition a b) := ⟨⟨{a, b}, by simp, by simp, by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨le_refl _, hab⟩
    · exact ⟨hab, le_refl _⟩⟩⟩
  -- A fixed default partition, used to get bounds.
  let Pd : Partition a b := Classical.arbitrary (Partition a b)
  constructor
  · intro hI ε hε
    -- The two integrals are equal.
    have hEq : lowerInt a b f = upperInt a b f := hI.2
    -- Some partition P has lower sum within ε/2 of the lower integral.
    have h1 : lowerInt a b f - ε / 2 < lowerInt a b f := by linarith
    have h1' : lowerInt a b f - ε / 2 < ⨆ P : Partition a b, lowerSum f P := h1
    obtain ⟨P, hP⟩ := exists_lt_of_lt_ciSup h1'
    -- Some partition Q has upper sum within ε/2 of the upper integral.
    have h2 : upperInt a b f < upperInt a b f + ε / 2 := by linarith
    have h2' : (⨅ Q : Partition a b, upperSum f Q) < upperInt a b f + ε / 2 := h2
    obtain ⟨Q, hQ⟩ := exists_lt_of_ciInf_lt h2'
    -- The union of the two partitions is a common refinement.
    let R : Partition a b :=
      ⟨P.points ∪ Q.points,
        Finset.mem_union.mpr (Or.inl P.left_mem),
        Finset.mem_union.mpr (Or.inl P.right_mem),
        by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact P.subset x hx
          · exact Q.subset x hx⟩
    -- Refining P does not lower its lower sum, and refining Q does not raise its upper sum.
    have hparts := t6_1_1b a b f hI.1 P R (by
      intro x hx
      exact Finset.mem_union.mpr (Or.inl hx))
    have hpartsQ := t6_1_1b a b f hI.1 Q R (by
      intro x hx
      exact Finset.mem_union.mpr (Or.inr hx))
    obtain ⟨g1, -, -⟩ := hparts
    obtain ⟨-, -, g3⟩ := hpartsQ
    -- The gap of R is below the gap of the two chosen sums, which is below ε.
    refine ⟨R, ?_⟩
    linarith
  · intro hcrit
    -- Every lower sum is bounded above by the upper sum of Pd.
    have hbddL : BddAbove (Set.range (fun P : Partition a b => lowerSum f P)) := by
      refine ⟨upperSum f Pd, ?_⟩
      rintro _ ⟨P, rfl⟩
      exact t6_1_3 a b f hf P Pd
    -- Every upper sum is bounded below by the lower sum of Pd.
    have hbddU : BddBelow (Set.range (fun Q : Partition a b => upperSum f Q)) := by
      refine ⟨lowerSum f Pd, ?_⟩
      rintro _ ⟨Q, rfl⟩
      exact t6_1_3 a b f hf Pd Q
    -- Each lower sum is below the lower integral, and the upper integral is below each upper sum.
    have hlowP : ∀ P : Partition a b, lowerSum f P ≤ lowerInt a b f :=
      fun P => le_ciSup hbddL P
    have hupQ : ∀ Q : Partition a b, upperInt a b f ≤ upperSum f Q :=
      fun Q => ciInf_le hbddU Q
    -- The lower integral is at most the upper integral, since every lower sum is below every upper sum.
    have hLU : lowerInt a b f ≤ upperInt a b f := by
      unfold lowerInt upperInt
      exact ciSup_le fun P => le_ciInf fun Q => t6_1_3 a b f hf P Q
    -- The small-gap condition rules out a strict gap the other way.
    have hUL : upperInt a b f ≤ lowerInt a b f := by
      by_contra hnot
      have hlt : lowerInt a b f < upperInt a b f := not_le.mp hnot
      have hpos : (upperInt a b f - lowerInt a b f) / 2 > 0 := by linarith
      obtain ⟨P, hP⟩ := hcrit _ hpos
      have h1 := hlowP P
      have h2 := hupQ P
      linarith
    exact ⟨hf, le_antisymm hLU hUL⟩
end P_t6_1_7
alias t6_1_7 := P_t6_1_7.t6_1_7

/- 6.0.4: Partitions with small mesh exist -/
namespace P_t6_0_4
theorem t6_0_4 (a b : ℝ) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) : ∃ P : Partition a b, P.MeshLe δ := by
  -- Choose a natural number n with n > (b - a) / δ.
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hab) hδ.le) hn
  have hne : (n:ℝ) ≠ 0 := ne_of_gt hn0
  -- From n > (b - a) / δ we get b - a < n * δ.
  have hmul : b - a < (n:ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  -- Step length s = (b - a) / n, so n * s = b - a.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (b - a) / n := ⟨_, rfl⟩
  have hprod : (n:ℝ) * s = b - a := by
    rw [hs, mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]
  -- The step is nonnegative.
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (sub_nonneg.mpr hab) hn0.le
  -- The step is at most δ.
  have hsδ : s ≤ δ := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_left h hn0
    linarith
  -- Grid points f k = a + k * s.
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ k : ℕ, f k = a + (k:ℝ) * s := ⟨fun k => a + (k:ℝ) * s, fun k => rfl⟩
  -- Every grid point with index at most n lies in [a, b].
  have hfa : ∀ k : ℕ, a ≤ f k := by
    intro k
    rw [hf]
    have h1' : (0:ℝ) ≤ (k:ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs0
    linarith
  have hfb : ∀ k : ℕ, k ≤ n → f k ≤ b := by
    intro k hk
    rw [hf]
    have hk' : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
    have h2' : (k:ℝ) * s ≤ (n:ℝ) * s := mul_le_mul_of_nonneg_right hk' hs0
    linarith
  -- The last grid point is b.
  have hb : f n = b := by
    rw [hf]
    linarith [hprod]
  -- Consecutive grid points differ by s.
  have hfstep : ∀ k : ℕ, f (k + 1) = f k + s := by
    intro k
    rw [hf, hf]
    push_cast
    ring
  -- Membership of grid points in the image finset.
  have hmem : ∀ j : ℕ, j ≤ n → f j ∈ Finset.image f (Finset.range (n + 1)) :=
    fun j hj => Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  have h1 : a ∈ Finset.image f (Finset.range (n + 1)) := by
    have h0 : f 0 = a := by
      rw [hf]
      simp
    rw [← h0]
    exact hmem 0 (Nat.zero_le n)
  have h2 : b ∈ Finset.image f (Finset.range (n + 1)) := by
    rw [← hb]
    exact hmem n le_rfl
  have h3 : ∀ x ∈ Finset.image f (Finset.range (n + 1)), a ≤ x ∧ x ≤ b := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    exact ⟨hfa k, hfb k hkn⟩
  -- Build the partition from the grid points.
  obtain ⟨P, hPf⟩ : ∃ P : Partition a b, P.points = Finset.image f (Finset.range (n + 1)) :=
    ⟨⟨Finset.image f (Finset.range (n + 1)), h1, h2, h3⟩, rfl⟩
  refine ⟨P, ?_⟩
  unfold Partition.MeshLe
  intro x hx
  -- Split x into x ≠ b and x in P.points.
  have hx2 := Finset.mem_erase.mp hx
  have hxne : x ≠ b := hx2.1
  have hxP0 : x ∈ P.points := hx2.2
  have hxlt : x < b := lt_of_le_of_ne (P.subset x hxP0).2 hxne
  have hxP : x ∈ Finset.image f (Finset.range (n + 1)) := by
    rw [← hPf]
    exact hxP0
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hxP
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  -- Since x ≠ b, the index k is strictly less than n.
  have hkn : k < n := by
    rcases Nat.lt_or_ge k n with h | h
    · exact h
    · exfalso
      apply hxne
      rw [← hkx, show k = n by omega]
      exact hb
  have hxf : x = f k := hkx.symm
  -- The step s is positive, since x < b.
  have e1 : x = a + (k:ℝ) * s := by
    rw [← hkx, hf]
  have hspos : 0 < s := by
    rcases hs0.eq_or_lt with h | h
    · exfalso
      have e2 : (n:ℝ) * s = 0 := by rw [← h, mul_zero]
      have e3 : (k:ℝ) * s = 0 := by rw [← h, mul_zero]
      linarith
    · exact h
  -- The next grid point f (k + 1) lies in the partition and is above x.
  have hy : f (k + 1) ∈ P.points := by
    rw [hPf]
    exact hmem (k + 1) (by omega)
  have hxy : x < f (k + 1) := by
    rw [hfstep k]
    linarith
  -- The successor of x is at most f (k + 1), so the gap is at most s.
  have hnext := t6_0_1 a b P x hx
  have hnle : P.next x ≤ f (k + 1) := hnext.2.2.2 (f (k + 1)) hy hxy
  have hsucc : f (k + 1) - x = s := by
    rw [hfstep k, hxf]
    ring
  linarith [hnle, hsδ, hsucc]
end P_t6_0_4
alias t6_0_4 := P_t6_0_4.t6_0_4

/- 6.1.8: Monotone functions are integrable -/
namespace P_t6_1_8
theorem t6_1_8 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hm : MonotoneOn f (Set.Icc a b) ∨ AntitoneOn f (Set.Icc a b)) : Integrable a b f := by
  -- Step 1: f is bounded on [a, b] by |f a| + |f b|, since its values lie between the endpoint values.
  have hBdd : BddOn a b f := by
    rcases hm with hmono | hanti
    · refine ⟨|f a| + |f b|, ?_⟩
      intro x hx
      have hax : f a ≤ f x := hmono ⟨le_rfl, hab⟩ hx hx.1
      have hxb : f x ≤ f b := hmono hx ⟨hab, le_rfl⟩ hx.2
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (f a), abs_nonneg (f b)]
      · linarith [le_abs_self (f b), abs_nonneg (f a)]
    · refine ⟨|f a| + |f b|, ?_⟩
      intro x hx
      have hxa : f x ≤ f a := hanti ⟨le_rfl, hab⟩ hx hx.1
      have hbx : f b ≤ f x := hanti hx ⟨hab, le_rfl⟩ hx.2
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (f b), abs_nonneg (f a)]
      · linarith [le_abs_self (f a), abs_nonneg (f b)]
  -- Step 2: By the integrability criterion, it suffices to find, for each ε > 0, a partition with upper minus lower sum below ε.
  apply (t6_1_7 a b hab f hBdd).2
  intro ε hε
  -- Step 3: Choose the mesh δ = ε / (|f b - f a| + 1), so that δ * (|f b - f a| + 1) = ε.
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (|f b - f a| + 1) := ⟨_, rfl⟩
  have hne : |f b - f a| + 1 ≠ 0 := by positivity
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε (by positivity)
  have hδeq : δ * (|f b - f a| + 1) = ε := by
    rw [hδdef]
    field_simp
  -- Step 4: Take a partition whose steps are all at most δ.
  obtain ⟨P, hmesh⟩ := t6_0_4 a b hab δ hδ
  have hmesh' : ∀ x ∈ P.points.erase b, P.next x - x ≤ δ := hmesh
  -- Step 5: The difference of the two Darboux sums is a sum of per-step differences.
  have hsum : upperSum f P - lowerSum f P = ∑ x ∈ P.points.erase b,
      (sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) - sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)) := by
    unfold upperSum lowerSum
    rw [Finset.sum_sub_distrib]
  -- Step 6: Bound the gap by δ times the total variation |f b - f a|, using monotonicity or antitonicity on each step.
  have hgap : upperSum f P - lowerSum f P ≤ δ * |f b - f a| := by
    rw [hsum]
    rcases hm with hmono | hanti
    · -- On each step [x, next x], the sup and inf of f are f(next x) and f x.
      have hterm : ∀ x ∈ P.points.erase b,
          sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) - sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)
            ≤ δ * (f (P.next x) - f x) := by
        intro x hx
        have hstep := t6_0_1 a b P x hx
        have hxmem : x ∈ Set.Icc a b := P.subset x (Finset.mem_of_mem_erase hx)
        have hxn : x < P.next x := hstep.2.1
        have hnb : P.next x ≤ b := hstep.2.2.1
        have hnmem : P.next x ∈ Set.Icc a b := ⟨le_trans hxmem.1 (le_of_lt hxn), hnb⟩
        have hne' : (f '' Set.Icc x (P.next x)).Nonempty := ⟨f x, x, ⟨le_rfl, le_of_lt hxn⟩, rfl⟩
        -- The infimum on the step is at least f x.
        have hlo : f x ≤ sInf (f '' Set.Icc x (P.next x)) := by
          apply le_csInf hne'
          rintro z ⟨y, hy, rfl⟩
          have hymem : y ∈ Set.Icc a b := ⟨le_trans hxmem.1 hy.1, le_trans hy.2 hnb⟩
          exact hmono hxmem hymem hy.1
        -- The supremum on the step is at most f(next x).
        have hhi : sSup (f '' Set.Icc x (P.next x)) ≤ f (P.next x) := by
          apply csSup_le hne'
          rintro z ⟨y, hy, rfl⟩
          have hymem : y ∈ Set.Icc a b := ⟨le_trans hxmem.1 hy.1, le_trans hy.2 hnb⟩
          exact hmono hymem hnmem hy.2
        have hinc : 0 ≤ f (P.next x) - f x := sub_nonneg.mpr (hmono hxmem hnmem (le_of_lt hxn))
        have hw : 0 ≤ P.next x - x := by linarith
        have hwδ : P.next x - x ≤ δ := hmesh' x hx
        have h1 := mul_le_mul_of_nonneg_right hhi hw
        have h2 := mul_le_mul_of_nonneg_right hlo hw
        have h3 := mul_le_mul_of_nonneg_left hwδ hinc
        nlinarith [h1, h2, h3]
      have hsle := Finset.sum_le_sum hterm
      have htel := t6_0_2 a b P f
      rw [← Finset.mul_sum, htel] at hsle
      have h6 : δ * (f b - f a) ≤ δ * |f b - f a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le
      linarith
    · -- On each step the sup is f x and the inf is f (next x), since f is antitone.
      have hterm : ∀ x ∈ P.points.erase b,
          sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) - sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)
            ≤ δ * (f x - f (P.next x)) := by
        intro x hx
        have hstep := t6_0_1 a b P x hx
        have hxmem : x ∈ Set.Icc a b := P.subset x (Finset.mem_of_mem_erase hx)
        have hxn : x < P.next x := hstep.2.1
        have hnb : P.next x ≤ b := hstep.2.2.1
        have hnmem : P.next x ∈ Set.Icc a b := ⟨le_trans hxmem.1 (le_of_lt hxn), hnb⟩
        have hne' : (f '' Set.Icc x (P.next x)).Nonempty := ⟨f x, x, ⟨le_rfl, le_of_lt hxn⟩, rfl⟩
        -- The infimum on the step is at least f (next x).
        have hlo : f (P.next x) ≤ sInf (f '' Set.Icc x (P.next x)) := by
          apply le_csInf hne'
          rintro z ⟨y, hy, rfl⟩
          have hymem : y ∈ Set.Icc a b := ⟨le_trans hxmem.1 hy.1, le_trans hy.2 hnb⟩
          exact hanti hymem hnmem hy.2
        -- The supremum on the step is at most f x.
        have hhi : sSup (f '' Set.Icc x (P.next x)) ≤ f x := by
          apply csSup_le hne'
          rintro z ⟨y, hy, rfl⟩
          have hymem : y ∈ Set.Icc a b := ⟨le_trans hxmem.1 hy.1, le_trans hy.2 hnb⟩
          exact hanti hxmem hymem hy.1
        have hinc : 0 ≤ f x - f (P.next x) := sub_nonneg.mpr (hanti hxmem hnmem (le_of_lt hxn))
        have hw : 0 ≤ P.next x - x := by linarith
        have hwδ : P.next x - x ≤ δ := hmesh' x hx
        have h1 := mul_le_mul_of_nonneg_right hhi hw
        have h2 := mul_le_mul_of_nonneg_right hlo hw
        have h3 := mul_le_mul_of_nonneg_left hwδ hinc
        nlinarith [h1, h2, h3]
      have hsle := Finset.sum_le_sum hterm
      -- The shifted telescoping sum equals f a - f b.
      have htel : ∑ x ∈ P.points.erase b, (f x - f (P.next x)) = f a - f b := by
        have h := t6_0_2 a b P f
        have h2 : ∑ x ∈ P.points.erase b, (f x - f (P.next x))
            = ∑ x ∈ P.points.erase b, -(f (P.next x) - f x) :=
          Finset.sum_congr rfl (fun x _ => by ring)
        rw [h2, Finset.sum_neg_distrib, h]
        ring
      rw [← Finset.mul_sum, htel] at hsle
      have h5 : f a - f b ≤ |f b - f a| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have h6 : δ * (f a - f b) ≤ δ * |f b - f a| :=
        mul_le_mul_of_nonneg_left h5 hδ.le
      linarith
  -- Step 7: Since δ * (|f b - f a| + 1) = ε, the gap is strictly below ε.
  have hlt : δ * |f b - f a| < ε := by nlinarith [hδeq, hδ]
  exact ⟨P, by linarith [hgap, hlt]⟩
end P_t6_1_8
alias t6_1_8 := P_t6_1_8.t6_1_8

/- 6.1.9: Continuous functions are integrable -/
namespace P_t6_1_9
theorem t6_1_9 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : Integrable a b f := by
  -- Continuity on the interval gives boundedness.
  have hbounded : BddOn a b f := t3_5_7 a b hab f hf
  -- Uniform continuity gives one scale that works for all pairs of points.
  have huniform : UnifContOn (Set.Icc a b) f := t3_8_6 a b f hf
  -- It suffices to make the gap between the upper and lower Darboux sums small.
  apply (t6_1_7 a b hab f hbounded).2
  intro ε hε
  -- Fix the target oscillation η = ε / (b - a + 1), kept as a variable with its defining equation.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (b - a + 1) := ⟨_, rfl⟩
  have hden : 0 < b - a + 1 := by linarith
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε hden
  -- Uniform continuity gives a distance scale δ₀ for the oscillation η.
  obtain ⟨δ₀, hδ₀, hclose⟩ := huniform η hη
  -- Choose a partition whose steps are at most δ₀ / 2.
  obtain ⟨P, hmesh⟩ := t6_0_4 a b hab (δ₀ / 2) (by linarith)
  -- On each subinterval, the sup minus the inf is at most η.
  have hosc : ∀ x ∈ P.points.erase b,
      sSup (f '' Set.Icc x (P.next x)) -
          sInf (f '' Set.Icc x (P.next x)) ≤ η := by
    intro x hx
    obtain ⟨hyP, hxy, hyb, hnext⟩ := t6_0_1 a b P x hx
    have hsub := P.subset x (Finset.mem_of_mem_erase hx)
    have hxa : a ≤ x := hsub.1
    have hwidth : P.next x - x ≤ δ₀ / 2 := hmesh x hx
    -- The image of the subinterval is nonempty, since it contains f x.
    have hne : (f '' Set.Icc x (P.next x)).Nonempty :=
      ⟨f x, ⟨x, ⟨le_rfl, le_of_lt hxy⟩, rfl⟩⟩
    -- Every point of the subinterval lies in [a, b].
    have hIcc : ∀ u ∈ Set.Icc x (P.next x), a ≤ u ∧ u ≤ b := by
      intro u hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    -- Each value f u lies within η above the infimum, because any two points of the subinterval are within δ₀.
    have hbelow : ∀ u ∈ Set.Icc x (P.next x),
        f u - η ≤ sInf (f '' Set.Icc x (P.next x)) := by
      intro u hu
      apply le_csInf hne
      rintro z ⟨v, hv, rfl⟩
      have huv : |u - v| < δ₀ := by
        rw [abs_lt]
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have hvals := hclose u (Set.mem_Icc.mpr (hIcc u hu))
        v (Set.mem_Icc.mpr (hIcc v hv)) huv
      have hlt : f u - f v < η := (abs_lt.mp hvals).2
      linarith
    -- Hence the supremum is at most the infimum plus η.
    have hsup : sSup (f '' Set.Icc x (P.next x)) ≤
        sInf (f '' Set.Icc x (P.next x)) + η := by
      apply csSup_le hne
      rintro z ⟨u, hu, rfl⟩
      have h := hbelow u hu
      linarith
    linarith
  -- The widths of the subintervals add up to b - a.
  have hwidthsum :
      (∑ x ∈ P.points.erase b, (P.next x - x)) = b - a := by
    simpa using (t6_0_2 a b P (fun z : ℝ => z))
  -- Rewrite the gap between the Darboux sums as a sum of oscillation times width.
  have hidentity :
      upperSum f P - lowerSum f P =
        ∑ x ∈ P.points.erase b,
          ((sSup (f '' Set.Icc x (P.next x)) -
            sInf (f '' Set.Icc x (P.next x))) * (P.next x - x)) := by
    unfold upperSum lowerSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  -- Each term is at most η times its width, since the widths are nonnegative.
  have hterm : ∀ x ∈ P.points.erase b,
      (sSup (f '' Set.Icc x (P.next x)) -
        sInf (f '' Set.Icc x (P.next x))) * (P.next x - x)
        ≤ η * (P.next x - x) := by
    intro x hx
    have hlen : 0 ≤ P.next x - x := by
      linarith [(t6_0_1 a b P x hx).2.1]
    exact mul_le_mul_of_nonneg_right (hosc x hx) hlen
  -- Summing gives the bound η * (b - a) on the gap.
  have hsum : upperSum f P - lowerSum f P ≤ η * (b - a) := by
    rw [hidentity]
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, hwidthsum] at hsum1
    exact hsum1
  -- The chosen η makes η * (b - a) smaller than ε.
  have hsmall : η * (b - a) < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [hε]
  refine ⟨P, ?_⟩
  linarith [hsum, hsmall]
end P_t6_1_9
alias t6_1_9 := P_t6_1_9.t6_1_9

/- 6.2.3a: Fine partitions are almost as good as any other -/
namespace P_t6_2_3a
theorem t6_2_3a (a b M δ : ℝ) (hδ0 : 0 ≤ δ) (f : ℝ → ℝ) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (P Q : Partition a b) (hδ : P.MeshLe δ) : lowerSum f Q - 2 * M * Q.points.card * δ ≤ lowerSum f P ∧ upperSum f P ≤ upperSum f Q + 2 * M * Q.points.card * δ := by
  -- The union of the partitions is a partition of the same interval.
  let R : Partition a b :=
    { points := P.points ∪ Q.points
      left_mem := Finset.mem_union.mpr (Or.inl P.left_mem)
      right_mem := Finset.mem_union.mpr (Or.inl P.right_mem)
      subset := by
        intro x hx
        rcases Finset.mem_union.mp hx with hp | hq
        · exact P.subset x hp
        · exact Q.subset x hq }
  -- Each original partition is contained in the union.
  have hPR : P.points ⊆ R.points := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have hQR : Q.points ⊆ R.points := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inr hx)
  -- The mesh of Q is bounded by the length of the interval.
  have hQmesh : Q.MeshLe (b - a) := by
    intro x hx
    obtain ⟨_, hlt, hnextle, _⟩ := t6_0_1 a b Q x hx
    have hxle : x ≤ b := (Q.subset x (Finset.mem_erase.mp hx).2).2
    have hax : a ≤ x := (Q.subset x (Finset.mem_erase.mp hx).2).1
    linarith
  -- The bound M is nonnegative.
  have hM0 : 0 ≤ M := by
    have hab : a ≤ b := (P.subset a P.left_mem).2
    have h := hM a ⟨le_rfl, hab⟩
    exact le_trans (abs_nonneg _) h
  -- Apply the comparison theorem to P and the union.
  have hP := t6_2_1 a b M δ f hM P R hδ hPR
  -- Apply it to Q and the union.
  have hQ := t6_2_1 a b M (b - a) f hM Q R hQmesh hQR
  -- Any points added to P by the union belong to Q.
  have hsub : R.points \ P.points ⊆ Q.points := by
    intro x hx
    have hxR := (Finset.mem_sdiff.mp hx).1
    have hxnot := (Finset.mem_sdiff.mp hx).2
    change x ∈ P.points ∪ Q.points at hxR
    rcases Finset.mem_union.mp hxR with hp | hq
    · exact False.elim (hxnot hp)
    · exact hq
  -- Thus the number of added points is at most the number in Q.
  have hcardN : (R.points \ P.points).card ≤ Q.points.card :=
    Finset.card_le_card hsub
  have hcard : ((R.points \ P.points).card : ℝ) ≤ (Q.points.card : ℝ) := by
    exact_mod_cast hcardN
  -- The error term for the union is bounded by the desired error term.
  have hfactor :
      2 * M * (R.points \ P.points).card * δ ≤
        2 * M * Q.points.card * δ := by
    have hcoef : 0 ≤ 2 * M := by positivity
    have hmid :=
      mul_le_mul_of_nonneg_left hcard hcoef
    exact mul_le_mul_of_nonneg_right hmid hδ0
  constructor
  · -- Compare the lower sum on Q with the lower sum on P.
    rcases hP with ⟨_, hPlower, _, _⟩
    rcases hQ with ⟨hQlower, _, _, _⟩
    change lowerSum f Q ≤ lowerSum f R at hQlower
    change lowerSum f R ≤
      lowerSum f P + 2 * M * (R.points \ P.points).card * δ at hPlower
    linarith
  · -- Compare the upper sum on P with the upper sum on Q.
    rcases hP with ⟨_, _, _, hPupper⟩
    rcases hQ with ⟨_, _, hQupper, _⟩
    change upperSum f P -
      2 * M * (R.points \ P.points).card * δ ≤ upperSum f R at hPupper
    change upperSum f R ≤ upperSum f Q at hQupper
    linarith
end P_t6_2_3a
alias t6_2_3a := P_t6_2_3a.t6_2_3a

/- 6.2.3: Darboux sums along partitions with mesh tending to zero -/
namespace P_t6_2_3
lemma aux_delta_t6 (K c ε : ℝ) (hK0 : 0 ≤ K) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * K * c * δ ≤ ε / 2 := by
  -- The product K * c is nonnegative.
  have hKc : 0 ≤ K * c := mul_nonneg hK0 hc
  -- The denominator 4 * (K * c + 1) is positive.
  have hpos : 0 < 4 * (K * c + 1) := by linarith
  have hne : 4 * (K * c + 1) ≠ 0 := hpos.ne'
  -- Take δ = ε / (4 * (K * c + 1)); it is positive.
  refine ⟨ε / (4 * (K * c + 1)), div_pos hε hpos, ?_⟩
  -- δ times 4 * (K * c + 1) gives back ε.
  have hδeq : ε / (4 * (K * c + 1)) * (4 * (K * c + 1)) = ε := by
    field_simp
  have hδ : 0 < ε / (4 * (K * c + 1)) := div_pos hε hpos
  -- Hence 2 * K * c * δ is at most ε / 2.
  generalize ε / (4 * (K * c + 1)) = δ at hδeq hδ ⊢
  nlinarith [hδeq, hδ, hKc]

theorem t6_2_3 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : BddOn a b f) (P : ℕ → Partition a b) (hP : MeshToZero P) : Lim (fun n => lowerSum f (P n)) (lowerInt a b f) ∧ Lim (fun n => upperSum f (P n)) (upperInt a b f) := by
  unfold MeshToZero at hP
  -- Extract the bound K with |f x| ≤ K on [a, b], keeping hf for later use.
  have hf2 := hf
  obtain ⟨K, hK⟩ := hf2
  -- The bound K is nonnegative.
  have hK0 : 0 ≤ K := by
    have h := hK a ⟨le_rfl, hab⟩
    have h' : 0 ≤ |f a| := abs_nonneg _
    linarith
  -- The partition type is nonempty, witnessed by P 0.
  haveI : Nonempty (Partition a b) := ⟨P 0⟩
  -- Every lower sum is bounded above by the upper sum of P 0.
  have hLowerBound :
      BddAbove (Set.range fun R : Partition a b => lowerSum f R) := by
    refine ⟨upperSum f (P 0), ?_⟩
    rintro y ⟨R, rfl⟩
    exact t6_1_3 a b f hf R (P 0)
  -- Every upper sum is bounded below by the lower sum of P 0.
  have hUpperBound :
      BddBelow (Set.range fun R : Partition a b => upperSum f R) := by
    refine ⟨lowerSum f (P 0), ?_⟩
    rintro y ⟨R, rfl⟩
    exact t6_1_3 a b f hf (P 0) R
  refine ⟨?_, ?_⟩
  · -- Lower sums converge to the lower integral.
    unfold Lim
    intro ε hε
    -- Pick a partition whose lower sum is within ε / 2 of the lower integral.
    have htarget : lowerInt a b f - ε / 2 < ⨆ R : Partition a b, lowerSum f R := by
      have heq : lowerInt a b f = ⨆ R : Partition a b, lowerSum f R := rfl
      linarith
    obtain ⟨Q, hQ⟩ := exists_lt_of_lt_ciSup htarget
    have hQ' : lowerInt a b f - ε / 2 < lowerSum f Q := hQ
    -- Choose a mesh tolerance δ making the refinement cost at most ε / 2.
    obtain ⟨δ, hδ, hcost⟩ := aux_delta_t6 K (Q.points.card : ℝ) ε hK0 (Nat.cast_nonneg _) hε
    -- The mesh hypothesis gives a threshold N.
    obtain ⟨N, hN⟩ := hP δ hδ
    refine ⟨N, ?_⟩
    intro n hn
    show |lowerSum f (P n) - lowerInt a b f| < ε
    -- Compare the lower sum of P n (fine mesh) with the fixed partition Q.
    have hmesh := hN n hn
    have hsum := (t6_2_3a a b K δ hδ.le f hK (P n) Q hmesh).1
    -- Every lower sum is at most the lower integral.
    have hhigh : lowerSum f (P n) ≤ lowerInt a b f := by
      unfold lowerInt
      exact le_ciSup hLowerBound (P n)
    -- Combine the bounds into the absolute value estimate.
    rw [abs_lt]
    constructor <;> linarith
  · -- Upper sums converge to the upper integral.
    unfold Lim
    intro ε hε
    -- Pick a partition whose upper sum is within ε / 2 of the upper integral.
    have htarget : ⨅ R : Partition a b, upperSum f R < upperInt a b f + ε / 2 := by
      have heq : upperInt a b f = ⨅ R : Partition a b, upperSum f R := rfl
      linarith
    obtain ⟨Q, hQ⟩ := exists_lt_of_ciInf_lt htarget
    have hQ' : upperSum f Q < upperInt a b f + ε / 2 := hQ
    -- Choose a mesh tolerance δ making the refinement cost at most ε / 2.
    obtain ⟨δ, hδ, hcost⟩ := aux_delta_t6 K (Q.points.card : ℝ) ε hK0 (Nat.cast_nonneg _) hε
    -- The mesh hypothesis gives a threshold N.
    obtain ⟨N, hN⟩ := hP δ hδ
    refine ⟨N, ?_⟩
    intro n hn
    show |upperSum f (P n) - upperInt a b f| < ε
    -- Compare the upper sum of P n (fine mesh) with the fixed partition Q.
    have hmesh := hN n hn
    have hsum := (t6_2_3a a b K δ hδ.le f hK (P n) Q hmesh).2
    -- Every upper sum is at least the upper integral.
    have hlow : upperInt a b f ≤ upperSum f (P n) := by
      unfold upperInt
      exact ciInf_le hUpperBound (P n)
    -- Combine the bounds into the absolute value estimate.
    rw [abs_lt]
    constructor <;> linarith
end P_t6_2_3
alias t6_2_3 := P_t6_2_3.t6_2_3

/- 6.2.4: Integrability through sequences of partitions -/
namespace P_t6_2_4
theorem t6_2_4 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : BddOn a b f) : Integrable a b f ↔ ∀ P : ℕ → Partition a b, MeshToZero P → ∃ l, Lim (fun n => lowerSum f (P n)) l ∧ Lim (fun n => upperSum f (P n)) l := by
  constructor
  · intro hI P hP
    -- The lower and upper sums converge to their respective integrals.
    have hlim := t6_2_3 a b hab f hI.1 P hP
    -- The two integrals agree, so both sequences have the same limit.
    refine ⟨lowerInt a b f, hlim.1, ?_⟩
    simpa only [← hI.2] using hlim.2
  · intro hseq
    -- Choose partitions whose mesh is bounded by a sequence tending to zero.
    let Q : ℕ → Partition a b := fun n =>
      Classical.choose (t6_0_4 a b hab (1 / ((n : ℝ) + 1)) (by positivity))
    -- Each chosen partition has the required mesh bound.
    have hstep : ∀ n, (Q n).MeshLe (1 / ((n : ℝ) + 1)) := by
      intro n
      dsimp [Q]
      exact Classical.choose_spec
        (t6_0_4 a b hab (1 / ((n : ℝ) + 1)) (by positivity))
    -- The chosen partitions have mesh tending to zero.
    have hQ : MeshToZero Q := by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, ?_⟩
      intro n hn
      have hnR : (N : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have hlt : 1 / δ < (n : ℝ) + 1 := by
        linarith
      have hprod : 1 < ((n : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp hlt
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hsmall : 1 / ((n : ℝ) + 1) < δ :=
        (div_lt_iff₀ hden).2 (by nlinarith)
      intro x hx
      exact le_trans (hstep n x hx) (le_of_lt hsmall)
    -- The assumed property gives a common limit for the chosen sequence.
    obtain ⟨l, hl, hu⟩ := hseq Q hQ
    -- The Darboux sums also converge to the lower and upper integrals.
    have hlim := t6_2_3 a b hab f hf Q hQ
    -- Uniqueness of limits identifies both integrals with the common limit.
    have heqL : lowerInt a b f = l :=
      t2_2_6 (fun n => lowerSum f (Q n)) (lowerInt a b f) l hlim.1 hl
    have heqU : upperInt a b f = l :=
      t2_2_6 (fun n => upperSum f (Q n)) (upperInt a b f) l hlim.2 hu
    exact ⟨hf, heqL.trans heqU.symm⟩
end P_t6_2_4
alias t6_2_4 := P_t6_2_4.t6_2_4

/- 6.3.2: Riemann sums reach both Darboux integrals -/
namespace P_t6_3_2
-- Helper: the image of f on [x, c] is nonempty and bounded (f is bounded on [a, b]).
lemma t6_3_2_img_facts (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (x c : ℝ)
    (hx : a ≤ x) (hc : c ≤ b) (hxc : x ≤ c) :
    BddBelow (f '' Set.Icc x c) ∧ (f '' Set.Icc x c).Nonempty ∧ BddAbove (f '' Set.Icc x c) := by
  obtain ⟨K, hK⟩ := hf
  have hsub : ∀ y ∈ Set.Icc x c, |f y| ≤ K := fun y hy =>
    hK y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨⟨-K, ?_⟩, ⟨f x, x, ⟨le_refl x, hxc⟩, rfl⟩, ⟨K, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hsub y hy
    linarith [neg_abs_le (f y)]
  · rintro _ ⟨y, hy, rfl⟩
    linarith [le_abs_self (f y), hsub y hy]

-- Helper: a point of [x, c] where f is within ε above the infimum.
lemma t6_3_2_near_inf (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (x c : ℝ)
    (hx : a ≤ x) (hc : c ≤ b) (hxc : x ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Set.Icc x c, f t < sInf (f '' Set.Icc x c) + ε ∧ sInf (f '' Set.Icc x c) ≤ f t := by
  obtain ⟨hbdd, hne, _⟩ := t6_3_2_img_facts a b f hf x c hx hc hxc
  have hlt : sInf (f '' Set.Icc x c) < sInf (f '' Set.Icc x c) + ε := by linarith
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht, hzlt, csInf_le hbdd ⟨t, ht, rfl⟩⟩

-- Helper: a point of [x, c] where f is within ε below the supremum.
lemma t6_3_2_near_sup (a b : ℝ) (f : ℝ → ℝ) (hf : BddOn a b f) (x c : ℝ)
    (hx : a ≤ x) (hc : c ≤ b) (hxc : x ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Set.Icc x c, sSup (f '' Set.Icc x c) - ε < f t ∧ f t ≤ sSup (f '' Set.Icc x c) := by
  obtain ⟨_, hne, hbdda⟩ := t6_3_2_img_facts a b f hf x c hx hc hxc
  have hlt : sSup (f '' Set.Icc x c) - ε < sSup (f '' Set.Icc x c) := by linarith
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht, hzlt, le_csSup hbdda ⟨t, ht, rfl⟩⟩

theorem t6_3_2 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : BddOn a b f) (P : ℕ → Partition a b) (hP : MeshToZero P) : ∃ s t : ℕ → ℝ → ℝ, (∀ n, IsChoice (P n) (s n) ∧ IsChoice (P n) (t n)) ∧ Lim (fun n => riemannSum f (P n) (s n)) (lowerInt a b f) ∧ Lim (fun n => riemannSum f (P n) (t n)) (upperInt a b f) := by
  -- The Darboux sums converge to the two integrals.
  obtain ⟨hL, hU⟩ := t6_2_3 a b hab f hf P hP
  -- For each n and each step start x, pick a point of the step where f is nearly minimal.
  have hchoice_low : ∀ n x, ∃ t : ℝ, x ∈ (P n).points.erase b → (x ≤ t ∧ t ≤ (P n).next x ∧ f t < sInf (f '' Set.Icc x ((P n).next x)) + 1/((n:ℝ)+1) ∧ sInf (f '' Set.Icc x ((P n).next x)) ≤ f t) := by
    intro n x
    by_cases hx : x ∈ (P n).points.erase b
    · -- Step start x lies in [a, b] and its successor is at most b.
      obtain ⟨_, h2, h3, _⟩ := t6_0_1 a b (P n) x hx
      have hax := (P n).subset x (Finset.mem_of_mem_erase hx)
      obtain ⟨t, ht, hlo, hhi⟩ := t6_3_2_near_inf a b f hf x ((P n).next x) hax.1 h3 (le_of_lt h2) (1/((n:ℝ)+1)) (by positivity)
      exact ⟨t, fun _ => ⟨ht.1, ht.2, hlo, hhi⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  -- Same for the points where f is nearly maximal.
  have hchoice_up : ∀ n x, ∃ t : ℝ, x ∈ (P n).points.erase b → (x ≤ t ∧ t ≤ (P n).next x ∧ sSup (f '' Set.Icc x ((P n).next x)) - 1/((n:ℝ)+1) < f t ∧ f t ≤ sSup (f '' Set.Icc x ((P n).next x))) := by
    intro n x
    by_cases hx : x ∈ (P n).points.erase b
    · obtain ⟨_, h2, h3, _⟩ := t6_0_1 a b (P n) x hx
      have hax := (P n).subset x (Finset.mem_of_mem_erase hx)
      obtain ⟨t, ht, hlo, hhi⟩ := t6_3_2_near_sup a b f hf x ((P n).next x) hax.1 h3 (le_of_lt h2) (1/((n:ℝ)+1)) (by positivity)
      exact ⟨t, fun _ => ⟨ht.1, ht.2, hlo, hhi⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  -- Choose the points for every n and every step start.
  choose sl hsl using hchoice_low
  choose su hsu using hchoice_up
  -- The lengths of the steps add up to b - a.
  have hsum_len : ∀ n, ∑ x ∈ (P n).points.erase b, ((P n).next x - x) = b - a := by
    intro n
    have h := t6_0_2 a b (P n) (fun x => x)
    exact h
  -- Lower sums: each term of the difference is between 0 and (1/(n+1)) times the step length.
  have hterm_low : ∀ n x, x ∈ (P n).points.erase b → 0 ≤ f (sl n x) * ((P n).next x - x) - sInf (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x) ∧ f (sl n x) * ((P n).next x - x) - sInf (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x) ≤ 1/((n:ℝ)+1) * ((P n).next x - x) := by
    intro n x hx
    obtain ⟨h1, h2, _, _⟩ := t6_0_1 a b (P n) x hx
    have hΔ : 0 ≤ (P n).next x - x := by linarith
    have hl : sInf (f '' Set.Icc x ((P n).next x)) ≤ f (sl n x) := (hsl n x hx).2.2.2
    have hu : f (sl n x) - sInf (f '' Set.Icc x ((P n).next x)) ≤ 1/((n:ℝ)+1) := by
      linarith [(hsl n x hx).2.2.1]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hl) hΔ]
    · nlinarith [mul_le_mul_of_nonneg_right hu hΔ]
  -- Upper sums: the same bound with the roles of the sups and the choice reversed.
  have hterm_up : ∀ n x, x ∈ (P n).points.erase b → 0 ≤ sSup (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x) - f (su n x) * ((P n).next x - x) ∧ sSup (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x) - f (su n x) * ((P n).next x - x) ≤ 1/((n:ℝ)+1) * ((P n).next x - x) := by
    intro n x hx
    obtain ⟨h1, h2, _, _⟩ := t6_0_1 a b (P n) x hx
    have hΔ : 0 ≤ (P n).next x - x := by linarith
    have hu : f (su n x) ≤ sSup (f '' Set.Icc x ((P n).next x)) := (hsu n x hx).2.2.2
    have hl : sSup (f '' Set.Icc x ((P n).next x)) - f (su n x) ≤ 1/((n:ℝ)+1) := by
      linarith [(hsu n x hx).2.2.1]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hu) hΔ]
    · nlinarith [mul_le_mul_of_nonneg_right hl hΔ]
  -- Bound on the gap between the Riemann sum for sl and the lower sum.
  have hgap_low : ∀ n, 0 ≤ riemannSum f (P n) (sl n) - lowerSum f (P n) ∧ riemannSum f (P n) (sl n) - lowerSum f (P n) ≤ (b-a)/((n:ℝ)+1) := by
    intro n
    have e : riemannSum f (P n) (sl n) - lowerSum f (P n) = ∑ x ∈ (P n).points.erase b, (f (sl n x) * ((P n).next x - x) - sInf (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x)) := by
      unfold riemannSum lowerSum
      rw [Finset.sum_sub_distrib]
    rw [e]
    constructor
    · exact Finset.sum_nonneg (fun x hx => (hterm_low n x hx).1)
    · refine le_trans (Finset.sum_le_sum fun x hx => (hterm_low n x hx).2) ?_
      rw [← Finset.mul_sum, hsum_len n]
      exact le_of_eq (by ring)
  -- Bound on the gap between the upper sum and the Riemann sum for su.
  have hgap_up : ∀ n, 0 ≤ upperSum f (P n) - riemannSum f (P n) (su n) ∧ upperSum f (P n) - riemannSum f (P n) (su n) ≤ (b-a)/((n:ℝ)+1) := by
    intro n
    have e : upperSum f (P n) - riemannSum f (P n) (su n) = ∑ x ∈ (P n).points.erase b, (sSup (f '' Set.Icc x ((P n).next x)) * ((P n).next x - x) - f (su n x) * ((P n).next x - x)) := by
      unfold upperSum riemannSum
      rw [Finset.sum_sub_distrib]
    rw [e]
    constructor
    · exact Finset.sum_nonneg (fun x hx => (hterm_up n x hx).1)
    · refine le_trans (Finset.sum_le_sum fun x hx => (hterm_up n x hx).2) ?_
      rw [← Finset.mul_sum, hsum_len n]
      exact le_of_eq (by ring)
  -- Choice facts: each chosen point lies in its own step.
  refine ⟨sl, su, fun n => ⟨fun x hx => ⟨(hsl n x hx).1, (hsl n x hx).2.1⟩, fun x hx => ⟨(hsu n x hx).1, (hsu n x hx).2.1⟩⟩, ?_, ?_⟩
  · -- The lower Riemann sums converge to the lower integral.
    obtain ⟨hL, _⟩ := t6_2_3 a b hab f hf P hP
    intro ε hε
    obtain ⟨N1, hN1⟩ := hL (ε/2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2*(b-a)/ε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hn2' : (N2:ℝ) ≤ n := by exact_mod_cast hn2
    have h1 : |lowerSum f (P n) - lowerInt a b f| < ε/2 := hN1 n hn1
    have hD : (b-a)/((n:ℝ)+1) < ε/2 := by
      have h2 : 2*(b-a)/ε < (n:ℝ) := lt_of_lt_of_le hN2 hn2'
      rw [div_lt_iff₀ hε] at h2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hd := hgap_low n
    show |riemannSum f (P n) (sl n) - lowerInt a b f| < ε
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [hd.1, hd.2]
  · -- The upper Riemann sums converge to the upper integral.
    obtain ⟨_, hU⟩ := t6_2_3 a b hab f hf P hP
    intro ε hε
    obtain ⟨N1, hN1⟩ := hU (ε/2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2*(b-a)/ε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hn2' : (N2:ℝ) ≤ n := by exact_mod_cast hn2
    have h1 : |upperSum f (P n) - upperInt a b f| < ε/2 := hN1 n hn1
    have hD : (b-a)/((n:ℝ)+1) < ε/2 := by
      have h2 : 2*(b-a)/ε < (n:ℝ) := lt_of_lt_of_le hN2 hn2'
      rw [div_lt_iff₀ hε] at h2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hd := hgap_up n
    show |riemannSum f (P n) (su n) - upperInt a b f| < ε
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [hd.1, hd.2]
end P_t6_3_2
alias t6_3_2 := P_t6_3_2.t6_3_2

/- 6.3.3: Integrability through Riemann sums -/
namespace P_t6_3_3
theorem t6_3_3 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : BddOn a b f) (I : ℝ) : (Integrable a b f ∧ integral a b f = I) ↔ ∀ (P : ℕ → Partition a b) (t : ℕ → ℝ → ℝ), MeshToZero P → (∀ n, IsChoice (P n) (t n)) → Lim (fun n => riemannSum f (P n) (t n)) I := by
  constructor
  · intro h P t hP ht
    -- Extract the Darboux integrability and the value of the integral.
    have hInt : Integrable a b f := h.1
    have hI : lowerInt a b f = I := h.2
    have hEq : lowerInt a b f = upperInt a b f := hInt.2
    have hUpperI : upperInt a b f = I := hEq.symm.trans hI
    -- Lower and upper Darboux sums both tend to I along P.
    have hlimits := t6_2_3 a b hab f hf P hP
    have hlow : Lim (fun n => lowerSum f (P n)) I := by
      rw [← hI]
      exact hlimits.1
    have hupp : Lim (fun n => upperSum f (P n)) I := by
      rw [← hUpperI]
      exact hlimits.2
    -- Every Riemann sum with a choice of tags lies between the lower and upper sums.
    have hbounds :
        ∀ Q : Partition a b, ∀ u : ℝ → ℝ, IsChoice Q u →
          lowerSum f Q ≤ riemannSum f Q u ∧ riemannSum f Q u ≤ upperSum f Q := by
      intro Q u hu
      obtain ⟨K, hK⟩ := hf
      -- Each term of the lower sum is below the corresponding Riemann term.
      have hlower :
          ∀ x ∈ Q.points.erase b,
            sInf (f '' Set.Icc x (Q.next x)) * (Q.next x - x) ≤
              f (u x) * (Q.next x - x) := by
        intro x hx
        obtain ⟨_, hxlt, hnextb, _⟩ := t6_0_1 a b Q x hx
        obtain ⟨hxu, hunext⟩ := hu x hx
        have hxa := (Q.subset x (Finset.mem_of_mem_erase hx)).1
        have hy : u x ∈ Set.Icc x (Q.next x) := ⟨hxu, hunext⟩
        have himage : f (u x) ∈ f '' Set.Icc x (Q.next x) :=
          ⟨u x, hy, rfl⟩
        have hbelow : BddBelow (f '' Set.Icc x (Q.next x)) := by
          refine ⟨-K, ?_⟩
          rintro z ⟨y, hy', rfl⟩
          have hyab : y ∈ Set.Icc a b :=
            ⟨le_trans hxa hy'.1, le_trans hy'.2 hnextb⟩
          exact (abs_le.mp (hK y hyab)).1
        have hinf := csInf_le hbelow himage
        have hlen : 0 ≤ Q.next x - x := by linarith
        exact mul_le_mul_of_nonneg_right hinf hlen
      -- Each term of the upper sum is above the corresponding Riemann term.
      have hupper :
          ∀ x ∈ Q.points.erase b,
            f (u x) * (Q.next x - x) ≤
              sSup (f '' Set.Icc x (Q.next x)) * (Q.next x - x) := by
        intro x hx
        obtain ⟨_, hxlt, hnextb, _⟩ := t6_0_1 a b Q x hx
        obtain ⟨hxu, hunext⟩ := hu x hx
        have hxa := (Q.subset x (Finset.mem_of_mem_erase hx)).1
        have hy : u x ∈ Set.Icc x (Q.next x) := ⟨hxu, hunext⟩
        have himage : f (u x) ∈ f '' Set.Icc x (Q.next x) :=
          ⟨u x, hy, rfl⟩
        have habove : BddAbove (f '' Set.Icc x (Q.next x)) := by
          refine ⟨K, ?_⟩
          rintro z ⟨y, hy', rfl⟩
          have hyab : y ∈ Set.Icc a b :=
            ⟨le_trans hxa hy'.1, le_trans hy'.2 hnextb⟩
          exact (abs_le.mp (hK y hyab)).2
        have hsup := le_csSup habove himage
        have hlen : 0 ≤ Q.next x - x := by linarith
        exact mul_le_mul_of_nonneg_right hsup hlen
      constructor
      · unfold lowerSum riemannSum
        exact Finset.sum_le_sum hlower
      · unfold upperSum riemannSum
        exact Finset.sum_le_sum hupper
    -- Squeeze the Riemann sums between two sequences tending to I.
    exact t2_5_1 (fun n => lowerSum f (P n)) (fun n => riemannSum f (P n) (t n))
      (fun n => upperSum f (P n)) I 0
      (fun n _ => hbounds (P n) (t n) (ht n)) hlow hupp
  · intro h
    classical
    -- Build, for each n, a partition with mesh at most 1 / (n + 1).
    have hex : ∀ n : ℕ, ∃ Q : Partition a b, Q.MeshLe (1 / ((n : ℝ) + 1)) :=
      fun n => t6_0_4 a b hab _ (by positivity)
    choose P hP using hex
    -- The chosen partitions have mesh tending to zero.
    have hPmesh : MeshToZero P := by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, ?_⟩
      intro n hn
      have hNn : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hNn
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hbound : 1 / ((n : ℝ) + 1) ≤ δ :=
        (div_le_iff₀ hden).2 (by nlinarith [h1, hδ])
      intro x hx
      exact le_trans (hP n x hx) hbound
    -- Choose tags for the lower and upper sums; their Riemann sums tend to the integral.
    obtain ⟨s, t, hchoices, hlow, hupp⟩ :=
      t6_3_2 a b hab f hf P hPmesh
    have hslim : Lim (fun n => riemannSum f (P n) (s n)) I :=
      h P s hPmesh (fun n => (hchoices n).1)
    have htl : Lim (fun n => riemannSum f (P n) (t n)) I :=
      h P t hPmesh (fun n => (hchoices n).2)
    -- By uniqueness of limits, the lower and upper integrals both equal I.
    have hlowI : lowerInt a b f = I := t2_2_6 _ _ _ hlow hslim
    have huppI : upperInt a b f = I := t2_2_6 _ _ _ hupp htl
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · exact hlowI.trans huppI.symm
    · unfold integral
      exact hlowI
end P_t6_3_3
alias t6_3_3 := P_t6_3_3.t6_3_3

/- 6.4.1a: The integral of a sum -/
namespace P_t6_4_1a
theorem t6_4_1a (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) : Integrable a b (fun x => f x + g x) ∧ integral a b (fun x => f x + g x) = integral a b f + integral a b g := by
  -- Extract bounds for each function on the interval.
  rcases hf.1 with ⟨Kf, hKf⟩
  rcases hg.1 with ⟨Kg, hKg⟩
  -- The sum is bounded by the sum of the two bounds.
  have hsumBdd : BddOn a b (fun x => f x + g x) := by
    refine ⟨Kf + Kg, ?_⟩
    intro x hx
    calc
      |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ Kf + Kg := add_le_add (hKf x hx) (hKg x hx)
  -- Apply the Riemann-sum characterization to the sum function.
  refine (t6_3_3 a b hab (fun x => f x + g x) hsumBdd
    (integral a b f + integral a b g)).2 ?_
  intro P t hmesh ht
  -- The Riemann sums for each integrable function converge to its integral.
  have hlimf : Lim (fun n => riemannSum f (P n) (t n)) (integral a b f) :=
    (t6_3_3 a b hab f hf.1 (integral a b f)).1 ⟨hf, rfl⟩ P t hmesh ht
  have hlimg : Lim (fun n => riemannSum g (P n) (t n)) (integral a b g) :=
    (t6_3_3 a b hab g hg.1 (integral a b g)).1 ⟨hg, rfl⟩ P t hmesh ht
  -- The sum of those Riemann sums converges to the sum of the integrals.
  have hlimSum :
      Lim (fun n => riemannSum f (P n) (t n) + riemannSum g (P n) (t n))
        (integral a b f + integral a b g) :=
    t2_6_1 _ _ _ _ hlimf hlimg
  -- Linearity of the finite sums identifies these with the Riemann sums of f + g.
  simpa [riemannSum, add_mul, Finset.sum_add_distrib] using hlimSum
end P_t6_4_1a
alias t6_4_1a := P_t6_4_1a.t6_4_1a

/- 6.4.1b: The integral of a multiple -/
namespace P_t6_4_1b
theorem t6_4_1b (a b c : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) : Integrable a b (fun x => c * f x) ∧ integral a b (fun x => c * f x) = c * integral a b f := by
  -- The scaled function is bounded on the interval.
  have hbounded : BddOn a b (fun x => c * f x) := by
    rcases hf.1 with ⟨K, hK⟩
    refine ⟨|c| * K, ?_⟩
    intro x hx
    calc
      |c * f x| = |c| * |f x| := abs_mul c (f x)
      _ ≤ |c| * K := mul_le_mul_of_nonneg_left (hK x hx) (abs_nonneg c)

  -- The original Riemann sums converge to the integral of the original function.
  have horiginal :
      ∀ (P : ℕ → Partition a b) (t : ℕ → ℝ → ℝ),
        MeshToZero P → (∀ n, IsChoice (P n) (t n)) →
          Lim (fun n => riemannSum f (P n) (t n)) (integral a b f) := by
    intro P t hmesh hchoice
    exact
      (t6_3_3 a b hab f hf.1 (integral a b f)).mp ⟨hf, rfl⟩ P t hmesh hchoice

  -- The constant zero sequence converges to zero.
  have hzero : Lim (fun _ : ℕ => (0 : ℝ)) 0 := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro n hn
    simpa using hε

  -- The scaled Riemann sums converge to the scaled integral.
  have hscaled :
      ∀ (P : ℕ → Partition a b) (t : ℕ → ℝ → ℝ),
        MeshToZero P → (∀ n, IsChoice (P n) (t n)) →
          Lim (fun n => riemannSum (fun x => c * f x) (P n) (t n))
            (c * integral a b f) := by
    intro P t hmesh hchoice
    have hlim := horiginal P t hmesh hchoice
    have hcomb :=
      t2_6_3
        (fun n => riemannSum f (P n) (t n))
        (fun _ => (0 : ℝ))
        (integral a b f) 0 c 0 hlim hzero
    have hsum (n : ℕ) :
        riemannSum (fun x => c * f x) (P n) (t n) =
          c * riemannSum f (P n) (t n) := by
      simp [riemannSum, mul_assoc, ← Finset.mul_sum]
    simpa [hsum, mul_zero, add_zero] using hcomb

  -- Apply the Riemann-sum characterization to the scaled function.
  have hresult :
      Integrable a b (fun x => c * f x) ∧
        integral a b (fun x => c * f x) = c * integral a b f := by
    apply
      (t6_3_3 a b hab (fun x => c * f x) hbounded
        (c * integral a b f)).mpr
    exact hscaled

  exact hresult
end P_t6_4_1b
alias t6_4_1b := P_t6_4_1b.t6_4_1b

/- 6.4.3a: Oscillation of a combination on a set -/
namespace P_t6_4_3a
theorem t6_4_3a (s : Set ℝ) (hs : s.Nonempty) (f g h : ℝ → ℝ) (K A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∀ t ∈ s, |f t| ≤ K) (hg : ∀ t ∈ s, |g t| ≤ K) (H : ∀ u ∈ s, ∀ v ∈ s, h u - h v ≤ A * |f u - f v| + B * |g u - g v|) : sSup (h '' s) - sInf (h '' s) ≤ A * (sSup (f '' s) - sInf (f '' s)) + B * (sSup (g '' s) - sInf (g '' s)) := by
  -- The image of f is bounded above by K.
  have hfub : BddAbove (f '' s) := by
    refine ⟨K, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact (abs_le.mp (hf t ht)).2
  -- The image of f is bounded below by -K.
  have hflb : BddBelow (f '' s) := by
    refine ⟨-K, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact (abs_le.mp (hf t ht)).1
  -- The image of g is bounded above by K.
  have hgub : BddAbove (g '' s) := by
    refine ⟨K, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact (abs_le.mp (hg t ht)).2
  -- The image of g is bounded below by -K.
  have hglb : BddBelow (g '' s) := by
    refine ⟨-K, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact (abs_le.mp (hg t ht)).1
  -- Any two values of f differ by at most the width of its image.
  have hfdiff (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) :
      |f u - f v| ≤ sSup (f '' s) - sInf (f '' s) := by
    apply abs_le.mpr
    constructor
    · have h1 : f v ≤ sSup (f '' s) := le_csSup hfub ⟨v, hv, rfl⟩
      have h2 : sInf (f '' s) ≤ f u := csInf_le hflb ⟨u, hu, rfl⟩
      linarith
    · have h1 : f u ≤ sSup (f '' s) := le_csSup hfub ⟨u, hu, rfl⟩
      have h2 : sInf (f '' s) ≤ f v := csInf_le hflb ⟨v, hv, rfl⟩
      linarith
  -- Any two values of g differ by at most the width of its image.
  have hgdiff (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) :
      |g u - g v| ≤ sSup (g '' s) - sInf (g '' s) := by
    apply abs_le.mpr
    constructor
    · have h1 : g v ≤ sSup (g '' s) := le_csSup hgub ⟨v, hv, rfl⟩
      have h2 : sInf (g '' s) ≤ g u := csInf_le hglb ⟨u, hu, rfl⟩
      linarith
    · have h1 : g u ≤ sSup (g '' s) := le_csSup hgub ⟨u, hu, rfl⟩
      have h2 : sInf (g '' s) ≤ g v := csInf_le hglb ⟨v, hv, rfl⟩
      linarith
  -- So for all u, v in s, h u is at most h v plus the proposed bound.
  have hdiff (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) :
      h u ≤ h v + (A * (sSup (f '' s) - sInf (f '' s)) + B * (sSup (g '' s) - sInf (g '' s))) := by
    have hfa := mul_le_mul_of_nonneg_left (hfdiff u v hu hv) hA
    have hgb := mul_le_mul_of_nonneg_left (hgdiff u v hu hv) hB
    have hbound := H u hu v hv
    linarith
  -- The supremum of h over s is at most h v plus the bound, for each v in s.
  have hsup (v : ℝ) (hv : v ∈ s) :
      sSup (h '' s) ≤ h v + (A * (sSup (f '' s) - sInf (f '' s)) + B * (sSup (g '' s) - sInf (g '' s))) := by
    apply csSup_le (hs.image h)
    rintro y ⟨u, hu, rfl⟩
    exact hdiff u v hu hv
  -- Subtracting the bound from the supremum gives a lower bound for the infimum.
  have hlow : sSup (h '' s) - (A * (sSup (f '' s) - sInf (f '' s)) + B * (sSup (g '' s) - sInf (g '' s))) ≤ sInf (h '' s) := by
    apply le_csInf (hs.image h)
    rintro y ⟨v, hv, rfl⟩
    have hsv := hsup v hv
    linarith
  -- Rearrange to get the oscillation inequality.
  linarith
end P_t6_4_3a
alias t6_4_3a := P_t6_4_3a.t6_4_3a

/- 6.4.3b: Difference of the Darboux sums of a combination -/
namespace P_t6_4_3b
theorem t6_4_3b (a b A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (f g h : ℝ → ℝ) (hf : BddOn a b f) (hg : BddOn a b g) (H : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, h u - h v ≤ A * |f u - f v| + B * |g u - g v|) (P : Partition a b) : upperSum h P - lowerSum h P ≤ A * (upperSum f P - lowerSum f P) + B * (upperSum g P - lowerSum g P) := by
  -- Rewrite the difference of sums and distribute the coefficients.
  simp only [upperSum, lowerSum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  -- It suffices to prove the inequality on each partition interval.
  apply Finset.sum_le_sum
  intro x hx
  -- Extract the point of the partition and the facts about the next point.
  have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
  obtain ⟨hnmem, hlt, hnle, hnext⟩ := t6_0_1 a b P x hx
  -- The interval [x, next x] has positive length.
  have hlen : 0 < P.next x - x := by
    linarith
  -- The interval [x, next x] is nonempty.
  have hs : (Set.Icc x (P.next x)).Nonempty :=
    ⟨x, ⟨le_rfl, le_of_lt hlt⟩⟩
  -- The interval [x, next x] lies inside [a, b].
  have hsub : ∀ y ∈ Set.Icc x (P.next x), y ∈ Set.Icc a b := by
    intro y hy
    have hax : a ≤ x := (P.subset x hxmem).1
    exact ⟨le_trans hax hy.1, le_trans hy.2 hnle⟩
  -- Extract the uniform bounds of f and g.
  obtain ⟨K₁, hK₁⟩ := hf
  obtain ⟨K₂, hK₂⟩ := hg
  -- Both functions are bounded by max K₁ K₂ on the interval.
  have hfS : ∀ t ∈ Set.Icc x (P.next x), |f t| ≤ max K₁ K₂ := by
    intro t ht
    exact le_trans (hK₁ t (hsub t ht)) (le_max_left K₁ K₂)
  have hgS : ∀ t ∈ Set.Icc x (P.next x), |g t| ≤ max K₁ K₂ := by
    intro t ht
    exact le_trans (hK₂ t (hsub t ht)) (le_max_right K₁ K₂)
  -- The oscillation of h on the interval is bounded by the oscillations of f and g.
  have hosc :
      sSup (h '' Set.Icc x (P.next x)) - sInf (h '' Set.Icc x (P.next x)) ≤
        A * (sSup (f '' Set.Icc x (P.next x)) - sInf (f '' Set.Icc x (P.next x))) +
        B * (sSup (g '' Set.Icc x (P.next x)) - sInf (g '' Set.Icc x (P.next x))) :=
    t6_4_3a (Set.Icc x (P.next x)) hs f g h (max K₁ K₂) A B hA hB hfS hgS
      (fun u hu v hv => H u (hsub u hu) v (hsub v hv))
  -- Multiply the oscillation inequality by the positive interval length.
  have key := mul_le_mul_of_nonneg_right hosc (le_of_lt hlen)
  -- Expand the products and conclude the term-wise inequality.
  nlinarith [key]
end P_t6_4_3b
alias t6_4_3b := P_t6_4_3b.t6_4_3b

/- 6.4.3c: One partition for two integrable functions -/
namespace P_t6_4_3c
theorem t6_4_3c (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) (ε : ℝ) (hε : 0 < ε) : ∃ P : Partition a b, upperSum f P - lowerSum f P < ε ∧ upperSum g P - lowerSum g P < ε := by
  -- Obtain a partition with a small Darboux gap for f.
  obtain ⟨P1, hP1⟩ := ((t6_1_7 a b hab f hf.1).mp hf) ε hε
  -- Obtain a partition with a small Darboux gap for g.
  obtain ⟨P2, hP2⟩ := ((t6_1_7 a b hab g hg.1).mp hg) ε hε
  -- Form the common refinement from the union of their point sets.
  let R : Partition a b := {
    points := P1.points ∪ P2.points
    left_mem := Finset.mem_union.mpr (Or.inl P1.left_mem)
    right_mem := Finset.mem_union.mpr (Or.inl P1.right_mem)
    subset := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact P1.subset x hx
      · exact P2.subset x hx
  }
  -- The refinement has no larger gap for f than P1.
  have hmonoF := t6_1_1b a b f hf.1 P1 R (by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx))
  -- The refinement has no larger gap for g than P2.
  have hmonoG := t6_1_1b a b g hg.1 P2 R (by
    intro x hx
    exact Finset.mem_union.mpr (Or.inr hx))
  -- The gap for f on R is bounded by the gap on P1.
  have hgapF : upperSum f R - lowerSum f R ≤ upperSum f P1 - lowerSum f P1 := by
    linarith [hmonoF.1, hmonoF.2.2]
  -- The gap for g on R is bounded by the gap on P2.
  have hgapG : upperSum g R - lowerSum g R ≤ upperSum g P2 - lowerSum g P2 := by
    linarith [hmonoG.1, hmonoG.2.2]
  -- Both gaps on the common refinement are less than epsilon.
  have hfinalF : upperSum f R - lowerSum f R < ε := by
    linarith [hgapF, hP1]
  have hfinalG : upperSum g R - lowerSum g R < ε := by
    linarith [hgapG, hP2]
  exact ⟨R, hfinalF, hfinalG⟩
end P_t6_4_3c
alias t6_4_3c := P_t6_4_3c.t6_4_3c

/- 6.4.3: Products of integrable functions -/
namespace P_t6_4_3
theorem t6_4_3 (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) : Integrable a b (fun x => f x * g x) := by
  -- Extract the bounds of f and g on [a, b].
  obtain ⟨Kf, hKf⟩ := hf.1
  obtain ⟨Kg, hKg⟩ := hg.1
  -- Each bound is nonnegative, since the interval contains a.
  have hKf0 : 0 ≤ Kf := le_trans (abs_nonneg _) (hKf a ⟨le_rfl, hab⟩)
  have hKg0 : 0 ≤ Kg := le_trans (abs_nonneg _) (hKg a ⟨le_rfl, hab⟩)
  -- A single nonnegative bound K for both |f| and |g| on [a, b].
  obtain ⟨K, hK, hboundf, hboundg⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ (∀ x ∈ Set.Icc a b, |f x| ≤ K) ∧ (∀ x ∈ Set.Icc a b, |g x| ≤ K) :=
    ⟨Kf + Kg, by linarith, fun x hx => by linarith [hKf x hx],
      fun x hx => by linarith [hKg x hx]⟩
  -- The product is bounded on [a, b] by K * K.
  have hprod : BddOn a b (fun x => f x * g x) := by
    refine ⟨K * K, ?_⟩
    intro x hx
    show |f x * g x| ≤ K * K
    have hfx := hboundf x hx
    have hgx := hboundg x hx
    rw [abs_mul]
    exact mul_le_mul hfx hgx (abs_nonneg _) hK
  -- The difference of product values is controlled by the differences of the factors.
  have hvariation :
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
        (fun x => f x * g x) u - (fun x => f x * g x) v ≤
          K * |f u - f v| + K * |g u - g v| := by
    intro u hu v hv
    have hgu := hboundg u hu
    have hfv := hboundf v hv
    have hterm1 : g u * (f u - f v) ≤ K * |f u - f v| := by
      calc
        g u * (f u - f v) ≤ |g u * (f u - f v)| := le_abs_self _
        _ = |g u| * |f u - f v| := abs_mul _ _
        _ ≤ K * |f u - f v| := mul_le_mul_of_nonneg_right hgu (abs_nonneg _)
    have hterm2 : f v * (g u - g v) ≤ K * |g u - g v| := by
      calc
        f v * (g u - g v) ≤ |f v * (g u - g v)| := le_abs_self _
        _ = |f v| * |g u - g v| := abs_mul _ _
        _ ≤ K * |g u - g v| := mul_le_mul_of_nonneg_right hfv (abs_nonneg _)
    calc
      (fun x => f x * g x) u - (fun x => f x * g x) v
          = g u * (f u - f v) + f v * (g u - g v) := by ring
      _ ≤ K * |f u - f v| + K * |g u - g v| := add_le_add hterm1 hterm2
  -- Every positive tolerance is achieved by some partition for the product.
  have hcrit : ∀ ε > 0, ∃ P : Partition a b,
      upperSum (fun x => f x * g x) P - lowerSum (fun x => f x * g x) P < ε := by
    intro ε hε
    -- Choose the tolerance δ= ε / (2K + 1) for the factors.
    have hden : 0 < 2 * K + 1 := by linarith
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (2 * K + 1) := ⟨_, rfl⟩
    have hδpos : 0 < δ := by
      rw [hδdef]
      exact div_pos hε hden
    have hδmul : δ * (2 * K + 1) = ε := by
      rw [hδdef]
      have hne : 2 * K + 1 ≠ 0 := hden.ne'
      field_simp
    -- Partition that is fine enough for both f and g.
    obtain ⟨P, hPf, hPg⟩ := t6_4_3c a b hab f g hf hg δ hδpos
    have hPf' : K * (upperSum f P - lowerSum f P) ≤ K * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hPf) hK
    have hPg' : K * (upperSum g P - lowerSum g P) ≤ K * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hPg) hK
    -- The product gap is at most 2 K δ.
    have hgap :
        upperSum (fun x => f x * g x) P - lowerSum (fun x => f x * g x) P
          ≤ 2 * K * δ := by
      calc
        upperSum (fun x => f x * g x) P - lowerSum (fun x => f x * g x) P
            ≤ K * (upperSum f P - lowerSum f P) +
                K * (upperSum g P - lowerSum g P) :=
              t6_4_3b a b K K hK hK f g (fun x => f x * g x) hf.1 hg.1 hvariation P
        _ ≤ K * δ + K * δ := add_le_add hPf' hPg'
        _ = 2 * K * δ := by ring
    -- Since δ (2K + 1) = ε and δ > 0, we get 2 K δ < ε.
    have hsmall : 2 * K * δ < ε := by
      nlinarith [hδmul, hδpos]
    exact ⟨P, lt_of_le_of_lt hgap hsmall⟩
  -- Apply the Darboux criterion to the bounded product.
  exact (t6_1_7 a b hab (fun x => f x * g x) hprod).2 hcrit
end P_t6_4_3
alias t6_4_3 := P_t6_4_3.t6_4_3

/- 6.4.5a: Joining two partitions -/
namespace P_t6_4_5a
theorem t6_4_5a (a b c : ℝ) (hac : a < c) (hcb : c < b) (P : Partition a c) (Q : Partition c b) : ∃ R : Partition a b, R.points = P.points ∪ Q.points ∧ ∀ F : ℝ → ℝ → ℝ, ∑ x ∈ R.points.erase b, F x (R.next x) = ∑ x ∈ P.points.erase c, F x (P.next x) + ∑ x ∈ Q.points.erase b, F x (Q.next x) := by
  -- Build the joined partition R with points P.points ∪ Q.points.
  have hex : ∃ R : Partition a b, R.points = P.points ∪ Q.points :=
    ⟨{ points := P.points ∪ Q.points
       left_mem := Finset.mem_union.mpr (Or.inl P.left_mem)
       right_mem := Finset.mem_union.mpr (Or.inr Q.right_mem)
       subset := by
         intro x hx
         rcases Finset.mem_union.mp hx with hp | hq
         · exact ⟨(P.subset x hp).1, le_trans (P.subset x hp).2 hcb.le⟩
         · exact ⟨le_trans hac.le (Q.subset x hq).1, (Q.subset x hq).2⟩ }, rfl⟩
  obtain ⟨R, hR⟩ := hex
  -- Membership in R.points is membership in P or Q.
  have hmemR : ∀ x, x ∈ R.points ↔ (x ∈ P.points ∨ x ∈ Q.points) := by
    intro x
    rw [hR, Finset.mem_union]
  refine ⟨R, hR, ?_⟩
  intro F
  -- The erased points of R split as P's points below c and Q's points from c on.
  have hdecomp : R.points.erase b = (P.points.erase c) ∪ (Q.points.erase b) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, hmemR]
    constructor
    · rintro ⟨hxb, hp | hq⟩
      · by_cases hxc : x = c
        · right
          refine ⟨hxb, ?_⟩
          rw [hxc]
          exact Q.left_mem
        · left
          exact ⟨hxc, hp⟩
      · right
        exact ⟨hxb, hq⟩
    · rintro (⟨hxc, hp⟩ | ⟨hxb, hq⟩)
      · refine ⟨fun h => ?_, Or.inl hp⟩
        linarith [(P.subset x hp).2]
      · exact ⟨hxb, Or.inr hq⟩
  -- The two pieces are disjoint.
  have hdis : Disjoint (P.points.erase c) (Q.points.erase b) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_erase] at hxA hxB
    have h1 : x ≤ c := (P.subset x hxA.2).2
    have h2 : c ≤ x := (Q.subset x hxB.2).1
    exact hxA.1 (le_antisymm h1 h2)
  -- Below c, the next point in R is the next point in P.
  have hnextP : ∀ x ∈ P.points.erase c, R.next x = P.next x := by
    intro x hx
    obtain ⟨hxc, hxP⟩ := Finset.mem_erase.mp hx
    have hxlt : x < c := lt_of_le_of_ne (P.subset x hxP).2 hxc
    have hxb : x ≠ b := by
      intro h
      linarith
    have hxR : x ∈ R.points.erase b :=
      Finset.mem_erase.mpr ⟨hxb, (hmemR x).mpr (Or.inl hxP)⟩
    obtain ⟨hPm, hPlt, hPle, hPmin⟩ := t6_0_1 a c P x hx
    obtain ⟨hRm, hRlt, _, hRmin⟩ := t6_0_1 a b R x hxR
    -- R.next x is at most P.next x, since P.next x lies in R.
    have h1 : R.next x ≤ P.next x :=
      hRmin (P.next x) ((hmemR _).mpr (Or.inl hPm)) hPlt
    -- P.next x is at most R.next x, by cases on where R.next x lies.
    have h2 : P.next x ≤ R.next x := by
      rcases (hmemR _).mp hRm with hRP | hRQ
      · exact hPmin _ hRP hRlt
      · have hcR : c ≤ R.next x := (Q.subset _ hRQ).1
        linarith
    exact le_antisymm h1 h2
  -- From c on, the next point in R is the next point in Q.
  have hnextQ : ∀ x ∈ Q.points.erase b, R.next x = Q.next x := by
    intro x hx
    obtain ⟨hxb, hxQ⟩ := Finset.mem_erase.mp hx
    have hcx : c ≤ x := (Q.subset x hxQ).1
    have hxR : x ∈ R.points.erase b :=
      Finset.mem_erase.mpr ⟨hxb, (hmemR x).mpr (Or.inr hxQ)⟩
    obtain ⟨hQm, hQlt, hQle, hQmin⟩ := t6_0_1 c b Q x hx
    obtain ⟨hRm, hRlt, _, hRmin⟩ := t6_0_1 a b R x hxR
    -- R.next x is at most Q.next x, since Q.next x lies in R.
    have h1 : R.next x ≤ Q.next x :=
      hRmin _ ((hmemR _).mpr (Or.inr hQm)) hQlt
    -- Q.next x is at most R.next x; R.next x cannot lie in P, since that would be ≤ c ≤ x.
    have h2 : Q.next x ≤ R.next x := by
      rcases (hmemR _).mp hRm with hRP | hRQ
      · have hle : R.next x ≤ c := (P.subset _ hRP).2
        linarith
      · exact hQmin _ hRQ hRlt
    exact le_antisymm h1 h2
  -- Rewrite the sum over R into the two pieces and match the terms.
  have e1 : ∑ x ∈ P.points.erase c, F x (R.next x) = ∑ x ∈ P.points.erase c, F x (P.next x) :=
    Finset.sum_congr rfl (fun x hx => by rw [hnextP x hx])
  have e2 : ∑ x ∈ Q.points.erase b, F x (R.next x) = ∑ x ∈ Q.points.erase b, F x (Q.next x) :=
    Finset.sum_congr rfl (fun x hx => by rw [hnextQ x hx])
  rw [hdecomp, Finset.sum_union hdis, e1, e2]
end P_t6_4_5a
alias t6_4_5a := P_t6_4_5a.t6_4_5a

/- 6.4.5b: Splitting a partition at one of its points -/
namespace P_t6_4_5b
theorem t6_4_5b (a b c : ℝ) (hac : a < c) (hcb : c < b) (R : Partition a b) (hc : c ∈ R.points) : ∃ (P : Partition a c) (Q : Partition c b), ∀ F : ℝ → ℝ → ℝ, ∑ x ∈ R.points.erase b, F x (R.next x) = ∑ x ∈ P.points.erase c, F x (P.next x) + ∑ x ∈ Q.points.erase b, F x (Q.next x) := by
  classical
  -- The left piece: the points of R that are at most c.
  let P : Partition a c :=
    { points := R.points.filter (fun x => x ≤ c)
      left_mem := by
        exact Finset.mem_filter.mpr ⟨R.left_mem, le_of_lt hac⟩
      right_mem := by
        exact Finset.mem_filter.mpr ⟨hc, le_rfl⟩
      subset := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxR, hxc⟩
        exact ⟨(R.subset x hxR).1, hxc⟩ }
  -- The right piece: the points of R that are at least c.
  let Q : Partition c b :=
    { points := R.points.filter (fun x => c ≤ x)
      left_mem := by
        exact Finset.mem_filter.mpr ⟨hc, le_rfl⟩
      right_mem := by
        exact Finset.mem_filter.mpr ⟨R.right_mem, le_of_lt hcb⟩
      subset := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxR, hcx⟩
        exact ⟨hcx, (R.subset x hxR).2⟩ }
  -- The two filtered sets together recover all the partition points.
  have h_union : P.points ∪ Q.points = R.points := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
    · intro hx
      rcases le_total x c with hxc | hcx
      · exact Or.inl ⟨hx, hxc⟩
      · exact Or.inr ⟨hx, hcx⟩
  -- Gluing P and Q with the splitting axiom gives a partition R' of [a, b] with the sum identity.
  obtain ⟨R', hpts, hsum⟩ := t6_4_5a a b c hac hcb P Q
  -- R' has the same points as R.
  have hpoints : R'.points = R.points := by
    calc
      R'.points = P.points ∪ Q.points := hpts
      _ = R.points := h_union
  -- Two partitions of [a, b] with the same points give the same sums, since next depends only on the points.
  have key : ∀ (S T : Partition a b), S.points = T.points →
      ∀ F : ℝ → ℝ → ℝ, ∑ x ∈ S.points.erase b, F x (S.next x) = ∑ x ∈ T.points.erase b, F x (T.next x) := by
    intro S T h F
    simp only [Partition.next, h]
  refine ⟨P, Q, ?_⟩
  intro F
  -- Transfer the sum from R' to R, then apply the axiom's identity.
  exact (key R' R hpoints F).symm.trans (hsum F)
end P_t6_4_5b
alias t6_4_5b := P_t6_4_5b.t6_4_5b

/- 6.4.5c: Integrability on the two parts of an interval -/
namespace P_t6_4_5c
theorem t6_4_5c (a b c : ℝ) (hac : a < c) (hcb : c < b) (f : ℝ → ℝ) : Integrable a b f ↔ Integrable a c f ∧ Integrable c b f := by
  constructor
  · intro hab
    -- The function is bounded on [a, b], so it is bounded on both parts.
    have hbounded : BddOn a b f := hab.1
    have hbounded_left : BddOn a c f := by
      obtain ⟨K, hK⟩ := hbounded
      refine ⟨K, ?_⟩
      intro x hx
      exact hK x ⟨hx.1, le_trans hx.2 hcb.le⟩
    have hbounded_right : BddOn c b f := by
      obtain ⟨K, hK⟩ := hbounded
      refine ⟨K, ?_⟩
      intro x hx
      exact hK x ⟨le_trans hac.le hx.1, hx.2⟩
    -- Step 1: small upper-minus-lower gap on [a, b] (criterion from t6_1_7).
    have hcriterion : ∀ ε > 0, ∃ P : Partition a b, upperSum f P - lowerSum f P < ε :=
      (t6_1_7 a b (le_of_lt (lt_trans hac hcb)) f hbounded).1 hab
    -- Step 2: refine a partition of [a, b] by adding c, then split it at c.
    -- The gap of the two pieces adds up to the gap of the refinement, which is below ε.
    have hsplit_all : ∀ ε > 0, ∃ P' : Partition a c, ∃ Q' : Partition c b,
        (upperSum f P' - lowerSum f P') + (upperSum f Q' - lowerSum f Q') < ε := by
      intro ε hε
      obtain ⟨P, hP⟩ := hcriterion ε hε
      -- Build the refinement R = P ∪ {c}.
      obtain ⟨R, hRpts⟩ : ∃ R : Partition a b, R.points = insert c P.points :=
        ⟨{ points := insert c P.points
           left_mem := Finset.mem_insert_of_mem P.left_mem
           right_mem := Finset.mem_insert_of_mem P.right_mem
           subset := by
             intro x hx
             rcases Finset.mem_insert.mp hx with h | h
             · rw [h]
               exact ⟨hac.le, hcb.le⟩
             · exact P.subset x h }, rfl⟩
      have hcR : c ∈ R.points := by
        rw [hRpts]
        exact Finset.mem_insert_self c P.points
      have hsub : P.points ⊆ R.points := by
        intro x hx
        rw [hRpts]
        exact Finset.mem_insert_of_mem hx
      -- Split R at c into partitions of [a, c] and [c, b].
      obtain ⟨P', Q', hsplit⟩ := t6_4_5b a b c hac hcb R hcR
      -- The upper and lower sums add over the two pieces.
      have hup : upperSum f R = upperSum f P' + upperSum f Q' := by
        unfold upperSum
        exact hsplit (fun x y => sSup (f '' Set.Icc x y) * (y - x))
      have hlow : lowerSum f R = lowerSum f P' + lowerSum f Q' := by
        unfold lowerSum
        exact hsplit (fun x y => sInf (f '' Set.Icc x y) * (y - x))
      -- Refining P does not increase the gap.
      have hrefine := t6_1_1b a b f hbounded P R hsub
      obtain ⟨hlo, hmid, hup'⟩ := hrefine
      refine ⟨P', Q', ?_⟩
      linarith
    -- Step 3: each piece has a nonnegative gap, so each one is below ε.
    have hleft_criterion : ∀ ε > 0, ∃ P : Partition a c, upperSum f P - lowerSum f P < ε := by
      intro ε hε
      obtain ⟨P', Q', h⟩ := hsplit_all ε hε
      have hnonnegQ : 0 ≤ upperSum f Q' - lowerSum f Q' := by
        have h' := t6_1_1a c b f hbounded_right Q'
        linarith
      exact ⟨P', by linarith⟩
    have hright_criterion : ∀ ε > 0, ∃ Q : Partition c b, upperSum f Q - lowerSum f Q < ε := by
      intro ε hε
      obtain ⟨P', Q', h⟩ := hsplit_all ε hε
      have hnonnegP : 0 ≤ upperSum f P' - lowerSum f P' := by
        have h' := t6_1_1a a c f hbounded_left P'
        linarith
      exact ⟨Q', by linarith⟩
    -- Step 4: apply the criterion on each part.
    have hleft : Integrable a c f := (t6_1_7 a c hac.le f hbounded_left).2 hleft_criterion
    have hright : Integrable c b f := (t6_1_7 c b hcb.le f hbounded_right).2 hright_criterion
    exact ⟨hleft, hright⟩
  · rintro ⟨h1, h2⟩
    -- Each part satisfies the criterion.
    have hL := (t6_1_7 a c hac.le f h1.1).1 h1
    have hR := (t6_1_7 c b hcb.le f h2.1).1 h2
    -- f is bounded on [a, b] with bound max K1 K2.
    have hbdd : BddOn a b f := by
      obtain ⟨K1, hK1⟩ := h1.1
      obtain ⟨K2, hK2⟩ := h2.1
      refine ⟨max K1 K2, ?_⟩
      intro x hx
      rcases le_total x c with h | h
      · exact le_trans (hK1 x ⟨hx.1, h⟩) (le_max_left _ _)
      · exact le_trans (hK2 x ⟨h, hx.2⟩) (le_max_right _ _)
    refine (t6_1_7 a b (le_of_lt (lt_trans hac hcb)) f hbdd).2 ?_
    intro ε hε
    -- Take partitions of each part with gap below ε / 2.
    obtain ⟨P1, hP1⟩ := hL (ε / 2) (half_pos hε)
    obtain ⟨P2, hP2⟩ := hR (ε / 2) (half_pos hε)
    -- Join them into a partition of [a, b].
    obtain ⟨R, hRpts, hsplit⟩ := t6_4_5a a b c hac hcb P1 P2
    -- The sums add over the joined partition.
    have hup : upperSum f R = upperSum f P1 + upperSum f P2 := by
      unfold upperSum
      exact hsplit (fun x y => sSup (f '' Set.Icc x y) * (y - x))
    have hlow : lowerSum f R = lowerSum f P1 + lowerSum f P2 := by
      unfold lowerSum
      exact hsplit (fun x y => sInf (f '' Set.Icc x y) * (y - x))
    -- The gap of R is below ε / 2 + ε / 2 = ε.
    exact ⟨R, by linarith⟩
end P_t6_4_5c
alias t6_4_5c := P_t6_4_5c.t6_4_5c

/- 6.4.5: Additivity over intervals -/
namespace P_t6_4_5
theorem t6_4_5 (a b c : ℝ) (hac : a < c) (hcb : c < b) (f : ℝ → ℝ) : (Integrable a b f ↔ Integrable a c f ∧ Integrable c b f) ∧ (Integrable a b f → integral a b f = integral a c f + integral c b f) := by
  -- The integrability equivalence follows by splitting the interval.
  have hequiv : Integrable a b f ↔ Integrable a c f ∧ Integrable c b f :=
    t6_4_5c a b c hac hcb f
  refine ⟨hequiv, ?_⟩
  intro hwhole
  -- Integrability on the full interval gives integrability on each piece.
  have hparts : Integrable a c f ∧ Integrable c b f := hequiv.mp hwhole
  rcases hparts with ⟨hleft, hright⟩
  -- Construct partitions whose Darboux-sum gaps are arbitrarily small.
  have hclose : ∀ ε : ℝ, 0 < ε →
      |integral a b f - (integral a c f + integral c b f)| < ε := by
    intro ε hε
    -- Half of a positive tolerance is positive.
    have hε2 : 0 < ε / 2 := by
      linarith
    -- Choose a partition of the left interval with a small gap.
    have hPprop := (t6_1_7 a c hac.le f hleft.1).mp hleft
    obtain ⟨P, hP⟩ := hPprop (ε / 2) hε2
    -- Choose a partition of the right interval with a small gap.
    have hQprop := (t6_1_7 c b hcb.le f hright.1).mp hright
    obtain ⟨Q, hQ⟩ := hQprop (ε / 2) hε2
    -- Join the partitions into one partition of the full interval.
    obtain ⟨R, hpoints, hformula⟩ := t6_4_5a a b c hac hcb P Q
    -- The joined lower sum is the sum of the two lower sums.
    have hlow : lowerSum f R = lowerSum f P + lowerSum f Q := by
      simpa [lowerSum] using
        hformula (fun x y => sInf (f '' Set.Icc x y) * (y - x))
    -- The joined upper sum is the sum of the two upper sums.
    have hupper : upperSum f R = upperSum f P + upperSum f Q := by
      simpa [upperSum] using
        hformula (fun x y => sSup (f '' Set.Icc x y) * (y - x))
    -- The full partition has a gap smaller than the tolerance.
    have hwidth : upperSum f R - lowerSum f R < ε := by
      rw [hupper, hlow]
      linarith
    -- Lower sums on the full interval are bounded above by this upper sum.
    have hBA : BddAbove (Set.range (fun S : Partition a b => lowerSum f S)) := by
      refine ⟨upperSum f R, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 a b f hwhole.1 S R
    -- Upper sums on the full interval are bounded below by this lower sum.
    have hBB : BddBelow (Set.range (fun S : Partition a b => upperSum f S)) := by
      refine ⟨lowerSum f R, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 a b f hwhole.1 R S
    -- The lower integral is at least this lower sum.
    have hLR : lowerSum f R ≤ lowerInt a b f := by
      change lowerSum f R ≤ ⨆ S : Partition a b, lowerSum f S
      exact le_ciSup hBA R
    -- The upper integral is at most this upper sum.
    have hUR : upperInt a b f ≤ upperSum f R := by
      change (⨅ S : Partition a b, upperSum f S) ≤ upperSum f R
      exact ciInf_le hBB R
    -- These bounds apply to the full-interval integral.
    have hIlo : lowerSum f R ≤ integral a b f := by
      simpa [integral] using hLR
    have hIhi : integral a b f ≤ upperSum f R := by
      unfold integral
      rw [hwhole.2]
      exact hUR
    -- Lower sums on the left interval are bounded above by this upper sum.
    have hBAP : BddAbove (Set.range (fun S : Partition a c => lowerSum f S)) := by
      refine ⟨upperSum f P, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 a c f hleft.1 S P
    -- Upper sums on the left interval are bounded below by this lower sum.
    have hBBP : BddBelow (Set.range (fun S : Partition a c => upperSum f S)) := by
      refine ⟨lowerSum f P, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 a c f hleft.1 P S
    -- The left lower integral is at least this lower sum.
    have hLP : lowerSum f P ≤ lowerInt a c f := by
      change lowerSum f P ≤ ⨆ S : Partition a c, lowerSum f S
      exact le_ciSup hBAP P
    -- The left upper integral is at most this upper sum.
    have hUP : upperInt a c f ≤ upperSum f P := by
      change (⨅ S : Partition a c, upperSum f S) ≤ upperSum f P
      exact ciInf_le hBBP P
    -- These bounds apply to the left-interval integral.
    have hJlo : lowerSum f P ≤ integral a c f := by
      simpa [integral] using hLP
    have hJhi : integral a c f ≤ upperSum f P := by
      unfold integral
      rw [hleft.2]
      exact hUP
    -- Lower sums on the right interval are bounded above by this upper sum.
    have hBAQ : BddAbove (Set.range (fun S : Partition c b => lowerSum f S)) := by
      refine ⟨upperSum f Q, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 c b f hright.1 S Q
    -- Upper sums on the right interval are bounded below by this lower sum.
    have hBBQ : BddBelow (Set.range (fun S : Partition c b => upperSum f S)) := by
      refine ⟨lowerSum f Q, ?_⟩
      rintro y ⟨S, rfl⟩
      exact t6_1_3 c b f hright.1 Q S
    -- The right lower integral is at least this lower sum.
    have hLQ : lowerSum f Q ≤ lowerInt c b f := by
      change lowerSum f Q ≤ ⨆ S : Partition c b, lowerSum f S
      exact le_ciSup hBAQ Q
    -- The right upper integral is at most this upper sum.
    have hUQ : upperInt c b f ≤ upperSum f Q := by
      change (⨅ S : Partition c b, upperSum f S) ≤ upperSum f Q
      exact ciInf_le hBBQ Q
    -- These bounds apply to the right-interval integral.
    have hKlo : lowerSum f Q ≤ integral c b f := by
      simpa [integral] using hLQ
    have hKhi : integral c b f ≤ upperSum f Q := by
      unfold integral
      rw [hright.2]
      exact hUQ
    -- The sum of the three integral bounds lies within the full gap.
    rw [abs_lt]
    constructor <;> linarith
  -- If the integrals differed, their absolute difference would be positive.
  by_contra hne
  have hd : 0 < |integral a b f - (integral a c f + integral c b f)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have hh := hclose _ hd
  linarith
end P_t6_4_5
alias t6_4_5 := P_t6_4_5.t6_4_5

/- 6.4.5e: The integral over a single point -/
namespace P_t6_4_5e
theorem t6_4_5e (a : ℝ) (f : ℝ → ℝ) : Integrable a a f ∧ integral a a f = 0 := by
  -- A partition of the degenerate interval has only the point a.
  have hpoints : ∀ P : Partition a a, P.points = {a} := by
    intro P
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      exact le_antisymm (P.subset x hx).2 (P.subset x hx).1
    · intro hx
      subst x
      exact P.left_mem
  -- Both Darboux sums vanish for every partition.
  have hlower : ∀ P : Partition a a, lowerSum f P = 0 := by
    intro P
    simp [lowerSum, hpoints P]
  have hupper : ∀ P : Partition a a, upperSum f P = 0 := by
    intro P
    simp [upperSum, hpoints P]
  -- The partition consisting of a alone supplies a nonempty index type.
  let P₀ : Partition a a :=
    ⟨{a}, by simp, by simp, by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      exact ⟨le_rfl, le_rfl⟩⟩
  letI : Nonempty (Partition a a) := ⟨P₀⟩
  -- The lower and upper integrals are both zero.
  have hl : lowerInt a a f = 0 := by
    simp [lowerInt, hlower]
  have hu : upperInt a a f = 0 := by
    simp [upperInt, hupper]
  -- The function is bounded on the singleton interval.
  have hb : BddOn a a f := by
    refine ⟨|f a|, ?_⟩
    intro x hx
    rcases hx with ⟨hax, hxa⟩
    have hxa' : x = a := le_antisymm hxa hax
    simpa [hxa']
  constructor
  · exact ⟨hb, hl.trans hu.symm⟩
  · simpa [integral] using hl
end P_t6_4_5e
alias t6_4_5e := P_t6_4_5e.t6_4_5e

/- 6.4.5d: The integral over a part of the interval -/
namespace P_t6_4_5d
theorem t6_4_5d (a b : ℝ) (f : ℝ → ℝ) (hf : Integrable a b f) (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) : Integrable x y f ∧ integral a y f - integral a x f = integral x y f := by
  -- The function is integrable from a to y.
  have hAy : Integrable a y f := by
    by_cases hybEq : y = b
    · subst y
      exact hf
    · by_cases hyaEq : y = a
      · subst y
        exact (t6_4_5e a f).1
      · have hay : a < y := lt_of_le_of_ne (le_trans hax hxy) (Ne.symm hyaEq)
        have hybLt : y < b := lt_of_le_of_ne hyb hybEq
        exact ((t6_4_5 a b y hay hybLt f).1.mp hf).1
  by_cases hxaEq : x = a
  · subst x
    -- The degenerate interval from a to a has integral zero.
    have hzero : integral a a f = 0 := (t6_4_5e a f).2
    exact ⟨hAy, by linarith⟩
  · by_cases hxyEq : x = y
    · subst y
      -- The degenerate interval from x to x has integral zero.
      have hzero : integral x x f = 0 := (t6_4_5e x f).2
      exact ⟨(t6_4_5e x f).1, by linarith⟩
    · -- Split the interval from a to y at x.
      have haxLt : a < x := lt_of_le_of_ne hax (Ne.symm hxaEq)
      have hxyLt : x < y := lt_of_le_of_ne hxy hxyEq
      have hsplit := t6_4_5 a y x haxLt hxyLt f
      have hxyInt : Integrable x y f := (hsplit.1.mp hAy).2
      have hadd : integral a y f = integral a x f + integral x y f :=
        hsplit.2 hAy
      exact ⟨hxyInt, by linarith⟩
end P_t6_4_5d
alias t6_4_5d := P_t6_4_5d.t6_4_5d

/- 6.4.6: Monotonicity of the integral -/
namespace P_t6_4_6
lemma one_div_succ_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 / ((n:ℝ) + 1) ≤ δ := by
  -- Pick N larger than 1/δ, so every n ≥ N has n + 1 > 1/δ.
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 / δ < (n:ℝ) + 1 := by linarith
  -- Rewrite this as 1 < (n + 1) * δ, which gives 1 / (n + 1) ≤ δ.
  rw [div_lt_iff₀ hδ] at h1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma next_bounds {a b : ℝ} (P : Partition a b) (x : ℝ) (hx : x ∈ P.points.erase b) :
    x < b ∧ x ≤ P.next x ∧ P.next x ≤ b := by
  -- x is a partition point different from b, so x < b.
  have hmem : x ∈ P.points := Finset.mem_of_mem_erase hx
  have hne : x ≠ b := Finset.ne_of_mem_erase hx
  have hle : x ≤ b := (P.subset x hmem).2
  have hxb : x < b := lt_of_le_of_ne hle hne
  -- The set of later points is nonempty (it contains b) and bounded below by x.
  have hS : {y : ℝ | y ∈ P.points ∧ x < y}.Nonempty := ⟨b, P.right_mem, hxb⟩
  have hBdd : BddBelow {y : ℝ | y ∈ P.points ∧ x < y} :=
    ⟨x, fun y hy => le_of_lt hy.2⟩
  refine ⟨hxb, ?_, ?_⟩
  · -- The next point is at least x, since every later point exceeds x.
    unfold Partition.next
    exact le_csInf hS (fun y hy => le_of_lt hy.2)
  · -- The next point is at most b, since b is a later point.
    unfold Partition.next
    exact csInf_le hBdd ⟨P.right_mem, hxb⟩

theorem t6_4_6 (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) (h : ∀ x ∈ Set.Icc a b, g x ≤ f x) : integral a b g ≤ integral a b f := by
  -- Riemann sums of f and g converge to their integrals along any mesh-to-zero sequence.
  have hLf : ∀ (P : ℕ → Partition a b) (t : ℕ → ℝ → ℝ), MeshToZero P →
      (∀ n, IsChoice (P n) (t n)) → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        |riemannSum f (P n) (t n) - integral a b f| < ε :=
    fun P t hm hc => (t6_3_3 a b hab f hf.1 (integral a b f)).mp ⟨hf, rfl⟩ P t hm hc
  have hLg : ∀ (P : ℕ → Partition a b) (t : ℕ → ℝ → ℝ), MeshToZero P →
      (∀ n, IsChoice (P n) (t n)) → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        |riemannSum g (P n) (t n) - integral a b g| < ε :=
    fun P t hm hc => (t6_3_3 a b hab g hg.1 (integral a b g)).mp ⟨hg, rfl⟩ P t hm hc
  -- Choose partitions P n with mesh at most 1/(n+1), from t6_0_4.
  have hpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  choose P hP using fun n : ℕ => t6_0_4 a b hab _ (hpos n)
  -- The mesh of P n tends to zero.
  have hmesh : MeshToZero P := by
    unfold MeshToZero
    intro δ hδ
    obtain ⟨N, hN⟩ := one_div_succ_le δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hp := hP n
    unfold Partition.MeshLe at hp ⊢
    intro x hx
    linarith [hp x hx, hN n hn]
  -- Use the left endpoint of each step as the intermediate point.
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ → ℝ, ∀ n x, T n x = x := ⟨fun _ x => x, fun _ _ => rfl⟩
  have hch : ∀ n, IsChoice (P n) (T n) := by
    intro n
    unfold IsChoice
    intro x hx
    obtain ⟨_, h1, _⟩ := next_bounds (P n) x hx
    rw [hT]
    exact ⟨le_refl x, h1⟩
  -- Each Riemann sum of g is at most the corresponding sum for f, since g ≤ f on [a, b].
  have hcmp : ∀ n, riemannSum g (P n) (T n) ≤ riemannSum f (P n) (T n) := by
    intro n
    unfold riemannSum
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hxb, h1, _⟩ := next_bounds (P n) x hx
    have hmem : x ∈ (P n).points := Finset.mem_of_mem_erase hx
    have hxI : x ∈ Set.Icc a b := ⟨((P n).subset x hmem).1, le_of_lt hxb⟩
    have hgf : g x ≤ f x := h x hxI
    have hlen : 0 ≤ (P n).next x - x := sub_nonneg.mpr h1
    rw [hT]
    exact mul_le_mul_of_nonneg_right hgf hlen
  -- Limit argument: if integral f were smaller than integral g, the sums could not keep this order.
  by_contra hcon
  push_neg at hcon
  -- Take ε = (∫g − ∫f)/2, which is positive under the assumption hcon.
  have hε : 0 < (integral a b g - integral a b f) / 2 := by linarith
  obtain ⟨N1, hN1⟩ := hLf P T hmesh hch ((integral a b g - integral a b f) / 2) hε
  obtain ⟨N2, hN2⟩ := hLg P T hmesh hch ((integral a b g - integral a b f) / 2) hε
  -- At the index max N1 N2, both Riemann sums are within ε of their integrals.
  have key1 : |riemannSum f (P (max N1 N2)) (T (max N1 N2)) - integral a b f|
      < (integral a b g - integral a b f) / 2 := hN1 (max N1 N2) (le_max_left _ _)
  have key2 : |riemannSum g (P (max N1 N2)) (T (max N1 N2)) - integral a b g|
      < (integral a b g - integral a b f) / 2 := hN2 (max N1 N2) (le_max_right _ _)
  obtain ⟨k1, k2⟩ := abs_lt.mp key1
  obtain ⟨m1, m2⟩ := abs_lt.mp key2
  -- Riemann sum of g is at most that of f at the same index.
  have hc := hcmp (max N1 N2)
  linarith
end P_t6_4_6
alias t6_4_6 := P_t6_4_6.t6_4_6

/- 6.4.6a: The Darboux integral of a constant -/
namespace P_t6_4_6a
lemma t6_4_6a_const_image (x y c : ℝ) (hxy : x ≤ y) :
    (fun _ : ℝ => c) '' Set.Icc x y = {c} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨x, ⟨le_rfl, hxy⟩, rfl⟩

lemma t6_4_6a_aux (a b c : ℝ) (P : Partition a b) :
    lowerSum (fun _ => c) P = c * (b - a) ∧
      upperSum (fun _ => c) P = c * (b - a) := by
  -- The infimum of each constant image is c.
  have hlow : ∀ x ∈ P.points.erase b,
      sInf ((fun _ : ℝ => c) '' Set.Icc x (P.next x)) = c := by
    intro x hx
    have hn := t6_0_1 a b P x hx
    have himg := t6_4_6a_const_image x (P.next x) c (le_of_lt hn.2.1)
    simp only [himg, csInf_singleton]
  -- The supremum of each constant image is c.
  have hupp : ∀ x ∈ P.points.erase b,
      sSup ((fun _ : ℝ => c) '' Set.Icc x (P.next x)) = c := by
    intro x hx
    have hn := t6_0_1 a b P x hx
    have himg := t6_4_6a_const_image x (P.next x) c (le_of_lt hn.2.1)
    simp only [himg, csSup_singleton]
  -- The sum of the lengths of the subintervals is b - a.
  have hlen : ∑ x ∈ P.points.erase b, (P.next x - x) = b - a :=
    t6_0_2 a b P (fun x => x)
  -- The lower sum is c times the sum of the interval lengths.
  have hls : lowerSum (fun _ => c) P = c * (b - a) := by
    calc
      lowerSum (fun _ => c) P =
          ∑ x ∈ P.points.erase b, c * (P.next x - x) := by
        unfold lowerSum
        apply Finset.sum_congr rfl
        intro x hx
        rw [hlow x hx]
      _ = c * (b - a) := by
        rw [← Finset.mul_sum, hlen]
  -- The upper sum is c times the sum of the interval lengths.
  have hus : upperSum (fun _ => c) P = c * (b - a) := by
    calc
      upperSum (fun _ => c) P =
          ∑ x ∈ P.points.erase b, c * (P.next x - x) := by
        unfold upperSum
        apply Finset.sum_congr rfl
        intro x hx
        rw [hupp x hx]
      _ = c * (b - a) := by
        rw [← Finset.mul_sum, hlen]
  exact ⟨hls, hus⟩

theorem t6_4_6a (a b c : ℝ) (hab : a ≤ b) : Integrable a b (fun _ => c) ∧ integral a b (fun _ => c) = c * (b - a) := by
  -- Choose a partition to ensure the family of partitions is nonempty.
  let Q : Partition a b :=
    ⟨{a, b}, by simp, by simp, by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | h
      · exact ⟨le_rfl, hab⟩
      · subst x
        exact ⟨hab, le_rfl⟩⟩
  letI : Nonempty (Partition a b) := ⟨Q⟩
  -- Every lower sum has the same value c * (b - a).
  have hP : ∀ P : Partition a b, lowerSum (fun _ => c) P = c * (b - a) :=
    fun P => (t6_4_6a_aux a b c P).1
  -- Every upper sum has the same value c * (b - a).
  have hU : ∀ P : Partition a b, upperSum (fun _ => c) P = c * (b - a) :=
    fun P => (t6_4_6a_aux a b c P).2
  -- The lower integral is the supremum of a constant family, hence c * (b - a).
  have hLI : lowerInt a b (fun _ => c) = c * (b - a) := by
    unfold lowerInt
    simp only [hP, ciSup_const]
  -- The upper integral is the infimum of a constant family, hence c * (b - a).
  have hUI : upperInt a b (fun _ => c) = c * (b - a) := by
    unfold upperInt
    simp only [hU, ciInf_const]
  -- The constant function is bounded on the interval.
  have hbounded : BddOn a b (fun _ => c) := by
    refine ⟨|c|, ?_⟩
    intro x hx
    exact le_rfl
  -- The lower and upper integrals agree.
  have hintegrable : Integrable a b (fun _ => c) :=
    ⟨hbounded, hLI.trans hUI.symm⟩
  constructor
  · exact hintegrable
  · change lowerInt a b (fun _ => c) = c * (b - a)
    exact hLI
end P_t6_4_6a
alias t6_4_6a := P_t6_4_6a.t6_4_6a

/- 6.4.6b: Bounds for the integral -/
namespace P_t6_4_6b
theorem t6_4_6b (a b m M : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) (h : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) : m * (b - a) ≤ integral a b f ∧ integral a b f ≤ M * (b - a) := by
  -- The constant function with value m is integrable.
  have hm : Integrable a b (fun _ : ℝ => m) := (t6_4_6a a b m hab).1
  -- The constant function with value M is integrable.
  have hM : Integrable a b (fun _ : ℝ => M) := (t6_4_6a a b M hab).1
  -- The constant m lies below f, so the integral of m is at most the integral of f.
  have hlow : integral a b (fun _ : ℝ => m) ≤ integral a b f :=
    t6_4_6 a b hab f (fun _ : ℝ => m) hf hm (fun x hx => (h x hx).1)
  -- f lies below the constant M, so the integral of f is at most the integral of M.
  have hup : integral a b f ≤ integral a b (fun _ : ℝ => M) :=
    t6_4_6 a b hab (fun _ : ℝ => M) f hM hf (fun x hx => (h x hx).2)
  -- The integral of the constant m equals m times the interval length.
  have hmi : integral a b (fun _ : ℝ => m) = m * (b - a) :=
    (t6_4_6a a b m hab).2
  -- The integral of the constant M equals M times the interval length.
  have hMi : integral a b (fun _ : ℝ => M) = M * (b - a) :=
    (t6_4_6a a b M hab).2
  -- Combine the comparisons with the constant integrals to get both bounds.
  constructor
  · linarith [hlow, hmi]
  · linarith [hup, hMi]
end P_t6_4_6b
alias t6_4_6b := P_t6_4_6b.t6_4_6b

/- 6.4.8: The integral of the absolute value -/
namespace P_t6_4_8
theorem t6_4_8 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) : Integrable a b (fun x => |f x|) ∧ |integral a b f| ≤ integral a b (fun x => |f x|) := by
  -- The absolute value of f is bounded on the interval, by the same bound K as f.
  have hAbsBdd : BddOn a b (fun x => |f x|) := by
    obtain ⟨K, hK⟩ := hf.1
    refine ⟨K, ?_⟩
    intro x hx
    simpa [abs_abs] using hK x hx
  -- The oscillation of |f| is controlled by the oscillation of f: ||f u| - |f v|| ≤ |f u - f v|.
  have hvariation :
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
        |f u| - |f v| ≤ 1 * |f u - f v| + 0 * |f u - f v| := by
    intro u hu v hv
    calc
      |f u| - |f v| ≤ |f u - f v| := abs_sub_abs_le_abs_sub _ _
      _ = 1 * |f u - f v| + 0 * |f u - f v| := by ring
  -- Integrability of f gives partitions with arbitrarily small Darboux gaps.
  have hsmall :
      ∀ ε > 0, ∃ P : Partition a b, upperSum f P - lowerSum f P < ε :=
    (t6_1_7 a b hab f hf.1).1 hf
  -- The same partitions have small Darboux gaps for |f|, so |f| is integrable.
  have hAbsInt : Integrable a b (fun x => |f x|) := by
    apply (t6_1_7 a b hab (fun x => |f x|) hAbsBdd).2
    intro ε hε
    obtain ⟨P, hP⟩ := hsmall ε hε
    have hgap := t6_4_3b a b 1 0 (by norm_num) (by norm_num) f f (fun x => |f x|)
      hf.1 hf.1 hvariation P
    have hgap' :
        upperSum (fun x => |f x|) P - lowerSum (fun x => |f x|) P
          ≤ upperSum f P - lowerSum f P := by
      linarith [hgap]
    exact ⟨P, lt_of_le_of_lt hgap' hP⟩
  -- f is pointwise at most |f|, so the integral of f is at most the integral of |f|.
  have hupper : integral a b f ≤ integral a b (fun x => |f x|) :=
    t6_4_6 a b hab (fun x => |f x|) f hAbsInt hf
      (by
        intro x hx
        exact le_abs_self (f x))
  -- Scaling |f| by -1 gives an integrable function whose integral is -(integral of |f|).
  -- t6_4_1b also needs the hypothesis a ≤ b.
  have hscale := t6_4_1b a b (-1) hab (fun x => |f x|) hAbsInt
  -- -|f| is pointwise at most f, so the integral of -|f| is at most the integral of f.
  have hlower : integral a b (fun x => -1 * |f x|) ≤ integral a b f :=
    t6_4_6 a b hab f (fun x => -1 * |f x|) hf hscale.1
      (by
        intro x hx
        show -1 * |f x| ≤ f x
        have := neg_abs_le (f x)
        linarith)
  -- Combine the two bounds to get |integral of f| ≤ integral of |f|.
  refine ⟨hAbsInt, ?_⟩
  apply abs_le.mpr
  constructor
  · linarith [hscale.2, hlower]
  · linarith [hupper]
end P_t6_4_8
alias t6_4_8 := P_t6_4_8.t6_4_8

/- 6.5.1: Fundamental theorem of calculus I -/
namespace P_t6_5_1
theorem t6_5_1_contAt_mono (X Y : Set ℝ) (g : ℝ → ℝ) (x₀ : ℝ)
    (h : ContAt X g x₀) (hYX : Y ⊆ X) : ContAt Y g x₀ := by
  unfold ContAt at *
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hxd => H x (hYX hx) hxd⟩

theorem t6_5_1_hasDer_mono (X Y : Set ℝ) (g : ℝ → ℝ) (x₀ d : ℝ)
    (h : HasDer X g x₀ d) (hYX : Y ⊆ X) : HasDer Y g x₀ d := by
  unfold HasDer FunLim at *
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hxne hxd => H x (hYX hx) hxne hxd⟩

theorem t6_5_1 (a b : ℝ) (hab : a < b) (f F : ℝ → ℝ) (hf : Integrable a b f) (hF : ContOn (Set.Icc a b) F) (hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) F x (f x)) : integral a b f = F b - F a := by
  -- The boundedness witness controls the values of f on the interval.
  obtain ⟨K, hK⟩ := hf.1
  -- On every partition interval, the increment of F is squeezed between the lower and upper sum terms.
  have hparts : ∀ P : Partition a b,
      lowerSum f P ≤ F b - F a ∧ F b - F a ≤ upperSum f P := by
    intro P
    have hstep : ∀ x ∈ P.points.erase b,
        sInf (f '' Set.Icc x (P.next x)) * (P.next x - x) ≤
            F (P.next x) - F x ∧
        F (P.next x) - F x ≤
            sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) := by
      intro x hx
      -- Basic facts about the next partition point.
      obtain ⟨hnmem, hxn, hnb, hnext⟩ := t6_0_1 a b P x hx
      have hxmem : x ∈ P.points := (Finset.mem_erase.mp hx).2
      have hxab := P.subset x hxmem
      have hnab := P.subset (P.next x) hnmem
      have hpos : 0 < P.next x - x := sub_pos.mpr hxn
      have hne : P.next x - x ≠ 0 := hpos.ne'
      -- F is continuous on the subinterval [x, next x].
      have hcont : ContOn (Set.Icc x (P.next x)) F := by
        intro z hz
        exact t6_5_1_contAt_mono (Set.Icc a b) (Set.Icc x (P.next x)) F z
          (hF z ⟨le_trans hxab.1 hz.1, le_trans hz.2 hnab.2⟩)
          (Set.Icc_subset_Icc hxab.1 hnab.2)
      -- F has derivative f on the interior of the subinterval.
      have hderiv : ∀ z ∈ Set.Ioo x (P.next x),
          HasDer (Set.Icc x (P.next x)) F z (f z) := by
        intro z hz
        exact t6_5_1_hasDer_mono (Set.Icc a b) (Set.Icc x (P.next x)) F z (f z)
          (hd z ⟨lt_of_le_of_lt hxab.1 hz.1, lt_of_lt_of_le hz.2 hnab.2⟩)
          (Set.Icc_subset_Icc hxab.1 hnab.2)
      -- Mean value theorem: some ξ in the subinterval has f ξ equal to the average slope.
      obtain ⟨ξ, hξ, hmvt⟩ :=
        t4_3_4 x (P.next x) hxn F f hcont hderiv
      -- The value f ξ belongs to the image of the subinterval.
      have hξmem : f ξ ∈ f '' Set.Icc x (P.next x) :=
        ⟨ξ, ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩, rfl⟩
      -- The values of f on the subinterval are bounded below.
      have hbelow : BddBelow (f '' Set.Icc x (P.next x)) := by
        refine ⟨-K, ?_⟩
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        have hzab : z ∈ Set.Icc a b :=
          ⟨le_trans hxab.1 hz.1, le_trans hz.2 hnab.2⟩
        have hbound := hK z hzab
        linarith [neg_abs_le (f z)]
      -- The values of f on the subinterval are bounded above.
      have habove : BddAbove (f '' Set.Icc x (P.next x)) := by
        refine ⟨K, ?_⟩
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        have hzab : z ∈ Set.Icc a b :=
          ⟨le_trans hxab.1 hz.1, le_trans hz.2 hnab.2⟩
        have hbound := hK z hzab
        linarith [le_abs_self (f z)]
      -- Infimum and supremum bracket f ξ.
      have hinf : sInf (f '' Set.Icc x (P.next x)) ≤ f ξ :=
        csInf_le hbelow hξmem
      have hsup : f ξ ≤ sSup (f '' Set.Icc x (P.next x)) :=
        le_csSup habove hξmem
      -- The increment of F equals f ξ times the length of the subinterval.
      have hdiff : F (P.next x) - F x = f ξ * (P.next x - x) := by
        rw [hmvt]
        field_simp
      -- Lower bound for the increment of F on this subinterval.
      have hlo : sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)
          ≤ F (P.next x) - F x := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right hinf hpos.le
      -- Upper bound for the increment of F on this subinterval.
      have hup : F (P.next x) - F x
          ≤ sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right hsup hpos.le
      exact ⟨hlo, hup⟩
    constructor
    · -- Summing the lower bounds telescopes to F b - F a.
      have hL : ∑ x ∈ P.points.erase b,
          sInf (f '' Set.Icc x (P.next x)) * (P.next x - x)
          ≤ ∑ x ∈ P.points.erase b, (F (P.next x) - F x) :=
        Finset.sum_le_sum (fun x hx => (hstep x hx).1)
      have hT := t6_0_2 a b P F
      unfold lowerSum
      linarith
    · -- Summing the upper bounds telescopes to F b - F a.
      have hU : ∑ x ∈ P.points.erase b, (F (P.next x) - F x)
          ≤ ∑ x ∈ P.points.erase b,
            sSup (f '' Set.Icc x (P.next x)) * (P.next x - x) :=
        Finset.sum_le_sum (fun x hx => (hstep x hx).2)
      have hT := t6_0_2 a b P F
      unfold upperSum
      linarith
  -- A partition {a, b} exists, so the outer sup and inf are over a nonempty index type.
  haveI : Nonempty (Partition a b) :=
    ⟨Partition.mk ({a, b} : Finset ℝ) (by simp) (by simp)
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> constructor <;> linarith)⟩
  -- The lower integral is at most F b - F a.
  have hli : lowerInt a b f ≤ F b - F a := by
    unfold lowerInt
    exact ciSup_le (fun P => (hparts P).1)
  -- The upper integral is at least F b - F a.
  have hui : F b - F a ≤ upperInt a b f := by
    unfold upperInt
    exact le_ciInf (fun P => (hparts P).2)
  unfold integral
  apply le_antisymm
  · linarith
  · linarith [hf.2]
end P_t6_5_1
alias t6_5_1 := P_t6_5_1.t6_5_1

/- 6.5.6a: The integral as a function of its upper limit is Lipschitz -/
namespace P_t6_5_6a
theorem t6_5_6a (a b M : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |integral a y f - integral a x f| ≤ M * |y - x| := by
  intro x hx y hy
  rcases hx with ⟨hax, hxb⟩
  rcases hy with ⟨hay, hyb⟩
  rcases le_total x y with hxy | hyx
  · -- The integrals split across the interval from x to y.
    have hdecomp := t6_4_5d a b f hf x y hax hxy hyb
    -- The function bounds on the smaller interval follow from those on [a,b].
    have hbound : ∀ z ∈ Set.Icc x y, -M ≤ f z ∧ f z ≤ M := by
      intro z hz
      have hzab : z ∈ Set.Icc a b :=
        ⟨le_trans hax hz.1, le_trans hz.2 hyb⟩
      exact abs_le.mp (hM z hzab)
    -- The lower and upper bounds control the absolute value of the subinterval integral.
    have hsum := t6_4_6b x y (-M) M hxy f hdecomp.1 hbound
    have habs : |integral x y f| ≤ M * (y - x) := by
      apply abs_le.mpr
      constructor
      · nlinarith [hsum.1]
      · exact hsum.2
    -- The distance from x to y is y - x in this order.
    rw [hdecomp.2, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact habs
  · -- The integrals split across the interval from y to x.
    have hdecomp := t6_4_5d a b f hf y x hay hyx hxb
    -- The function bounds on the smaller interval follow from those on [a,b].
    have hbound : ∀ z ∈ Set.Icc y x, -M ≤ f z ∧ f z ≤ M := by
      intro z hz
      have hzab : z ∈ Set.Icc a b :=
        ⟨le_trans hay hz.1, le_trans hz.2 hxb⟩
      exact abs_le.mp (hM z hzab)
    -- The lower and upper bounds control the absolute value of the subinterval integral.
    have habs : |integral y x f| ≤ M * (x - y) := by
      have hsum := t6_4_6b y x (-M) M hyx f hdecomp.1 hbound
      apply abs_le.mpr
      constructor
      · nlinarith [hsum.1]
      · exact hsum.2
    -- The distance from y to x is x - y in this order.
    have hlen : |y - x| = x - y := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
      ring
    rw [abs_sub_comm, hdecomp.2, hlen]
    exact habs
end P_t6_5_6a
alias t6_5_6a := P_t6_5_6a.t6_5_6a

/- 6.5.6b: Fundamental theorem of calculus II -/
namespace P_t6_5_6b
theorem t6_5_6b (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : Integrable a b f) (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc a b) (hc : ContAt (Set.Icc a b) f x₀) : HasDer (Set.Icc a b) (fun x => integral a x f) x₀ (f x₀) := by
  -- Given ε > 0, pick δ from continuity with tolerance ε / 2.
  intro ε hε
  have he2 : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hclose⟩ := hc (ε / 2) he2
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxne hdist
  -- Unpack |x - x₀| < δ into two linear inequalities.
  have h1 := abs_lt.mp hdist
  by_cases hright : x₀ < x
  · -- Case x₀ < x: the difference quotient is the average of f over [x₀, x].
    have hpart := t6_4_5d a b f hf x₀ x hx₀.1 (le_of_lt hright) hx.2
    rcases hpart with ⟨hix, hadd⟩
    have hdx : 0 < x - x₀ := sub_pos.mpr hright
    -- On [x₀, x], f stays within ε / 2 of f x₀.
    have hbound : ∀ t ∈ Set.Icc x₀ x,
        f x₀ - ε / 2 ≤ f t ∧ f t ≤ f x₀ + ε / 2 := by
      intro t ht
      have htI : t ∈ Set.Icc a b :=
        ⟨le_trans hx₀.1 ht.1, le_trans ht.2 hx.2⟩
      have hdistt : |t - x₀| < δ :=
        abs_lt.mpr ⟨by linarith [hδ, ht.1], by linarith [h1.2, ht.2]⟩
      have hct := hclose t htI hdistt
      obtain ⟨k1, k2⟩ := abs_lt.mp hct
      constructor <;> linarith
    -- Bound the integral between (f x₀ - ε/2)(x - x₀) and (f x₀ + ε/2)(x - x₀).
    have hbounds := t6_4_6b x₀ x (f x₀ - ε / 2) (f x₀ + ε / 2)
      (le_of_lt hright) f hix hbound
    rcases hbounds with ⟨hlo, hhi⟩
    -- Divide by x - x₀ to get bounds on the quotient.
    have hloq : f x₀ - ε / 2 ≤ integral x₀ x f / (x - x₀) :=
      (le_div_iff₀ hdx).2 hlo
    have hhiq : integral x₀ x f / (x - x₀) ≤ f x₀ + ε / 2 :=
      (div_le_iff₀ hdx).2 hhi
    -- Rewrite the quotient of integrals using the additivity identity.
    show |(integral a x f - integral a x₀ f) / (x - x₀) - f x₀| < ε
    rw [hadd]
    apply abs_lt.mpr
    constructor <;> linarith
  · -- Case x < x₀: same argument on [x, x₀].
    have hleft : x < x₀ := lt_of_le_of_ne (not_lt.mp hright) hxne
    have hpart := t6_4_5d a b f hf x x₀ hx.1 (le_of_lt hleft) hx₀.2
    rcases hpart with ⟨hix, hadd⟩
    have hlen : 0 < x₀ - x := sub_pos.mpr hleft
    -- On [x, x₀], f stays within ε / 2 of f x₀.
    have hbound : ∀ t ∈ Set.Icc x x₀,
        f x₀ - ε / 2 ≤ f t ∧ f t ≤ f x₀ + ε / 2 := by
      intro t ht
      have htI : t ∈ Set.Icc a b :=
        ⟨le_trans hx.1 ht.1, le_trans ht.2 hx₀.2⟩
      have hdistt : |t - x₀| < δ :=
        abs_lt.mpr ⟨by linarith [h1.1, ht.1], by linarith [ht.2, hδ]⟩
      have hct := hclose t htI hdistt
      obtain ⟨k1, k2⟩ := abs_lt.mp hct
      constructor <;> linarith
    -- Bound the integral over [x, x₀].
    have hbounds := t6_4_6b x x₀ (f x₀ - ε / 2) (f x₀ + ε / 2)
      (le_of_lt hleft) f hix hbound
    rcases hbounds with ⟨hlo, hhi⟩
    have hloq : f x₀ - ε / 2 ≤ integral x x₀ f / (x₀ - x) :=
      (le_div_iff₀ hlen).2 hlo
    have hhiq : integral x x₀ f / (x₀ - x) ≤ f x₀ + ε / 2 :=
      (div_le_iff₀ hlen).2 hhi
    -- The integral over [a, x] minus over [a, x₀] equals minus the integral over [x, x₀].
    have hadd' : integral a x f - integral a x₀ f = -integral x x₀ f := by
      linarith [hadd]
    -- The quotient with denominator x - x₀ equals the one with denominator x₀ - x.
    have hqeq : (integral a x f - integral a x₀ f) / (x - x₀) =
        integral x x₀ f / (x₀ - x) := by
      rw [hadd', show x - x₀ = -(x₀ - x) by ring, neg_div_neg_eq]
    show |(integral a x f - integral a x₀ f) / (x - x₀) - f x₀| < ε
    rw [hqeq]
    apply abs_lt.mpr
    constructor <;> linarith
end P_t6_5_6b
alias t6_5_6b := P_t6_5_6b.t6_5_6b

/- 6.5.4: Monotone functions with a jump have no antiderivative -/
namespace P_t6_5_4
theorem t6_5_4 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hm : MonotoneOn f (Set.Icc a b) ∨ AntitoneOn f (Set.Icc a b)) (hc : ¬ ContOn (Set.Ioo a b) f) : ¬ ∃ F : ℝ → ℝ, ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) F x (f x) := by
  intro hex
  rcases hex with ⟨F, hF⟩

  -- The closed interval [a, b] is an interval.
  have hI : IsInterval (Set.Icc a b) := by
    intro x hx y hy z hxz hzy
    exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩

  -- Darboux: if f(x) < z < f(y) with x, y in (a, b), some point between x and y has f-value z.
  have hmid : ∀ x y z, x ∈ Set.Ioo a b → y ∈ Set.Ioo a b →
      f x < z → z < f y → z ∈ f '' Set.Ioo a b := by
    intro x y z hx hy h1 h2
    have hxI : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hyI : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    -- x and y are distinct, since f x < f y.
    have hne : x ≠ y := by
      intro h
      rw [h] at h1
      linarith
    rcases lt_or_gt_of_ne hne with hxy | hxy
    · -- Case x < y: apply the intermediate value property of derivatives on [x, y].
      obtain ⟨ξ, hξ, hξval⟩ :=
        t4_3_3 (Set.Icc a b) hI F f hF x y hxI hyI hxy z (Or.inl ⟨h1, h2⟩)
      have hξopen : ξ ∈ Set.Ioo a b :=
        ⟨lt_trans hx.1 hξ.1, lt_trans hξ.2 hy.2⟩
      exact ⟨ξ, hξopen, hξval⟩
    · -- Case y < x: apply the same property on [y, x], with the roles swapped.
      obtain ⟨ξ, hξ, hξval⟩ :=
        t4_3_3 (Set.Icc a b) hI F f hF y x hyI hxI hxy z (Or.inr ⟨h1, h2⟩)
      have hξopen : ξ ∈ Set.Ioo a b :=
        ⟨lt_trans hy.1 hξ.1, lt_trans hξ.2 hx.2⟩
      exact ⟨ξ, hξopen, hξval⟩

  -- The image of the open interval is an interval (every value between two image values is attained).
  have himage : IsInterval (f '' Set.Ioo a b) := by
    intro u hu v hv z huz hzv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    -- Endpoint values are attained directly.
    by_cases h1 : z = f x
    · exact ⟨x, hx, h1.symm⟩
    by_cases h2 : z = f y
    · exact ⟨y, hy, h2.symm⟩
    -- Otherwise the inequalities are strict, and the Darboux step applies.
    have h1' : f x < z := lt_of_le_of_ne huz (fun h => h1 h.symm)
    have h2' : z < f y := lt_of_le_of_ne hzv h2
    exact hmid x y z hx hy h1' h2'

  -- Monotonicity on the closed interval restricts to the open interval.
  have hsub : ∀ x ∈ Set.Ioo a b, x ∈ Set.Icc a b :=
    fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hm' : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b) := by
    rcases hm with hmono | hanti
    · left
      intro x hx y hy hxy
      exact hmono (hsub x hx) (hsub y hy) hxy
    · right
      intro x hx y hy hxy
      exact hanti (hsub x hx) (hsub y hy) hxy

  -- A monotone function whose image is an interval is continuous on the open interval.
  have hcont : ContOn (Set.Ioo a b) f :=
    t3_7_1 (Set.Ioo a b) f hm' himage
  exact hc hcont
end P_t6_5_4
alias t6_5_4 := P_t6_5_4.t6_5_4

/- 6.5.7: Continuous functions have antiderivatives -/
namespace P_t6_5_7
theorem t6_5_7 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : ∃ F : ℝ → ℝ, ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) F x (f x) := by
  -- Continuity on the interval implies integrability.
  have hInt : Integrable a b f := by
    exact t6_1_9 a b (le_of_lt hab) f hf
  refine ⟨fun x => integral a x f, ?_⟩
  intro x hx
  -- Continuity holds at every point of the interval.
  have hcont : ContAt (Set.Icc a b) f x := hf x hx
  -- The derivative of the accumulated integral is the integrand.
  exact t6_5_6b a b hab f hInt x hx hcont
end P_t6_5_7
alias t6_5_7 := P_t6_5_7.t6_5_7

/- 6.5.8: Mean value theorem for integrals -/
namespace P_t6_5_8
theorem t6_5_8 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) : ∃ ξ ∈ Set.Ioo a b, integral a b f = f ξ * (b - a) := by
  -- Obtain a primitive whose derivative is f on the interval.
  obtain ⟨F, hder⟩ := t6_5_7 a b hab f hf
  -- The primitive is continuous on the interval.
  have hFcont : ContOn (Set.Icc a b) F := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) F x (f x) (hder x hx)
  -- The function f is integrable on the interval.
  have hint : Integrable a b f :=
    t6_1_9 a b (le_of_lt hab) f hf
  -- The primitive's derivative agrees with f in the open interval.
  have hd : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) F x (f x) := by
    intro x hx
    exact hder x (Set.mem_Icc_of_Ioo hx)
  -- Apply the fundamental theorem of calculus.
  have hFTC : integral a b f = F b - F a :=
    t6_5_1 a b hab f F hint hFcont hd
  -- Apply the mean value theorem to the primitive.
  obtain ⟨ξ, hξ, hmvt⟩ := t4_3_4 a b hab F f hFcont hd
  -- The interval length is nonzero.
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  -- Express the difference of primitive values using the mean value theorem.
  have hval : F b - F a = f ξ * (b - a) := by
    calc
      F b - F a = ((F b - F a) / (b - a)) * (b - a) := by
        field_simp [hba]
      _ = f ξ * (b - a) := by rw [← hmvt]
  -- Substitute the fundamental theorem equality.
  exact ⟨ξ, hξ, by rw [hFTC]; exact hval⟩
end P_t6_5_8
alias t6_5_8 := P_t6_5_8.t6_5_8

/- 6.5.9: Nonnegative continuous functions with zero integral vanish -/
namespace P_t6_5_9
theorem t6_5_9 (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hi : integral a b f = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  -- f is integrable on [a, b], since it is continuous there
  have hint : Integrable a b f := t6_1_9 a b hab.le f hf
  have hbdd : BddOn a b f := hint.1
  -- Suppose f x₁ ≠ 0 at some point x₁; then f x₁ > 0
  intro x₁ hx₁
  by_contra hne
  have hfpos : 0 < f x₁ := lt_of_le_of_ne (h0 x₁ hx₁) (Ne.symm hne)
  -- Continuity at x₁ gives δ > 0 with f y > f x₁ / 2 for y near x₁
  obtain ⟨δ, hδ, hδP⟩ := hf x₁ hx₁ (f x₁ / 2) (by linarith)
  -- Choose a subinterval [c, d] around x₁ that lies inside [a, b]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = max a (x₁ - δ / 2) := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = min b (x₁ + δ / 2) := ⟨_, rfl⟩
  have hac : a ≤ c := by
    rw [hcdef]; exact le_max_left _ _
  have hc' : x₁ - δ / 2 ≤ c := by
    rw [hcdef]; exact le_max_right _ _
  have hdb : d ≤ b := by
    rw [hddef]; exact min_le_left _ _
  have hd' : d ≤ x₁ + δ / 2 := by
    rw [hddef]; exact min_le_right _ _
  -- c < d, so the subinterval has positive length
  have hcd : c < d := by
    rw [hcdef, hddef]
    exact max_lt (lt_min hab (by linarith [hx₁.1])) (lt_min (by linarith [hx₁.2]) (by linarith))
  -- On [c, d] the values of f exceed f x₁ / 2
  have hgood : ∀ y, c ≤ y → y ≤ d → f x₁ / 2 < f y := by
    intro y hy1 hy2
    have hyab : y ∈ Set.Icc a b := ⟨le_trans hac hy1, le_trans hy2 hdb⟩
    have hyδ : |y - x₁| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 := hδP y hyab hyδ
    have h2 := (abs_lt.mp h1).1
    linarith
  -- The partition with points {a, c, d, b}
  obtain ⟨P, hP⟩ : ∃ P : Partition a b, ∀ x, x ∈ P.points ↔ (x = a ∨ x = c ∨ x = d ∨ x = b) := by
    refine ⟨⟨insert a (insert c (insert d {b})), by simp, by simp, ?_⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact ⟨le_refl a, hab.le⟩
      · exact ⟨hac, hcd.le.trans hdb⟩
      · exact ⟨hac.trans hcd.le, hdb⟩
      · exact ⟨hab.le, le_refl b⟩
    · intro x
      simp
  -- The point following c in P is d
  have hnc : P.next c = d := by
    unfold Partition.next
    apply le_antisymm
    · apply csInf_le
      · exact ⟨c, fun y (hy : y ∈ P.points ∧ c < y) => le_of_lt hy.2⟩
      · exact ⟨(hP d).2 (Or.inr (Or.inr (Or.inl rfl))), hcd⟩
    · apply le_csInf
      · exact ⟨b, (hP b).2 (Or.inr (Or.inr (Or.inr rfl))), lt_of_lt_of_le hcd hdb⟩
      · rintro y ⟨hy1, hy2⟩
        rcases (hP y).1 hy1 with h | h | h | h <;> linarith
  -- Every term of the lower sum is nonnegative
  have hterm : ∀ x ∈ P.points.erase b, 0 ≤ sInf (f '' Set.Icc x (P.next x)) * (P.next x - x) := by
    intro x hx
    obtain ⟨hxb, hxP⟩ := Finset.mem_erase.mp hx
    have hxa : a ≤ x := (P.subset x hxP).1
    have hbmem : b ∈ {y : ℝ | y ∈ P.points ∧ x < y} :=
      ⟨P.right_mem, lt_of_le_of_ne (P.subset x hxP).2 hxb⟩
    have hnx : x ≤ P.next x := by
      unfold Partition.next
      exact le_csInf ⟨b, hbmem⟩ (fun y hy => le_of_lt hy.2)
    have hnb : P.next x ≤ b := by
      unfold Partition.next
      exact csInf_le ⟨x, fun y (hy : y ∈ P.points ∧ x < y) => le_of_lt hy.2⟩ hbmem
    have hnn : 0 ≤ sInf (f '' Set.Icc x (P.next x)) := by
      rcases Set.eq_empty_or_nonempty (f '' Set.Icc x (P.next x)) with he | hne'
      · simp [he]
      · exact le_csInf hne' (by
          rintro y ⟨z, hz, rfl⟩
          exact h0 z ⟨le_trans hxa hz.1, le_trans hz.2 hnb⟩)
    exact mul_nonneg hnn (by linarith)
  -- c belongs to P without the last point b
  have hcmem : c ∈ P.points.erase b := by
    rw [Finset.mem_erase]
    exact ⟨ne_of_lt (lt_of_lt_of_le hcd hdb), (hP c).2 (Or.inr (Or.inl rfl))⟩
  -- The lower sum of P dominates its term for c, since all terms are nonnegative
  have hLP : sInf (f '' Set.Icc c (P.next c)) * (P.next c - c) ≤ lowerSum f P := by
    unfold lowerSum
    exact Finset.single_le_sum (f := fun x => sInf (f '' Set.Icc x (P.next x)) * (P.next x - x))
      (fun x hx => hterm x hx) hcmem
  -- The infimum of f on [c, P.next c] = [c, d] is at least f x₁ / 2
  have hbig : f x₁ / 2 ≤ sInf (f '' Set.Icc c (P.next c)) := by
    rw [hnc]
    have hne2 : (f '' Set.Icc c d).Nonempty := ⟨f c, c, ⟨le_refl c, hcd.le⟩, rfl⟩
    apply le_csInf hne2
    rintro y ⟨z, hz, rfl⟩
    exact (hgood z hz.1 hz.2).le
  -- The term for c is at least f x₁ / 2 times the length d - c, which is positive
  have hlen : 0 < P.next c - c := by
    rw [hnc]; linarith
  have hpos : 0 < f x₁ / 2 * (P.next c - c) := mul_pos (by linarith) hlen
  have hmul : f x₁ / 2 * (P.next c - c) ≤ sInf (f '' Set.Icc c (P.next c)) * (P.next c - c) :=
    mul_le_mul_of_nonneg_right hbig hlen.le
  -- The lower sum of P is bounded above by the lower integral
  have hbddA : BddAbove (Set.range (fun Q : Partition a b => lowerSum f Q)) :=
    ⟨upperSum f P, by
      rintro _ ⟨Q, rfl⟩
      exact t6_1_3 a b f hbdd Q P⟩
  have hsup : lowerSum f P ≤ lowerInt a b f := by
    unfold lowerInt
    exact le_ciSup hbddA P
  -- The integral is zero, so the lower integral is zero
  have hI : lowerInt a b f = 0 := by
    unfold integral at hi
    exact hi
  -- Combine: 0 < lowerSum f P ≤ lowerInt a b f = 0, a contradiction
  linarith [hLP, hmul, hpos, hsup, hI]
end P_t6_5_9
alias t6_5_9 := P_t6_5_9.t6_5_9

/- 6.6.1: Integration by parts -/
namespace P_t6_6_1
theorem t6_6_1 (a b : ℝ) (hab : a < b) (f g f' g' : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) f x (f' x)) (hg : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) g x (g' x)) (hf' : Integrable a b f') (hg' : Integrable a b g') : integral a b (fun x => f' x * g x) = f b * g b - f a * g a - integral a b (fun x => f x * g' x) := by
  -- Derivatives give continuity of f on the interval.
  have hfc : ContOn (Set.Icc a b) f := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) f x (f' x) (hf x hx)
  -- Derivatives give continuity of g on the interval.
  have hgc : ContOn (Set.Icc a b) g := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) g x (g' x) (hg x hx)
  -- The product is continuous on the interval.
  have hF : ContOn (Set.Icc a b) (fun x => f x * g x) := by
    intro x hx
    exact t3_4_1b (Set.Icc a b) f g x (hfc x hx) (hgc x hx)
  -- The functions f and g are integrable on the interval.
  have hfI : Integrable a b f := t6_1_9 a b (le_of_lt hab) f hfc
  have hgI : Integrable a b g := t6_1_9 a b (le_of_lt hab) g hgc
  -- Both products in the derivative formula are integrable.
  have hp : Integrable a b (fun x => f' x * g x) :=
    t6_4_3 a b (le_of_lt hab) f' g hf' hgI
  have hq : Integrable a b (fun x => f x * g' x) :=
    t6_4_3 a b (le_of_lt hab) f g' hfI hg'
  -- The sum of those products is integrable.
  have hsum := t6_4_1a a b (le_of_lt hab)
    (fun x => f' x * g x) (fun x => f x * g' x) hp hq
  -- The product rule gives the derivative of the product in the interior.
  have hder : ∀ x ∈ Set.Ioo a b,
      HasDer (Set.Icc a b) (fun x => f x * g x) x
        (f' x * g x + f x * g' x) := by
    intro x hx
    have hxi : x ∈ Set.Icc a b :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact t4_1_4b (Set.Icc a b) f g x (f' x) (g' x)
      (hf x hxi) (hg x hxi)
  -- The fundamental theorem evaluates the integral of the derivative sum.
  have hFTC := t6_5_1 a b hab
    (fun x => f' x * g x + f x * g' x)
    (fun x => f x * g x) hsum.1 hF hder
  -- Additivity identifies that integral with the sum of the two integrals.
  have htotal :
      integral a b (fun x => f' x * g x) +
        integral a b (fun x => f x * g' x) =
        f b * g b - f a * g a := by
    calc
      _ = integral a b (fun x => f' x * g x + f x * g' x) :=
        hsum.2.symm
      _ = f b * g b - f a * g a := by simpa using hFTC
  -- Rearranging gives the integration-by-parts identity.
  linarith
end P_t6_6_1
alias t6_6_1 := P_t6_6_1.t6_6_1

/- 6.6.3: Integration by substitution -/
namespace P_t6_6_3
theorem integral_self_aux (u : ℝ) (f : ℝ → ℝ) : integral u u f = 0 := by
  -- The one-point partition {u} of the degenerate interval [u, u].
  have P0 : Partition u u :=
    { points := {u}
      left_mem := by simp
      right_mem := by simp
      subset := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact ⟨le_rfl, le_rfl⟩ }
  -- Every partition of a degenerate interval has point set {u}.
  have hp : ∀ P : Partition u u, P.points = {u} := by
    intro P
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have hx' := P.subset x hx
      have hxu : x = u := le_antisymm hx'.2 hx'.1
      rw [hxu]
      simp
    · intro hx
      have hxu : x = u := by simpa using hx
      rw [hxu]
      exact P.left_mem
  -- Every lower sum on [u, u] is an empty sum, hence 0.
  have hlow : ∀ P : Partition u u, lowerSum f P = 0 := by
    intro P
    unfold lowerSum
    rw [hp P]
    simp
  -- The lower integral is the supremum of a constant family equal to 0.
  have hl : lowerInt u u f = 0 := by
    unfold lowerInt
    haveI : Nonempty (Partition u u) := ⟨P0⟩
    simp only [hlow]
    exact ciSup_const
  unfold integral
  exact hl

theorem contAt_mono_dom (X Y : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (hXY : ∀ y ∈ X, y ∈ Y)
    (h : ContAt Y f x₀) : ContAt X f x₀ := by
  -- Continuity on a larger set gives continuity on a smaller set with the same δ.
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hd => hH x (hXY x hx) hd⟩

theorem hasDer_mono_dom (X Y : Set ℝ) (f : ℝ → ℝ) (x₀ d : ℝ) (hXY : ∀ y ∈ X, y ∈ Y)
    (h : HasDer Y f x₀ d) : HasDer X f x₀ d := by
  -- A derivative over a larger set restricts to a smaller set with the same δ.
  unfold HasDer FunLim at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hne hd => hH x (hXY x hx) hne hd⟩

theorem t6_6_3 (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f φ φ' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hφ : ∀ t ∈ Set.Icc c d, φ t ∈ Set.Icc a b ∧ HasDer (Set.Icc c d) φ t (φ' t)) (hφ' : Integrable c d φ') (hle : φ c ≤ φ d) : integral c d (fun t => f (φ t) * φ' t) = integral (φ c) (φ d) f := by
  -- Choose an antiderivative F of f on [a, b].
  obtain ⟨F, hFder⟩ := t6_5_7 a b hab f hf
  -- F is continuous on [a, b].
  have hFcont : ContOn (Set.Icc a b) F := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) F x (f x) (hFder x hx)
  -- f ∘ φ is continuous on [c, d].
  have hcomp : ContOn (Set.Icc c d) (fun t => f (φ t)) := by
    intro t ht
    exact t3_4_2 (Set.Icc c d) (Set.Icc a b) φ f t
      (fun x hx => (hφ x hx).1)
      (t4_1_2 (Set.Icc c d) φ t (φ' t) (hφ t ht).2)
      (hf (φ t) (hφ t ht).1)
  -- F ∘ φ is continuous on [c, d].
  have hGcont : ContOn (Set.Icc c d) (fun t => F (φ t)) := by
    intro t ht
    exact t3_4_2 (Set.Icc c d) (Set.Icc a b) φ F t
      (fun x hx => (hφ x hx).1)
      (t4_1_2 (Set.Icc c d) φ t (φ' t) (hφ t ht).2)
      (hFcont (φ t) (hφ t ht).1)
  -- The chain rule gives the derivative of F ∘ φ on the interior of [c, d].
  have hGder : ∀ t ∈ Set.Ioo c d,
      HasDer (Set.Icc c d) (fun t => F (φ t)) t (f (φ t) * φ' t) := by
    intro t ht
    have htcc : t ∈ Set.Icc c d := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact t4_2_1 (Set.Icc c d) (Set.Icc a b) φ F t (φ' t) (f (φ t))
      (fun x hx => (hφ x hx).1)
      (hφ t htcc).2
      (hFder (φ t) (hφ t htcc).1)
  -- The integrand f(φ t) φ'(t) is integrable on [c, d].
  have hcompI : Integrable c d (fun t => f (φ t)) :=
    t6_1_9 c d (le_of_lt hcd) (fun t => f (φ t)) hcomp
  have hprodI : Integrable c d (fun t => f (φ t) * φ' t) :=
    t6_4_3 c d (le_of_lt hcd) (fun t => f (φ t)) φ' hcompI hφ'
  -- The fundamental theorem gives the left-hand integral as F(φ d) - F(φ c).
  have hleft : integral c d (fun t => f (φ t) * φ' t) = F (φ d) - F (φ c) :=
    t6_5_1 c d hcd (fun t => f (φ t) * φ' t) (fun t => F (φ t)) hprodI hGcont hGder
  -- The image points φ c and φ d lie in [a, b].
  have hpc : φ c ∈ Set.Icc a b :=
    (hφ c ⟨le_rfl, le_of_lt hcd⟩).1
  have hpd : φ d ∈ Set.Icc a b :=
    (hφ d ⟨le_of_lt hcd, le_rfl⟩).1
  -- The interval [φ c, φ d] lies inside [a, b].
  have hJ : ∀ x ∈ Set.Icc (φ c) (φ d), x ∈ Set.Icc a b := by
    intro x hx
    exact ⟨le_trans hpc.1 hx.1, le_trans hx.2 hpd.2⟩
  -- f is continuous on [φ c, φ d].
  have hcontJ : ContOn (Set.Icc (φ c) (φ d)) f := by
    intro x₀ hx
    exact contAt_mono_dom _ _ f x₀ hJ (hf x₀ (hJ x₀ hx))
  -- Split on whether φ c is strictly less than φ d or equal to it.
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- Strict case: the fundamental theorem applies on [φ c, φ d] too.
    have hI : Integrable (φ c) (φ d) f :=
      t6_1_9 (φ c) (φ d) (le_of_lt hlt) f hcontJ
    have hFJ : ContOn (Set.Icc (φ c) (φ d)) F := by
      intro x₀ hx
      exact contAt_mono_dom _ _ F x₀ hJ (hFcont x₀ (hJ x₀ hx))
    have hdJ : ∀ x ∈ Set.Ioo (φ c) (φ d),
        HasDer (Set.Icc (φ c) (φ d)) F x (f x) := by
      intro x hx
      have hxI : x ∈ Set.Icc a b := hJ x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      exact hasDer_mono_dom _ _ F x (f x) hJ (hFder x hxI)
    have hright : integral (φ c) (φ d) f = F (φ d) - F (φ c) :=
      t6_5_1 (φ c) (φ d) hlt f F hI hFJ hdJ
    rw [hleft, hright]
  · -- Degenerate case: both sides are zero.
    have h0 : integral (φ c) (φ d) f = 0 := by
      rw [← heq]
      exact integral_self_aux (φ c) f
    have hF0 : F (φ d) - F (φ c) = 0 := by
      rw [heq, sub_self]
    rw [hleft, h0, hF0]
end P_t6_6_3
alias t6_6_3 := P_t6_6_3.t6_6_3

/- 6.3.4b: How to recognise the next point of a partition -/
namespace P_t6_3_4b
theorem t6_3_4b (a b : ℝ) (P : Partition a b) (x y : ℝ) (hx : x ∈ P.points.erase b) (hy : y ∈ P.points) (hxy : x < y) (h : ∀ z ∈ P.points, x < z → y ≤ z) : P.next x = y := by
  -- The next point belongs to the partition, lies after x, and is no greater than any later point.
  have hfacts :
      P.next x ∈ P.points ∧ x < P.next x ∧ P.next x ≤ b ∧
        ∀ z ∈ P.points, x < z → P.next x ≤ z :=
    t6_0_1 a b P x hx
  rcases hfacts with ⟨hmem, hlt, hbound, hmin⟩
  -- The next point is no greater than y.
  have hle : P.next x ≤ y := hmin y hy hxy
  -- By the hypothesis, y is no greater than the next point.
  have hge : y ≤ P.next x := h (P.next x) hmem hlt
  exact le_antisymm hle hge
end P_t6_3_4b
alias t6_3_4b := P_t6_3_4b.t6_3_4b

/- 6.3.4a: The partition of [0, 1] into equal steps -/
namespace P_t6_3_4a
lemma aux_div_lt {a b c : ℝ} (hc : 0 < c) (h : a < b) : a / c < b / c := by
  rw [div_lt_div_iff₀ hc hc]
  nlinarith

lemma aux_div_le {a b c : ℝ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_le_div_iff₀ hc hc]
  nlinarith

theorem t6_3_4a (n : ℕ) (hn : 0 < n) : ∃ P : Partition 0 1, P.MeshLe (1 / (n : ℝ)) ∧ ∀ F : ℝ → ℝ → ℝ, ∑ x ∈ P.points.erase 1, F x (P.next x) = ∑ k ∈ Finset.range n, F ((k : ℝ) / n) (((k : ℝ) + 1) / n) := by
  -- the grid points k / n for k = 0, ..., n
  let q : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  let S : Finset ℝ := (Finset.range (n + 1)).image q
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  -- the grid map is injective
  have q_inj : ∀ i j, q i = q j → i = j := by
    intro i j hij
    dsimp [q] at hij
    field_simp [hnR.ne'] at hij
    exact_mod_cast (by nlinarith [hij] : (i : ℝ) = (j : ℝ))
  -- the partition has the grid points as its points
  let P : Partition 0 1 :=
    ⟨S,
      by
        apply Finset.mem_image.mpr
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp [q, hnR.ne'],
      by
        apply Finset.mem_image.mpr
        refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
        simp [q, hnR.ne'],
      by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        have hk_le : k ≤ n := by omega
        constructor
        · apply div_nonneg
          · exact_mod_cast (Nat.zero_le k)
          · exact le_of_lt hnR
        · rw [div_le_iff₀ hnR, one_mul]
          exact_mod_cast hk_le⟩
  -- the points other than 1 are exactly k / n for k < n
  have herase : P.points.erase 1 = (Finset.range n).image q := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxP⟩
      rcases Finset.mem_image.mp hxP with ⟨k, hk, rfl⟩
      have hk_le : k ≤ n := by
        have := Finset.mem_range.mp hk
        omega
      have hk_ne : k ≠ n := by
        intro heq
        apply hne
        subst k
        simp [q, hnR.ne']
      have hklt : k < n := by omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hklt, rfl⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hklt : k < n := Finset.mem_range.mp hk
      apply Finset.mem_erase.mpr
      constructor
      · intro heq
        have hcast : (k : ℝ) = (n : ℝ) := by
          dsimp [q] at heq
          field_simp [hnR.ne'] at heq
          nlinarith [heq]
        have : k = n := by exact_mod_cast hcast
        omega
      · apply Finset.mem_image.mpr
        refine ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  -- the next point after k / n is (k + 1) / n
  have hnext (k : ℕ) (hkn : k < n) (hx : q k ∈ P.points.erase 1) :
      P.next (q k) = q (k + 1) := by
    apply t6_3_4b 0 1 P (q k) (q (k + 1)) hx
    · apply Finset.mem_image.mpr
      exact ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
    · show ((k : ℕ) : ℝ) / (n : ℝ) < ((k + 1 : ℕ) : ℝ) / (n : ℝ)
      exact aux_div_lt hnR (by push_cast; linarith)
    · intro z hz hzk
      rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
      have hzk' : (k : ℝ) / n < (j : ℝ) / n := hzk
      -- k < j, since q k < q j
      have hkj : (k : ℝ) < (j : ℝ) := by
        by_contra hc
        push_neg at hc
        have := aux_div_le hnR hc
        linarith
      have hkj' : k < j := by exact_mod_cast hkj
      have hsucc : k + 1 ≤ j := by omega
      show ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ)
      exact aux_div_le hnR (by exact_mod_cast hsucc)
  -- the cast of k + 1 as a real number
  have hc : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := fun k => Nat.cast_succ k
  refine ⟨P, ?_, ?_⟩
  · -- every step has length 1 / n
    intro x hx
    rw [herase] at hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkn : k < n := Finset.mem_range.mp hk
    have hx' : q k ∈ P.points.erase 1 := by
      rw [herase]
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    rw [hnext k hkn hx']
    have e : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      rw [hc k]
      ring
    show ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ)
    exact le_of_eq e
  · -- the sum over the partition is the sum over the equal steps
    intro F
    have hinj : Set.InjOn q ((Finset.range n : Finset ℕ) : Set ℕ) := by
      intro i _ j _ hij
      exact q_inj i j hij
    rw [herase, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hx : q k ∈ P.points.erase 1 := by
      rw [herase]
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    rw [hnext k hkn hx]
    show F (((k : ℕ) : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ))
      = F ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))
    rw [hc k]
end P_t6_3_4a
alias t6_3_4a := P_t6_3_4a.t6_3_4a

/- 6.3.4: The integral over [0, 1] as a limit of averages -/
namespace P_t6_3_4
theorem t6_3_4 (f : ℝ → ℝ) (hf : Integrable 0 1 f) : Lim (fun n : ℕ => (∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / n)) / n) (integral 0 1 f) := by
  -- For each index, choose a partition with the required mesh and sum identity.
  have h :
      ∀ n : ℕ, ∃ Q : Partition 0 1,
        (0 < n →
          Q.MeshLe (1 / (n : ℝ)) ∧
            ∀ F : ℝ → ℝ → ℝ,
              ∑ x ∈ Q.points.erase 1, F x (Q.next x) =
                ∑ k ∈ Finset.range n,
                  F ((k : ℝ) / n) (((k : ℝ) + 1) / n)) := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨Q, hQ, hF⟩ := t6_3_4a n hn
      exact ⟨Q, fun _ => ⟨hQ, hF⟩⟩
    · obtain ⟨Q, hQ, hF⟩ := t6_3_4a 1 (by norm_num)
      exact ⟨Q, by
        intro hn'
        exact False.elim (hn hn')⟩
  choose P hP using h

  -- Choose the right endpoint of each partition step.
  let t : ℕ → ℝ → ℝ := fun n x => (P n).next x
  -- These chosen points lie in their respective partition steps.
  have hchoice : ∀ n, IsChoice (P n) (t n) := by
    intro n x hx
    obtain ⟨_, hxlt, _, _⟩ := t6_0_1 0 1 (P n) x hx
    exact ⟨le_of_lt hxlt, le_rfl⟩

  -- The partition meshes tend to zero.
  have hmesh : MeshToZero P := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, ?_⟩
    intro n hn
    have hNδ : 1 < (N : ℝ) * δ := by
      exact (div_lt_iff₀ hδ).mp hN
    have hnreal : (0 : ℝ) < (n : ℝ) := by
      have hNpos : (0 : ℝ) < (1 / δ) := by positivity
      have hNlt : (1 / δ) < (n : ℝ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      exact lt_trans hNpos hNlt
    have hnpos : 0 < n := Nat.cast_pos.mp hnreal
    have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hbound : 1 / (n : ℝ) ≤ δ := by
      apply (div_le_iff₀ hnreal).2
      nlinarith [mul_le_mul_of_nonneg_right hNle (le_of_lt hδ)]
    intro x hx
    exact le_trans ((hP n hnpos).1 x hx) hbound

  -- The theorem on Darboux sums gives convergence of these Riemann sums.
  have hlim :
      Lim (fun n : ℕ => riemannSum f (P n) (t n)) (integral 0 1 f) := by
    exact
      (t6_3_3 0 1 (by norm_num) f hf.1 (integral 0 1 f)).mp
        ⟨hf, rfl⟩ P t hmesh hchoice

  -- At every positive index, the Riemann sum is the stated average.
  have havg (n : ℕ) (hnpos : 0 < n) :
      (∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / n)) / n =
        riemannSum f (P n) (t n) := by
    have hnreal : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hnpos)
    have hsum :
        riemannSum f (P n) (t n) =
          ∑ k ∈ Finset.range n,
            f (((k : ℝ) + 1) / n) * (1 / (n : ℝ)) := by
      calc
        riemannSum f (P n) (t n) =
            ∑ x ∈ (P n).points.erase 1,
              (fun x y => f y * (y - x)) x ((P n).next x) := by
                simp [riemannSum, t]
        _ = ∑ k ∈ Finset.range n,
              (fun x y => f y * (y - x))
                ((k : ℝ) / n) (((k : ℝ) + 1) / n) :=
              (hP n hnpos).2 (fun x y => f y * (y - x))
        _ = ∑ k ∈ Finset.range n,
              f (((k : ℝ) + 1) / n) *
                ((((k : ℝ) + 1) / n) - ((k : ℝ) / n)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rfl
        _ = ∑ k ∈ Finset.range n,
              f (((k : ℝ) + 1) / n) * (1 / (n : ℝ)) := by
              apply Finset.sum_congr rfl
              intro k hk
              congr 1
              field_simp [hnreal]
              ring
    calc
      (∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / n)) / n =
          (∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / n)) *
            (1 / (n : ℝ)) := by
              simp [div_eq_mul_inv]
      _ = ∑ k ∈ Finset.range n,
            f (((k : ℝ) + 1) / n) * (1 / (n : ℝ)) := by
              rw [Finset.sum_mul]
      _ = riemannSum f (P n) (t n) := hsum.symm

  -- Ignore index zero by starting beyond both the convergence bound and one.
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hNn : N ≤ n := le_trans (Nat.le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_right N 1) hn
  have hnpos : 0 < n := by omega
  have key := hN n hNn
  dsimp only at key
  rw [← havg n hnpos] at key
  exact key
end P_t6_3_4
alias t6_3_4 := P_t6_3_4.t6_3_4

/- 6.4.2: Linear combinations and products of integrable functions -/
namespace P_t6_4_2
theorem t6_4_2 (a b c d : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ) (hf : Integrable a b f) (hg : Integrable a b g) : Integrable a b (fun x => c * f x + d * g x) ∧ integral a b (fun x => c * f x + d * g x) = c * integral a b f + d * integral a b g ∧ Integrable a b (fun x => f x * g x) := by
  -- Scaling f by c preserves integrability and scales its integral by c.
  have hc : Integrable a b (fun x => c * f x) ∧ integral a b (fun x => c * f x) = c * integral a b f :=
    t6_4_1b a b c hab f hf
  -- Scaling g by d preserves integrability and scales its integral by d.
  have hd : Integrable a b (fun x => d * g x) ∧ integral a b (fun x => d * g x) = d * integral a b g :=
    t6_4_1b a b d hab g hg
  rcases hc with ⟨hcf, hci⟩
  rcases hd with ⟨hdg, hdi⟩
  -- The sum of the two scaled functions is integrable and its integral is additive.
  have hs : Integrable a b (fun x => c * f x + d * g x) ∧
      integral a b (fun x => c * f x + d * g x) =
        integral a b (fun x => c * f x) + integral a b (fun x => d * g x) :=
    t6_4_1a a b hab (fun x => c * f x) (fun x => d * g x) hcf hdg
  rcases hs with ⟨hadd, hiadd⟩
  -- The product of the original integrable functions is integrable.
  have hprod : Integrable a b (fun x => f x * g x) := t6_4_3 a b hab f g hf hg
  refine ⟨hadd, ?_, hprod⟩
  -- Replace the integral of the sum by the sum of the scaled integrals, then use the scaling formulas.
  rw [hiadd, hci, hdi]
end P_t6_4_2
alias t6_4_2 := P_t6_4_2.t6_4_2

/- 6.4.7: The integral of a nonnegative function -/
namespace P_t6_4_7
theorem t6_4_7 (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) (h : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : 0 ≤ integral a b f := by
  -- The zero multiple of f is integrable, by t6_4_1b with c = 0.
  have hzero : Integrable a b (fun x => (0:ℝ) * f x) :=
    (t6_4_1b a b 0 hab f hf).1
  -- The integral of the zero multiple equals 0 times the integral of f, which is 0.
  have hzero_int : integral a b (fun x => (0:ℝ) * f x) = 0 := by
    have h2 := (t6_4_1b a b 0 hab f hf).2
    exact h2.trans (zero_mul _)
  -- Pointwise on [a, b], 0 * f x is at most f x, since f x ≥ 0.
  have hle_point : ∀ x ∈ Set.Icc a b, (0:ℝ) * f x ≤ f x := by
    intro x hx
    have hfx : 0 ≤ f x := h x hx
    linarith
  -- Monotonicity: the smaller function is 0 * f, so its integral is at most that of f.
  -- The axiom takes the larger function first, then the smaller one.
  have hle_int : integral a b (fun x => (0:ℝ) * f x) ≤ integral a b f :=
    t6_4_6 a b hab f (fun x => (0:ℝ) * f x) hf hzero hle_point
  -- Combining with the zero integral gives 0 ≤ integral a b f.
  linarith
end P_t6_4_7
alias t6_4_7 := P_t6_4_7.t6_4_7

/- 6.5.2: The integral of a derivative -/
namespace P_t6_5_2
theorem t6_5_2 (a b : ℝ) (hab : a < b) (F F' : ℝ → ℝ) (hd : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) F x (F' x)) (hi : Integrable a b F') : integral a b F' = F b - F a := by
  -- F is continuous at every point of [a, b], since it has a derivative there.
  have hF : ContOn (Set.Icc a b) F := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) F x (F' x) (hd x hx)
  -- The derivative hypothesis restricts to the interior (a, b).
  have hd' : ∀ x ∈ Set.Ioo a b, HasDer (Set.Icc a b) F x (F' x) := by
    intro x hx
    apply hd x
    constructor
    · exact hx.1.le
    · exact hx.2.le
  -- Apply the fundamental theorem with integrand F' and antiderivative F.
  -- The argument order is (f := F') then (F := F), matching t6_5_1.
  exact t6_5_1 a b hab F' F hi hF hd'
end P_t6_5_2
alias t6_5_2 := P_t6_5_2.t6_5_2

/- 6.6.6: Substitution with an increasing function -/
namespace P_t6_6_6
theorem t6_6_6 (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f φ φ' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hm : MonotoneOn φ (Set.Icc c d)) (himg : φ '' Set.Icc c d = Set.Icc a b) (hφ : ∀ t ∈ Set.Icc c d, HasDer (Set.Icc c d) φ t (φ' t)) (hφ' : Integrable c d φ') : integral a b f = integral c d (fun t => f (φ t) * φ' t) := by
  -- The left endpoint a lies in the image of [c, d].
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
  have ha_image : a ∈ φ '' Set.Icc c d := by
    rw [himg]
    exact ha_mem
  -- Pick a point t₁ in [c, d] with φ t₁ = a.
  obtain ⟨t₁, ht₁, hφt₁⟩ := ha_image
  -- The left endpoint c of the domain lies in [c, d].
  have hc_mem : c ∈ Set.Icc c d := ⟨le_rfl, le_of_lt hcd⟩
  -- The right endpoint d of the domain lies in [c, d].
  have hd_mem : d ∈ Set.Icc c d := ⟨le_of_lt hcd, le_rfl⟩
  -- φ c lies in [a, b], since φ maps [c, d] onto [a, b].
  have hφc_mem : φ c ∈ Set.Icc a b := by
    rw [← himg]
    exact ⟨c, hc_mem, rfl⟩
  -- Hence a ≤ φ c.
  have hφc_lower : a ≤ φ c := (Set.mem_Icc.mp hφc_mem).1
  -- Monotonicity gives φ c ≤ φ t₁ = a.
  have hφc_upper : φ c ≤ a := by
    have hmono : φ c ≤ φ t₁ := hm hc_mem ht₁ (Set.mem_Icc.mp ht₁).1
    rw [hφt₁] at hmono
    exact hmono
  -- So φ c = a.
  have hφc : φ c = a := le_antisymm hφc_upper hφc_lower
  -- The right endpoint b lies in the image of [c, d].
  have hb_mem : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hb_image : b ∈ φ '' Set.Icc c d := by
    rw [himg]
    exact hb_mem
  -- Pick a point t₂ in [c, d] with φ t₂ = b.
  obtain ⟨t₂, ht₂, hφt₂⟩ := hb_image
  -- φ d lies in [a, b].
  have hφd_mem : φ d ∈ Set.Icc a b := by
    rw [← himg]
    exact ⟨d, hd_mem, rfl⟩
  -- Hence φ d ≤ b.
  have hφd_upper : φ d ≤ b := (Set.mem_Icc.mp hφd_mem).2
  -- Monotonicity gives b = φ t₂ ≤ φ d.
  have hφd_lower : b ≤ φ d := by
    have hmono : φ t₂ ≤ φ d := hm ht₂ hd_mem (Set.mem_Icc.mp ht₂).2
    rw [hφt₂] at hmono
    exact hmono
  -- So φ d = b.
  have hφd : φ d = b := le_antisymm hφd_upper hφd_lower
  -- Every value φ t on [c, d] lies in [a, b] and has the derivative φ' t.
  have hφ3 : ∀ t ∈ Set.Icc c d, φ t ∈ Set.Icc a b ∧ HasDer (Set.Icc c d) φ t (φ' t) := by
    intro t ht
    constructor
    · rw [← himg]
      exact ⟨t, ht, rfl⟩
    · exact hφ t ht
  -- The endpoint values satisfy φ c ≤ φ d.
  have hle : φ c ≤ φ d := by
    rw [hφc, hφd]
    exact le_of_lt hab
  -- Rewrite the left side using the endpoint values.
  have hleft : integral a b f = integral (φ c) (φ d) f := by
    rw [hφc, hφd]
  -- Apply the substitution theorem for an increasing φ with these endpoints.
  rw [hleft]
  exact (t6_6_3 a b c d hab hcd f φ φ' hf hφ3 hφ' hle).symm
end P_t6_6_6
alias t6_6_6 := P_t6_6_6.t6_6_6

/- 6.2.4b: The common limit of the Darboux sums is the integral -/
namespace P_t6_2_4b
theorem t6_2_4b (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) (P : ℕ → Partition a b) (hP : MeshToZero P) : Lim (fun n => lowerSum f (P n)) (integral a b f) ∧ Lim (fun n => upperSum f (P n)) (integral a b f) := by
  -- Integrability gives boundedness and equality of the two integrals.
  have hparts : BddOn a b f ∧ lowerInt a b f = upperInt a b f := hf
  -- The lower and upper sums converge to their respective Darboux integrals.
  have hlimits :
      Lim (fun n => lowerSum f (P n)) (lowerInt a b f) ∧
        Lim (fun n => upperSum f (P n)) (upperInt a b f) :=
    t6_2_3 a b hab f hparts.1 P hP
  -- The integral equals the lower Darboux integral by definition.
  have hlower : integral a b f = lowerInt a b f := by
    rfl
  -- The integral also equals the upper Darboux integral by integrability.
  have hupper : integral a b f = upperInt a b f := by
    rw [hlower, hparts.2]
  constructor
  · -- The lower sums converge to the integral.
    simpa [hlower] using hlimits.1
  · -- The upper sums converge to the integral.
    simpa [hupper] using hlimits.2
end P_t6_2_4b
alias t6_2_4b := P_t6_2_4b.t6_2_4b

/- 6.5.6c: The integral as a function of its upper limit is continuous -/
namespace P_t6_5_6c
theorem t6_5_6c (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Integrable a b f) : ContOn (Set.Icc a b) (fun x => integral a x f) := by
  -- Take a point x₀ of the interval and a tolerance ε > 0.
  intro x₀ hx₀ ε hε
  -- Get a uniform bound K for |f| on [a, b].
  obtain ⟨K, hKbound⟩ := hf.1
  -- The bound K is nonnegative, since |f a| ≤ K and |f a| ≥ 0.
  have hK : 0 ≤ K := by
    have haK := hKbound a ⟨le_rfl, hab⟩
    linarith [abs_nonneg (f a)]
  -- The number K + 1 is strictly positive.
  have hden : 0 < K + 1 := by linarith
  -- Choose δ = ε / (K + 1), which is positive.
  refine ⟨ε / (K + 1), div_pos hε hden, ?_⟩
  -- Take x in the interval with |x - x₀| < δ.
  intro x hx hdist
  -- Rewrite the goal without the lambda, so the integrals appear directly.
  show |integral a x f - integral a x₀ f| < ε
  -- Turn the distance bound into |x - x₀| · (K + 1) < ε.
  have hsmall : |x - x₀| * (K + 1) < ε :=
    (lt_div_iff₀ hden).mp hdist
  -- The integral estimate gives |∫₀^x f - ∫₀^x₀ f| ≤ K · |x - x₀|.
  have hLip : |integral a x f - integral a x₀ f| ≤ K * |x - x₀| :=
    t6_5_6a a b K hab f hf hKbound x₀ hx₀ x hx
  -- Since K ≤ K + 1, the bound K · |x - x₀| is at most (K + 1) · |x - x₀|, which is less than ε.
  have hfinal : K * |x - x₀| ≤ (K + 1) * |x - x₀| := by
    nlinarith [abs_nonneg (x - x₀)]
  -- Combine the estimates to get the strict inequality.
  have hend : (K + 1) * |x - x₀| < ε := by
    nlinarith [hsmall, abs_nonneg (x - x₀)]
  linarith [hLip, hfinal, hend]
end P_t6_5_6c
alias t6_5_6c := P_t6_5_6c.t6_5_6c

/- 6.6.1b: The integrals in integration by parts exist -/
namespace P_t6_6_1b
theorem t6_6_1b (a b : ℝ) (hab : a < b) (f g f' g' : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) f x (f' x)) (hg : ∀ x ∈ Set.Icc a b, HasDer (Set.Icc a b) g x (g' x)) (hf' : Integrable a b f') (hg' : Integrable a b g') : Integrable a b (fun x => f' x * g x) ∧ Integrable a b (fun x => f x * g' x) := by
  -- The interval endpoints are ordered.
  have hle : a ≤ b := le_of_lt hab
  -- The derivative hypothesis gives continuity of f on the interval.
  have hfc : ContOn (Set.Icc a b) f := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) f x (f' x) (hf x hx)
  -- The derivative hypothesis gives continuity of g on the interval.
  have hgc : ContOn (Set.Icc a b) g := by
    intro x hx
    exact t4_1_2 (Set.Icc a b) g x (g' x) (hg x hx)
  -- Continuity makes f integrable on the interval.
  have hfi : Integrable a b f := t6_1_9 a b hle f hfc
  -- Continuity makes g integrable on the interval.
  have hgi : Integrable a b g := t6_1_9 a b hle g hgc
  -- The product of f' and g is integrable.
  have h1 : Integrable a b (fun x => f' x * g x) :=
    t6_4_3 a b hle f' g hf' hgi
  -- The product of f and g' is integrable.
  have h2 : Integrable a b (fun x => f x * g' x) :=
    t6_4_3 a b hle f g' hfi hg'
  exact ⟨h1, h2⟩
end P_t6_6_1b
alias t6_6_1b := P_t6_6_1b.t6_6_1b

/- 6.6.3c: The integral in the substitution rule exists -/
namespace P_t6_6_3c
theorem t6_6_3c (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f φ φ' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hφ : ∀ t ∈ Set.Icc c d, φ t ∈ Set.Icc a b ∧ HasDer (Set.Icc c d) φ t (φ' t)) (hφ' : Integrable c d φ') : Integrable c d (fun t => f (φ t) * φ' t) := by
  -- The interval endpoints are ordered.
  have hcd_le : c ≤ d := le_of_lt hcd
  -- The composition f ∘ φ is continuous on [c, d].
  have hcomp : ContOn (Set.Icc c d) (fun t => f (φ t)) := by
    intro t ht
    -- The image of this point lies in the domain of f.
    have himage : φ t ∈ Set.Icc a b := (hφ t ht).1
    -- The inner function φ is continuous at this point, since it has a derivative there.
    have hinner : ContAt (Set.Icc c d) φ t :=
      t4_1_2 (Set.Icc c d) φ t (φ' t) (hφ t ht).2
    -- The outer function f is continuous at the image point φ t.
    have houter : ContAt (Set.Icc a b) f (φ t) := hf (φ t) himage
    -- So the composition is continuous at t.
    exact t3_4_2 (Set.Icc c d) (Set.Icc a b) φ f t
      (fun x hx => (hφ x hx).1) hinner houter
  -- The composition f ∘ φ is integrable, since it is continuous on [c, d].
  have hcomp_int : Integrable c d (fun t => f (φ t)) :=
    t6_1_9 c d hcd_le (fun t => f (φ t)) hcomp
  -- The product of the integrable functions f ∘ φ and φ' is integrable.
  exact t6_4_3 c d hcd_le (fun t => f (φ t)) φ' hcomp_int hφ'
end P_t6_6_3c
alias t6_6_3c := P_t6_6_3c.t6_6_3c

/- 6.6.3b: Substitution with exchanged limits -/
namespace P_t6_6_3b
-- Helper: a derivative on a larger set I restricts to any subset J of I.
lemma aux_hasDer_restrict_6_6_3b (I J : Set ℝ) (F : ℝ → ℝ) (x d : ℝ)
    (hJI : ∀ y ∈ J, y ∈ I) (h : HasDer I F x d) : HasDer J F x d := by
  unfold HasDer FunLim at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := h ε hε
  exact ⟨δ, hδ, fun y hy hyne hyd => hh y (hJI y hy) hyne hyd⟩

theorem t6_6_3b (a b c d : ℝ) (hab : a < b) (hcd : c < d) (f φ φ' : ℝ → ℝ) (hf : ContOn (Set.Icc a b) f) (hφ : ∀ t ∈ Set.Icc c d, φ t ∈ Set.Icc a b ∧ HasDer (Set.Icc c d) φ t (φ' t)) (hφ' : Integrable c d φ') (hle : φ d ≤ φ c) : integral c d (fun t => f (φ t) * φ' t) = -integral (φ d) (φ c) f := by
  -- Choose an antiderivative F of f on [a,b].
  obtain ⟨F, hFder⟩ := t6_5_7 a b hab f hf
  -- The integrand f(φ t) * φ' t is integrable on [c,d].
  have hprod : Integrable c d (fun t => f (φ t) * φ' t) :=
    t6_6_3c a b c d hab hcd f φ φ' hf hφ hφ'
  -- By the chain rule, F ∘ φ has derivative f(φ t) * φ' t on [c,d].
  have hcompDer (t : ℝ) (ht : t ∈ Set.Icc c d) :
      HasDer (Set.Icc c d) (fun u => F (φ u)) t (f (φ t) * φ' t) := by
    exact t4_2_1 (Set.Icc c d) (Set.Icc a b) φ F t (φ' t) (f (φ t))
      (by intro x hx; exact (hφ x hx).1)
      (hφ t ht).2
      (hFder (φ t) (hφ t ht).1)
  -- F ∘ φ is continuous on [c,d].
  have hcompCont : ContOn (Set.Icc c d) (fun t => F (φ t)) := by
    intro t ht
    exact t4_1_2 (Set.Icc c d) (fun u => F (φ u)) t
      (f (φ t) * φ' t) (hcompDer t ht)
  -- Fundamental theorem on [c,d]: the integral equals F(φ d) - F(φ c).
  have hmain :
      integral c d (fun t => f (φ t) * φ' t) = F (φ d) - F (φ c) := by
    exact t6_5_1 c d hcd (fun t => f (φ t) * φ' t)
      (fun t => F (φ t)) hprod hcompCont
      (by
        intro t ht
        exact hcompDer t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  -- The endpoints φ c and φ d lie in [a,b].
  have hc : a ≤ φ c ∧ φ c ≤ b :=
    (hφ c ⟨le_rfl, le_of_lt hcd⟩).1
  have hd : a ≤ φ d ∧ φ d ≤ b :=
    (hφ d ⟨le_of_lt hcd, le_rfl⟩).1
  -- The reversed interval [φ d, φ c] lies inside [a,b].
  have hrevSubset : ∀ x ∈ Set.Icc (φ d) (φ c), x ∈ Set.Icc a b := by
    intro x hx
    exact ⟨le_trans hd.1 hx.1, le_trans hx.2 hc.2⟩
  -- f is continuous on the reversed interval, since it is continuous on [a,b].
  have hrevCont : ContOn (Set.Icc (φ d) (φ c)) f := by
    intro x hx ε hε
    obtain ⟨δ, hδ, h⟩ := hf x (hrevSubset x hx) ε hε
    exact ⟨δ, hδ, fun y hy hyd => h y (hrevSubset y hy) hyd⟩
  -- f is integrable on the reversed interval.
  have hrevInt : Integrable (φ d) (φ c) f :=
    t6_1_9 (φ d) (φ c) hle f hrevCont
  -- Split on whether the endpoints coincide.
  rcases eq_or_lt_of_le hle with heq | hlt
  · -- If φ d = φ c, the integral over the reversed interval is zero.
    have hzero : integral (φ d) (φ c) f = 0 := by
      rw [heq]
      exact (t6_4_5e (φ c) f).2
    -- F takes the same value at both equal endpoints.
    have hFeq : F (φ d) = F (φ c) := by
      rw [heq]
    rw [hmain, hzero]
    linarith
  · -- Otherwise F is continuous on the reversed interval.
    have hFcont : ContOn (Set.Icc (φ d) (φ c)) F := by
      intro x hx ε hε
      obtain ⟨δ, hδ, h⟩ := (t4_1_2 (Set.Icc a b) F x (f x) (hFder x (hrevSubset x hx))) ε hε
      exact ⟨δ, hδ, fun y hy hyd => h y (hrevSubset y hy) hyd⟩
    -- F has derivative f on the interior of the reversed interval.
    have hsubDer : ∀ x ∈ Set.Ioo (φ d) (φ c),
        HasDer (Set.Icc (φ d) (φ c)) F x (f x) := by
      intro x hx
      have hxI : x ∈ Set.Icc a b := hrevSubset x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      exact aux_hasDer_restrict_6_6_3b (Set.Icc a b) (Set.Icc (φ d) (φ c)) F x (f x)
        hrevSubset (hFder x hxI)
    -- Fundamental theorem on the reversed interval: integral = F(φ c) - F(φ d).
    have hrevFtc :
        integral (φ d) (φ c) f = F (φ c) - F (φ d) :=
      t6_5_1 (φ d) (φ c) hlt f F hrevInt hFcont hsubDer
    -- Combine the two evaluations.
    rw [hmain, hrevFtc]
    ring
end P_t6_6_3b
alias t6_6_3b := P_t6_6_3b.t6_6_3b

