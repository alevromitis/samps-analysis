import AnalysisProofs.III.Definitions
import AnalysisProofs.I.Derivatives
import AnalysisProofs.I.Integral
import AnalysisProofs.II.Differentiation
import AnalysisProofs.III.Integrals
import AnalysisProofs.III.Surfaces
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

/-! # Potentials, curl and divergence -/

open Course
set_option linter.all false

/- III.9.1a: Fixing one variable -/
namespace P_tIII_9_1a
theorem tIII_9_1a (W : Set (ℝ × ℝ × ℝ)) (hW : Open3 W) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 W f fx fy fz) (c : ℝ) : (Open2 {p : ℝ × ℝ | (p.1, p.2, c) ∈ W} ∧ C1On {p : ℝ × ℝ | (p.1, p.2, c) ∈ W} (fun x y => f x y c) (fun x y => fx x y c) (fun x y => fy x y c)) ∧ (Open2 {p : ℝ × ℝ | (p.1, c, p.2) ∈ W} ∧ C1On {p : ℝ × ℝ | (p.1, c, p.2) ∈ W} (fun x z => f x c z) (fun x z => fx x c z) (fun x z => fz x c z)) ∧ (Open2 {p : ℝ × ℝ | (c, p.1, p.2) ∈ W} ∧ C1On {p : ℝ × ℝ | (c, p.1, p.2) ∈ W} (fun y z => f c y z) (fun y z => fy c y z) (fun y z => fz c y z)) := by
  constructor
  · constructor
    · intro x y hxy
      -- The open ball around the corresponding point stays in the slice.
      have hmem : (x, y, c) ∈ W := hxy
      obtain ⟨r, hr, hball⟩ := hW x y c hmem
      refine ⟨r, hr, ?_⟩
      intro u v hu hv
      exact hball u v c hu hv (by simpa using hr)
    · intro x y hxy
      -- The slice inherits the two partial derivatives and their continuity.
      have hmem : (x, y, c) ∈ W := hxy
      obtain ⟨hfx, hfy, hfz, hctsx, hctsy, hctsz⟩ := hf x y c hmem
      constructor
      · exact hfx
      constructor
      · exact hfy
      constructor
      · intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := hctsx ε hε
        refine ⟨δ, hδ, ?_⟩
        intro u v hu hv
        simpa using hbound u v c hu hv (by simpa using hδ)
      · intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := hctsy ε hε
        refine ⟨δ, hδ, ?_⟩
        intro u v hu hv
        simpa using hbound u v c hu hv (by simpa using hδ)
  · constructor
    · constructor
      · intro x z hxz
        -- The open ball around the corresponding point stays in the slice.
        have hmem : (x, c, z) ∈ W := hxz
        obtain ⟨r, hr, hball⟩ := hW x c z hmem
        refine ⟨r, hr, ?_⟩
        intro u v hu hv
        exact hball u c v hu (by simpa using hr) hv
      · intro x z hxz
        -- The slice inherits the two partial derivatives and their continuity.
        have hmem : (x, c, z) ∈ W := hxz
        obtain ⟨hfx, hfy, hfz, hctsx, hctsy, hctsz⟩ := hf x c z hmem
        constructor
        · exact hfx
        constructor
        · exact hfz
        constructor
        · intro ε hε
          obtain ⟨δ, hδ, hbound⟩ := hctsx ε hε
          refine ⟨δ, hδ, ?_⟩
          intro u v hu hv
          simpa using hbound u c v hu (by simpa using hδ) hv
        · intro ε hε
          obtain ⟨δ, hδ, hbound⟩ := hctsz ε hε
          refine ⟨δ, hδ, ?_⟩
          intro u v hu hv
          simpa using hbound u c v hu (by simpa using hδ) hv
    · constructor
      · intro y z hyz
        -- The open ball around the corresponding point stays in the slice.
        have hmem : (c, y, z) ∈ W := hyz
        obtain ⟨r, hr, hball⟩ := hW c y z hmem
        refine ⟨r, hr, ?_⟩
        intro u v hu hv
        exact hball c u v (by simpa using hr) hu hv
      · intro y z hyz
        -- The slice inherits the two partial derivatives and their continuity.
        have hmem : (c, y, z) ∈ W := hyz
        obtain ⟨hfx, hfy, hfz, hctsx, hctsy, hctsz⟩ := hf c y z hmem
        constructor
        · exact hfy
        constructor
        · exact hfz
        constructor
        · intro ε hε
          obtain ⟨δ, hδ, hbound⟩ := hctsy ε hε
          refine ⟨δ, hδ, ?_⟩
          intro u v hu hv
          simpa using hbound c u v (by simpa using hδ) hu hv
        · intro ε hε
          obtain ⟨δ, hδ, hbound⟩ := hctsz ε hε
          refine ⟨δ, hδ, ?_⟩
          intro u v hu hv
          simpa using hbound c u v (by simpa using hδ) hu hv
end P_tIII_9_1a
alias tIII_9_1a := P_tIII_9_1a.tIII_9_1a

/- III.9.1: The curl of a gradient is zero -/
namespace P_tIII_9_1
theorem tIII_9_1 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f A B C) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) : ∀ x y z, (x, y, z) ∈ U → Cy x y z - Bz x y z = 0 ∧ Az x y z - Cx x y z = 0 ∧ Bx x y z - Ay x y z = 0 := by
  intro x y z hxyz
  -- Fix x: the slice of f in (y, z) has partials B and C, which are C1 on the slice.
  have hV1 := (tIII_9_1a U hU f A B C hf x).2.2.1
  have hX1 := (tIII_9_1a U hU f A B C hf x).2.2.2
  -- Fix x: the slice of B has partials By and Bz.
  have hXu1 := (tIII_9_1a U hU B Bx By Bz hB x).2.2.2
  -- Fix x: the slice of C has partials Cy and Cz.
  have hXv1 := (tIII_9_1a U hU C Cx Cy Cz hC x).2.2.2
  -- The point (y, z) lies in the slice for x.
  have hpt1 : (y, z) ∈ {p : ℝ × ℝ | (x, p.1, p.2) ∈ U} := hxyz
  -- Mixed partials agree on this slice: Bz = Cy.
  have heq1 : Bz x y z = Cy x y z :=
    tIII_7_2b _ hV1 _ _ _ _ _ _ _ hX1 hXu1 hXv1 y z hpt1
  -- Fix y: the slice of f in (x, z) has partials A and C.
  have hV2 := (tIII_9_1a U hU f A B C hf y).2.1.1
  have hX2 := (tIII_9_1a U hU f A B C hf y).2.1.2
  -- Fix y: the slice of A has partials Ax and Az.
  have hXu2 := (tIII_9_1a U hU A Ax Ay Az hA y).2.1.2
  -- Fix y: the slice of C has partials Cx and Cz.
  have hXv2 := (tIII_9_1a U hU C Cx Cy Cz hC y).2.1.2
  -- The point (x, z) lies in the slice for y.
  have hpt2 : (x, z) ∈ {p : ℝ × ℝ | (p.1, y, p.2) ∈ U} := hxyz
  -- Mixed partials agree on this slice: Az = Cx.
  have heq2 : Az x y z = Cx x y z :=
    tIII_7_2b _ hV2 _ _ _ _ _ _ _ hX2 hXu2 hXv2 x z hpt2
  -- Fix z: the slice of f in (x, y) has partials A and B.
  have hV3 := (tIII_9_1a U hU f A B C hf z).1.1
  have hX3 := (tIII_9_1a U hU f A B C hf z).1.2
  -- Fix z: the slice of A has partials Ax and Ay.
  have hXu3 := (tIII_9_1a U hU A Ax Ay Az hA z).1.2
  -- Fix z: the slice of B has partials Bx and By.
  have hXv3 := (tIII_9_1a U hU B Bx By Bz hB z).1.2
  -- The point (x, y) lies in the slice for z.
  have hpt3 : (x, y) ∈ {p : ℝ × ℝ | (p.1, p.2, z) ∈ U} := hxyz
  -- Mixed partials agree on this slice: Ay = Bx.
  have heq3 : Ay x y z = Bx x y z :=
    tIII_7_2b _ hV3 _ _ _ _ _ _ _ hX3 hXu3 hXv3 x y hpt3
  -- Combine the three equalities into the requested differences being zero.
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
end P_tIII_9_1
alias tIII_9_1 := P_tIII_9_1.tIII_9_1

/- III.9.2: The divergence of a curl is zero -/
namespace P_tIII_9_2
theorem tIII_9_2_sub (I : Set ℝ) (f g : ℝ → ℝ) (x₀ d e : ℝ) (hf : HasDer I f x₀ d) (hg : HasDer I g x₀ e) :
    HasDer I (fun s => f s - g s) x₀ (d - e) := by
  -- Multiply g by -1 and add it to f.
  have h2 := t4_1_4a I f (fun s => (-1) * g s) x₀ d ((-1) * e) hf (t4_1_4d I g x₀ (-1) e hg)
  -- Rewrite the difference as a sum with a scalar multiple.
  have e1 : (fun s => f s - g s) = (fun s => f s + (-1) * g s) := by
    funext s
    ring
  have e2 : d - e = d + (-1) * e := by ring
  rw [e1, e2]
  exact h2

theorem tIII_9_2 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (A B C Ay Az Bx Bz Cx Cy Ayz Azy Bxz Bzx Cxy Cyx : ℝ → ℝ → ℝ → ℝ) (h : ∀ x y z, (x, y, z) ∈ U → (HasDer Set.univ (fun s => A x s z) y (Ay x y z) ∧ HasDer Set.univ (fun s => A x y s) z (Az x y z) ∧ HasDer Set.univ (fun s => Ay x y s) z (Ayz x y z) ∧ HasDer Set.univ (fun s => Az x s z) y (Azy x y z)) ∧ (HasDer Set.univ (fun s => B s y z) x (Bx x y z) ∧ HasDer Set.univ (fun s => B x y s) z (Bz x y z) ∧ HasDer Set.univ (fun s => Bx x y s) z (Bxz x y z) ∧ HasDer Set.univ (fun s => Bz s y z) x (Bzx x y z)) ∧ (HasDer Set.univ (fun s => C s y z) x (Cx x y z) ∧ HasDer Set.univ (fun s => C x s z) y (Cy x y z) ∧ HasDer Set.univ (fun s => Cx x s z) y (Cxy x y z) ∧ HasDer Set.univ (fun s => Cy s y z) x (Cyx x y z)) ∧ Cts3 Ayz x y z ∧ Cts3 Azy x y z ∧ Cts3 Bxz x y z ∧ Cts3 Bzx x y z ∧ Cts3 Cxy x y z ∧ Cts3 Cyx x y z) : ∀ x y z, (x, y, z) ∈ U → HasDer Set.univ (fun s => Cy s y z - Bz s y z) x (Cyx x y z - Bzx x y z) ∧ HasDer Set.univ (fun s => Az x s z - Cx x s z) y (Azy x y z - Cxy x y z) ∧ HasDer Set.univ (fun s => Bx x y s - Ay x y s) z (Bxz x y z - Ayz x y z) ∧ (Cyx x y z - Bzx x y z) + (Azy x y z - Cxy x y z) + (Bxz x y z - Ayz x y z) = 0 := by
  intro x y z hxyz
  -- Take a box around the point that lies inside U.
  obtain ⟨r, hr, hball⟩ := hU x y z hxyz
  -- Unpack all the derivative and continuity data at the point.
  obtain ⟨⟨hA1, hA2, hA3, hA4⟩, ⟨hB1, hB2, hB3, hB4⟩, ⟨hC1, hC2, hC3, hC4⟩, hAyzC, hAzyC, hBxzC, hBzxC, hCxyC, hCyxC⟩ := h x y z hxyz
  -- Fixing z, the mixed partials of C are continuous in (x, y).
  have hCxy2 : Cts2 (fun u v => Cxy u v z) x y := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hCxyC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb u v z hu hv (by rw [sub_self, abs_zero]; exact hδ)
  have hCyx2 : Cts2 (fun u v => Cyx u v z) x y := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hCyxC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb u v z hu hv (by rw [sub_self, abs_zero]; exact hδ)
  -- The four derivative facts for C hold near (x, y) with z fixed.
  have hCmixed : ∀ u v, |u - x| < r → |v - y| < r → HasDer Set.univ (fun s => C s v z) u (Cx u v z) ∧ HasDer Set.univ (fun t => C u t z) v (Cy u v z) ∧ HasDer Set.univ (fun t => Cx u t z) v (Cxy u v z) ∧ HasDer Set.univ (fun s => Cy s v z) u (Cyx u v z) := by
    intro u v hu hv
    have huv : (u, v, z) ∈ U := hball u v z hu hv (by rw [sub_self, abs_zero]; exact hr)
    obtain ⟨hc1, hc2, hc3, hc4⟩ := (h u v z huv).2.2.1
    exact ⟨hc1, hc2, hc3, hc4⟩
  -- Mixed partials of C agree (Schwarz/Clairaut type theorem).
  have hC : Cxy x y z = Cyx x y z :=
    tII_6_11 (fun u v => C u v z) (fun u v => Cx u v z) (fun u v => Cy u v z)
      (fun u v => Cxy u v z) (fun u v => Cyx u v z) x y r hr hCmixed hCxy2 hCyx2
  -- Fixing x, the mixed partials of A are continuous in (y, z).
  have hAyz2 : Cts2 (fun u v => Ayz x u v) y z := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hAyzC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb x u v (by rw [sub_self, abs_zero]; exact hδ) hu hv
  have hAzy2 : Cts2 (fun u v => Azy x u v) y z := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hAzyC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb x u v (by rw [sub_self, abs_zero]; exact hδ) hu hv
  -- The four derivative facts for A hold near (y, z) with x fixed.
  have hAmixed : ∀ u v, |u - y| < r → |v - z| < r → HasDer Set.univ (fun s => A x s v) u (Ay x u v) ∧ HasDer Set.univ (fun t => A x u t) v (Az x u v) ∧ HasDer Set.univ (fun t => Ay x u t) v (Ayz x u v) ∧ HasDer Set.univ (fun s => Az x s v) u (Azy x u v) := by
    intro u v hu hv
    have huv : (x, u, v) ∈ U := hball x u v (by rw [sub_self, abs_zero]; exact hr) hu hv
    obtain ⟨ha1, ha2, ha3, ha4⟩ := (h x u v huv).1
    exact ⟨ha1, ha2, ha3, ha4⟩
  -- Mixed partials of A agree.
  have hA : Ayz x y z = Azy x y z :=
    tII_6_11 (fun u v => A x u v) (fun u v => Ay x u v) (fun u v => Az x u v)
      (fun u v => Ayz x u v) (fun u v => Azy x u v) y z r hr hAmixed hAyz2 hAzy2
  -- Fixing y, the mixed partials of B are continuous in (x, z).
  have hBxz2 : Cts2 (fun u v => Bxz u y v) x z := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hBxzC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb u y v hu (by rw [sub_self, abs_zero]; exact hδ) hv
  have hBzx2 : Cts2 (fun u v => Bzx u y v) x z := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hBzxC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro u v hu hv
    exact hb u y v hu (by rw [sub_self, abs_zero]; exact hδ) hv
  -- The four derivative facts for B hold near (x, z) with y fixed.
  have hBmixed : ∀ u v, |u - x| < r → |v - z| < r → HasDer Set.univ (fun s => B s y v) u (Bx u y v) ∧ HasDer Set.univ (fun t => B u y t) v (Bz u y v) ∧ HasDer Set.univ (fun t => Bx u y t) v (Bxz u y v) ∧ HasDer Set.univ (fun s => Bz s y v) u (Bzx u y v) := by
    intro u v hu hv
    have huv : (u, y, v) ∈ U := hball u y v hu (by rw [sub_self, abs_zero]; exact hr) hv
    obtain ⟨hb1, hb2, hb3, hb4⟩ := (h u y v huv).2.1
    exact ⟨hb1, hb2, hb3, hb4⟩
  -- Mixed partials of B agree.
  have hB : Bxz x y z = Bzx x y z :=
    tII_6_11 (fun u v => B u y v) (fun u v => Bx u y v) (fun u v => Bz u y v)
      (fun u v => Bxz u y v) (fun u v => Bzx u y v) x z r hr hBmixed hBxz2 hBzx2
  -- First component: subtract the derivatives of Bz and Cy in s.
  have part1 : HasDer Set.univ (fun s => Cy s y z - Bz s y z) x (Cyx x y z - Bzx x y z) :=
    tIII_9_2_sub Set.univ (fun s => Cy s y z) (fun s => Bz s y z) x (Cyx x y z) (Bzx x y z) hC4 hB4
  -- Second component: subtract the derivatives of Cx and Az in t.
  have part2 : HasDer Set.univ (fun s => Az x s z - Cx x s z) y (Azy x y z - Cxy x y z) :=
    tIII_9_2_sub Set.univ (fun s => Az x s z) (fun s => Cx x s z) y (Azy x y z) (Cxy x y z) hA4 hC3
  -- Third component: subtract the derivatives of Ay and Bx in u.
  have part3 : HasDer Set.univ (fun s => Bx x y s - Ay x y s) z (Bxz x y z - Ayz x y z) :=
    tIII_9_2_sub Set.univ (fun s => Bx x y s) (fun s => Ay x y s) z (Bxz x y z) (Ayz x y z) hB3 hA3
  -- The sum of the three differences vanishes, since each mixed pair is equal.
  have part4 : (Cyx x y z - Bzx x y z) + (Azy x y z - Cxy x y z) + (Bxz x y z - Ayz x y z) = 0 := by
    linarith [hC, hA, hB]
  exact ⟨part1, part2, part3, part4⟩
end P_tIII_9_2
alias tIII_9_2 := P_tIII_9_2.tIII_9_2

/- III.9.3: Fundamental theorem for line integrals in space -/
namespace P_tIII_9_3
theorem tIII_9_3 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (α β : ℝ) (hαβ : α < β) (X Y Z X' Y' Z' : ℝ → ℝ) (hγ : Curve3 U α β X Y Z X' Y' Z') : integral α β (fun t => fx (X t) (Y t) (Z t) * X' t + fy (X t) (Y t) (Z t) * Y' t + fz (X t) (Y t) (Z t) * Z' t) = f (X β) (Y β) (Z β) - f (X α) (Y α) (Z α) := by
  -- The coordinate functions are continuous on the parameter interval.
  have hXon : ContinuousOn X (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) X).mp (by
      intro s hs
      exact t4_1_2 (Set.Icc α β) X s (X' s) ((hγ.1 s hs).2.1))
  have hYon : ContinuousOn Y (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) Y).mp (by
      intro s hs
      exact t4_1_2 (Set.Icc α β) Y s (Y' s) ((hγ.1 s hs).2.2.1))
  have hZon : ContinuousOn Z (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) Z).mp (by
      intro s hs
      exact t4_1_2 (Set.Icc α β) Z s (Z' s) ((hγ.1 s hs).2.2.2))

  -- The coordinate derivatives are continuous on the parameter interval.
  have hXpon : ContinuousOn X' (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) X').mp hγ.2.1
  have hYpon : ContinuousOn Y' (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) Y').mp hγ.2.2.1
  have hZpon : ContinuousOn Z' (Set.Icc α β) :=
    (tIII_0_0d (Set.Icc α β) Z').mp hγ.2.2.2

  -- The composite has the derivative given by the chain rule.
  have hder : ∀ t ∈ Set.Icc α β,
      HasDer (Set.Icc α β) (fun s => f (X s) (Y s) (Z s)) t
        (fx (X t) (Y t) (Z t) * X' t +
          fy (X t) (Y t) (Z t) * Y' t +
          fz (X t) (Y t) (Z t) * Z' t) := by
    intro t htIcc
    exact tIII_7_0 U hU (Set.Icc α β) f fx fy fz hf X Y Z t
      (X' t) (Y' t) (Z' t) htIcc (hγ.1 t htIcc).1
      ((hγ.1 t htIcc).2.1) ((hγ.1 t htIcc).2.2.1)
      ((hγ.1 t htIcc).2.2.2)

  -- The composite is continuous on the interval by its derivative.
  have hF : ContOn (Set.Icc α β) (fun s => f (X s) (Y s) (Z s)) := by
    intro t ht
    exact t4_1_2 (Set.Icc α β) (fun s => f (X s) (Y s) (Z s)) t
      (fx (X t) (Y t) (Z t) * X' t +
        fy (X t) (Y t) (Z t) * Y' t +
        fz (X t) (Y t) (Z t) * Z' t)
      (hder t ht)

  -- The integrand is continuous on the parameter interval.
  have hG : ContinuousOn
      (fun t => fx (X t) (Y t) (Z t) * X' t +
        fy (X t) (Y t) (Z t) * Y' t +
        fz (X t) (Y t) (Z t) * Z' t) (Set.Icc α β) := by
    intro t ht
    have hXw : ContinuousWithinAt X (Set.Icc α β) t :=
      hXon.continuousWithinAt ht
    have hYw : ContinuousWithinAt Y (Set.Icc α β) t :=
      hYon.continuousWithinAt ht
    have hZw : ContinuousWithinAt Z (Set.Icc α β) t :=
      hZon.continuousWithinAt ht
    have hXpw : ContinuousWithinAt X' (Set.Icc α β) t :=
      hXpon.continuousWithinAt ht
    have hYpw : ContinuousWithinAt Y' (Set.Icc α β) t :=
      hYpon.continuousWithinAt ht
    have hZpw : ContinuousWithinAt Z' (Set.Icc α β) t :=
      hZpon.continuousWithinAt ht

    -- The curve takes values in the open set at this parameter.
    have hpoint : (X t, Y t, Z t) ∈ U := (hγ.1 t ht).1
    -- The curve itself is continuous within the interval.
    have hcurve : ContinuousWithinAt (fun s => (X s, Y s, Z s))
        (Set.Icc α β) t :=
      hXw.prodMk (hYw.prodMk hZw)

    -- Each partial derivative is continuous at the point on the curve.
    have hfxAt : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2) (X t, Y t, Z t) :=
      (tIII_0_0c.2 fx (X t) (Y t) (Z t)).mp
        ((hf (X t) (Y t) (Z t) hpoint).2.2.2.1)
    have hfyAt : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fy p.1 p.2.1 p.2.2) (X t, Y t, Z t) :=
      (tIII_0_0c.2 fy (X t) (Y t) (Z t)).mp
        ((hf (X t) (Y t) (Z t) hpoint).2.2.2.2.1)
    have hfzAt : ContinuousAt
        (fun p : ℝ × ℝ × ℝ => fz p.1 p.2.1 p.2.2) (X t, Y t, Z t) :=
      (tIII_0_0c.2 fz (X t) (Y t) (Z t)).mp
        ((hf (X t) (Y t) (Z t) hpoint).2.2.2.2.2)

    -- Composing these partial derivatives with the curve preserves continuity.
    have hfxw : ContinuousWithinAt (fun s => fx (X s) (Y s) (Z s))
        (Set.Icc α β) t := by
      exact ContinuousAt.comp_continuousWithinAt (g := fun p : ℝ × ℝ × ℝ => fx p.1 p.2.1 p.2.2)
        (f := fun s => (X s, Y s, Z s)) hfxAt hcurve
    have hfyw : ContinuousWithinAt (fun s => fy (X s) (Y s) (Z s))
        (Set.Icc α β) t := by
      exact ContinuousAt.comp_continuousWithinAt (g := fun p : ℝ × ℝ × ℝ => fy p.1 p.2.1 p.2.2)
        (f := fun s => (X s, Y s, Z s)) hfyAt hcurve
    have hfzw : ContinuousWithinAt (fun s => fz (X s) (Y s) (Z s))
        (Set.Icc α β) t := by
      exact ContinuousAt.comp_continuousWithinAt (g := fun p : ℝ × ℝ × ℝ => fz p.1 p.2.1 p.2.2)
        (f := fun s => (X s, Y s, Z s)) hfzAt hcurve

    -- Products and sums of the continuous terms give a continuous integrand.
    have hterm1 : ContinuousWithinAt
        (fun s => fx (X s) (Y s) (Z s) * X' s) (Set.Icc α β) t :=
      hfxw.mul hXpw
    have hterm2 : ContinuousWithinAt
        (fun s => fy (X s) (Y s) (Z s) * Y' s) (Set.Icc α β) t :=
      hfyw.mul hYpw
    have hterm3 : ContinuousWithinAt
        (fun s => fz (X s) (Y s) (Z s) * Z' s) (Set.Icc α β) t :=
      hfzw.mul hZpw
    exact (hterm1.add hterm2).add hterm3

  -- Continuity makes the integrand integrable.
  have hint : Integrable α β
      (fun t => fx (X t) (Y t) (Z t) * X' t +
        fy (X t) (Y t) (Z t) * Y' t +
        fz (X t) (Y t) (Z t) * Z' t) :=
    t6_1_9 α β (le_of_lt hαβ) (fun t => fx (X t) (Y t) (Z t) * X' t +
      fy (X t) (Y t) (Z t) * Y' t +
      fz (X t) (Y t) (Z t) * Z' t)
      ((tIII_0_0d (Set.Icc α β) _).mpr hG)

  -- The fundamental theorem evaluates the integral at the endpoints.
  exact t6_5_1 α β hαβ
    (fun t => fx (X t) (Y t) (Z t) * X' t +
      fy (X t) (Y t) (Z t) * Y' t +
      fz (X t) (Y t) (Z t) * Z' t)
    (fun t => f (X t) (Y t) (Z t)) hint hF
    (fun t ht => hder t (Set.Ioo_subset_Icc_self ht))
end P_tIII_9_3
alias tIII_9_3 := P_tIII_9_3.tIII_9_3

/- III.9.4b: The integrand of the potential in space, differentiated in x -/
namespace P_tIII_9_4b
lemma pullContinuousOn3
    (U : Set (ℝ × ℝ × ℝ)) (D : Set (ℝ × ℝ))
    (q : ℝ × ℝ → ℝ × ℝ × ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hq : Continuous q)
    (hmap : ∀ p ∈ D, q p ∈ U)
    (hf : ∀ a b c, (a, b, c) ∈ U → Cts3 f a b c) :
    ContinuousOn (fun p => f (q p).1 (q p).2.1 (q p).2.2) D := by
  intro p hp
  have hqAt : ContinuousAt q p := hq.continuousAt
  have hcts : Cts3 f (q p).1 (q p).2.1 (q p).2.2 :=
    hf (q p).1 (q p).2.1 (q p).2.2 (hmap p hp)
  have hfAt : ContinuousAt
      (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2) (q p) :=
    ((tIII_0_0c).2 f (q p).1 (q p).2.1 (q p).2.2).mp hcts
  have hcomp : ContinuousAt
      (fun p => f (q p).1 (q p).2.1 (q p).2.2) p :=
    hfAt.comp hqAt
  exact hcomp.continuousWithinAt

theorem tIII_9_4b (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (x y z r : ℝ) (hr : 0 < r) (h : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * s, t * y, t * z) ∈ U) : CtsRect (x - r) (x + r) 0 1 (fun s t => s * A (t * s) (t * y) (t * z) + y * B (t * s) (t * y) (t * z) + z * C (t * s) (t * y) (t * z)) ∧ CtsRect (x - r) (x + r) 0 1 (fun s t => A (t * s) (t * y) (t * z) + s * (t * Ax (t * s) (t * y) (t * z)) + y * (t * Bx (t * s) (t * y) (t * z)) + z * (t * Cx (t * s) (t * y) (t * z))) ∧ ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDer Set.univ (fun u => u * A (t * u) (t * y) (t * z) + y * B (t * u) (t * y) (t * z) + z * C (t * u) (t * y) (t * z)) s (A (t * s) (t * y) (t * z) + s * (t * Ax (t * s) (t * y) (t * z)) + y * (t * Bx (t * s) (t * y) (t * z)) + z * (t * Cx (t * s) (t * y) (t * z))) := by
  -- The rectangle D and the map q sending (s, t) to the point (t*s, t*y, t*z) in space.
  let D : Set (ℝ × ℝ) := Set.Icc (x - r) (x + r) ×ˢ Set.Icc (0 : ℝ) 1
  let q : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2 * p.1, p.2 * y, p.2 * z)

  -- The map q is continuous.
  have hq : Continuous q := by
    fun_prop

  -- The map q sends the rectangle into the open set U.
  have hmap : ∀ p ∈ D, q p ∈ U := by
    intro p hp
    rcases p with ⟨s, t⟩
    rcases hp with ⟨hs, ht⟩
    exact h s hs t ht

  -- The fields A, B, C are continuous at points of U.
  have hA3 : ∀ a b c, (a, b, c) ∈ U → Cts3 A a b c := by
    intro a b c hab
    exact tIII_0_5a U hU A Ax Ay Az hA a b c hab
  have hB3 : ∀ a b c, (a, b, c) ∈ U → Cts3 B a b c := by
    intro a b c hab
    exact tIII_0_5a U hU B Bx By Bz hB a b c hab
  have hC3 : ∀ a b c, (a, b, c) ∈ U → Cts3 C a b c := by
    intro a b c hab
    exact tIII_0_5a U hU C Cx Cy Cz hC a b c hab

  -- The x-partial derivatives Ax, Bx, Cx are continuous at points of U.
  have hAx3 : ∀ a b c, (a, b, c) ∈ U → Cts3 Ax a b c := by
    intro a b c hab
    exact (hA a b c hab).2.2.2.1
  have hBx3 : ∀ a b c, (a, b, c) ∈ U → Cts3 Bx a b c := by
    intro a b c hab
    exact (hB a b c hab).2.2.2.1
  have hCx3 : ∀ a b c, (a, b, c) ∈ U → Cts3 Cx a b c := by
    intro a b c hab
    exact (hC a b c hab).2.2.2.1

  -- Pull each field back along q to the rectangle.
  have hAc : ContinuousOn (fun p : ℝ × ℝ => A (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q A hq hmap hA3
  have hBc : ContinuousOn (fun p : ℝ × ℝ => B (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q B hq hmap hB3
  have hCc : ContinuousOn (fun p : ℝ × ℝ => C (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q C hq hmap hC3
  have hAxc : ContinuousOn (fun p : ℝ × ℝ => Ax (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q Ax hq hmap hAx3
  have hBxc : ContinuousOn (fun p : ℝ × ℝ => Bx (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q Bx hq hmap hBx3
  have hCxc : ContinuousOn (fun p : ℝ × ℝ => Cx (q p).1 (q p).2.1 (q p).2.2) D :=
    pullContinuousOn3 U D q Cx hq hmap hCx3

  -- The coordinate functions s and t are continuous.
  have hsCont : ContinuousOn (fun p : ℝ × ℝ => p.1) D :=
    continuous_fst.continuousOn
  have htCont : ContinuousOn (fun p : ℝ × ℝ => p.2) D :=
    continuous_snd.continuousOn
  have hcY : ContinuousOn (fun _ : ℝ × ℝ => y) D :=
    continuousOn_const
  have hcZ : ContinuousOn (fun _ : ℝ × ℝ => z) D :=
    continuousOn_const

  -- A chain rule for u ↦ g (t * u), proved inside the theorem.
  have chain_aux : ∀ (g : ℝ → ℝ) (g' t s : ℝ), HasDerivAt g g' (t * s) →
      HasDerivAt (fun u => g (t * u)) (t * g') s := by
    intro g g' t s hg
    have hl : HasDerivAt (fun u : ℝ => t * u) t s := by
      have h1 : HasDerivAt (fun u : ℝ => t * u) (t * 1) s :=
        (hasDerivAt_id' s).const_mul t
      exact HasDerivAt.congr_deriv h1 (by ring)
    have hc : HasDerivAt (g ∘ fun u : ℝ => t * u) (g' * t) s :=
      hg.comp s hl
    exact HasDerivAt.congr_deriv hc (by ring)

  -- The first integrand is continuous on the rectangle.
  have hF1 : ContinuousOn
      (fun p : ℝ × ℝ =>
        p.1 * A (p.2 * p.1) (p.2 * y) (p.2 * z) +
        y * B (p.2 * p.1) (p.2 * y) (p.2 * z) +
        z * C (p.2 * p.1) (p.2 * y) (p.2 * z)) D :=
    ((hsCont.mul hAc).add (hcY.mul hBc)).add (hcZ.mul hCc)

  -- The second integrand is continuous on the rectangle.
  have hF2 : ContinuousOn
      (fun p : ℝ × ℝ =>
        A (p.2 * p.1) (p.2 * y) (p.2 * z) +
        p.1 * (p.2 * Ax (p.2 * p.1) (p.2 * y) (p.2 * z)) +
        y * (p.2 * Bx (p.2 * p.1) (p.2 * y) (p.2 * z)) +
        z * (p.2 * Cx (p.2 * p.1) (p.2 * y) (p.2 * z))) D :=
    (((hAc.add (hsCont.mul (htCont.mul hAxc))).add
      (hcY.mul (htCont.mul hBxc))).add (hcZ.mul (htCont.mul hCxc)))

  -- Both continuity claims convert to CtsRect via tIII_0_0a.
  refine ⟨(tIII_0_0a _ _ _ _ _).2 hF1, (tIII_0_0a _ _ _ _ _).2 hF2, ?_⟩

  -- Derivative in s: fix s and t, and use the chain and product rules.
  intro s hs t ht
  apply (t4_1_0 _ _ _).2

  -- Each field has its first-argument derivative at the point (t*s, t*y, t*z).
  have hAg : HasDerivAt (fun w => A w (t * y) (t * z)) (Ax (t * s) (t * y) (t * z)) (t * s) :=
    (t4_1_0 _ _ _).1 (hA (t * s) (t * y) (t * z) (h s hs t ht)).1
  have hBg : HasDerivAt (fun w => B w (t * y) (t * z)) (Bx (t * s) (t * y) (t * z)) (t * s) :=
    (t4_1_0 _ _ _).1 (hB (t * s) (t * y) (t * z) (h s hs t ht)).1
  have hCg : HasDerivAt (fun w => C w (t * y) (t * z)) (Cx (t * s) (t * y) (t * z)) (t * s) :=
    (t4_1_0 _ _ _).1 (hC (t * s) (t * y) (t * z) (h s hs t ht)).1

  -- Chain rule in u for each field.
  have hAd := chain_aux (fun w => A w (t * y) (t * z)) (Ax (t * s) (t * y) (t * z)) t s hAg
  have hBd := (chain_aux (fun w => B w (t * y) (t * z)) (Bx (t * s) (t * y) (t * z)) t s hBg).const_mul y
  have hCd := (chain_aux (fun w => C w (t * y) (t * z)) (Cx (t * s) (t * y) (t * z)) t s hCg).const_mul z

  -- The derivative of u ↦ u is 1.
  have hid : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id' s

  -- Product rule, sum rule, then match the stated derivative.
  have hsum := ((hid.mul hAd).add hBd).add hCd
  exact HasDerivAt.congr_deriv hsum (by ring)
end P_tIII_9_4b
alias tIII_9_4b := P_tIII_9_4b.tIII_9_4b

/- III.9.4c: The derivative of t A(tx, ty, tz) -/
namespace P_tIII_9_4c
theorem tIII_9_4c (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (A Ax Ay Az : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (x y z : ℝ) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * x, t * y, t * z) ∈ U) : integral 0 1 (fun t => A (t * x) (t * y) (t * z) + t * (Ax (t * x) (t * y) (t * z) * x + Ay (t * x) (t * y) (t * z) * y + Az (t * x) (t * y) (t * z) * z)) = A x y z := by
  -- Linear maps s ↦ s * c have derivative c.
  have hlin : ∀ (c t : ℝ), HasDerivAt (fun s : ℝ => s * c) c t := by
    intro c t
    exact ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  -- Continuity in space gives continuity along the segment.
  have key : ∀ (G : ℝ → ℝ → ℝ → ℝ) (t : ℝ), Cts3 G (t * x) (t * y) (t * z) →
      ContinuousAt (fun s : ℝ => G (s * x) (s * y) (s * z)) t := by
    intro G t hG
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (t * x, t * y, t * z) :=
      (tIII_0_0c.2 G (t * x) (t * y) (t * z)).mp hG
    have h2 : ContinuousAt (fun s : ℝ => (s * x, s * y, s * z)) t := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => (s * x, s * y, s * z))
      (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) h1 h2
  have hAc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => A (s * x) (s * y) (s * z)) t :=
    fun t ht => key A t (tIII_0_5a U hU A Ax Ay Az hA _ _ _ (h t ht))
  have hXc := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => key Ax t (hA _ _ _ (h t ht)).2.2.2.1
  have hYc := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => key Ay t (hA _ _ _ (h t ht)).2.2.2.2.1
  have hZc := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => key Az t (hA _ _ _ (h t ht)).2.2.2.2.2
  -- The integrand is continuous, hence integrable.
  have hf : Integrable 0 1 (fun s : ℝ => A (s * x) (s * y) (s * z) + s *
      (Ax (s * x) (s * y) (s * z) * x + Ay (s * x) (s * y) (s * z) * y +
        Az (s * x) (s * y) (s * z) * z)) := by
    refine t6_1_9 0 1 (by norm_num) _ ((tIII_0_0d _ _).mpr ?_)
    intro t ht
    exact ((hAc t ht).add (continuousAt_id.mul
      ((((hXc t ht).mul continuousAt_const).add ((hYc t ht).mul continuousAt_const)).add
        ((hZc t ht).mul continuousAt_const)))).continuousWithinAt
  -- F(s) = s * A(sx, sy, sz) is continuous.
  have hF : ContOn (Set.Icc 0 1) (fun s : ℝ => s * A (s * x) (s * y) (s * z)) := by
    refine (tIII_0_0d _ _).mpr ?_
    intro t ht
    exact (continuousAt_id.mul (hAc t ht)).continuousWithinAt
  -- The integrand is the derivative of F: chain rule and product rule.
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDer (Set.Icc 0 1) (fun s : ℝ => s * A (s * x) (s * y) (s * z)) t
        (A (t * x) (t * y) (t * z) + t *
          (Ax (t * x) (t * y) (t * z) * x + Ay (t * x) (t * y) (t * z) * y +
            Az (t * x) (t * y) (t * z) * z)) := by
    intro t ht'
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht'
    have hG := tIII_7_0 U hU (Set.Icc 0 1) A Ax Ay Az hA
      (fun s => s * x) (fun s => s * y) (fun s => s * z) t x y z ht (h t ht)
      ((t4_1_0w _ _ _ _).mpr (hlin x t).hasDerivWithinAt)
      ((t4_1_0w _ _ _ _).mpr (hlin y t).hasDerivWithinAt)
      ((t4_1_0w _ _ _ _).mpr (hlin z t).hasDerivWithinAt)
    have hid : HasDer (Set.Icc 0 1) (fun s : ℝ => s) t 1 :=
      (t4_1_0w _ _ _ _).mpr (hasDerivAt_id' t).hasDerivWithinAt
    have hprod := t4_1_4b (Set.Icc 0 1) (fun s : ℝ => s)
      (fun s : ℝ => A (s * x) (s * y) (s * z)) t 1 _ hid hG
    convert hprod using 1
    ring
  -- The fundamental theorem evaluates the integral.
  have hint := t6_5_1 0 1 (by norm_num) _ _ hf hF hd
  rw [hint]
  norm_num
end P_tIII_9_4c
alias tIII_9_4c := P_tIII_9_4c.tIII_9_4c

/- III.9.4d: The potential in space has the derivative A in x -/
namespace P_tIII_9_4d
theorem tIII_9_4d (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hs : ∀ x y z, (x, y, z) ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * x, t * y, t * z) ∈ U) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (h : ∀ x y z, (x, y, z) ∈ U → Az x y z = Cx x y z ∧ Bx x y z = Ay x y z) (x y z : ℝ) (hp : (x, y, z) ∈ U) : HasDer Set.univ (fun s => integral 0 1 (fun t => s * A (t * s) (t * y) (t * z) + y * B (t * s) (t * y) (t * z) + z * C (t * s) (t * y) (t * z))) x (A x y z) := by
  -- Openness gives a radius rho around x such that nearby points lie in U.
  obtain ⟨rho, hrho, hopen⟩ := hU x y z hp
  -- Take a half-radius r, so the interval around x stays inside that radius.
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = rho / 2 := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hr_def]
    linarith
  -- Every point of the interval, and its radial segment to the origin, lies in U.
  have hrect : ∀ s ∈ Set.Icc (x - r) (x + r), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t * s, t * y, t * z) ∈ U := by
    intro s hsmem t htmem
    have hsb : x - r ≤ s ∧ s ≤ x + r := hsmem
    have htb : 0 ≤ t ∧ t ≤ 1 := htmem
    -- The first coordinate s is within rho of x.
    have hsx : |s - x| < rho := by
      rw [abs_lt]
      constructor <;> linarith [hsb.1, hsb.2]
    -- The other two coordinates are unchanged, so their distance is 0 < rho.
    have hyy : |y - y| < rho := by
      rw [sub_self, abs_zero]
      exact hrho
    have hzz : |z - z| < rho := by
      rw [sub_self, abs_zero]
      exact hrho
    -- So (s, y, z) lies in U, and scaling by t keeps it in U.
    have hpoint : (s, y, z) ∈ U := hopen s y z hsx hyy hzz
    exact hs s y z hpoint t htb.1 htb.2
  -- The radial integral of the x-derivative identity holds on the interval (tIII_9_4b).
  have hb := tIII_9_4b U hU A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC x y z r hr hrect
  -- Differentiation under the integral sign (tIII_1_10c).
  have hder := tIII_1_10c x r 0 1 hr (by norm_num)
    (fun s t => s * A (t * s) (t * y) (t * z) +
      y * B (t * s) (t * y) (t * z) + z * C (t * s) (t * y) (t * z))
    (fun s t => A (t * s) (t * y) (t * z) +
      s * (t * Ax (t * s) (t * y) (t * z)) +
      y * (t * Bx (t * s) (t * y) (t * z)) +
      z * (t * Cx (t * s) (t * y) (t * z)))
    hb.1 hb.2.1 hb.2.2
  -- On the segment, the curvature identities Az = Cx and Bx = Ay make the two integrands equal pointwise.
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (A (t * x) (t * y) (t * z) +
        x * (t * Ax (t * x) (t * y) (t * z)) +
        y * (t * Bx (t * x) (t * y) (t * z)) +
        z * (t * Cx (t * x) (t * y) (t * z))) =
      (A (t * x) (t * y) (t * z) +
        t * (Ax (t * x) (t * y) (t * z) * x +
          Ay (t * x) (t * y) (t * z) * y +
          Az (t * x) (t * y) (t * z) * z)) := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
    have hpath : (t * x, t * y, t * z) ∈ U := hs x y z hp t ht0 ht1
    obtain ⟨hAzCx, hBxAy⟩ := h (t * x) (t * y) (t * z) hpath
    rw [hBxAy, ← hAzCx]
    ring
  -- Hence the two integrals over [0, 1] are equal (tIII_1_0a).
  have hint : integral 0 1
      (fun t => A (t * x) (t * y) (t * z) +
        x * (t * Ax (t * x) (t * y) (t * z)) +
        y * (t * Bx (t * x) (t * y) (t * z)) +
        z * (t * Cx (t * x) (t * y) (t * z))) =
      integral 0 1
      (fun t => A (t * x) (t * y) (t * z) +
        t * (Ax (t * x) (t * y) (t * z) * x +
          Ay (t * x) (t * y) (t * z) * y +
          Az (t * x) (t * y) (t * z) * z)) :=
    (tIII_1_0a 0 1 _ _ hpoint).2
  -- The segment lies in U for every t in [0, 1].
  have hpathall : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * x, t * y, t * z) ∈ U := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
    exact hs x y z hp t ht0 ht1
  -- The radial integral equals the potential A at (x, y, z) (tIII_9_4c).
  have hc := tIII_9_4c U hU A Ax Ay Az hA x y z hpathall
  have hfin := hint.trans hc
  -- Replacing the derivative value by an equal one keeps the HasDer statement.
  have key : ∀ (f : ℝ → ℝ) (d1 d2 : ℝ), d1 = d2 →
      HasDer Set.univ f x d1 → HasDer Set.univ f x d2 := by
    intro f d1 d2 e hd
    subst e
    exact hd
  exact key _ _ _ hfin hder
end P_tIII_9_4d
alias tIII_9_4d := P_tIII_9_4d.tIII_9_4d

/- III.9.4: A field with zero curl on a star-shaped set has a potential -/
namespace P_tIII_9_4
theorem tIII_9_4 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (hs : ∀ x y z, (x, y, z) ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t * x, t * y, t * z) ∈ U) (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 U A Ax Ay Az) (hB : C1On3 U B Bx By Bz) (hC : C1On3 U C Cx Cy Cz) (h : ∀ x y z, (x, y, z) ∈ U → Cy x y z = Bz x y z ∧ Az x y z = Cx x y z ∧ Bx x y z = Ay x y z) : ∃ f : ℝ → ℝ → ℝ → ℝ, C1On3 U f A B C := by
  -- The same situation with the variables in the order y, x, z.
  have s1 : ∀ (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ), Cts3 g b a c → Cts3 (fun y x z => g x y z) a b c := by
    intro g a b c hg ε hε
    obtain ⟨δ, hδ, h'⟩ := hg ε hε
    exact ⟨δ, hδ, fun u v w hu hv hw => h' v u w hv hu hw⟩
  have o1 : Open3 {p : ℝ × ℝ × ℝ | (p.2.1, p.1, p.2.2) ∈ U} := fun a b c habc => by
    obtain ⟨r, hr, h'⟩ := hU b a c habc
    exact ⟨r, hr, fun u v w hu hv hw => h' v u w hv hu hw⟩
  have t1 : ∀ f fx fy fz : ℝ → ℝ → ℝ → ℝ, C1On3 U f fx fy fz →
      C1On3 {p : ℝ × ℝ × ℝ | (p.2.1, p.1, p.2.2) ∈ U} (fun y x z => f x y z)
        (fun y x z => fy x y z) (fun y x z => fx x y z) (fun y x z => fz x y z) := by
    intro f fx fy fz hf a b c habc
    obtain ⟨d1, d2, d3, c1, c2, c3⟩ := hf b a c habc
    exact ⟨d2, d1, d3, s1 fy a b c c2, s1 fx a b c c1, s1 fz a b c c3⟩
  -- The same with the variables in the order z, x, y.
  have s2 : ∀ (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ), Cts3 g b c a → Cts3 (fun z x y => g x y z) a b c := by
    intro g a b c hg ε hε
    obtain ⟨δ, hδ, h'⟩ := hg ε hε
    exact ⟨δ, hδ, fun u v w hu hv hw => h' v w u hv hw hu⟩
  have o2 : Open3 {p : ℝ × ℝ × ℝ | (p.2.1, p.2.2, p.1) ∈ U} := fun a b c habc => by
    obtain ⟨r, hr, h'⟩ := hU b c a habc
    exact ⟨r, hr, fun u v w hu hv hw => h' v w u hv hw hu⟩
  have t2 : ∀ f fx fy fz : ℝ → ℝ → ℝ → ℝ, C1On3 U f fx fy fz →
      C1On3 {p : ℝ × ℝ × ℝ | (p.2.1, p.2.2, p.1) ∈ U} (fun z x y => f x y z)
        (fun z x y => fz x y z) (fun z x y => fx x y z) (fun z x y => fy x y z) := by
    intro f fx fy fz hf a b c habc
    obtain ⟨d1, d2, d3, c1, c2, c3⟩ := hf b c a habc
    exact ⟨d3, d1, d2, s2 fz a b c c3, s2 fx a b c c1, s2 fy a b c c2⟩
  -- The potential is the integral along the segment from the origin.
  refine ⟨fun x y z => integral 0 1 (fun t => x * A (t * x) (t * y) (t * z) +
    y * B (t * x) (t * y) (t * z) + z * C (t * x) (t * y) (t * z)), ?_⟩
  intro x y z hp
  refine ⟨tIII_9_4d U hU hs A B C Ax Ay Az Bx By Bz Cx Cy Cz hA hB hC
      (fun a b c habc => (h a b c habc).2) x y z hp, ?_, ?_,
    tIII_0_5a U hU A Ax Ay Az hA x y z hp, tIII_0_5a U hU B Bx By Bz hB x y z hp,
    tIII_0_5a U hU C Cx Cy Cz hC x y z hp⟩
  -- The derivative in y.
  · have h1 := tIII_9_4d _ o1 (fun a b c habc t h0 h1 => hs b a c habc t h0 h1)
      _ _ _ _ _ _ _ _ _ _ _ _ (t1 B Bx By Bz hB) (t1 A Ax Ay Az hA) (t1 C Cx Cy Cz hC)
      (fun a b c habc => ⟨(h b a c habc).1.symm, (h b a c habc).2.2.symm⟩) y x z hp
    have e : (fun s => integral 0 1 (fun t => x * A (t * x) (t * s) (t * z) +
        s * B (t * x) (t * s) (t * z) + z * C (t * x) (t * s) (t * z))) =
        fun s => integral 0 1 (fun t => s * B (t * x) (t * s) (t * z) +
          x * A (t * x) (t * s) (t * z) + z * C (t * x) (t * s) (t * z)) := by
      funext s
      congr 1
      funext t
      ring
    show HasDer Set.univ (fun s => integral 0 1 (fun t => x * A (t * x) (t * s) (t * z) +
      s * B (t * x) (t * s) (t * z) + z * C (t * x) (t * s) (t * z))) y (B x y z)
    rw [e]
    exact h1
  -- The derivative in z.
  · have h1 := tIII_9_4d _ o2 (fun a b c habc t h0 h1 => hs b c a habc t h0 h1)
      _ _ _ _ _ _ _ _ _ _ _ _ (t2 C Cx Cy Cz hC) (t2 A Ax Ay Az hA) (t2 B Bx By Bz hB)
      (fun a b c habc => ⟨(h b c a habc).1, (h b c a habc).2.1⟩) z x y hp
    have e : (fun s => integral 0 1 (fun t => x * A (t * x) (t * y) (t * s) +
        y * B (t * x) (t * y) (t * s) + s * C (t * x) (t * y) (t * s))) =
        fun s => integral 0 1 (fun t => s * C (t * x) (t * y) (t * s) +
          x * A (t * x) (t * y) (t * s) + y * B (t * x) (t * y) (t * s)) := by
      funext s
      congr 1
      funext t
      ring
    show HasDer Set.univ (fun s => integral 0 1 (fun t => x * A (t * x) (t * y) (t * s) +
      y * B (t * x) (t * y) (t * s) + s * C (t * x) (t * y) (t * s))) z (C x y z)
    rw [e]
    exact h1
end P_tIII_9_4
alias tIII_9_4 := P_tIII_9_4.tIII_9_4

/- III.9.5a: The integral of a derivative along a segment from zero -/
namespace P_tIII_9_5a
theorem tIII_9_5a (g g' : ℝ → ℝ) (hg : ∀ s, HasDer Set.univ g s (g' s)) (hc : ContOn Set.univ g') (z : ℝ) : z * integral 0 1 (fun t => g' (t * z)) = g z - g 0 := by
  -- The linear map u ↦ u * z has derivative z at every t, and restricting to [0, 1] keeps that.
  have hlin (t : ℝ) : HasDer (Set.Icc 0 1) (fun u => u * z) t z :=
    (t4_1_0m Set.univ (Set.Icc 0 1) (Set.subset_univ _) (fun u => u * z) t z).2
      ((t4_1_0 (fun u => u * z) t z).2
        (by simpa using (hasDerivAt_id t).mul_const z))

  -- Chain rule: u ↦ g (u * z) has derivative z * g' (t * z) on [0, 1].
  have hder (t : ℝ) : HasDer (Set.Icc 0 1) (fun u => g (u * z)) t (z * g' (t * z)) := by
    have h := t4_2_1 (Set.Icc 0 1) Set.univ (fun u => u * z) g t z (g' (t * z))
      (fun _ _ => Set.mem_univ _) (hlin t) (hg (t * z))
    have e1 : g' (t * z) * z = z * g' (t * z) := mul_comm _ _
    rw [e1] at h
    exact h

  -- The composed function is continuous on [0, 1], since it has a derivative there.
  have hF : ContOn (Set.Icc 0 1) (fun u => g (u * z)) := by
    intro t _
    exact t4_1_2 (Set.Icc 0 1) (fun u => g (u * z)) t (z * g' (t * z)) (hder t)

  -- g' is continuous on all of ℝ.
  have hcont : Continuous g' := by
    have h := (tIII_0_0d Set.univ g').1 hc
    exact continuousOn_univ.mp h

  -- t ↦ g' (t * z) is continuous, hence continuous on [0, 1].
  have hcomp : Continuous (fun t => g' (t * z)) :=
    hcont.comp (continuous_id.mul continuous_const)
  have hfcont : ContOn (Set.Icc 0 1) (fun t => g' (t * z)) :=
    (tIII_0_0d (Set.Icc 0 1) (fun t => g' (t * z))).2 hcomp.continuousOn

  -- The integrand is integrable on [0, 1].
  have hf : Integrable 0 1 (fun t => g' (t * z)) :=
    t6_1_9 0 1 (by norm_num) (fun t => g' (t * z)) hfcont

  -- Pulling the constant z out of the integral.
  have hscale := t6_4_1b 0 1 z (by norm_num) (fun t => g' (t * z)) hf

  -- Fundamental theorem of calculus applied to t ↦ g (t * z) with integrand z * g' (t * z).
  have hFTC :=
    t6_5_1 0 1 (by norm_num) (fun t => z * g' (t * z))
      (fun t => g (t * z)) hscale.1 hF
      (fun x _ => hder x)

  -- Evaluate the endpoints: g (1 * z) - g (0 * z) = g z - g 0.
  have hEq : integral 0 1 (fun t => z * g' (t * z)) = g z - g 0 := by
    rw [hFTC]
    simp

  -- Combine the scaling identity with the FTC result.
  have key : z * integral 0 1 (fun t => g' (t * z)) = integral 0 1 (fun t => z * g' (t * z)) :=
    hscale.2.symm
  rw [key]
  exact hEq
end P_tIII_9_5a
alias tIII_9_5a := P_tIII_9_5a.tIII_9_5a

/- III.9.5b: An antiderivative of a continuous function on the whole line -/
namespace P_tIII_9_5b
-- Helper: on (-R, R), s * (integral of g(t*s) over [0,1]) equals F s - F 0,
-- where F is an antiderivative of g on [-R, R].
lemma aux_id (g : ℝ → ℝ) (hc : ContOn Set.univ g) (R : ℝ) (hR : 0 < R)
    (F : ℝ → ℝ) (hF : ∀ x ∈ Set.Icc (-R) R, HasDer (Set.Icc (-R) R) F x (g x))
    (s : ℝ) (hs : |s| < R) :
    s * integral 0 1 (fun t => g (t * s)) = F s - F 0 := by
  -- g is continuous on the whole line
  have hgc : ContinuousOn g Set.univ := (tIII_0_0d _ _).1 hc
  -- F is continuous on [-R, R]
  have hFc : ContinuousOn F (Set.Icc (-R) R) := fun x hx =>
    ((t4_1_0w _ F x (g x)).1 (hF x hx)).continuousWithinAt
  by_cases hs0 : s = 0
  · -- the case s = 0 is trivial
    subst hs0
    simp
  · -- points t * s stay in [-R, R] for t in [0, 1]
    have hmaps : ∀ t ∈ Set.Icc (0:ℝ) 1, t * s ∈ Set.Icc (-R) R := by
      intro t ht
      obtain ⟨h0, h1⟩ := ht
      obtain ⟨h2a, h2b⟩ := abs_lt.1 hs
      constructor
      · nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ R + s),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hR.le]
      · nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ R - s),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hR.le]
    -- the linear map t ↦ t * s
    have hlinc : ContinuousOn (fun t : ℝ => t * s) (Set.Icc 0 1) :=
      (continuous_id.mul continuous_const).continuousOn
    -- the integrand is integrable
    have hcg : ContinuousOn (fun t : ℝ => g (t * s)) (Set.Icc 0 1) :=
      hgc.comp hlinc (Set.mapsTo_univ _ _)
    have hint : Integrable 0 1 (fun t : ℝ => g (t * s)) :=
      t6_1_9 0 1 zero_le_one _ ((tIII_0_0d _ _).2 hcg)
    -- the candidate antiderivative t ↦ F (t * s) / s is continuous on [0, 1]
    have hHc : ContinuousOn (fun t : ℝ => F (t * s) / s) (Set.Icc 0 1) :=
      (hFc.comp hlinc (fun t ht => hmaps t ht)).div_const s
    -- the candidate has derivative g (t * s) at every interior point
    have hHd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDer (Set.Icc 0 1) (fun t => F (t * s) / s) t (g (t * s)) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      -- t * s lies strictly inside (-R, R)
      have habs : |t * s| < R := by
        rw [abs_mul, abs_of_pos ht0]
        nlinarith [abs_nonneg s]
      have hin : t * s ∈ Set.Ioo (-R) R := abs_lt.1 habs
      -- F is differentiable at t * s
      have hFt : HasDerivAt F (g (t * s)) (t * s) :=
        ((t4_1_0w _ F _ _).1 (hF (t * s) (Set.Ioo_subset_Icc_self hin))).hasDerivAt
          (Icc_mem_nhds hin.1 hin.2)
      -- chain rule for t ↦ F (t * s)
      have hcomp : HasDerivAt (fun x => F (x * s)) (g (t * s) * (1 * s)) t :=
        hFt.comp t ((hasDerivAt_id' t).mul_const s)
      have hdiv : HasDerivAt (fun x => F (x * s) / s) (g (t * s) * (1 * s) / s) t :=
        hcomp.div_const s
      have hval : g (t * s) * (1 * s) / s = g (t * s) := by field_simp
      rw [hval] at hdiv
      exact (t4_1_0w _ _ _ _).2 hdiv.hasDerivWithinAt
    have hHc' : ContOn (Set.Icc 0 1) (fun t : ℝ => F (t * s) / s) := (tIII_0_0d _ _).2 hHc
    -- the fundamental theorem gives the integral of g (t * s) over [0, 1]
    have key := t6_5_1 0 1 (by norm_num) (fun t => g (t * s)) (fun t => F (t * s) / s) hint hHc' hHd
    simp only [one_mul, zero_mul] at key
    have e1 : s * (F s / s) = F s := by field_simp
    have e2 : s * (F 0 / s) = F 0 := by field_simp
    rw [key, mul_sub, e1, e2]

theorem tIII_9_5b (g : ℝ → ℝ) (hc : ContOn Set.univ g) (z : ℝ) : HasDer Set.univ (fun s => s * integral 0 1 (fun t => g (t * s))) z (g z) := by
  -- choose R = |z| + 1, so z lies strictly inside (-R, R)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = |z| + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hzR : -R < z ∧ z < R := by
    have h1 := neg_abs_le z
    have h2 := le_abs_self z
    constructor <;> linarith [abs_nonneg z]
  -- g is continuous on [-R, R]
  have hgI : ContOn (Set.Icc (-R) R) g :=
    (tIII_0_0d (Set.Icc (-R) R) g).2 (((tIII_0_0d Set.univ g).1 hc).mono (Set.subset_univ _))
  -- an antiderivative F of g on [-R, R]
  obtain ⟨F, hF⟩ := t6_5_7 (-R) R (by linarith) g hgI
  rw [t4_1_0]
  -- F is differentiable at z with derivative g z
  have hFz : HasDerivAt F (g z) z :=
    ((t4_1_0w _ F z (g z)).1 (hF z ⟨hzR.1.le, hzR.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hzR.1 hzR.2)
  have hd : HasDerivAt (fun s => F s - F 0) (g z) z := hFz.sub_const (F 0)
  -- near z, the function agrees with F s - F 0
  have heq : ∀ᶠ s in nhds z, s * integral 0 1 (fun t => g (t * s)) = F s - F 0 := by
    filter_upwards [Ioo_mem_nhds hzR.1 hzR.2] with s hs
    exact aux_id g hc R hR F hF s (abs_lt.2 ⟨hs.1, hs.2⟩)
  -- transfer the derivative of F s - F 0 to our function
  exact hd.congr_of_eventuallyEq heq
end P_tIII_9_5b
alias tIII_9_5b := P_tIII_9_5b.tIII_9_5b

/- III.9.5c: A parameter in such an integral -/
namespace P_tIII_9_5c
theorem tIII_9_5c (F Fx : ℝ → ℝ → ℝ) (hF : ∀ x z, Cts2 F x z ∧ Cts2 Fx x z ∧ HasDer Set.univ (fun s => F s z) x (Fx x z)) (x z : ℝ) : HasDer Set.univ (fun s => z * integral 0 1 (fun t => F s (t * z))) x (z * integral 0 1 (fun t => Fx x (t * z))) := by
  -- Scaling the second coordinate preserves continuity on the rectangle.
  have hrect : ∀ (g : ℝ → ℝ → ℝ), (∀ a b, Cts2 g a b) →
      CtsRect (x - 1) (x + 1) 0 1 (fun s t => g s (t * z)) := by
    intro g hg
    apply (tIII_0_0a (x - 1) (x + 1) 0 1 (fun s t => g s (t * z))).2
    intro p hp
    rcases p with ⟨s, t⟩
    change s ∈ Set.Icc (x - 1) (x + 1) ∧ t ∈ Set.Icc 0 1 at hp
    rcases hp with ⟨hs, ht⟩
    -- Continuity of g at the scaled point follows from Cts2.
    have hbase : ContinuousAt (fun q : ℝ × ℝ => g q.1 q.2) (s, t * z) :=
      (tIII_0_0c.1 g s (t * z)).mp (hg s (t * z))
    -- The map that scales the second coordinate is continuous.
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 * z)) (s, t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul_const z)
    -- Their composition is continuous at the original point.
    have hcomp : ContinuousAt (fun q : ℝ × ℝ => g q.1 (q.2 * z)) (s, t) := by
      exact ContinuousAt.comp (g := fun q : ℝ × ℝ => g q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, q.2 * z)) (x := (s, t)) hbase hmap
    exact hcomp.continuousWithinAt
  -- The transformed integrands are continuous on the required rectangle.
  have hrectF : CtsRect (x - 1) (x + 1) 0 1 (fun s t => F s (t * z)) :=
    hrect F (fun a b => (hF a b).1)
  -- The transformed derivative is also continuous on the rectangle.
  have hrectFx : CtsRect (x - 1) (x + 1) 0 1 (fun s t => Fx s (t * z)) :=
    hrect Fx (fun a b => (hF a b).2.1)
  -- Differentiation in the first variable holds at every point of the rectangle.
  have hd : ∀ s ∈ Set.Icc (x - 1) (x + 1), ∀ y ∈ Set.Icc 0 1,
      HasDer Set.univ (fun u => F u (y * z)) s (Fx s (y * z)) := by
    intro s hs y hy
    exact (hF s (y * z)).2.2
  -- Apply differentiation under the integral sign on [0, 1].
  have hinter : HasDer Set.univ
      (fun s => integral 0 1 (fun t => F s (t * z))) x
      (integral 0 1 (fun t => Fx x (t * z))) :=
    tIII_1_10c x 1 0 1 (by norm_num) (by norm_num)
      (fun s t => F s (t * z)) (fun s t => Fx s (t * z)) hrectF hrectFx hd
  -- Multiplication by z scales both the function and its derivative.
  exact t4_1_4d Set.univ
    (fun s => integral 0 1 (fun t => F s (t * z))) x z
    (integral 0 1 (fun t => Fx x (t * z))) hinter
end P_tIII_9_5c
alias tIII_9_5c := P_tIII_9_5c.tIII_9_5c

/- III.9.5d: Sections of continuous functions of three variables -/
namespace P_tIII_9_5d
lemma cts3_section_first (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ)
    (h : Cts3 g a b c) : Cts2 (fun s r => g s b r) a c := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s r hs hr
  -- Fix the middle coordinate at its center.
  have hb : |b - b| < δ := by simpa using hδ
  exact hbound s b r hs hb hr

lemma cts3_section_middle (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ)
    (h : Cts3 g a b c) : Cts2 (fun s r => g a s r) b c := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s r hs hr
  -- Fix the first coordinate at its center.
  have ha : |a - a| < δ := by simpa using hδ
  exact hbound a s r ha hs hr

lemma cts3_last_contOn (g : ℝ → ℝ → ℝ → ℝ) (a b : ℝ)
    (h : ∀ c, Cts3 g a b c) : ContOn Set.univ (fun r => g a b r) := by
  intro r hr
  change ContAt Set.univ (fun r => g a b r) r
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h r ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hdist
  -- Keep the first two coordinates at their centers.
  have ha : |a - a| < δ := by simpa using hδ
  have hb : |b - b| < δ := by simpa using hδ
  exact hbound a b s ha hb hdist

lemma cts3_middle_contOn (g : ℝ → ℝ → ℝ → ℝ) (a c : ℝ)
    (h : ∀ b, Cts3 g a b c) : ContOn Set.univ (fun s => g a s c) := by
  intro s hs
  change ContAt Set.univ (fun s => g a s c) s
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h s ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht hdist
  -- Keep the first and third coordinates at their centers.
  have ha : |a - a| < δ := by simpa using hδ
  have hc : |c - c| < δ := by simpa using hδ
  exact hbound a t c ha hdist hc

theorem tIII_9_5d (A Ax Ay Az : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 Set.univ A Ax Ay Az) (x y z : ℝ) : (Cts2 (fun s r => A s y r) x z ∧ Cts2 (fun s r => Ax s y r) x z) ∧ (Cts2 (fun s r => A x s r) y z ∧ Cts2 (fun s r => Ay x s r) y z) ∧ ContOn Set.univ (fun r => A x y r) ∧ ContOn Set.univ (fun r => Az x y r) ∧ ContOn Set.univ (fun s => A x s z) ∧ ContOn Set.univ (fun s => Ax x y s) ∧ ContOn Set.univ (fun s => Ay x y s) := by
  -- The whole space is open.
  have hopen : Open3 Set.univ := by
    intro a b c _
    exact ⟨1, one_pos, fun u v w _ _ _ => Set.mem_univ _⟩
  -- The function A is continuous in three variables at every point (earlier theorem).
  have hctsA : ∀ u v w, Cts3 A u v w := by
    intro u v w
    exact tIII_0_5a Set.univ hopen A Ax Ay Az hA u v w (Set.mem_univ _)
  -- Each partial derivative is continuous in three variables at every point (part of C1On3).
  have hCtsAx : ∀ u v w, Cts3 Ax u v w := by
    intro u v w
    obtain ⟨_, _, _, h4, _, _⟩ := hA u v w (Set.mem_univ _)
    exact h4
  have hCtsAy : ∀ u v w, Cts3 Ay u v w := by
    intro u v w
    obtain ⟨_, _, _, _, h5, _⟩ := hA u v w (Set.mem_univ _)
    exact h5
  have hCtsAz : ∀ u v w, Cts3 Az u v w := by
    intro u v w
    obtain ⟨_, _, _, _, _, h6⟩ := hA u v w (Set.mem_univ _)
    exact h6
  -- Fixing two variables at the point (x, y, z) gives the section continuity claims.
  have hsec1 : Cts2 (fun s r => A s y r) x z := cts3_section_first A x y z (hctsA x y z)
  have hsec2 : Cts2 (fun s r => Ax s y r) x z := cts3_section_first Ax x y z (hCtsAx x y z)
  have hsec3 : Cts2 (fun s r => A x s r) y z := cts3_section_middle A x y z (hctsA x y z)
  have hsec4 : Cts2 (fun s r => Ay x s r) y z := cts3_section_middle Ay x y z (hCtsAy x y z)
  -- Fixing the first two variables gives continuity along the last variable, and so on.
  have hc1 : ContOn Set.univ (fun r => A x y r) := cts3_last_contOn A x y (fun c => hctsA x y c)
  have hc2 : ContOn Set.univ (fun r => Az x y r) := cts3_last_contOn Az x y (fun c => hCtsAz x y c)
  have hc3 : ContOn Set.univ (fun s => A x s z) := cts3_middle_contOn A x z (fun b => hctsA x b z)
  have hc4 : ContOn Set.univ (fun s => Ax x y s) := cts3_last_contOn Ax x y (fun c => hCtsAx x y c)
  have hc5 : ContOn Set.univ (fun s => Ay x y s) := cts3_last_contOn Ay x y (fun c => hCtsAy x y c)
  -- Assemble the seven claims.
  exact ⟨⟨hsec1, hsec2⟩, ⟨hsec3, hsec4⟩, hc1, hc2, hc3, hc4, hc5⟩
end P_tIII_9_5d
alias tIII_9_5d := P_tIII_9_5d.tIII_9_5d

/- III.9.5: A field with zero divergence on the whole space is a curl -/
namespace P_tIII_9_5
theorem tIII_9_5 (A B C Ax Ay Az Bx By Bz Cx Cy Cz : ℝ → ℝ → ℝ → ℝ) (hA : C1On3 Set.univ A Ax Ay Az) (hB : C1On3 Set.univ B Bx By Bz) (hC : C1On3 Set.univ C Cx Cy Cz) (h : ∀ x y z, Ax x y z + By x y z + Cz x y z = 0) : ∃ P Q Py Pz Qx Qz : ℝ → ℝ → ℝ → ℝ, ∀ x y z, HasDer Set.univ (fun s => P x s z) y (Py x y z) ∧ HasDer Set.univ (fun s => P x y s) z (Pz x y z) ∧ HasDer Set.univ (fun s => Q s y z) x (Qx x y z) ∧ HasDer Set.univ (fun s => Q x y s) z (Qz x y z) ∧ A x y z = -Qz x y z ∧ B x y z = Pz x y z ∧ C x y z = Qx x y z - Py x y z := by
  -- The coefficients are continuous along lines, so the integrals below exist.
  have hint : ∀ (g : ℝ → ℝ) (z : ℝ), ContOn Set.univ g → Integrable 0 1 (fun t => g (t * z)) := by
    intro g z hg
    have h1 : Continuous g := continuousOn_univ.mp ((tIII_0_0d _ _).mp hg)
    exact t6_1_9 0 1 zero_le_one _
      ((tIII_0_0d _ _).mpr (h1.comp (continuous_id.mul continuous_const)).continuousOn)
  refine ⟨fun x y z => z * integral 0 1 (fun t => B x y (t * z)) -
      y * integral 0 1 (fun t => C x (t * y) 0),
    fun x y z => -(z * integral 0 1 (fun t => A x y (t * z))),
    fun x y z => z * integral 0 1 (fun t => By x y (t * z)) - C x y 0,
    fun x y z => B x y z,
    fun x y z => -(z * integral 0 1 (fun t => Ax x y (t * z))),
    fun x y z => -A x y z, ?_⟩
  intro x y z
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  -- The derivative of P in y.
  · have h1 := (t4_1_0 _ _ _).mp (tIII_9_5c (fun s r => B x s r) (fun s r => By x s r)
      (fun s r => ⟨(tIII_9_5d B Bx By Bz hB x s r).2.1.1, (tIII_9_5d B Bx By Bz hB x s r).2.1.2,
        (hB x s r trivial).2.1⟩) y z)
    have h2 := (t4_1_0 _ _ _).mp (tIII_9_5b (fun s => C x s 0)
      (tIII_9_5d C Cx Cy Cz hC x y 0).2.2.2.2.1 y)
    exact (t4_1_0 _ _ _).mpr (h1.sub h2)
  -- The derivative of P in z.
  · have h1 := (t4_1_0 _ _ _).mp (tIII_9_5b (fun r => B x y r)
      (tIII_9_5d B Bx By Bz hB x y z).2.2.1 z)
    exact (t4_1_0 _ _ _).mpr (h1.sub_const _)
  -- The derivative of Q in x.
  · have h1 := (t4_1_0 _ _ _).mp (tIII_9_5c (fun s r => A s y r) (fun s r => Ax s y r)
      (fun s r => ⟨(tIII_9_5d A Ax Ay Az hA s y r).1.1, (tIII_9_5d A Ax Ay Az hA s y r).1.2,
        (hA s y r trivial).1⟩) x z)
    exact (t4_1_0 _ _ _).mpr h1.neg
  -- The derivative of Q in z.
  · have h1 := (t4_1_0 _ _ _).mp (tIII_9_5b (fun r => A x y r)
      (tIII_9_5d A Ax Ay Az hA x y z).2.2.1 z)
    exact (t4_1_0 _ _ _).mpr h1.neg
  -- The first component.
  · show A x y z = -(-A x y z)
    ring
  -- The third component: the divergence is zero.
  · have iA := hint (fun s => Ax x y s) z (tIII_9_5d A Ax Ay Az hA x y z).2.2.2.2.2.1
    have iB := hint (fun s => By x y s) z (tIII_9_5d B Bx By Bz hB x y z).2.2.2.2.2.2
    have iC := hint (fun s => Cz x y s) z (tIII_9_5d C Cx Cy Cz hC x y z).2.2.2.1
    have e1 := (t6_4_1a 0 1 zero_le_one (fun t => Ax x y (t * z)) (fun t => By x y (t * z)) iA iB).2
    have e2 := (t6_4_1b 0 1 (-1) zero_le_one (fun t => Cz x y (t * z)) iC).2
    have e3 := (tIII_1_0a 0 1 (fun t => Ax x y (t * z) + By x y (t * z))
      (fun t => -1 * Cz x y (t * z)) (fun t _ => by linarith [h x y (t * z)])).2
    have e4 := tIII_9_5a (fun r => C x y r) (fun r => Cz x y r)
      (fun r => (hC x y r trivial).2.2.1) (tIII_9_5d C Cx Cy Cz hC x y z).2.2.2.1 z
    have e5 : integral 0 1 (fun t => Ax x y (t * z)) + integral 0 1 (fun t => By x y (t * z)) =
        -1 * integral 0 1 (fun t => Cz x y (t * z)) := by rw [← e1, e3, e2]
    show C x y z = -(z * integral 0 1 (fun t => Ax x y (t * z))) -
      (z * integral 0 1 (fun t => By x y (t * z)) - C x y 0)
    have e6 : z * integral 0 1 (fun t => Cz x y (t * z)) = C x y z - C x y 0 := e4
    linear_combination (-1) * e6 + z * e5
end P_tIII_9_5
alias tIII_9_5 := P_tIII_9_5.tIII_9_5

/- III.9.6: The same in space -/
namespace P_tIII_9_6
theorem tIII_9_6 (U : Set (ℝ × ℝ × ℝ)) (hU : Open3 U) (f fx fy fz : ℝ → ℝ → ℝ → ℝ) (hf : C1On3 U f fx fy fz) (n : ℕ) (α β : ℕ → ℝ) (X Y Z X' Y' Z' : ℕ → ℝ → ℝ) (hαβ : ∀ i ≤ n, α i < β i) (hγ : ∀ i ≤ n, Curve3 U (α i) (β i) (X i) (Y i) (Z i) (X' i) (Y' i) (Z' i)) (hj : ∀ i < n, X (i + 1) (α (i + 1)) = X i (β i) ∧ Y (i + 1) (α (i + 1)) = Y i (β i) ∧ Z (i + 1) (α (i + 1)) = Z i (β i)) : ∑ i ∈ Finset.range (n + 1), integral (α i) (β i) (fun t => fx (X i t) (Y i t) (Z i t) * X' i t + fy (X i t) (Y i t) (Z i t) * Y' i t + fz (X i t) (Y i t) (Z i t) * Z' i t) = f (X n (β n)) (Y n (β n)) (Z n (β n)) - f (X 0 (α 0)) (Y 0 (α 0)) (Z 0 (α 0)) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    exact tIII_9_3 U hU f fx fy fz hf _ _ (hαβ 0 le_rfl) _ _ _ _ _ _ (hγ 0 le_rfl)
  | succ n ih =>
    -- The first n pieces telescope; the last one starts where they end.
    rw [Finset.sum_range_succ, ih (fun i hi => hαβ i (hi.trans n.le_succ))
      (fun i hi => hγ i (hi.trans n.le_succ)) (fun i hi => hj i (hi.trans n.lt_succ_self))]
    have h1 := tIII_9_3 U hU f fx fy fz hf _ _ (hαβ (n + 1) le_rfl) _ _ _ _ _ _ (hγ (n + 1) le_rfl)
    obtain ⟨e1, e2, e3⟩ := hj n n.lt_succ_self
    rw [h1, e1, e2, e3]
    ring
end P_tIII_9_6
alias tIII_9_6 := P_tIII_9_6.tIII_9_6

