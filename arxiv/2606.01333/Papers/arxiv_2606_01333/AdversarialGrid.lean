module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import Papers.arxiv_2606_01333.ReCom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Adversarial 3-Partition on Planar Square Grid Graphs (Grid Construction)

This module constructs the rotationally symmetric 3-partition `advPartition n ε = {R₁ⁿ, R₂ⁿ, R₃ⁿ}`
of the `advS n × advS n` planar square grid graph `advGrid n` used in Section 6 (Theorem 8,
`thm:main`) of Micah Gold's *"Adversarial Configurations for the ReCom Transition Function"*
(`arXiv:2606.01333`).

For every `n : ℕ`, we define `advS n = 144 * (n + 1) + 3` and ladder half-length
`advM n = 18 * (n + 1) = Θ(n)` together with an exact (`0`-balanced, hence `ε`-balanced for every
`ε ≥ 0`) 3-partition `advPartition n ε = {R₁ⁿ, R₂ⁿ, R₃ⁿ}` invariant under 180-degree rotation
(swapping `R₁ⁿ ↔ R₃ⁿ` and preserving `R₂ⁿ`):

- `R₁ⁿ`, `R₂ⁿ`, `R₃ⁿ` each have exact cardinality `(advS n)^2 / 3` and induce connected subgraphs.
- `R₁ⁿ` and `R₃ⁿ` are nowhere adjacent in `advGrid n`.
- `mem_advR1_union_advR2_iff` characterizes the merged subgraph `G_n[R₁ⁿ ∪ R₂ⁿ]` as the five
  disjoint highway pieces used by `AdversarialPartition.lean`.

## Main definitions

- `Papers.arxiv_2606_01333.advS`, `Papers.arxiv_2606_01333.advM`,
  `Papers.arxiv_2606_01333.advGrid`: side length, ladder half-length, and square grid graph.
- `Papers.arxiv_2606_01333.advColor`, `Papers.arxiv_2606_01333.advR1`,
  `Papers.arxiv_2606_01333.advR2`, `Papers.arxiv_2606_01333.advR3`: explicit 3-coloring and
  the three districts.
- `Papers.arxiv_2606_01333.advPartition`: the `ε`-balanced 3-partition `P_n` of `advGrid n`.

## Main results

- `Papers.arxiv_2606_01333.advR1_card`, `advR2_card`, `advR3_card`: exact `1/3`-mass formulas.
- `Papers.arxiv_2606_01333.not_partsAdjacent_advR1_advR3`: `R₁ⁿ` and `R₃ⁿ` are non-adjacent.
- `Papers.arxiv_2606_01333.advR1_connected`, `advR2_connected`, `advR3_connected`: connectedness
  of all three districts.
- `Papers.arxiv_2606_01333.mem_advR1_union_advR2_iff`: five-piece highway decomposition of
  `R₁ⁿ ∪ R₂ⁿ`.
-/

public section

open Finset

namespace Papers.arxiv_2606_01333

section Parameters

/-- Ladder half-length `m(n) = 18 (n + 1) = Θ(n)`. -/
def advM (n : ℕ) : ℕ := 18 * (n + 1)

/-- Ladder length `L(n) = 2 m(n) + 1 = 36 (n + 1) + 1`. -/
def advL (n : ℕ) : ℕ := 2 * advM n + 1

/-- Width of the left and right outer zones `a(n) = 36 (n + 1)`. -/
def advA (n : ℕ) : ℕ := 36 * (n + 1)

/-- Side length of the square grid `S(n) = 2 a(n) + 2 L(n) + 1 = 144 (n + 1) + 3`. -/
def advS (n : ℕ) : ℕ := 2 * advA n + 2 * advL n + 1

/-- Exact vertex count of each inner tethered block `R_T` (and its mirror `R_T'`). -/
def advMassT (n : ℕ) : ℕ := 3456 * (n + 1) ^ 2 - 108 * (n + 1) - 3

/-- Width `L(n) - 2 = 36 (n + 1) - 1` of the inner tethered block `R_T`. -/
def advWidthT (n : ℕ) : ℕ := advL n - 2

/-- Number of full rows in `R_T`. -/
def advQ (n : ℕ) : ℕ := advMassT n / advWidthT n

/-- Remainder width in the partial bottom row of `R_T`. -/
def advR (n : ℕ) : ℕ := advMassT n % advWidthT n

/-- The `advS n × advS n` planar square grid graph `G_n`. -/
abbrev advGrid (n : ℕ) : SimpleGraph (Fin (advS n) × Fin (advS n)) :=
  squareGridGraph (advS n) (advS n)

theorem advM_eq (n : ℕ) : advM n = 18 * (n + 1) := by rfl

theorem advA_eq (n : ℕ) : advA n = 36 * (n + 1) := by rfl

theorem advMassT_eq (n : ℕ) : advMassT n = 3456 * (n + 1) ^ 2 - 108 * (n + 1) - 3 := by
  rw [advMassT]

theorem advM_pos (n : ℕ) : 0 < advM n := by unfold advM; omega

theorem advS_eq (n : ℕ) : advS n = 144 * (n + 1) + 3 := by
  unfold advS advA advL advM; omega

theorem advL_eq (n : ℕ) : advL n = 36 * (n + 1) + 1 := by
  unfold advL advM; omega

theorem advWidthT_eq (n : ℕ) : advWidthT n = 36 * (n + 1) - 1 := by
  unfold advWidthT advL advM; omega

theorem advWidthT_pos (n : ℕ) : 0 < advWidthT n := by
  rw [advWidthT_eq]; omega

theorem three_dvd_advS (n : ℕ) : 3 ∣ advS n := by
  refine ⟨48 * (n + 1) + 1, ?_⟩
  rw [advS_eq]; omega

theorem three_dvd_advS_sq (n : ℕ) : 3 ∣ advS n * advS n :=
  dvd_mul_of_dvd_left (three_dvd_advS n) _

theorem advMassT_exact (n : ℕ) :
    2 * advMassT n + (3 * advS n + 2 * advL n - 2) = advS n * advS n / 3 := by
  have hS : advS n = 3 * (48 * (n + 1) + 1) := by rw [advS_eq]; omega
  have hL := advL_eq n
  have hdiv : advS n * advS n / 3 = 3 * (48 * (n + 1) + 1) ^ 2 := by
    rw [hS]
    have hmul : 3 * (48 * (n + 1) + 1) * (3 * (48 * (n + 1) + 1)) =
        3 * (3 * (48 * (n + 1) + 1) ^ 2) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [hdiv, advMassT]
  set k := n + 1
  have hk : 1 ≤ k := Nat.succ_pos n
  have h1 : 108 * k + 3 ≤ 3456 * k ^ 2 := by nlinarith
  have h2 : 2 ≤ 3 * advS n + 2 * advL n := by omega
  have hS' : advS n = 144 * k + 3 := advS_eq n
  have hL' : advL n = 36 * k + 1 := hL
  zify [h1, h2]
  have h3 : (3456 * k ^ 2 - 108 * k - 3 : ℕ) = (3456 * k ^ 2 : ℤ) - 108 * k - 3 := by
    have ha : 108 * k ≤ 3456 * k ^ 2 := by nlinarith
    have hb : 3 ≤ 3456 * k ^ 2 - 108 * k := by omega
    zify [ha, hb]
  rw [h3, hS', hL']
  push_cast
  ring

theorem advQ_pos (n : ℕ) : 1 ≤ advQ n := by
  rw [advQ, Nat.le_div_iff_mul_le (advWidthT_pos n), one_mul, advWidthT_eq, advMassT]
  set k := n + 1
  have hk : 1 ≤ k := Nat.succ_pos n
  have h1 : 1 ≤ 36 * k := by omega
  have h2 : 108 * k ≤ 3456 * k ^ 2 := by nlinarith
  have h3 : 108 * k + 3 ≤ 3456 * k ^ 2 := by nlinarith
  have h4 : 3 ≤ 3456 * k ^ 2 - 108 * k := by omega
  zify [h1, h2, h4]
  nlinarith

theorem advQ_add_five_le_advS (n : ℕ) : advQ n + 5 ≤ advS n := by
  have hlt : advQ n < advS n - 4 := by
    rw [advQ, Nat.div_lt_iff_lt_mul (advWidthT_pos n), advWidthT_eq, advS_eq, advMassT]
    set k := n + 1
    have hk : 1 ≤ k := Nat.succ_pos n
    have h1 : 144 * k + 3 - 4 = 144 * k - 1 := by omega
    rw [h1]
    have h2 : 1 ≤ 144 * k := by omega
    have h3 : 1 ≤ 36 * k := by omega
    have h4 : 108 * k ≤ 3456 * k ^ 2 := by nlinarith
    have h5 : 108 * k + 3 ≤ 3456 * k ^ 2 := by nlinarith
    have h6 : 3 ≤ 3456 * k ^ 2 - 108 * k := by omega
    zify [h2, h3, h4, h6]
    nlinarith
  have hS : 5 ≤ advS n := by rw [advS_eq]; omega
  omega

theorem advR_lt_advWidthT (n : ℕ) : advR n < advWidthT n :=
  Nat.mod_lt _ (advWidthT_pos n)

theorem advQ_mul_add_advR (n : ℕ) : advQ n * advWidthT n + advR n = advMassT n := by
  rw [advQ, advR, mul_comm]
  exact Nat.div_add_mod _ _

end Parameters

section ColoringAndSymmetry

/-- Predicate defining the inner tethered block `R_T` inside Zone B. -/
def inRT (n x y : ℕ) : Prop :=
  advA n + 1 ≤ x ∧ x ≤ advA n + advL n - 2 ∧
  ((3 ≤ y ∧ y < 3 + advQ n) ∨ (y = 3 + advQ n ∧ x < advA n + 1 + advR n))

theorem inRT_iff (n x y : ℕ) :
    inRT n x y ↔
      advA n + 1 ≤ x ∧ x ≤ advA n + advL n - 2 ∧
        ((3 ≤ y ∧ y < 3 + advQ n) ∨ (y = 3 + advQ n ∧ x < advA n + 1 + advR n)) := by
  exact Iff.rfl

instance instDecidableInRT (n x y : ℕ) : Decidable (inRT n x y) :=
  decidable_of_iff' _ (inRT_iff n x y)

/-- 180-degree point-reflection involution on the `advS n × advS n` square grid. -/
def advRot (n : ℕ) : (Fin (advS n) × Fin (advS n)) ≃ (Fin (advS n) × Fin (advS n)) where
  toFun p := (⟨advS n - 1 - p.1.val, by omega⟩, ⟨advS n - 1 - p.2.val, by omega⟩)
  invFun p := (⟨advS n - 1 - p.1.val, by omega⟩, ⟨advS n - 1 - p.2.val, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem advRot_invol (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    advRot n (advRot n p) = p :=
  (advRot n).left_inv p

/-- 180-degree rotation is a graph automorphism of `advGrid n`. -/
def advRotIso (n : ℕ) : advGrid n ≃g advGrid n where
  toEquiv := advRot n
  map_rel_iff' := by
    intro u v
    simp only [advGrid, squareGridGraph_adj_iff, advRot, Equiv.coe_fn_mk, Fin.ext_iff]
    constructor <;> (
      rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
      · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩)

theorem advRot_adj_iff (n : ℕ) (u v : Fin (advS n) × Fin (advS n)) :
    (advGrid n).Adj (advRot n u) (advRot n v) ↔ (advGrid n).Adj u v := by
  exact (advRotIso n).map_rel_iff

/-- Involution on `Fin 3` swapping color `0` (`R₁`) and color `2` (`R₃`) while fixing `1` (`R₂`).
-/
def swap02 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

@[simp]
theorem swap02_zero : swap02 0 = 2 := by rfl

@[simp]
theorem swap02_one : swap02 1 = 1 := by rfl

@[simp]
theorem swap02_two : swap02 2 = 0 := by rfl

@[simp]
theorem swap02_invol (c : Fin 3) : swap02 (swap02 c) = c := by
  fin_cases c <;> rfl

/-- Left-half (and center-column) coloring of `advGrid n`. -/
def advColorLeft (n : ℕ) (p : Fin (advS n) × Fin (advS n)) : Fin 3 :=
  let x := p.1.val
  let y := p.2.val
  if x < advA n then
    if x = advA n - 1 ∧ 1 ≤ y then 1 else 0
  else if x < advA n + advL n then
    if y = 0 then 0
    else if y = 1 then 1
    else if y = 2 ∧ x = advA n + advM n then 1
    else if inRT n x y then 1
    else 2
  else
    if y = 0 then 0
    else if y = advS n - 1 then 2
    else 1

/-- Full 3-coloring of `advGrid n`, extended symmetrically by 180-degree rotation `advRot n`. -/
def advColor (n : ℕ) (p : Fin (advS n) × Fin (advS n)) : Fin 3 :=
  if p.1.val ≤ advA n + advL n then
    advColorLeft n p
  else
    swap02 (advColorLeft n (advRot n p))

/-- 180-degree rotation swaps color `0` and color `2` while preserving color `1`. -/
theorem advColor_rot (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    advColor n (advRot n p) = swap02 (advColor n p) := by
  have hS : advS n = 2 * advA n + 2 * advL n + 1 := rfl
  by_cases hlt : p.1.val < advA n + advL n
  · have hrot_gt : ¬(advRot n p).1.val ≤ advA n + advL n := by
      simp only [advRot, Equiv.coe_fn_mk]; omega
    have hle : p.1.val ≤ advA n + advL n := Nat.le_of_lt hlt
    simp only [advColor, hrot_gt, hle, ↓reduceIte, advRot_invol]
  · by_cases heq : p.1.val = advA n + advL n
    · have hrot_eq : (advRot n p).1.val = advA n + advL n := by
        simp only [advRot, Equiv.coe_fn_mk]; omega
      have hle : p.1.val ≤ advA n + advL n := le_of_eq heq
      have hrot_le : (advRot n p).1.val ≤ advA n + advL n := le_of_eq hrot_eq
      simp only [advColor, hle, hrot_le, ↓reduceIte, advColorLeft]
      have hnotA : ¬p.1.val < advA n := by omega
      have hnotAL : ¬p.1.val < advA n + advL n := by omega
      have hrot_notA : ¬(advRot n p).1.val < advA n := by omega
      have hrot_notAL : ¬(advRot n p).1.val < advA n + advL n := by omega
      simp only [hnotA, hnotAL, hrot_notA, hrot_notAL, ↓reduceIte]
      dsimp only [advRot, Equiv.coe_fn_mk]
      have hS_pos : 2 ≤ advS n := by rw [advS_eq]; omega
      by_cases hy0 : p.2.val = 0
      · simp [hy0, show ¬(advS n - 1 = 0) by omega]
      · by_cases hy1 : p.2.val = advS n - 1
        · simp [hy1, show ¬(advS n - 1 = 0) by omega]
        · simp [hy0, hy1, show ¬(advS n - 1 - p.2.val = 0) by omega,
            show ¬(advS n - 1 - p.2.val = advS n - 1) by omega]
    · have hgt : ¬p.1.val ≤ advA n + advL n := by omega
      have hrot_le : (advRot n p).1.val ≤ advA n + advL n := by
        simp only [advRot, Equiv.coe_fn_mk]; omega
      simp only [advColor, hgt, hrot_le, ↓reduceIte, swap02_invol]

/-- District `R₁ⁿ` (color `0`). -/
def advR1 (n : ℕ) : Finset (Fin (advS n) × Fin (advS n)) :=
  Finset.univ.filter fun p => advColor n p = 0

/-- District `R₂ⁿ` (color `1`). -/
def advR2 (n : ℕ) : Finset (Fin (advS n) × Fin (advS n)) :=
  Finset.univ.filter fun p => advColor n p = 1

/-- District `R₃ⁿ` (color `2`). -/
def advR3 (n : ℕ) : Finset (Fin (advS n) × Fin (advS n)) :=
  Finset.univ.filter fun p => advColor n p = 2

theorem mem_advR1_iff (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    p ∈ advR1 n ↔ advColor n p = 0 := by
  simp [advR1]

theorem mem_advR2_iff (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    p ∈ advR2 n ↔ advColor n p = 1 := by
  simp [advR2]

theorem mem_advR3_iff (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    p ∈ advR3 n ↔ advColor n p = 2 := by
  simp [advR3]

theorem advR1_card_eq_advR3_card (n : ℕ) : (advR1 n).card = (advR3 n).card := by
  refine Finset.card_bij (fun p _ => advRot n p) ?_ (fun _ _ _ _ h => (advRot n).injective h) ?_
  · intro p hp
    simp only [advR1, advR3, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [advColor_rot, hp]; rfl
  · intro p hp
    rw [mem_advR3_iff] at hp
    refine ⟨advRot n p, ?_, advRot_invol n p⟩
    rw [mem_advR1_iff, advColor_rot, hp]; rfl

/-- Exact cardinality of the inner tethered block `R_T`. -/
theorem card_inRT (n : ℕ) :
    #(Finset.univ.filter fun p : Fin (advS n) × Fin (advS n) => inRT n p.1.val p.2.val) =
      advMassT n := by
  have hQ5 := advQ_add_five_le_advS n
  have hRlt := advR_lt_advWidthT n
  have hL := advL_eq n
  have hS := advS_eq n
  set F1 : Finset (Fin (advS n) × Fin (advS n)) :=
    Finset.univ.filter fun p =>
      advA n + 1 ≤ p.1.val ∧ p.1.val ≤ advA n + advL n - 2 ∧
      3 ≤ p.2.val ∧ p.2.val < 3 + advQ n
  set F2 : Finset (Fin (advS n) × Fin (advS n)) :=
    Finset.univ.filter fun p =>
      advA n + 1 ≤ p.1.val ∧ p.1.val < advA n + 1 + advR n ∧
      p.2.val = 3 + advQ n
  have hUnion :
      (Finset.univ.filter fun p : Fin (advS n) × Fin (advS n) => inRT n p.1.val p.2.val) =
        F1 ∪ F2 := by
    ext ⟨x, y⟩
    simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inRT_iff]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h4, h3⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, Or.inl ⟨h3, h4⟩⟩
      · refine ⟨h1, ?_, Or.inr ⟨h3, h2⟩⟩
        unfold advWidthT at hRlt
        omega
  have hDisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hCard1 : F1.card = advQ n * advWidthT n := by
    have hbij : F1.card = (Finset.Ico 0 (advWidthT n) ×ˢ Finset.Ico 0 (advQ n)).card := by
      refine Finset.card_bij
        (fun p _ => (p.1.val - (advA n + 1), p.2.val - 3)) ?_ ?_ ?_
      · intro p hp
        simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_Ico, advWidthT]
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_Ico, advWidthT] at hq
        refine ⟨(⟨advA n + 1 + q.1, by unfold advA; omega⟩,
          ⟨3 + q.2, by omega⟩), ?_, ?_⟩
        · simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    rw [hbij, Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.sub_zero,
      mul_comm]
  have hCard2 : F2.card = advR n := by
    have hbij : F2.card = (Finset.Ico 0 (advR n)).card := by
      refine Finset.card_bij (fun p _ => p.1.val - (advA n + 1)) ?_ ?_ ?_
      · intro p hp
        simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_Ico]; omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        simp only [Finset.mem_Ico] at hq
        refine ⟨(⟨advA n + 1 + q, by unfold advA advWidthT at *; omega⟩,
          ⟨3 + advQ n, by omega⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp; omega, rfl⟩
        · dsimp; omega
    rw [hbij, Nat.card_Ico, Nat.sub_zero]
  rw [hUnion, Finset.card_union_of_disjoint hDisj, hCard1, hCard2, advQ_mul_add_advR]

/-- Exact cardinality of `R₂ⁿ`: `|R₂ⁿ| = (advS n)^2 / 3`. -/
theorem advR2_card (n : ℕ) : (advR2 n).card = advS n * advS n / 3 := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA : advA n = 36 * (n + 1) := rfl
  have hM : advM n = 18 * (n + 1) := rfl
  set P_lt := (advR2 n).filter fun p => p.1.val < advA n + advL n
  set P_eq := (advR2 n).filter fun p => p.1.val = advA n + advL n
  set P_gt := (advR2 n).filter fun p => advA n + advL n < p.1.val
  have hsplit : (advR2 n).card = P_lt.card + P_eq.card + P_gt.card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [P_lt, P_eq, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1.val (advA n + advL n) with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr ⟨hp, h3⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P_lt, P_eq, P_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P_lt, P_eq, Finset.mem_filter] at h1 h2
      omega
  have hgt_eq : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => advRot n p) ?_ (fun _ _ _ _ h => (advRot n).injective h) ?_
    · intro p hp
      simp only [P_gt, P_lt, advR2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by rw [advColor_rot, hp.1]; rfl, ?_⟩
      simp only [advRot, Equiv.coe_fn_mk]; unfold advS; omega
    · intro p hp
      simp only [P_lt, Finset.mem_filter, mem_advR2_iff] at hp
      refine ⟨advRot n p, ?_, advRot_invol n p⟩
      simp only [P_gt, Finset.mem_filter, mem_advR2_iff, advColor_rot, hp.1]
      refine ⟨rfl, ?_⟩
      simp only [advRot, Equiv.coe_fn_mk]; unfold advS; omega
  have heq_card : P_eq.card = advS n - 2 := by
    have hbij : P_eq.card = (Finset.Ico 1 (advS n - 1)).card := by
      refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
      · intro p hp
        simp only [P_eq, Finset.mem_filter, mem_advR2_iff] at hp
        rcases hp with ⟨hcol, hEq⟩
        have h1 : p.1.val ≤ advA n + advL n := le_of_eq hEq
        have h2 : ¬p.1.val < advA n := by omega
        have h3 : ¬p.1.val < advA n + advL n := by omega
        simp only [advColor, h1, ↓reduceIte, advColorLeft, h2, h3] at hcol
        have hy0 : p.2.val ≠ 0 := by intro h; simp [h] at hcol
        have hy1 : p.2.val ≠ advS n - 1 := by
          intro h; simp [h, show ¬(advS n - 1 = 0) by omega] at hcol
        simp only [Finset.mem_Ico]; omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [P_eq, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (Fin.ext (hp₁.2.trans hp₂.2.symm)) (Fin.ext hEq)
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        refine ⟨(⟨advA n + advL n, by omega⟩, ⟨y, by omega⟩), ?_, rfl⟩
        simp only [P_eq, Finset.mem_filter, mem_advR2_iff, and_true]
        simp only [advColor, le_rfl, ↓reduceIte, advColorLeft]
        simp [show ¬advA n + advL n < advA n by omega, show ¬y = 0 by omega,
          show ¬y = advS n - 1 by omega]
    rw [hbij, Nat.card_Ico]; omega
  -- Decompose `P_lt` into 4 disjoint pieces: sheath (`S - 1`), rail (`L`), tendril (`1`),
  -- and `R_T` (`M`).
  set Q_sheath : Finset (Fin (advS n) × Fin (advS n)) :=
    Finset.univ.filter fun p => p.1.val = advA n - 1 ∧ 1 ≤ p.2.val
  set Q_rail : Finset (Fin (advS n) × Fin (advS n)) :=
    Finset.univ.filter fun p => advA n ≤ p.1.val ∧ p.1.val < advA n + advL n ∧ p.2.val = 1
  set Q_tend : Finset (Fin (advS n) × Fin (advS n)) :=
    {(⟨advA n + advM n, by omega⟩, ⟨2, by omega⟩)}
  set Q_rt : Finset (Fin (advS n) × Fin (advS n)) :=
    Finset.univ.filter fun p => inRT n p.1.val p.2.val
  have hPlt_eq : P_lt = Q_sheath ∪ Q_rail ∪ Q_tend ∪ Q_rt := by
    ext p
    simp only [P_lt, advR2, Q_sheath, Q_rail, Q_tend, Q_rt, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨hcol, hlt⟩
      have hle : p.1.val ≤ advA n + advL n := Nat.le_of_lt hlt
      simp only [advColor, hle, ↓reduceIte, advColorLeft] at hcol
      by_cases hxA : p.1.val < advA n
      · simp only [hxA, ↓reduceIte] at hcol
        split_ifs at hcol with hsh
        · exact Or.inl (Or.inl (Or.inl hsh))
        · simp at hcol
      · simp only [hxA, hlt, ↓reduceIte] at hcol
        split_ifs at hcol with hy0 hy1 ht hrt
        · simp at hcol
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, hlt, hy1⟩))
        · exact Or.inl (Or.inr ⟨ht.2, ht.1⟩)
        · exact Or.inr hrt
        · simp at hcol
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | hrt)
      · refine ⟨?_, by omega⟩
        simp only [advColor, show p.1.val ≤ advA n + advL n by omega, ↓reduceIte, advColorLeft,
          show p.1.val < advA n by omega]
        simp [h1, h2]
      · refine ⟨?_, h2⟩
        simp only [advColor, Nat.le_of_lt h2, ↓reduceIte, advColorLeft,
          show ¬p.1.val < advA n by omega, h2]
        simp [h3]
      · refine ⟨?_, by omega⟩
        simp only [advColor, show p.1.val ≤ advA n + advL n by omega, ↓reduceIte, advColorLeft,
          show ¬p.1.val < advA n by omega, show p.1.val < advA n + advL n by omega]
        simp [h1, h2]
      · have hlt : p.1.val < advA n + advL n := by unfold inRT at hrt; omega
        have hnotA : ¬p.1.val < advA n := by unfold inRT at hrt; omega
        have hy3 : 3 ≤ p.2.val := by
          unfold inRT at hrt
          rcases hrt.2.2 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
        refine ⟨?_, hlt⟩
        simp only [advColor, Nat.le_of_lt hlt, ↓reduceIte, advColorLeft, hnotA, hlt,
          show ¬p.2.val = 0 by omega, show ¬p.2.val = 1 by omega,
          show ¬(p.2.val = 2 ∧ p.1.val = advA n + advM n) by omega, hrt]
  have hQ12 : Disjoint Q_sheath Q_rail := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Q_sheath, Q_rail, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hQ123 : Disjoint (Q_sheath ∪ Q_rail) Q_tend := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Q_sheath, Q_rail, Q_tend, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h1 h2
    rcases h1 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have hQ1234 : Disjoint (Q_sheath ∪ Q_rail ∪ Q_tend) Q_rt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Q_sheath, Q_rail, Q_tend, Q_rt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h1 h2
    rw [inRT_iff] at h2
    rcases h2 with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
      rcases h1 with ((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩) <;> omega
  have hcard_sh : Q_sheath.card = advS n - 1 := by
    have hbij : Q_sheath.card = (Finset.Ico 1 (advS n)).card := by
      refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
      · intro p hp
        simp only [Q_sheath, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_Ico]; exact ⟨hp.2, p.2.isLt⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Q_sheath, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (Fin.ext (hp₁.1.trans hp₂.1.symm)) (Fin.ext hEq)
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        exact ⟨(⟨advA n - 1, by omega⟩, ⟨y, hy.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hy.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hcard_rail : Q_rail.card = advL n := by
    have hbij : Q_rail.card = (Finset.Ico 0 (advL n)).card := by
      refine Finset.card_bij (fun p _ => p.1.val - advA n) ?_ ?_ ?_
      · intro p hp
        simp only [Q_rail, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_Ico]; omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Q_rail, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨(⟨advA n + j, by omega⟩, ⟨1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, rfl⟩,
          by dsimp; omega⟩
    rw [hbij, Nat.card_Ico, Nat.sub_zero]
  have hPlt_card : P_lt.card = advS n - 1 + advL n + 1 + advMassT n := by
    rw [hPlt_eq, Finset.card_union_of_disjoint hQ1234, Finset.card_union_of_disjoint hQ123,
      Finset.card_union_of_disjoint hQ12, hcard_sh, hcard_rail, Finset.card_singleton, card_inRT]
  rw [hsplit, hgt_eq, heq_card, hPlt_card]
  have hmass := advMassT_exact n
  omega

theorem advR1_card (n : ℕ) : (advR1 n).card = advS n * advS n / 3 := by
  have htot : (advR1 n).card + (advR2 n).card + (advR3 n).card = advS n * advS n := by
    have hunion : advR1 n ∪ advR2 n ∪ advR3 n = Finset.univ := by
      ext p
      simp only [Finset.mem_union, mem_advR1_iff, mem_advR2_iff, mem_advR3_iff,
        Finset.mem_univ, iff_true]
      generalize advColor n p = c
      fin_cases c <;> simp
    have hd12 : Disjoint (advR1 n) (advR2 n) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [advR1, advR2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact absurd h2 (by decide)
    have hd123 : Disjoint (advR1 n ∪ advR2 n) (advR3 n) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [advR1, advR2, advR3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with h | h <;> (rw [h] at h2; exact absurd h2 (by decide))
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h13 := advR1_card_eq_advR3_card n
  have h2 := advR2_card n
  have hdiv := three_dvd_advS_sq n
  omega

theorem advR3_card (n : ℕ) : (advR3 n).card = advS n * advS n / 3 := by
  rw [← advR1_card_eq_advR3_card, advR1_card]

/-- `R₁ⁿ` and `R₃ⁿ` are nowhere adjacent in `advGrid n`. -/
theorem not_partsAdjacent_advR1_advR3 (n : ℕ) :
    ¬PartsAdjacent (advGrid n) (advR1 n) (advR3 n) := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA : advA n = 36 * (n + 1) := rfl
  have hM : advM n = 18 * (n + 1) := rfl
  -- First prove: no adjacent pair `(u, v)` with `u.1 ≤ advA n + advL n` has colors
  -- `(0, 2)` or `(2, 0)`.
  have hleft_no : ∀ u v : Fin (advS n) × Fin (advS n),
      u.1.val ≤ advA n + advL n → (advGrid n).Adj u v →
      ¬((advColor n u = 0 ∧ advColor n v = 2) ∨ (advColor n u = 2 ∧ advColor n v = 0)) := by
    intro u v hu hadj hcol
    -- Extract coordinate step
    have hstep : (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
        (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
      rw [advGrid, squareGridGraph_adj_iff] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congr_arg Fin.val h1, h2⟩
      · exact Or.inr ⟨congr_arg Fin.val h1, h2⟩
    rcases hcol with ⟨hu0, hv2⟩ | ⟨hu2, hv0⟩
    · -- `advColor n u = 0` and `u.1 ≤ a + L`
      simp only [advColor, hu, ↓reduceIte, advColorLeft] at hu0
      by_cases huA : u.1.val < advA n
      · simp only [huA, ↓reduceIte] at hu0
        have hu_notsh : ¬(u.1.val = advA n - 1 ∧ 1 ≤ u.2.val) := by
          intro h; simp [h] at hu0
        have hv_le : v.1.val ≤ advA n + advL n := by rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
        simp only [advColor, hv_le, ↓reduceIte, advColorLeft] at hv2
        by_cases hvA : v.1.val < advA n
        · simp only [hvA, ↓reduceIte] at hv2
          split_ifs at hv2 <;> simp at hv2
        · -- Then `u.1 = a - 1`, `v.1 = a`, so `u.2 = v.2 = 0`
          have huv : u.1.val = advA n - 1 ∧ v.1.val = advA n ∧ v.2.val = 0 := by
            rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
          simp only [hvA, show v.1.val < advA n + advL n by omega, huv.2.2, ↓reduceIte] at hv2
          simp at hv2
      · by_cases huAL : u.1.val < advA n + advL n
        · simp only [huA, huAL, ↓reduceIte] at hu0
          have huy0 : u.2.val = 0 := by
            by_contra h
            simp only [h, ↓reduceIte] at hu0
            split_ifs at hu0 <;> simp at hu0
          have hv_le : v.1.val ≤ advA n + advL n := by
            rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
          simp only [advColor, hv_le, ↓reduceIte, advColorLeft] at hv2
          have hvy : v.2.val = 0 ∨ v.2.val = 1 := by
            rcases hstep with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
          by_cases hvA : v.1.val < advA n
          · simp only [hvA, ↓reduceIte] at hv2; split_ifs at hv2 <;> simp at hv2
          · by_cases hvAL : v.1.val < advA n + advL n
            · simp only [hvA, hvAL, ↓reduceIte] at hv2
              rcases hvy with h0 | h1
              · simp [h0] at hv2
              · simp [h1] at hv2
            · simp only [hvA, hvAL, ↓reduceIte] at hv2
              rcases hvy with h0 | h1
              · simp [h0] at hv2
              · have : ¬(1 = advS n - 1) := by omega
                simp [h1, this] at hv2
        · -- Center column `u.1 = a + L`, `u.2 = 0`
          have hu_eq : u.1.val = advA n + advL n := by omega
          simp only [huA, huAL, ↓reduceIte] at hu0
          have huy0 : u.2.val = 0 := by
            by_contra h
            simp only [h, ↓reduceIte] at hu0
            split_ifs at hu0 <;> simp at hu0
          by_cases hv_le : v.1.val ≤ advA n + advL n
          · simp only [advColor, hv_le, ↓reduceIte, advColorLeft] at hv2
            have hvy : v.2.val = 0 ∨ v.2.val = 1 := by
              rcases hstep with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
            have hvnotA : ¬v.1.val < advA n := by rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
            simp only [hvnotA, ↓reduceIte] at hv2
            by_cases hvAL : v.1.val < advA n + advL n
            · simp only [hvAL, ↓reduceIte] at hv2
              rcases hvy with h0 | h1
              · simp [h0] at hv2
              · simp [h1] at hv2
            · simp only [hvAL, ↓reduceIte] at hv2
              rcases hvy with h0 | h1
              · simp [h0] at hv2
              · simp [h1, show ¬(1 = advS n - 1) by omega] at hv2
          · -- `v = (a + L + 1, 0)` ⇒ `rot v = (a + L - 1, S - 1)` (color `2`, `swap02 2 = 0`)
            have hv_coords : v.1.val = advA n + advL n + 1 ∧ v.2.val = 0 := by
              rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
            simp only [advColor, hv_le, ↓reduceIte, advColorLeft, advRot, Equiv.coe_fn_mk] at hv2
            have hr1 : ¬advS n - 1 - v.1.val < advA n := by unfold advS; omega
            have hr2 : advS n - 1 - v.1.val < advA n + advL n := by unfold advS; omega
            have hr_y : advS n - 1 - v.2.val = advS n - 1 := by omega
            have hr_not0 : ¬advS n - 1 - v.2.val = 0 := by omega
            have hr_not1 : ¬advS n - 1 - v.2.val = 1 := by omega
            have hr_not2 :
                ¬(advS n - 1 - v.2.val = 2 ∧ advS n - 1 - v.1.val = advA n + advM n) := by
              omega
            have hr_notRT : ¬inRT n (advS n - 1 - v.1.val) (advS n - 1 - v.2.val) := by
              intro hrt; unfold inRT at hrt; unfold advS at *; omega
            simp only [hr1, hr2, hr_not0, hr_not1, hr_not2, hr_notRT, ↓reduceIte, swap02] at hv2
            simp at hv2
    · -- `advColor n u = 2` and `u.1 ≤ a + L`
      simp only [advColor, hu, ↓reduceIte, advColorLeft] at hu2
      by_cases huA : u.1.val < advA n
      · simp only [huA, ↓reduceIte] at hu2; split_ifs at hu2 <;> simp at hu2
      · by_cases huAL : u.1.val < advA n + advL n
        · simp only [huA, huAL, ↓reduceIte] at hu2
          have huy2 : 2 ≤ u.2.val := by
            by_contra h
            have : u.2.val = 0 ∨ u.2.val = 1 := by omega
            rcases this with h0 | h1
            · simp [h0] at hu2
            · simp [h1] at hu2
          have hv_le : v.1.val ≤ advA n + advL n := by
            rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
          simp only [advColor, hv_le, ↓reduceIte, advColorLeft] at hv0
          have hvy1 : 1 ≤ v.2.val := by rcases hstep with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
          by_cases hvA : v.1.val < advA n
          · have hvx : v.1.val = advA n - 1 := by rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
            simp only [hvA, ↓reduceIte] at hv0
            simp [hvx, hvy1] at hv0
          · by_cases hvAL : v.1.val < advA n + advL n
            · simp only [hvA, hvAL, show ¬v.2.val = 0 by omega, ↓reduceIte] at hv0
              split_ifs at hv0 <;> simp at hv0
            · simp only [hvA, hvAL, show ¬v.2.val = 0 by omega, ↓reduceIte] at hv0
              split_ifs at hv0 <;> simp at hv0
        · -- `u = (a + L, S - 1)`
          have hu_eq : u.1.val = advA n + advL n := by omega
          simp only [huA, huAL, ↓reduceIte] at hu2
          have huyS : u.2.val = advS n - 1 := by
            by_contra h
            by_cases h0 : u.2.val = 0
            · simp [h0] at hu2
            · simp [h0, h] at hu2
          by_cases hv_le : v.1.val ≤ advA n + advL n
          · simp only [advColor, hv_le, ↓reduceIte, advColorLeft] at hv0
            have hvy1 : 1 ≤ v.2.val := by rcases hstep with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
            have hvnotA : ¬v.1.val < advA n := by rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
            simp only [hvnotA, ↓reduceIte] at hv0
            by_cases hvAL : v.1.val < advA n + advL n
            · simp only [hvAL, show ¬v.2.val = 0 by omega, ↓reduceIte] at hv0
              split_ifs at hv0 <;> simp at hv0
            · simp only [hvAL, show ¬v.2.val = 0 by omega, ↓reduceIte] at hv0
              split_ifs at hv0 <;> simp at hv0
          · -- `v = (a + L + 1, S - 1)` ⇒ `rot v = (a + L - 1, 0)` (color `0`, `swap02 0 = 2`)
            have hv_coords : v.1.val = advA n + advL n + 1 ∧ v.2.val = advS n - 1 := by
              rcases hstep with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> omega
            simp only [advColor, hv_le, ↓reduceIte, advColorLeft, advRot, Equiv.coe_fn_mk] at hv0
            have hr1 : ¬advS n - 1 - v.1.val < advA n := by unfold advS; omega
            have hr2 : advS n - 1 - v.1.val < advA n + advL n := by unfold advS; omega
            have hr_y : advS n - 1 - v.2.val = 0 := by omega
            simp only [hr1, hr2, hr_y, ↓reduceIte, swap02] at hv0
            simp at hv0
  rw [partsAdjacent_iff]
  rintro ⟨u, hu, v, hv, huv⟩
  simp only [advR1, advR3, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  by_cases hule : u.1.val ≤ advA n + advL n
  · exact hleft_no u v hule huv (Or.inl ⟨hu, hv⟩)
  · have hrot_le : (advRot n u).1.val ≤ advA n + advL n := by
      simp only [advRot, Equiv.coe_fn_mk]; unfold advS; omega
    have hrot_adj : (advGrid n).Adj (advRot n u) (advRot n v) :=
      (advRotIso n).map_rel_iff.mpr huv
    exact hleft_no (advRot n u) (advRot n v) hrot_le hrot_adj
      (Or.inr ⟨by rw [advColor_rot, hu]; rfl, by rw [advColor_rot, hv]; rfl⟩)

end ColoringAndSymmetry

section ConnectivityAndHighway

/-- `R₃ⁿ` induces a connected subgraph of `advGrid n`. -/
theorem advR3_connected (n : ℕ) :
    ((advGrid n).induce (advR3 n : Set (Fin (advS n) × Fin (advS n)))).Connected := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA : advA n = 36 * (n + 1) := rfl
  have hM : advM n = 18 * (n + 1) := rfl
  have hQpos := advQ_pos n
  have hQ5 := advQ_add_five_le_advS n
  have hRlt := advR_lt_advWidthT n
  have hWT := advWidthT_eq n
  -- Base vertex `base := (a + L, S - 1) ∈ R₃ⁿ`
  let base : Fin (advS n) × Fin (advS n) := (⟨advA n + advL n, by omega⟩, ⟨advS n - 1, by omega⟩)
  have hbase : base ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
    rw [Finset.mem_coe, mem_advR3_iff]
    simp only [advColor, advColorLeft, base]
    simp [show ¬advA n + advL n < advA n by omega, show ¬advS n - 1 = 0 by omega]
  have : Nonempty (advR3 n : Set (Fin (advS n) × Fin (advS n))) := ⟨⟨base, hbase⟩⟩
  -- Helper: membership of `R₃` on bottom row `y = S - 1` for `a ≤ x < S`
  have hbot_mem : ∀ (x : ℕ) (_hx1 : advA n ≤ x) (_hx2 : x < advS n),
      (⟨x, by omega⟩, ⟨advS n - 1, by omega⟩) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
    intro x hx1 hx2
    rw [Finset.mem_coe, mem_advR3_iff]
    simp only [advColor, advColorLeft]
    by_cases hle : x ≤ advA n + advL n
    · simp only [hle, ↓reduceIte]
      have hnotA : ¬x < advA n := by omega
      by_cases hAL : x < advA n + advL n
      · have hnotRT : ¬inRT n x (advS n - 1) := by
          intro h; unfold inRT at h; rcases h.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        simp [hnotA, hAL, show ¬advS n - 1 = 0 by omega, show ¬advS n - 1 = 1 by omega,
          show ¬advS n - 1 = 2 by omega, hnotRT]
      · simp [hnotA, hAL, show ¬advS n - 1 = 0 by omega]
    · simp only [hle, ↓reduceIte]
      dsimp only [advRot, Equiv.coe_fn_mk]
      by_cases hrA : advS n - 1 - x < advA n
      · simp [hrA]
      · have hrAL : advS n - 1 - x < advA n + advL n := by unfold advS; omega
        simp [hrA, hrAL]
  -- Helper: any point `(x, S - 1)` with `a ≤ x < S` reaches `base` along row `S - 1`
  have hreach_bot : ∀ (x : ℕ) (hx1 : advA n ≤ x) (hx2 : x < advS n),
      ((advGrid n).induce (advR3 n : Set _)).Reachable
        ⟨(⟨x, hx2⟩, ⟨advS n - 1, by omega⟩), hbot_mem x hx1 hx2⟩ ⟨base, hbase⟩ := by
    intro x hx1 hx2
    by_cases hle : x ≤ advA n + advL n
    · exact squareGridGraph_induce_reachable_horiz hle (by omega)
        (fun z hz1 hz2 => hbot_mem z (by omega) (by omega))
    · exact (squareGridGraph_induce_reachable_horiz (x₁ := advA n + advL n) (x₂ := x)
        (by omega) hx2 (fun z hz1 hz2 => hbot_mem z (by omega) (by omega))).symm
  -- Helper: every `p ∈ R₃ⁿ` reaches `base`
  have hreach : ∀ p : (advR3 n : Set (Fin (advS n) × Fin (advS n))),
      ((advGrid n).induce (advR3 n : Set _)).Reachable p ⟨base, hbase⟩ := by
    intro ⟨p, hp⟩
    have hpcol : advColor n p = 2 := (mem_advR3_iff n p).mp (Finset.mem_coe.mp hp)
    by_cases hle : p.1.val ≤ advA n + advL n
    · simp only [advColor, hle, ↓reduceIte, advColorLeft] at hpcol
      by_cases hA' : p.1.val < advA n
      · simp only [hA', ↓reduceIte] at hpcol; split_ifs at hpcol <;> simp at hpcol
      · by_cases hAL : p.1.val < advA n + advL n
        · simp only [hA', hAL, ↓reduceIte] at hpcol
          have hy2 : 2 ≤ p.2.val := by
            by_contra h
            have : p.2.val = 0 ∨ p.2.val = 1 := by omega
            rcases this with h0 | h1
            · simp [h0] at hpcol
            · simp [h1] at hpcol
          have hnot_tend : ¬(p.2.val = 2 ∧ p.1.val = advA n + advM n) := by
            intro h
            have h0 : p.2.val ≠ 0 := by omega
            have h1 : p.2.val ≠ 1 := by omega
            simp only [h0, h1, ↓reduceIte] at hpcol
            simp [h] at hpcol
          have hnot_rt : ¬inRT n p.1.val p.2.val := by
            intro h
            simp [show ¬p.2.val = 0 by omega, show ¬p.2.val = 1 by omega, hnot_tend, h] at hpcol
          -- Helper: vertical column `x = a` or `x = a + L - 1` for `y ≥ 2` is all in `R₃`
          have hborder_mem : ∀ (x y : ℕ) (_hx : x = advA n ∨ x = advA n + advL n - 1)
              (_hy1 : 2 ≤ y) (_hy2 : y < advS n),
              (⟨x, by rcases _hx with rfl | rfl <;> omega⟩, ⟨y, _hy2⟩) ∈
                (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
            intro x y hx hy1 hy2
            rw [Finset.mem_coe, mem_advR3_iff]
            simp only [advColor, advColorLeft]
            have hle' : x ≤ advA n + advL n := by rcases hx with rfl | rfl <;> omega
            have hnotA' : ¬x < advA n := by rcases hx with rfl | rfl <;> omega
            have hAL' : x < advA n + advL n := by rcases hx with rfl | rfl <;> omega
            have hnt : ¬(y = 2 ∧ x = advA n + advM n) := by rcases hx with rfl | rfl <;> omega
            have hnrt : ¬inRT n x y := by
              intro h; unfold inRT at h; rcases hx with rfl | rfl <;> omega
            simp [hle', hnotA', hAL', show ¬y = 0 by omega, show ¬y = 1 by omega, hnt, hnrt]
          -- Case split on `p`:
          by_cases hxborder : p.1.val = advA n ∨ p.1.val = advA n + advL n - 1
          · have hv := squareGridGraph_induce_reachable_vert (x := p.1) (y₁ := p.2.val)
              (y₂ := advS n - 1) (by omega) (by omega)
              (fun y hy1 hy2 => hborder_mem p.1.val y hxborder (by omega) (by omega))
            exact hv.trans (hreach_bot p.1.val (by omega) p.1.isLt)
          · by_cases hy_below : 3 + advQ n + 1 ≤ p.2.val
            · -- Go straight down to row `S - 1`
              have hmem_col : ∀ (y : ℕ) (_hy1 : p.2.val ≤ y) (_hy2 : y ≤ advS n - 1),
                  (p.1, ⟨y, by omega⟩) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
                intro y hy1 hy2
                rw [Finset.mem_coe, mem_advR3_iff]
                simp only [advColor, advColorLeft, hle, hA', hAL, ↓reduceIte]
                have hnrt : ¬inRT n p.1.val y := by
                  intro h; unfold inRT at h; rcases h.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                simp [show ¬y = 0 by omega, show ¬y = 1 by omega,
                  show ¬(y = 2 ∧ p.1.val = advA n + advM n) by omega, hnrt]
              have hv := squareGridGraph_induce_reachable_vert (x := p.1) (y₁ := p.2.val)
                (y₂ := advS n - 1) (by omega) (by omega) hmem_col
              exact hv.trans (hreach_bot p.1.val (by omega) p.1.isLt)
            · by_cases hy_eq2 : p.2.val = 2
              · by_cases hxltm : p.1.val < advA n + advM n
                · -- Go left along row `y = 2` to `(a, 2)`, then down col `a`
                  have hmem_row : ∀ (x : ℕ) (_hx1 : advA n ≤ x) (_hx2 : x ≤ p.1.val),
                      (⟨x, by omega⟩, p.2) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
                    intro x hx1 hx2
                    rw [Finset.mem_coe, mem_advR3_iff]
                    simp only [advColor, advColorLeft]
                    have hnrt : ¬inRT n x 2 := by
                      intro h; unfold inRT at h; rcases h.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    simp [show x ≤ advA n + advL n by omega, show ¬x < advA n by omega,
                      show x < advA n + advL n by omega, hy_eq2,
                      show ¬x = advA n + advM n by omega, hnrt]
                  have hh := (squareGridGraph_induce_reachable_horiz (y := p.2) (x₁ := advA n)
                    (x₂ := p.1.val) (by omega) p.1.isLt hmem_row).symm
                  have hv := squareGridGraph_induce_reachable_vert (x := ⟨advA n, by omega⟩)
                    (y₁ := p.2.val) (y₂ := advS n - 1) (by omega) (by omega)
                    (fun y hy1 hy2 => hborder_mem (advA n) y (Or.inl rfl) (by omega) (by omega))
                  exact (hh.trans hv).trans (hreach_bot (advA n) le_rfl (by omega))
                · -- Go right along row `y = 2` to `(a + L - 1, 2)`, then down col `a + L - 1`
                  have hxgtm : advA n + advM n < p.1.val := by omega
                  have hmem_row : ∀ (x : ℕ) (_hx1 : p.1.val ≤ x) (_hx2 : x ≤ advA n + advL n - 1),
                      (⟨x, by omega⟩, p.2) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
                    intro x hx1 hx2
                    rw [Finset.mem_coe, mem_advR3_iff]
                    simp only [advColor, advColorLeft]
                    have hnrt : ¬inRT n x 2 := by
                      intro h; unfold inRT at h; rcases h.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    simp [show x ≤ advA n + advL n by omega, show ¬x < advA n by omega,
                      show x < advA n + advL n by omega, hy_eq2,
                      show ¬x = advA n + advM n by omega, hnrt]
                  have hh := squareGridGraph_induce_reachable_horiz (y := p.2) (x₁ := p.1.val)
                    (x₂ := advA n + advL n - 1) (by omega) (by omega) hmem_row
                  have hv := squareGridGraph_induce_reachable_vert
                    (x := ⟨advA n + advL n - 1, by omega⟩) (y₁ := p.2.val) (y₂ := advS n - 1)
                    (by omega) (by omega)
                    (fun y hy1 hy2 => hborder_mem (advA n + advL n - 1) y (Or.inr rfl)
                      (by omega) (by omega))
                  exact (hh.trans hv).trans (hreach_bot (advA n + advL n - 1) (by omega) (by omega))
              · -- Remaining case: `y = 3 + advQ n` (since `3 ≤ y < 3 + advQ n` would be in `inRT`!)
                have hy_eqQ : p.2.val = 3 + advQ n := by
                  by_contra hneq
                  apply hnot_rt
                  exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
                have hmem_col : ∀ (y : ℕ) (_hy1 : p.2.val ≤ y) (_hy2 : y ≤ advS n - 1),
                    (p.1, ⟨y, by omega⟩) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
                  intro y hy1 hy2
                  by_cases hyEq : y = p.2.val
                  · subst hyEq; simpa using hp
                  · rw [Finset.mem_coe, mem_advR3_iff]
                    simp only [advColor, advColorLeft, hle, hA', hAL, ↓reduceIte]
                    have hnrt : ¬inRT n p.1.val y := by
                      intro h; unfold inRT at h; rcases h.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    simp [show ¬y = 0 by omega, show ¬y = 1 by omega,
                      show ¬(y = 2 ∧ p.1.val = advA n + advM n) by omega, hnrt]
                have hv := squareGridGraph_induce_reachable_vert (x := p.1) (y₁ := p.2.val)
                  (y₂ := advS n - 1) (by omega) (by omega) hmem_col
                exact hv.trans (hreach_bot p.1.val (by omega) p.1.isLt)
        · -- Center column `p.1 = a + L`: must be `base`
          have hp_eq : p = base := by
            simp only [hA', hAL, ↓reduceIte] at hpcol
            have hyS : p.2.val = advS n - 1 := by
              by_contra h
              by_cases h0 : p.2.val = 0 <;> simp [h0, h] at hpcol
            exact Prod.ext (Fin.ext (by dsimp [base]; omega)) (Fin.ext (by dsimp [base]; omega))
          subst hp_eq
          exact SimpleGraph.Reachable.refl _
    · -- Right side `p.1 > a + L` (Zones C and D): `color p = 2 ↔ color (rot p) = 0`
      -- Either `p.2 = S - 1` (already handled by `hreach_bot`), or `p.1 ≥ a + 2L + 2` (solid
      -- rectangle of Zone D, go straight down to `y = S - 1`, then left to `base`!)
      by_cases hyS : p.2.val = advS n - 1
      · have hp_eq : p = (p.1, ⟨advS n - 1, by omega⟩) := Prod.ext rfl (Fin.ext hyS)
        have hstep := hreach_bot p.1.val (by omega) p.1.isLt
        convert hstep using 2
      · -- Must have `p.1 ≥ a + 2L + 2`
        have hxD : advA n + 2 * advL n + 2 ≤ p.1.val := by
          simp only [advColor, hle, ↓reduceIte] at hpcol
          set r := advRot n p
          have hr1 : r.1.val = advS n - 1 - p.1.val := rfl
          have hr2 : r.2.val = advS n - 1 - p.2.val := rfl
          simp only [advColorLeft] at hpcol
          have hr_y : 1 ≤ r.2.val := by omega
          by_cases hrA : r.1.val < advA n
          · simp only [hrA, ↓reduceIte] at hpcol
            have hnotsh : ¬(r.1.val = advA n - 1 ∧ 1 ≤ r.2.val) := by
              intro h; simp [h] at hpcol
            have hne : r.1.val ≠ advA n - 1 := fun h => hnotsh ⟨h, hr_y⟩
            unfold advS at *; omega
          · have hrAL : r.1.val < advA n + advL n := by unfold advS; omega
            have hr2_ne0 : r.2.val ≠ 0 := by omega
            simp only [hrA, hrAL, hr2_ne0, ↓reduceIte] at hpcol
            split_ifs at hpcol <;> simp [swap02] at hpcol
        have hmem_D : ∀ (y : ℕ) (_hy1 : p.2.val ≤ y) (_hy2 : y ≤ advS n - 1),
            (p.1, ⟨y, by omega⟩) ∈ (advR3 n : Set (Fin (advS n) × Fin (advS n))) := by
          intro y hy1 hy2
          rw [Finset.mem_coe, mem_advR3_iff]
          simp only [advColor, hle, ↓reduceIte, advColorLeft]
          dsimp only [advRot, Equiv.coe_fn_mk]
          have hrA : advS n - 1 - p.1.val < advA n := by unfold advS; omega
          have hr_notsh : ¬(advS n - 1 - p.1.val = advA n - 1 ∧ 1 ≤ advS n - 1 - y) := by
            unfold advS; omega
          simp [hrA, hr_notsh]
        have hv := squareGridGraph_induce_reachable_vert (x := p.1) (y₁ := p.2.val)
          (y₂ := advS n - 1) (by omega) (by omega) hmem_D
        exact hv.trans (hreach_bot p.1.val (by omega) p.1.isLt)
  exact SimpleGraph.Connected.mk fun u v => (hreach u).trans (hreach v).symm

/-- `R₁ⁿ` induces a connected subgraph of `advGrid n` (by 180-degree rotational symmetry from
`advR3_connected`). -/
theorem advR1_connected (n : ℕ) :
    ((advGrid n).induce (advR1 n : Set (Fin (advS n) × Fin (advS n)))).Connected := by
  let iso : (advGrid n).induce (advR3 n : Set _) ≃g (advGrid n).induce (advR1 n : Set _) :=
    { toFun := fun p => ⟨advRot n p.1, by
        have hp : advColor n p.1 = 2 := by simpa [advR3] using p.2
        simp [advR1, advColor_rot, hp, swap02]⟩
      invFun := fun p => ⟨advRot n p.1, by
        have hp : advColor n p.1 = 0 := by simpa [advR1] using p.2
        simp [advR3, advColor_rot, hp, swap02]⟩
      left_inv := fun p => Subtype.ext (advRot_invol n p.1)
      right_inv := fun p => Subtype.ext (advRot_invol n p.1)
      map_rel_iff' := fun {u v} => (advRotIso n).map_rel_iff }
  exact iso.connected_iff.mp (advR3_connected n)

/-- Helper: any vertex `p` with `advColor n p = 1` in `R_T` reaches the tendril `v_T = (a + m, 2)`
inside `G_n[{p | advColor n p = 1}]`. -/
private theorem advR2_inRT_reachable_vT (n : ℕ) (p : Fin (advS n) × Fin (advS n))
    (hp : p ∈ ({q | advColor n q = 1} : Set (Fin (advS n) × Fin (advS n))))
    (hrt : inRT n p.1.val p.2.val)
    (hvT : (⟨advA n + advM n, by rw [advS_eq, advA_eq, advM_eq]; omega⟩,
        ⟨2, by rw [advS_eq]; omega⟩) ∈
        ({q | advColor n q = 1} : Set (Fin (advS n) × Fin (advS n)))) :
    ((advGrid n).induce ({q | advColor n q = 1} : Set _)).Reachable ⟨p, hp⟩
      ⟨(⟨advA n + advM n, by rw [advS_eq, advA_eq, advM_eq]; omega⟩,
        ⟨2, by rw [advS_eq]; omega⟩), hvT⟩ := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA := advA_eq n
  have hM := advM_eq n
  have hQpos := advQ_pos n
  have hQ5 := advQ_add_five_le_advS n
  have hrt1 : advA n + 1 ≤ p.1.val := hrt.1
  have hrt2 : p.1.val ≤ advA n + advL n - 2 := hrt.2.1
  have hmem_rt : ∀ (x y : ℕ) (_hx1 : advA n + 1 ≤ x) (_hx2 : x ≤ advA n + advL n - 2)
      (_hy3 : 3 ≤ y) (_hyq : y < 3 + advQ n),
      (⟨x, by omega⟩, ⟨y, by omega⟩) ∈
        ({q | advColor n q = 1} : Set (Fin (advS n) × Fin (advS n))) := by
    intro x y hx1 hx2 hy3 hyq
    change advColor n (⟨x, by omega⟩, ⟨y, by omega⟩) = 1
    simp only [advColor, advColorLeft]
    have hIn : inRT n x y := ⟨hx1, hx2, Or.inl ⟨hy3, hyq⟩⟩
    simp [show x ≤ advA n + advL n by omega, show ¬x < advA n by omega,
      show x < advA n + advL n by omega, show ¬y = 0 by omega, show ¬y = 1 by omega,
      show ¬(y = 2 ∧ x = advA n + advM n) by omega, hIn]
  have hy3 : 3 ≤ p.2.val := by rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hup : ((advGrid n).induce ({q | advColor n q = 1} : Set _)).Reachable ⟨p, hp⟩
      ⟨(p.1, ⟨3, by omega⟩), hmem_rt p.1.val 3 hrt1 hrt2 le_rfl (by omega)⟩ := by
    have hmem_v : ∀ (y : ℕ) (_hy1 : 3 ≤ y) (_hy2 : y ≤ p.2.val),
        (p.1, ⟨y, by omega⟩) ∈
          ({q | advColor n q = 1} : Set (Fin (advS n) × Fin (advS n))) := by
      intro y hy1 hy2
      by_cases hyEq : y = p.2.val
      · subst hyEq; simpa using hp
      · have hyq : y < 3 + advQ n := by rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact hmem_rt p.1.val y hrt1 hrt2 hy1 hyq
    exact (squareGridGraph_induce_reachable_vert (S := {q | advColor n q = 1}) (x := p.1)
      (y₁ := 3) (y₂ := p.2.val) hy3 p.2.isLt hmem_v).symm
  have hrow3 : ((advGrid n).induce ({q | advColor n q = 1} : Set _)).Reachable
      ⟨(⟨p.1.val, p.1.isLt⟩, ⟨3, by omega⟩), hmem_rt p.1.val 3 hrt1 hrt2 le_rfl (by omega)⟩
      ⟨(⟨advA n + advM n, by omega⟩, ⟨3, by omega⟩),
        hmem_rt (advA n + advM n) 3 (by omega) (by omega) le_rfl (by omega)⟩ := by
    by_cases hle' : p.1.val ≤ advA n + advM n
    · exact squareGridGraph_induce_reachable_horiz (S := {q | advColor n q = 1})
        (y := ⟨3, by omega⟩) (x₁ := p.1.val) (x₂ := advA n + advM n) hle' (by omega)
        (fun x hx1 hx2 => hmem_rt x 3 (by omega) (by omega) le_rfl (by omega))
    · exact (squareGridGraph_induce_reachable_horiz (S := {q | advColor n q = 1})
        (y := ⟨3, by omega⟩) (x₁ := advA n + advM n) (x₂ := p.1.val) (by omega) p.1.isLt
        (fun x hx1 hx2 => hmem_rt x 3 (by omega) (by omega) le_rfl (by omega))).symm
  have hstep_vT : ((advGrid n).induce ({q | advColor n q = 1} : Set _)).Adj
      ⟨(⟨advA n + advM n, by omega⟩, ⟨3, by omega⟩),
        hmem_rt (advA n + advM n) 3 (by omega) (by omega) le_rfl (by omega)⟩
      ⟨(⟨advA n + advM n, by rw [advS_eq, advA_eq, advM_eq]; omega⟩,
        ⟨2, by rw [advS_eq]; omega⟩), hvT⟩ := by
    change (squareGridGraph (advS n) (advS n)).Adj _ _
    rw [squareGridGraph_adj_iff]
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  exact (hup.trans hrow3).trans hstep_vT.reachable

/-- Helper: the color-`1` set `{q | advColor n q = 1}` induces a connected subgraph of `advGrid n`.
-/
private theorem advR2_set_connected (n : ℕ) :
    ((advGrid n).induce
      ({q | advColor n q = 1} : Set (Fin (advS n) × Fin (advS n)))).Connected := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA : advA n = 36 * (n + 1) := rfl
  have hM : advM n = 18 * (n + 1) := rfl
  have hQpos := advQ_pos n
  have hQ5 := advQ_add_five_le_advS n
  have hRlt := advR_lt_advWidthT n
  have hWT := advWidthT_eq n
  let S2 : Set (Fin (advS n) × Fin (advS n)) := {q | advColor n q = 1}
  -- Base vertex `hub := (a + L, 1) ∈ S2`
  let hub : Fin (advS n) × Fin (advS n) := (⟨advA n + advL n, by omega⟩, ⟨1, by omega⟩)
  have hhub : hub ∈ S2 := by
    change advColor n hub = 1
    simp only [advColor, advColorLeft, hub]
    simp [show ¬advA n + advL n < advA n by omega, show ¬(1 = advS n - 1) by omega]
  have : Nonempty S2 := ⟨⟨hub, hhub⟩⟩
  -- Center column `(a + L, y)` for `1 ≤ y ≤ S - 2` is all in `S2`
  have hcenter_mem : ∀ (y : ℕ) (_hy1 : 1 ≤ y) (_hy2 : y ≤ advS n - 2),
      (⟨advA n + advL n, by omega⟩, ⟨y, by omega⟩) ∈ S2 := by
    intro y hy1 hy2
    change advColor n _ = 1
    simp only [advColor, advColorLeft]
    simp [show ¬advA n + advL n < advA n by omega, show ¬y = 0 by omega,
      show ¬y = advS n - 1 by omega]
  -- Bottom rail of top ladder `(x, 1)` for `a - 1 ≤ x ≤ a + L` is all in `S2`
  have hrail_mem : ∀ (x : ℕ) (_hx1 : advA n - 1 ≤ x) (_hx2 : x ≤ advA n + advL n),
      (⟨x, by omega⟩, ⟨1, by omega⟩) ∈ S2 := by
    intro x hx1 hx2
    change advColor n _ = 1
    simp only [advColor, advColorLeft, hx2, ↓reduceIte]
    by_cases hxA : x < advA n
    · have : x = advA n - 1 := by omega
      simp only [hxA, ↓reduceIte]
      simp [this]
    · by_cases hxAL : x < advA n + advL n
      · simp [hxA, hxAL]
      · simp [hxA, hxAL, show ¬(1 = advS n - 1) by omega]
  -- Left half reachability: every `p ∈ S2` with `p.1 ≤ a + L` reaches `hub`
  have hreach_left : ∀ (p : Fin (advS n) × Fin (advS n)) (hp : p ∈ S2),
      p.1.val ≤ advA n + advL n →
      ((advGrid n).induce S2).Reachable ⟨p, hp⟩ ⟨hub, hhub⟩ := by
    intro p hp hle
    have hpcol : advColor n p = 1 := hp
    simp only [advColor, hle, ↓reduceIte, advColorLeft] at hpcol
    by_cases hxA : p.1.val < advA n
    · -- Zone A sheath: `x = a - 1`, `y ≥ 1` → walk to `(a - 1, 1)`, then right along rail
      simp only [hxA, ↓reduceIte] at hpcol
      have hsh : p.1.val = advA n - 1 ∧ 1 ≤ p.2.val := by
        by_contra h; simp [h] at hpcol
      have hmem_sh : ∀ (y : ℕ) (_hy1 : 1 ≤ y) (_hy2 : y ≤ p.2.val),
          (p.1, ⟨y, by omega⟩) ∈ S2 := by
        intro y hy1 hy2
        change advColor n _ = 1
        simp only [advColor, advColorLeft, hle, hxA, ↓reduceIte]
        simp [hsh.1, hy1]
      have hv := (squareGridGraph_induce_reachable_vert (S := S2) (x := p.1) (y₁ := 1)
        (y₂ := p.2.val) hsh.2 p.2.isLt hmem_sh).symm
      have hh := squareGridGraph_induce_reachable_horiz (S := S2) (y := ⟨1, by omega⟩)
        (x₁ := p.1.val) (x₂ := advA n + advL n) (by omega) (by omega)
        (fun x hx1 hx2 => hrail_mem x (by omega) hx2)
      exact hv.trans hh
    · by_cases hxAL : p.1.val < advA n + advL n
      · simp only [hxA, hxAL, ↓reduceIte] at hpcol
        by_cases hy1 : p.2.val = 1
        · have hh := squareGridGraph_induce_reachable_horiz (S := S2) (y := ⟨1, by omega⟩)
            (x₁ := p.1.val) (x₂ := advA n + advL n) (by omega) (by omega)
            (fun x hx1 hx2 => hrail_mem x (by omega) hx2)
          have hp_eq : p = (p.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hy1)
          convert hh using 2
        · -- Either `p = v_T = (a + m, 2)` or `p ∈ R_T`
          let vT : Fin (advS n) × Fin (advS n) := (⟨advA n + advM n, by omega⟩, ⟨2, by omega⟩)
          have hvT : vT ∈ S2 := by
            change advColor n vT = 1
            simp only [advColor, advColorLeft, vT]
            simp [show advA n + advM n ≤ advA n + advL n by omega,
              show ¬advA n + advM n < advA n by omega,
              show advA n + advM n < advA n + advL n by omega]
          have hvT_hub :
              ((advGrid n).induce S2).Reachable ⟨vT, hvT⟩ ⟨hub, hhub⟩ := by
            have hadj : ((advGrid n).induce S2).Adj ⟨vT, hvT⟩
                ⟨(⟨advA n + advM n, by omega⟩, ⟨1, by omega⟩),
                  hrail_mem (advA n + advM n) (by omega) (by omega)⟩ := by
              change (squareGridGraph (advS n) (advS n)).Adj vT _
              rw [squareGridGraph_adj_iff]
              exact Or.inl ⟨rfl, Or.inr rfl⟩
            have hh := squareGridGraph_induce_reachable_horiz (S := S2) (y := ⟨1, by omega⟩)
              (x₁ := advA n + advM n) (x₂ := advA n + advL n) (by omega) (by omega)
              (fun x hx1 hx2 => hrail_mem x (by omega) hx2)
            exact hadj.reachable.trans hh
          by_cases ht : p.2.val = 2 ∧ p.1.val = advA n + advM n
          · have hsub : (⟨p, hp⟩ : S2) = ⟨vT, hvT⟩ :=
              Subtype.ext (Prod.ext (Fin.ext ht.2) (Fin.ext ht.1))
            rw [hsub]
            exact hvT_hub
          · have hrt : inRT n p.1.val p.2.val := by
              by_contra h
              by_cases hy0 : p.2.val = 0
              · simp [hy0] at hpcol
              · simp [hy0, hy1, ht, h] at hpcol
            exact (advR2_inRT_reachable_vT n p hp hrt hvT).trans hvT_hub
      · -- Center column `x = a + L`, `1 ≤ y ≤ S - 2`: walk up to `hub`
        have hx_eq : p.1.val = advA n + advL n := by omega
        simp only [hxA, hxAL, ↓reduceIte] at hpcol
        have hy_bounds : 1 ≤ p.2.val ∧ p.2.val ≤ advS n - 2 := by
          have h0 : p.2.val ≠ 0 := by intro h; simp [h] at hpcol
          have h1 : p.2.val ≠ advS n - 1 := by
            intro h; simp [h, show ¬(advS n - 1 = 0) by omega] at hpcol
          omega
        have hv := (squareGridGraph_induce_reachable_vert (S := S2)
          (x := ⟨advA n + advL n, by omega⟩)
          (y₁ := 1) (y₂ := p.2.val) hy_bounds.1 p.2.isLt
          (fun y hy1 hy2 => hcenter_mem y hy1 (by omega))).symm
        have hp_eq : p = (⟨advA n + advL n, by omega⟩, p.2) := Prod.ext (Fin.ext hx_eq) rfl
        convert hv using 2
  -- Hub reaches `rot hub = (a + L, S - 2)` along the center column!
  have hhub_rot :
      ((advGrid n).induce S2).Reachable ⟨advRot n hub, by
        change advColor n (advRot n hub) = 1
        rw [advColor_rot]
        have h : advColor n hub = 1 := hhub
        rw [h]; rfl⟩ ⟨hub, hhub⟩ := by
    have hrot_eq : advRot n hub = (⟨advA n + advL n, by omega⟩, ⟨advS n - 2, by omega⟩) := by
      apply Prod.ext <;> apply Fin.ext
      · change advS n - 1 - (advA n + advL n) = advA n + advL n; omega
      · change advS n - 1 - 1 = advS n - 2; omega
    have hv := (squareGridGraph_induce_reachable_vert (S := S2) (x := ⟨advA n + advL n, by omega⟩)
      (y₁ := 1) (y₂ := advS n - 2) (by omega) (by omega) hcenter_mem).symm
    convert hv using 2
  -- Rotation automorphism of `advGrid n[S2]`
  let rotR2 : (advGrid n).induce S2 →g (advGrid n).induce S2 :=
    { toFun := fun p => ⟨advRot n p.1, by
        change advColor n (advRot n p.1) = 1
        have hp : advColor n p.1 = 1 := p.2
        rw [advColor_rot, hp]; rfl⟩
      map_rel' := fun h => (advRotIso n).map_rel_iff.mpr h }
  have hreach_all : ∀ p : S2, ((advGrid n).induce S2).Reachable p ⟨hub, hhub⟩ := by
    intro ⟨p, hp⟩
    by_cases hle : p.1.val ≤ advA n + advL n
    · exact hreach_left p hp hle
    · have hrot_le : (advRot n p).1.val ≤ advA n + advL n := by
        simp only [advRot, Equiv.coe_fn_mk]; unfold advS; omega
      have hrot_mem : advRot n p ∈ S2 := by
        change advColor n (advRot n p) = 1
        have hp' : advColor n p = 1 := hp
        rw [advColor_rot, hp']; rfl
      have hr := (hreach_left (advRot n p) hrot_mem hrot_le).map rotR2
      have hback : rotR2 ⟨advRot n p, hrot_mem⟩ = ⟨p, hp⟩ := Subtype.ext (advRot_invol n p)
      rw [hback] at hr
      exact hr.trans hhub_rot
  exact SimpleGraph.Connected.mk fun u v => (hreach_all u).trans (hreach_all v).symm

/-- `R₂ⁿ` induces a connected subgraph of `advGrid n`. -/
theorem advR2_connected (n : ℕ) :
    ((advGrid n).induce (advR2 n : Set (Fin (advS n) × Fin (advS n)))).Connected := by
  have hEq : (advR2 n : Set (Fin (advS n) × Fin (advS n))) = {q | advColor n q = 1} := by
    ext q
    exact mem_advR2_iff n q
  rw [hEq]
  exact advR2_set_connected n

/-- The explicit `ε`-balanced 3-partition `P_n = {R₁ⁿ, R₂ⁿ, R₃ⁿ}` of `advGrid n`, valid for every
`n : ℕ` and every `ε ≥ 0`. -/
def advPartition (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    BalancedPartition (advGrid n) 3 ε := by
  have hS3 : 3 ≤ advS n := by rw [advS_eq]; omega
  have hSsq_pos : 0 < advS n * advS n / 3 :=
    Nat.div_pos (le_trans hS3 (Nat.le_mul_of_pos_right _ (by omega))) (by decide)
  have hne12 : advR1 n ≠ advR2 n := fun h => by
    have hpos : 0 < (advR1 n).card := by rw [advR1_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp1 : advColor n p = 0 := (mem_advR1_iff n p).mp hp
    have hp2 : advColor n p = 1 := (mem_advR2_iff n p).mp (h ▸ hp)
    rw [hp1] at hp2; exact absurd hp2 (by decide)
  have hne13 : advR1 n ≠ advR3 n := fun h => by
    have hpos : 0 < (advR1 n).card := by rw [advR1_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp1 : advColor n p = 0 := (mem_advR1_iff n p).mp hp
    have hp3 : advColor n p = 2 := (mem_advR3_iff n p).mp (h ▸ hp)
    rw [hp1] at hp3; exact absurd hp3 (by decide)
  have hne23 : advR2 n ≠ advR3 n := fun h => by
    have hpos : 0 < (advR2 n).card := by rw [advR2_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp2 : advColor n p = 1 := (mem_advR2_iff n p).mp hp
    have hp3 : advColor n p = 2 := (mem_advR3_iff n p).mp (h ▸ hp)
    rw [hp2] at hp3; exact absurd hp3 (by decide)
  have hd12 : Disjoint (advR1 n) (advR2 n) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have c1 := (mem_advR1_iff n p).mp h1; have c2 := (mem_advR2_iff n p).mp h2
    rw [c1] at c2; exact absurd c2 (by decide)
  have hd13 : Disjoint (advR1 n) (advR3 n) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have c1 := (mem_advR1_iff n p).mp h1; have c2 := (mem_advR3_iff n p).mp h2
    rw [c1] at c2; exact absurd c2 (by decide)
  have hd23 : Disjoint (advR2 n) (advR3 n) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have c1 := (mem_advR2_iff n p).mp h1; have c2 := (mem_advR3_iff n p).mp h2
    rw [c1] at c2; exact absurd c2 (by decide)
  refine ⟨{
    parts := {advR1 n, advR2 n, advR3 n}
    card_parts := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne23]
      · simp [hne12, hne13]
    pairwiseDisjoint := by
      intro X hX Y hY hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact absurd rfl hne
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact absurd rfl hne
    biUnion_eq_univ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
        Finset.mem_univ, iff_true]
      generalize hc : advColor n p = c
      fin_cases c
      · exact ⟨advR1 n, Or.inl rfl, (mem_advR1_iff n p).mpr hc⟩
      · exact ⟨advR2 n, Or.inr (Or.inl rfl), (mem_advR2_iff n p).mpr hc⟩
      · exact ⟨advR3 n, Or.inr (Or.inr rfl), (mem_advR3_iff n p).mpr hc⟩
    connected_part := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact advR1_connected n
      · exact advR2_connected n
      · exact advR3_connected n
  }, ?_⟩
  rw [GraphPartition.isEpsBalanced_iff]
  intro A hA
  have hcardA : A.card = advS n * advS n / 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact advR1_card n
    · exact advR2_card n
    · exact advR3_card n
  rw [isEpsBalancedPart_iff, hcardA, Fintype.card_prod, Fintype.card_fin]
  rcases three_dvd_advS_sq n with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right q (by decide)]
  have hcast : ((3 * q : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
  rw [hcast, sub_self, abs_zero]
  positivity

theorem advPartition_parts (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (advPartition n hε).1.parts = {advR1 n, advR2 n, advR3 n} := by
  rfl

/-- Exact characterization of membership in the merge `R₁ⁿ ∪ R₂ⁿ`:
a grid vertex `p` lies in `R₁ⁿ ∪ R₂ⁿ` iff it belongs to one of the five disjoint highway pieces
`R_L`, `L`, `{v_T}`, `R_T`, or `R_R = [a + L, a + 2L + 1] × [0, S - 2]`. -/
theorem mem_advR1_union_advR2_iff (n : ℕ) (p : Fin (advS n) × Fin (advS n)) :
    p ∈ advR1 n ∪ advR2 n ↔
      p.1.val < advA n ∨
      (advA n ≤ p.1.val ∧ p.1.val < advA n + advL n ∧ p.2.val ≤ 1) ∨
      (p.1.val = advA n + advM n ∧ p.2.val = 2) ∨
      inRT n p.1.val p.2.val ∨
      (advA n + advL n ≤ p.1.val ∧ p.1.val ≤ advA n + 2 * advL n + 1 ∧ p.2.val ≤ advS n - 2) := by
  have hS := advS_eq n
  have hL := advL_eq n
  have hA : advA n = 36 * (n + 1) := rfl
  have hM : advM n = 18 * (n + 1) := rfl
  have hQ5 := advQ_add_five_le_advS n
  have hmem : p ∈ advR1 n ∪ advR2 n ↔ advColor n p ≠ 2 := by
    simp only [Finset.mem_union, mem_advR1_iff, mem_advR2_iff]
    generalize advColor n p = c
    fin_cases c <;> simp
  rw [hmem]
  by_cases hle : p.1.val ≤ advA n + advL n
  · simp only [advColor, hle, ↓reduceIte, advColorLeft]
    by_cases hA' : p.1.val < advA n
    · simp only [hA', ↓reduceIte, true_or, iff_true]
      split_ifs <;> decide
    · by_cases hAL : p.1.val < advA n + advL n
      · constructor
        · intro hne
          simp only [hA', hAL, ↓reduceIte] at hne
          by_cases hy0 : p.2.val = 0
          · exact Or.inr (Or.inl ⟨by omega, hAL, by omega⟩)
          · by_cases hy1 : p.2.val = 1
            · exact Or.inr (Or.inl ⟨by omega, hAL, by omega⟩)
            · by_cases ht : p.2.val = 2 ∧ p.1.val = advA n + advM n
              · exact Or.inr (Or.inr (Or.inl ⟨ht.2, ht.1⟩))
              · by_cases hrt : inRT n p.1.val p.2.val
                · exact Or.inr (Or.inr (Or.inr (Or.inl hrt)))
                · simp [hy0, hy1, ht, hrt] at hne
        · rintro (h | ⟨_, _, hy1⟩ | ⟨hx, hy⟩ | hrt | ⟨hge, _, _⟩)
          · omega
          · simp only [hA', hAL, ↓reduceIte]
            have : p.2.val = 0 ∨ p.2.val = 1 := by omega
            rcases this with h0 | h1
            · simp [h0]
            · simp [h1]
          · simp only [hA', hAL, ↓reduceIte]
            simp [hx, hy]
          · simp only [hA', hAL, ↓reduceIte]
            have hy3 : 3 ≤ p.2.val := by
              unfold inRT at hrt; rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            simp [show ¬p.2.val = 0 by omega, show ¬p.2.val = 1 by omega,
              show ¬(p.2.val = 2 ∧ p.1.val = advA n + advM n) by omega, hrt]
          · omega
      · -- Center column `x = a + L`
        have hxEq : p.1.val = advA n + advL n := by omega
        constructor
        · intro hne
          simp only [hA', hAL, ↓reduceIte] at hne
          have hy_le : p.2.val ≤ advS n - 2 := by
            by_contra h
            have hyS : p.2.val = advS n - 1 := by omega
            simp [hyS, show ¬advS n - 1 = 0 by omega] at hne
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hy_le⟩)))
        · rintro (h | ⟨_, h, _⟩ | ⟨h, _⟩ | hrt | ⟨_, _, hy⟩)
          · omega
          · omega
          · omega
          · unfold inRT at hrt; omega
          · simp only [hA', hAL, ↓reduceIte]
            by_cases hy0 : p.2.val = 0
            · simp [hy0]
            · simp [hy0, show ¬p.2.val = advS n - 1 by omega]
  · -- Right side `x > a + L`: `swap02 c ≠ 2 ↔ c ≠ 0`
    simp only [advColor, hle, ↓reduceIte]
    set r := advRot n p
    have hr1 : r.1.val = advS n - 1 - p.1.val := rfl
    have hr2 : r.2.val = advS n - 1 - p.2.val := rfl
    simp only [advColorLeft]
    have hnot_left : ¬p.1.val < advA n ∧
        ¬(advA n ≤ p.1.val ∧ p.1.val < advA n + advL n ∧ p.2.val ≤ 1) ∧
        ¬(p.1.val = advA n + advM n ∧ p.2.val = 2) ∧ ¬inRT n p.1.val p.2.val := by
      refine ⟨by omega, by omega, by omega, fun h => by unfold inRT at h; omega⟩
    simp only [hnot_left.1, hnot_left.2.1, hnot_left.2.2.1, hnot_left.2.2.2, false_or]
    by_cases hrA : r.1.val < advA n
    · simp only [hrA, ↓reduceIte]
      constructor
      · intro hne
        have hsh : r.1.val = advA n - 1 ∧ 1 ≤ r.2.val := by
          by_contra h; simp [h] at hne
        unfold advS at *; omega
      · rintro ⟨_, hx2, hy2⟩
        have hsh : r.1.val = advA n - 1 ∧ 1 ≤ r.2.val := by
          unfold advS at *; omega
        simp [hsh]
    · have hrAL : r.1.val < advA n + advL n := by unfold advS; omega
      simp only [hrA, hrAL, ↓reduceIte]
      constructor
      · intro hne
        have hy_not0 : r.2.val ≠ 0 := by
          intro h; simp [h] at hne
        unfold advS at *; omega
      · rintro ⟨_, _, hy2⟩
        have hy_not0 : ¬r.2.val = 0 := by omega
        simp only [hy_not0, ↓reduceIte]
        split_ifs <;> decide


end ConnectivityAndHighway

end Papers.arxiv_2606_01333
