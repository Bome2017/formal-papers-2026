module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cycle Bisection Foundations and Cut-Edge Equivalence

Foundational definitions for the online bisection problem with ring demands from
Mateusz Basiak, Marcin Bienkowski, Guy Even, and Agnieszka Tatarczuk,
*Online Bisection with Ring Demands* (`arXiv:2602.10337`, Sections 1–2 and 3.3).

We model the $n$-node cycle by `ZMod n` (with `[NeZero n]`), where vertex `i` is connected by
ring edge `i` to vertex `i + 1`. Two-colorings `Coloring n := ZMod n → Bool` correspond two-to-one
(up to global color swap) with even-cardinality sets of cut-edges (`IsValidCutSet`).

## Main definitions

* `Papers.arxiv_2602_10337.Coloring`: two-coloring of the $n$-node ring (`true` = red,
  `false` = blue).
* `Papers.arxiv_2602_10337.cutEdges`: set of ring edges whose endpoints have distinct colors.
* `Papers.arxiv_2602_10337.IsValidCutSet`: parity predicate `Even C.card` for valid cut-edge sets.
* `Papers.arxiv_2602_10337.coloringOfCutSet`: canonical coloring induced by a cut-edge set.
* `Papers.arxiv_2602_10337.cwArc`, `shortArc`, `arcDist`: clockwise arc $A^\circ(e_1, e_2)$,
  shorter arc $A(e_1, e_2)$, and arc distance $d(e_1, e_2)$.
* `Papers.arxiv_2602_10337.lessCount`, `lessCut`, `IsBalanced`, `IsBalancedCut`: color frequency
  $\mathrm{less}(\mathcal{C})$ and $\alpha$-balance.
* `Papers.arxiv_2602_10337.onlineBisectionProblem`: `Cslib.DataStructure.Online.Problem`
  instance for $\alpha$-augmented online bisection with ring demands.

## Main results

* `Papers.arxiv_2602_10337.cutEdges_even`: every coloring induces an even number of cut-edges.
* `Papers.arxiv_2602_10337.cutEdges_coloringOfCutSet`: every valid cut-edge set induces a
  coloring whose cut-edges recover the set.
* `Papers.arxiv_2602_10337.cutEdges_eq_iff`: two colorings have the same cut-edges iff they are
  equal or complementary.
* `Papers.arxiv_2602_10337.obs_arc_coloring`: Observation `obs:arc_coloring` (`main.tex:444-447`):
  flipping two distinct edges is equivalent (up to color swap) to recoloring `shortArc e₁ e₂`.
-/

public section

namespace Papers.arxiv_2602_10337

open Cslib.DataStructure.Online

/-- A two-coloring of the $n$-node cycle (`true` denotes red and `false` denotes blue). -/
abbrev Coloring (n : ℕ) : Type := ZMod n → Bool

section ColorOps

variable {n : ℕ}

/-- Global color swap exchanging red (`true`) and blue (`false`). -/
def flipColoring (c : Coloring n) : Coloring n :=
  fun v ↦ !c v

/-- Recolor every node belonging to `S` while leaving all other nodes unchanged. -/
def flipSet (c : Coloring n) (S : Finset (ZMod n)) : Coloring n :=
  fun v ↦ if v ∈ S then !c v else c v

/-- Recolor a single node `w`. -/
def flipNode (c : Coloring n) (w : ZMod n) : Coloring n :=
  flipSet c {w}

/-- Hit cost incurred by coloring `c` on ring edge request `e = (e, e + 1)`. -/
def hitCost (c : Coloring n) (e : ZMod n) : ℕ :=
  if c e ≠ c (e + 1) then 1 else 0

theorem flipColoring_apply (c : Coloring n) (v : ZMod n) :
    flipColoring c v = !c v := by rfl

@[simp]
theorem flipColoring_involutive (c : Coloring n) :
    flipColoring (flipColoring c) = c := by
  funext v
  simp [flipColoring]

theorem flipSet_apply (c : Coloring n) (S : Finset (ZMod n)) (v : ZMod n) :
    flipSet c S v = if v ∈ S then !c v else c v := by rfl

@[simp]
theorem flipSet_empty (c : Coloring n) : flipSet c ∅ = c := by
  funext v
  simp [flipSet]

theorem flipSet_flipSet (c : Coloring n) (S T : Finset (ZMod n)) :
    flipSet (flipSet c S) T = flipSet c (symmDiff S T) := by
  funext v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [flipSet, Finset.mem_symmDiff, hS, hT]

theorem flipNode_eq_flipSet (c : Coloring n) (w : ZMod n) :
    flipNode c w = flipSet c {w} := by rfl

theorem flipNode_apply (c : Coloring n) (w v : ZMod n) :
    flipNode c w v = if v = w then !c v else c v := by
  simp [flipNode, flipSet]

theorem hitCost_le_one (c : Coloring n) (e : ZMod n) : hitCost c e ≤ 1 := by
  unfold hitCost; split_ifs <;> omega

end ColorOps

section BasicColoring

variable {n : ℕ} [NeZero n]

/-- Set of cut-edges of coloring `c`: edge `e` connects vertex `e` to `e + 1` along the cycle. -/
def cutEdges (c : Coloring n) : Finset (ZMod n) :=
  Finset.univ.filter fun e ↦ c e ≠ c (e + 1)

/-- A set of ring edges is a valid cut-edge set iff it has even cardinality. -/
def IsValidCutSet (C : Finset (ZMod n)) : Prop :=
  Even C.card

omit [NeZero n] in
theorem isValidCutSet_iff (C : Finset (ZMod n)) : IsValidCutSet C ↔ Even C.card := by rfl

/-- Number of red (`true`) nodes in coloring `c`. -/
def redCount (c : Coloring n) : ℕ :=
  (Finset.univ.filter fun v ↦ c v = true).card

theorem redCount_eq_card (c : Coloring n) :
    redCount c = (Finset.univ.filter fun v ↦ c v = true).card := by rfl

/-- Number of blue (`false`) nodes in coloring `c`. -/
def blueCount (c : Coloring n) : ℕ :=
  (Finset.univ.filter fun v ↦ c v = false).card

theorem blueCount_eq_card (c : Coloring n) :
    blueCount c = (Finset.univ.filter fun v ↦ c v = false).card := by rfl

/-- Number of nodes assigned the less frequent color in `c`. -/
def lessCount (c : Coloring n) : ℕ :=
  min (redCount c) (blueCount c)

theorem lessCount_eq_min (c : Coloring n) :
    lessCount c = min (redCount c) (blueCount c) := by rfl

/-- Recoloring cost (Hamming distance) between colorings `c₁` and `c₂`. -/
def recolorCost (c₁ c₂ : Coloring n) : ℕ :=
  (Finset.univ.filter fun v ↦ c₁ v ≠ c₂ v).card

theorem recolorCost_eq_card (c₁ c₂ : Coloring n) :
    recolorCost c₁ c₂ = (Finset.univ.filter fun v ↦ c₁ v ≠ c₂ v).card := by rfl

/-- Coloring `c` is `α`-balanced if each color is assigned to at most `α * (n / 2)` nodes. -/
def IsBalanced (α : ℝ) (c : Coloring n) : Prop :=
  (redCount c : ℝ) ≤ α * ((n : ℝ) / 2) ∧ (blueCount c : ℝ) ≤ α * ((n : ℝ) / 2)

theorem isBalanced_iff_counts (α : ℝ) (c : Coloring n) :
    IsBalanced α c ↔
      (redCount c : ℝ) ≤ α * ((n : ℝ) / 2) ∧ (blueCount c : ℝ) ≤ α * ((n : ℝ) / 2) := by rfl

@[simp]
theorem flipSet_univ (c : Coloring n) : flipSet c Finset.univ = flipColoring c := by
  funext v
  simp [flipSet, flipColoring]

theorem flipSet_compl (c : Coloring n) (S : Finset (ZMod n)) :
    flipSet c Sᶜ = flipColoring (flipSet c S) := by
  funext v
  by_cases hv : v ∈ S <;> simp [flipSet, flipColoring, hv]

@[simp]
theorem mem_cutEdges_iff (c : Coloring n) (e : ZMod n) :
    e ∈ cutEdges c ↔ c e ≠ c (e + 1) := by
  simp [cutEdges]

@[simp]
theorem cutEdges_flipColoring (c : Coloring n) :
    cutEdges (flipColoring c) = cutEdges c := by
  ext e
  simp [cutEdges, flipColoring]

theorem cutEdges_flipSet_iff (c : Coloring n) (S : Finset (ZMod n)) (e : ZMod n) :
    e ∈ cutEdges (flipSet c S) ↔
      ((e ∈ cutEdges c) ≠ (e ∈ S ↔ e + 1 ∉ S)) := by
  simp only [mem_cutEdges_iff, flipSet_apply, ne_eq]
  by_cases he : e ∈ S <;> by_cases he1 : e + 1 ∈ S <;>
    cases hc1 : c e <;> cases hc2 : c (e + 1) <;> simp [he, he1]

/-- Every coloring induces an even number of cut-edges around the cycle. -/
theorem cutEdges_even (c : Coloring n) : IsValidCutSet (cutEdges c) := by
  rw [IsValidCutSet]
  have hsum : (∑ e : ZMod n, (if c e ≠ c (e + 1) then (1 : ZMod 2) else 0)) = 0 := by
    have hpt : ∀ e : ZMod n,
        (if c e ≠ c (e + 1) then (1 : ZMod 2) else 0) =
          (if c e then (1 : ZMod 2) else 0) + (if c (e + 1) then (1 : ZMod 2) else 0) := by
      intro e
      cases c e <;> cases c (e + 1) <;> decide
    simp_rw [hpt, Finset.sum_add_distrib]
    have hshift :
        (∑ e : ZMod n, if c (e + 1) then (1 : ZMod 2) else 0) =
          ∑ e : ZMod n, if c e then (1 : ZMod 2) else 0 :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ ↦ rfl)
    rw [hshift]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h2 _
  have hcard : ((cutEdges c).card : ZMod 2) = 0 := by
    rw [cutEdges, Finset.card_filter]
    have hcast : ∀ s : Finset (ZMod n),
        ((∑ e ∈ s, if c e ≠ c (e + 1) then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
          ∑ e ∈ s, if c e ≠ c (e + 1) then (1 : ZMod 2) else 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, ih]
        split_ifs <;> simp
    rw [hcast Finset.univ]
    exact hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hcard

/-- Canonical coloring induced by a set `C` of cut-edges starting with `base` at vertex `0`. -/
def coloringOfCutSet (C : Finset (ZMod n)) (base : Bool) : Coloring n :=
  fun v ↦ xor base (decide (Odd (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C).card))

@[simp]
theorem coloringOfCutSet_zero (C : Finset (ZMod n)) (base : Bool) :
    coloringOfCutSet C base 0 = base := by
  have h0 : (0 : ZMod n).val = 0 := ZMod.val_zero
  simp [coloringOfCutSet, h0]

theorem coloringOfCutSet_not (C : Finset (ZMod n)) (base : Bool) :
    coloringOfCutSet C (!base) = flipColoring (coloringOfCutSet C base) := by
  funext v
  cases base <;> simp [coloringOfCutSet, flipColoring]

omit [NeZero n] in
private lemma zmod_val_one_of_two_le (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  have hne1 : n ≠ 1 := by omega
  have hlt : 1 < n := by omega
  simpa [Nat.mod_eq_of_lt hlt] using ZMod.val_one'' hne1

private lemma zmod_val_add_one_of_lt {v : ZMod n} (hv : v.val + 1 < n) :
    (v + 1).val = v.val + 1 := by
  have h1 : (v + 1).val = (v.val + (1 : ZMod n).val) % n := ZMod.val_add v 1
  have h1val : (1 : ZMod n).val = 1 := zmod_val_one_of_two_le (by omega)
  rw [h1, h1val, Nat.mod_eq_of_lt hv]

private lemma zmod_add_one_eq_zero_of_eq {v : ZMod n} (hv : v.val + 1 = n) :
    v + 1 = 0 := by
  have hcast : ((v.val + 1 : ℕ) : ZMod n) = 0 := by
    rw [hv, ZMod.natCast_self]
  simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast

private lemma filter_lt_succ_card (C : Finset (ZMod n)) {v : ZMod n} (hv : v.val + 1 < n) :
    (Finset.univ.filter fun e : ZMod n ↦ e.val < (v + 1).val ∧ e ∈ C).card =
      (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C).card +
        if v ∈ C then 1 else 0 := by
  rw [zmod_val_add_one_of_lt hv]
  by_cases hvC : v ∈ C
  · simp only [hvC, ↓reduceIte]
    have hinsert :
        (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val + 1 ∧ e ∈ C) =
          insert v (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, heC⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, heC⟩
        · exact Or.inl (ZMod.val_injective n h)
      · rintro (rfl | ⟨hlt, heC⟩)
        · exact ⟨Nat.lt_succ_self _, hvC⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, heC⟩
    rw [hinsert, Finset.card_insert_of_notMem]
    simp
  · simp only [hvC, ↓reduceIte, add_zero]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, heC⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact ⟨h, heC⟩
      · exfalso
        exact hvC (ZMod.val_injective n h ▸ heC)
    · rintro ⟨hlt, heC⟩
      exact ⟨Nat.lt_succ_of_lt hlt, heC⟩

private lemma filter_lt_last_card (C : Finset (ZMod n)) {v : ZMod n} (hv : v.val + 1 = n) :
    (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C).card +
        (if v ∈ C then 1 else 0) = C.card := by
  by_cases hvC : v ∈ C
  · simp only [hvC, ↓reduceIte]
    have hinsert :
        insert v (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C) = C := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, heC⟩)
        · exact hvC
        · exact heC
      · intro heC
        have hlt : e.val < n := ZMod.val_lt e
        have hle : e.val ≤ v.val := by omega
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact Or.inr ⟨h, heC⟩
        · exact Or.inl (ZMod.val_injective n h)
    have hcard := congrArg Finset.card hinsert
    rw [Finset.card_insert_of_notMem (by simp)] at hcard
    omega
  · simp only [hvC, ↓reduceIte, add_zero]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro heC
      have hlt : e.val < n := ZMod.val_lt e
      have hne : e.val ≠ v.val := fun h ↦ hvC (ZMod.val_injective n h ▸ heC)
      exact ⟨by omega, heC⟩

/-- Every valid (even-cardinality) set of cut-edges is the cut-edge set of its induced coloring. -/
theorem cutEdges_coloringOfCutSet {C : Finset (ZMod n)} (hC : IsValidCutSet C) (base : Bool) :
    cutEdges (coloringOfCutSet C base) = C := by
  ext v
  rw [mem_cutEdges_iff]
  have hlt : v.val < n := ZMod.val_lt v
  by_cases hlast : v.val + 1 < n
  · simp only [coloringOfCutSet]
    rw [filter_lt_succ_card C hlast]
    set k := (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C).card
    by_cases hvC : v ∈ C
    · simp only [hvC, ↓reduceIte, iff_true]
      have hpar : decide (Odd (k + 1)) = !decide (Odd k) := by
        by_cases hk : Odd k
        · simp [hk, Nat.not_odd_iff_even.mpr (hk.add_one)]
        · have hev : Even k := Nat.not_odd_iff_even.mp hk
          simp [hk, hev.add_one]
      rw [hpar]
      cases base <;> cases decide (Odd k) <;> decide
    · simp [hvC]
  · have heq : v.val + 1 = n := by omega
    rw [zmod_add_one_eq_zero_of_eq heq, coloringOfCutSet_zero]
    simp only [coloringOfCutSet]
    have hsum := filter_lt_last_card C heq
    set k := (Finset.univ.filter fun e : ZMod n ↦ e.val < v.val ∧ e ∈ C).card
    by_cases hvC : v ∈ C
    · simp only [hvC, ↓reduceIte] at hsum ⊢
      have hk_odd : Odd k := by
        rcases hC with ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        omega
      simp only [hk_odd, decide_true, iff_true]
      cases base <;> decide
    · simp only [hvC, ↓reduceIte, add_zero] at hsum ⊢
      have hk_not_odd : ¬Odd k := Nat.not_odd_iff_even.mpr (hsum ▸ hC)
      simp [hk_not_odd]

/-- Every coloring equals the canonical coloring reconstructed from its cut-edges and `c 0`. -/
theorem eq_coloringOfCutSet (c : Coloring n) :
    c = coloringOfCutSet (cutEdges c) (c 0) := by
  funext v
  suffices h : ∀ k < n, c (k : ZMod n) = coloringOfCutSet (cutEdges c) (c 0) (k : ZMod n) by
    simpa [ZMod.natCast_zmod_val] using h v.val (ZMod.val_lt v)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hprev := ih hk'
    have hcut := cutEdges_coloringOfCutSet (cutEdges_even c) (c 0)
    have hmem : ((k : ZMod n) ∈ cutEdges (coloringOfCutSet (cutEdges c) (c 0))) ↔
        ((k : ZMod n) ∈ cutEdges c) := by rw [hcut]
    rw [mem_cutEdges_iff, mem_cutEdges_iff] at hmem
    have hcast : ((k + 1 : ℕ) : ZMod n) = (k : ZMod n) + 1 := Nat.cast_succ k
    rw [hcast]
    rw [← hprev] at hmem
    cases hc : c (k : ZMod n) <;>
      cases h1 : c ((k : ZMod n) + 1) <;>
      cases h2 : coloringOfCutSet (cutEdges c) (c 0) ((k : ZMod n) + 1) <;>
      simp_all

/-- Two colorings induce the same cut-edge set iff they are identical or complementary. -/
theorem cutEdges_eq_iff (c₁ c₂ : Coloring n) :
    cutEdges c₁ = cutEdges c₂ ↔ c₁ = c₂ ∨ c₁ = flipColoring c₂ := by
  constructor
  · intro h
    by_cases h0 : c₁ 0 = c₂ 0
    · left
      rw [eq_coloringOfCutSet c₁, eq_coloringOfCutSet c₂, h, h0]
    · right
      have h0' : c₁ 0 = !(c₂ 0) := by
        cases h1 : c₁ 0 <;> cases h2 : c₂ 0 <;> simp_all
      rw [eq_coloringOfCutSet c₁, eq_coloringOfCutSet c₂, h, h0', coloringOfCutSet_not]
  · rintro (rfl | rfl)
    · rfl
    · exact cutEdges_flipColoring c₂

/-! ### Clockwise and shorter arcs -/

/-- Clockwise arc $A^\circ(e_1, e_2)$: all vertices strictly after edge `e₁` up to and including
edge `e₂` in clockwise order. Empty when `e₁ = e₂`. -/
def cwArc (e₁ e₂ : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun v ↦ 0 < (v - e₁).val ∧ (v - e₁).val ≤ (e₂ - e₁).val

/-- Shorter arc $A(e_1, e_2)$ between edges `e₁` and `e₂` along the cycle. -/
def shortArc (e₁ e₂ : ZMod n) : Finset (ZMod n) :=
  if (cwArc e₁ e₂).card ≤ (cwArc e₂ e₁).card then cwArc e₁ e₂ else cwArc e₂ e₁

/-- Arc distance $d(e_1, e_2) = |A(e_1, e_2)|$ between edges `e₁` and `e₂`. -/
def arcDist (e₁ e₂ : ZMod n) : ℕ :=
  (shortArc e₁ e₂).card

theorem mem_cwArc_iff (e₁ e₂ v : ZMod n) :
    v ∈ cwArc e₁ e₂ ↔ 0 < (v - e₁).val ∧ (v - e₁).val ≤ (e₂ - e₁).val := by
  simp [cwArc]

@[simp]
theorem cwArc_self (e : ZMod n) : cwArc e e = ∅ := by
  ext v
  simp [cwArc]

theorem card_cwArc (e₁ e₂ : ZMod n) : (cwArc e₁ e₂).card = (e₂ - e₁).val := by
  have hbij : (cwArc e₁ e₂).card =
      ((Finset.univ : Finset (ZMod n)).filter fun x ↦ 0 < x.val ∧ x.val ≤ (e₂ - e₁).val).card := by
    refine Finset.card_bij (fun v _ ↦ v - e₁) ?_ ?_ ?_
    · intro v hv
      simp only [cwArc, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ h
      exact sub_left_inj.mp h
    · intro x hx
      refine ⟨x + e₁, ?_, by ring⟩
      simp only [cwArc, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right] at hx ⊢
      exact hx
  rw [hbij]
  have hbij2 :
      ((Finset.univ : Finset (ZMod n)).filter fun x ↦ 0 < x.val ∧ x.val ≤ (e₂ - e₁).val).card =
        (Finset.Ioc 0 (e₂ - e₁).val).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ioc.mpr hx
    · intro x₁ _ x₂ _ h
      exact ZMod.val_injective n h
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hkn : k < n := lt_of_le_of_lt hk.2 (ZMod.val_lt _)
      refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hkn⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hkn]
      exact hk
  rw [hbij2, Nat.card_Ioc, Nat.sub_zero]

private lemma val_sub_swap {x y : ZMod n} (hxy : x ≠ y) :
    (x - y).val + (y - x).val = n := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hneg : y - x = -(x - y) := by ring
  rw [hneg, ZMod.neg_val]
  simp only [hne, ↓reduceIte]
  have hlt := ZMod.val_lt (x - y)
  omega

theorem cwArc_compl {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    (cwArc e₁ e₂)ᶜ = cwArc e₂ e₁ := by
  ext v
  simp only [Finset.mem_compl, mem_cwArc_iff]
  have hm_pos : 0 < (e₂ - e₁).val :=
    Nat.pos_of_ne_zero fun h0 ↦ h (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
  have hm_lt : (e₂ - e₁).val < n := ZMod.val_lt _
  have hswap := val_sub_swap h
  have hv_lt : (v - e₁).val < n := ZMod.val_lt _
  have hrel : (v - e₂).val =
      if (e₂ - e₁).val ≤ (v - e₁).val then (v - e₁).val - (e₂ - e₁).val
      else (v - e₁).val + (e₁ - e₂).val := by
    have hsum : v - e₂ = (v - e₁) + (e₁ - e₂) := by ring
    rw [hsum, ZMod.val_add]
    split_ifs with hle
    · have heq : (v - e₁).val + (e₁ - e₂).val = ((v - e₁).val - (e₂ - e₁).val) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hrel]
  split_ifs with hle <;> omega

theorem cwArc_disjoint {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    Disjoint (cwArc e₁ e₂) (cwArc e₂ e₁) := by
  rw [← cwArc_compl h]
  exact disjoint_compl_right

theorem cwArc_union_swap {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    cwArc e₁ e₂ ∪ cwArc e₂ e₁ = Finset.univ := by
  rw [← cwArc_compl h, Finset.union_compl]

theorem card_cwArc_add_swap {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    (cwArc e₁ e₂).card + (cwArc e₂ e₁).card = n := by
  rw [card_cwArc, card_cwArc, add_comm]
  exact val_sub_swap h

/-- Clockwise arc around a single node `w` between its two incident edges `w - 1` and `w`. -/
theorem cwArc_sub_one_self (hn : 2 ≤ n) (w : ZMod n) :
    cwArc (w - 1) w = {w} := by
  have h1val : (1 : ZMod n).val = 1 := zmod_val_one_of_two_le hn
  ext v
  simp only [mem_cwArc_iff, Finset.mem_singleton]
  have hdiff : w - (w - 1) = (1 : ZMod n) := by ring
  rw [hdiff, h1val]
  constructor
  · rintro ⟨hpos, hle⟩
    have hv1 : (v - (w - 1)).val = 1 := by omega
    have hveq : v - (w - 1) = (1 : ZMod n) := ZMod.val_injective n (by rw [hv1, h1val])
    calc v = (v - (w - 1)) + (w - 1) := by ring
      _ = 1 + (w - 1) := by rw [hveq]
      _ = w := by ring
  · rintro rfl
    rw [hdiff, h1val]
    exact ⟨Nat.zero_lt_one, le_rfl⟩

/-- Clockwise arcs concatenate cleanly for triples in clockwise order. -/
theorem cwArc_union_of_le {e₁ e₂ e₃ : ZMod n}
    (h12 : (e₂ - e₁).val ≤ (e₃ - e₁).val) :
    cwArc e₁ e₃ = cwArc e₁ e₂ ∪ cwArc e₂ e₃ := by
  ext v
  simp only [Finset.mem_union, mem_cwArc_iff]
  have hlt1 : (e₂ - e₁).val < n := ZMod.val_lt _
  have hlt2 : (e₃ - e₁).val < n := ZMod.val_lt _
  have hv_lt : (v - e₁).val < n := ZMod.val_lt _
  have h32 : (e₃ - e₂).val = (e₃ - e₁).val - (e₂ - e₁).val := by
    have hsum : (e₃ - e₂) + (e₂ - e₁) = e₃ - e₁ := by ring
    have hval := ZMod.val_add (e₃ - e₂) (e₂ - e₁)
    rw [hsum] at hval
    have hlt32 : (e₃ - e₂).val < n := ZMod.val_lt _
    by_cases hlt_sum : (e₃ - e₂).val + (e₂ - e₁).val < n
    · rw [Nat.mod_eq_of_lt hlt_sum] at hval; omega
    · have hmod : ((e₃ - e₂).val + (e₂ - e₁).val) % n =
          (e₃ - e₂).val + (e₂ - e₁).val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega
  have hv2 : (v - e₂).val =
      if (e₂ - e₁).val ≤ (v - e₁).val then (v - e₁).val - (e₂ - e₁).val
      else (v - e₁).val + n - (e₂ - e₁).val := by
    have hsum : (v - e₂) + (e₂ - e₁) = v - e₁ := by ring
    have hval := ZMod.val_add (v - e₂) (e₂ - e₁)
    rw [hsum] at hval
    have hltv2 : (v - e₂).val < n := ZMod.val_lt _
    by_cases hlt_sum : (v - e₂).val + (e₂ - e₁).val < n
    · rw [Nat.mod_eq_of_lt hlt_sum] at hval
      split_ifs <;> omega
    · have hmod : ((v - e₂).val + (e₂ - e₁).val) % n =
          (v - e₂).val + (e₂ - e₁).val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      split_ifs <;> omega
  rw [h32, hv2]
  split_ifs with hle <;> omega

/-- Clockwise arcs in clockwise order are disjoint. -/
theorem cwArc_disjoint_of_le {e₁ e₂ e₃ : ZMod n}
    (h12 : (e₂ - e₁).val ≤ (e₃ - e₁).val) :
    Disjoint (cwArc e₁ e₂) (cwArc e₂ e₃) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_cwArc_iff] at hv1 hv2
  have hlt1 : (e₂ - e₁).val < n := ZMod.val_lt _
  have hlt2 : (e₃ - e₁).val < n := ZMod.val_lt _
  have hlt32 : (e₃ - e₂).val < n := ZMod.val_lt _
  have hltv2 : (v - e₂).val < n := ZMod.val_lt _
  have h32 : (e₃ - e₂).val = (e₃ - e₁).val - (e₂ - e₁).val := by
    have hsum : (e₃ - e₂) + (e₂ - e₁) = e₃ - e₁ := by ring
    have hval := ZMod.val_add (e₃ - e₂) (e₂ - e₁)
    rw [hsum] at hval
    by_cases hlt_sum : (e₃ - e₂).val + (e₂ - e₁).val < n
    · rw [Nat.mod_eq_of_lt hlt_sum] at hval; omega
    · have hmod : ((e₃ - e₂).val + (e₂ - e₁).val) % n =
          (e₃ - e₂).val + (e₂ - e₁).val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega
  have hsumv : (v - e₂) + (e₂ - e₁) = v - e₁ := by ring
  have hvalv := ZMod.val_add (v - e₂) (e₂ - e₁)
  rw [hsumv] at hvalv
  by_cases hlt_sum : (v - e₂).val + (e₂ - e₁).val < n
  · rw [Nat.mod_eq_of_lt hlt_sum] at hvalv; omega
  · have hmod : ((v - e₂).val + (e₂ - e₁).val) % n =
        (v - e₂).val + (e₂ - e₁).val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hvalv; omega

/-- An edge `e` crosses the boundary of `cwArc e₁ e₂` (with `e₁ ≠ e₂`) iff `e = e₁` or `e = e₂`. -/
theorem cwArc_boundary_iff {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) (e : ZMod n) :
    (e ∈ cwArc e₁ e₂ ↔ e + 1 ∉ cwArc e₁ e₂) ↔ e = e₁ ∨ e = e₂ := by
  simp only [mem_cwArc_iff]
  have hm_pos : 0 < (e₂ - e₁).val :=
    Nat.pos_of_ne_zero fun h0 ↦ h (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
  have hm_lt : (e₂ - e₁).val < n := ZMod.val_lt _
  have he_lt : (e - e₁).val < n := ZMod.val_lt _
  have hstep : (e + 1 - e₁).val = if (e - e₁).val + 1 < n then (e - e₁).val + 1 else 0 := by
    have hre : e + 1 - e₁ = (e - e₁) + 1 := by ring
    rw [hre]
    split_ifs with hlt
    · exact zmod_val_add_one_of_lt hlt
    · have heq : (e - e₁).val + 1 = n := by omega
      rw [zmod_add_one_eq_zero_of_eq heq, ZMod.val_zero]
  have he1_iff : e = e₁ ↔ (e - e₁).val = 0 := by
    rw [← sub_eq_zero, ZMod.val_eq_zero]
  have he2_iff : e = e₂ ↔ (e - e₁).val = (e₂ - e₁).val := by
    constructor
    · rintro rfl; rfl
    · intro hv
      have := ZMod.val_injective n hv
      exact sub_left_inj.mp this
  rw [hstep, he1_iff, he2_iff]
  split_ifs with hlt <;> omega

/-- Recoloring the clockwise arc `cwArc e₁ e₂` flips precisely the cut-edge statuses of `e₁` and
`e₂`. -/
theorem cutEdges_flipSet_cwArc (c : Coloring n) {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    cutEdges (flipSet c (cwArc e₁ e₂)) = symmDiff (cutEdges c) {e₁, e₂} := by
  ext e
  rw [cutEdges_flipSet_iff, cwArc_boundary_iff h, Finset.mem_symmDiff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Recoloring a single node `w` (for `n ≥ 2`) flips precisely its two incident edges `w - 1` and
`w`. -/
theorem cutEdges_flipNode (hn : 2 ≤ n) (c : Coloring n) (w : ZMod n) :
    cutEdges (flipNode c w) = symmDiff (cutEdges c) {w - 1, w} := by
  have hne : w - 1 ≠ w := by
    intro heq
    have h1 : (1 : ZMod n) = 0 := by
      have : w - (w - 1) = w - w := congrArg (w - ·) heq
      simpa using this
    have h1val : (1 : ZMod n).val = 1 := zmod_val_one_of_two_le hn
    rw [h1, ZMod.val_zero] at h1val
    omega
  rw [flipNode_eq_flipSet]
  conv_lhs => rw [← cwArc_sub_one_self hn w]
  exact cutEdges_flipSet_cwArc c hne

/-- **Observation `obs:arc_coloring`** (`main.tex:444-447`): for any two distinct ring edges
`e₁ ≠ e₂`, flipping their cut-edge states is equivalent (up to global color swap) to recoloring
all nodes on the shorter arc `shortArc e₁ e₂` (and only them). -/
theorem obs_arc_coloring (c : Coloring n) {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    cutEdges (flipSet c (shortArc e₁ e₂)) = symmDiff (cutEdges c) {e₁, e₂} ∧
      ∀ c' : Coloring n, cutEdges c' = symmDiff (cutEdges c) {e₁, e₂} ↔
        c' = flipSet c (shortArc e₁ e₂) ∨
          c' = flipColoring (flipSet c (shortArc e₁ e₂)) := by
  have hcut : cutEdges (flipSet c (shortArc e₁ e₂)) = symmDiff (cutEdges c) {e₁, e₂} := by
    unfold shortArc
    split_ifs
    · exact cutEdges_flipSet_cwArc c h
    · rw [cutEdges_flipSet_cwArc c h.symm, Finset.pair_comm]
  refine ⟨hcut, fun c' ↦ ?_⟩
  rw [← hcut, cutEdges_eq_iff]

theorem arcDist_le_half {e₁ e₂ : ZMod n} (h : e₁ ≠ e₂) :
    2 * arcDist e₁ e₂ ≤ n := by
  have hsum := card_cwArc_add_swap h
  unfold arcDist shortArc
  split_ifs with hle <;> omega

theorem arcDist_comm (e₁ e₂ : ZMod n) : arcDist e₁ e₂ = arcDist e₂ e₁ := by
  unfold arcDist shortArc
  split_ifs with h1 h2 <;> omega

/-! ### Color counts, balance, and costs -/

theorem redCount_add_blueCount (c : Coloring n) : redCount c + blueCount c = n := by
  unfold redCount blueCount
  have hcompl : (Finset.univ.filter fun v : ZMod n ↦ c v = false) =
      (Finset.univ.filter fun v : ZMod n ↦ c v = true)ᶜ := by
    ext v; cases c v <;> simp
  rw [hcompl, Finset.card_add_card_compl, ZMod.card]

theorem redCount_flipColoring (c : Coloring n) :
    redCount (flipColoring c) = blueCount c := by
  unfold redCount blueCount flipColoring
  apply congrArg Finset.card
  ext v; cases c v <;> simp

theorem blueCount_flipColoring (c : Coloring n) :
    blueCount (flipColoring c) = redCount c := by
  unfold redCount blueCount flipColoring
  apply congrArg Finset.card
  ext v; cases c v <;> simp

@[simp]
theorem lessCount_flipColoring (c : Coloring n) :
    lessCount (flipColoring c) = lessCount c := by
  unfold lessCount
  rw [redCount_flipColoring, blueCount_flipColoring, min_comm]

theorem two_mul_lessCount_le (c : Coloring n) : 2 * lessCount c ≤ n := by
  have hsum := redCount_add_blueCount c
  unfold lessCount
  omega

/-- Less-frequent color count of a valid cut-edge set `C`, denoted $\mathrm{less}(\mathcal{C})$. -/
def lessCut (C : Finset (ZMod n)) : ℕ :=
  lessCount (coloringOfCutSet C false)

theorem lessCut_eq_lessCount (C : Finset (ZMod n)) :
    lessCut C = lessCount (coloringOfCutSet C false) := by rfl

theorem lessCount_eq_lessCut (c : Coloring n) :
    lessCount c = lessCut (cutEdges c) := by
  have h := (cutEdges_eq_iff c (coloringOfCutSet (cutEdges c) false)).mp
    (cutEdges_coloringOfCutSet (cutEdges_even c) false).symm
  rcases h with h1 | h2
  · exact congrArg lessCount h1
  · calc lessCount c = lessCount (flipColoring (coloringOfCutSet (cutEdges c) false)) :=
          congrArg lessCount h2
      _ = lessCount (coloringOfCutSet (cutEdges c) false) := lessCount_flipColoring _
      _ = lessCut (cutEdges c) := rfl

/-- A cut-edge set `C` is `α`-balanced iff its induced coloring is `α`-balanced. -/
def IsBalancedCut (α : ℝ) (C : Finset (ZMod n)) : Prop :=
  IsBalanced α (coloringOfCutSet C false)

theorem isBalancedCut_iff_isBalanced (α : ℝ) (C : Finset (ZMod n)) :
    IsBalancedCut α C ↔ IsBalanced α (coloringOfCutSet C false) := by rfl

theorem isBalanced_flipColoring_iff (α : ℝ) (c : Coloring n) :
    IsBalanced α (flipColoring c) ↔ IsBalanced α c := by
  unfold IsBalanced
  rw [redCount_flipColoring, blueCount_flipColoring, and_comm]

theorem isBalanced_iff_isBalancedCut (α : ℝ) (c : Coloring n) :
    IsBalanced α c ↔ IsBalancedCut α (cutEdges c) := by
  have h := (cutEdges_eq_iff c (coloringOfCutSet (cutEdges c) false)).mp
    (cutEdges_coloringOfCutSet (cutEdges_even c) false).symm
  rcases h with h1 | h2
  · rw [IsBalancedCut, ← h1]
  · rw [IsBalancedCut]
    conv_lhs => rw [h2]
    exact isBalanced_flipColoring_iff α _

theorem isBalanced_iff_lessCount (α : ℝ) (c : Coloring n) :
    IsBalanced α c ↔ (n : ℝ) - α * ((n : ℝ) / 2) ≤ (lessCount c : ℝ) := by
  have hsum : (redCount c : ℝ) + (blueCount c : ℝ) = (n : ℝ) := by
    exact_mod_cast redCount_add_blueCount c
  unfold IsBalanced lessCount
  push_cast
  constructor
  · rintro ⟨hr, hb⟩
    exact le_min (by linarith) (by linarith)
  · intro h
    have h1 : (n : ℝ) - α * ((n : ℝ) / 2) ≤ (redCount c : ℝ) := le_trans h (min_le_left _ _)
    have h2 : (n : ℝ) - α * ((n : ℝ) / 2) ≤ (blueCount c : ℝ) := le_trans h (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

theorem isBalancedCut_iff_lessCut (α : ℝ) (C : Finset (ZMod n)) :
    IsBalancedCut α C ↔ (n : ℝ) - α * ((n : ℝ) / 2) ≤ (lessCut C : ℝ) :=
  isBalanced_iff_lessCount α (coloringOfCutSet C false)

theorem isBalanced_mono {α β : ℝ} (hαβ : α ≤ β) {c : Coloring n} (hc : IsBalanced α c) :
    IsBalanced β c := by
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  exact ⟨hc.1.trans (mul_le_mul_of_nonneg_right hαβ hn),
    hc.2.trans (mul_le_mul_of_nonneg_right hαβ hn)⟩

theorem isBalanced_one_iff (hn : Even n) (c : Coloring n) :
    IsBalanced 1 c ↔ redCount c = n / 2 ∧ blueCount c = n / 2 := by
  rcases hn with ⟨m, rfl⟩
  have hsum := redCount_add_blueCount c
  have h2 : (m + m) / 2 = m := by omega
  unfold IsBalanced
  rw [h2, one_mul]
  have hcast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hcast]
  constructor
  · rintro ⟨hr, hb⟩
    have hr' : redCount c ≤ m := by exact_mod_cast hr
    have hb' : blueCount c ≤ m := by exact_mod_cast hb
    omega
  · rintro ⟨hr, hb⟩
    exact ⟨by exact_mod_cast hr.le, by exact_mod_cast hb.le⟩

theorem lessCount_of_isBalanced_one (hn : Even n) {c : Coloring n} (hc : IsBalanced 1 c) :
    lessCount c = n / 2 := by
  obtain ⟨hr, hb⟩ := (isBalanced_one_iff hn c).mp hc
  simp [lessCount, hr, hb]

theorem hitCost_eq_one_iff (c : Coloring n) (e : ZMod n) :
    hitCost c e = 1 ↔ e ∈ cutEdges c := by
  simp [hitCost, cutEdges]

theorem hitCost_le_of_cutEdges_subset {c₁ c₂ : Coloring n}
    (h : cutEdges c₁ ⊆ cutEdges c₂) (e : ZMod n) :
    hitCost c₁ e ≤ hitCost c₂ e := by
  unfold hitCost
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have hmem : e ∈ cutEdges c₁ := (mem_cutEdges_iff c₁ e).mpr h1
    exact h2 ((mem_cutEdges_iff c₂ e).mp (h hmem))
  · exact Nat.zero_le _
  · exact le_rfl

@[simp]
theorem recolorCost_self (c : Coloring n) : recolorCost c c = 0 := by
  simp [recolorCost]

theorem recolorCost_comm (c₁ c₂ : Coloring n) : recolorCost c₁ c₂ = recolorCost c₂ c₁ := by
  unfold recolorCost
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm

theorem recolorCost_eq_zero_iff (c₁ c₂ : Coloring n) : recolorCost c₁ c₂ = 0 ↔ c₁ = c₂ := by
  simp [recolorCost, Finset.filter_eq_empty_iff, funext_iff]

theorem recolorCost_le_n (c₁ c₂ : Coloring n) : recolorCost c₁ c₂ ≤ n := by
  calc recolorCost c₁ c₂
      ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, ZMod.card]

theorem recolorCost_flipSet (c : Coloring n) (S : Finset (ZMod n)) :
    recolorCost c (flipSet c S) = S.card := by
  unfold recolorCost flipSet
  congr 1
  ext v
  by_cases hv : v ∈ S <;> cases c v <;> simp [hv]

theorem recolorCost_flipNode (c : Coloring n) (w : ZMod n) :
    recolorCost c (flipNode c w) = 1 := by
  rw [flipNode_eq_flipSet, recolorCost_flipSet, Finset.card_singleton]

theorem recolorCost_triangle (c₁ c₂ c₃ : Coloring n) :
    recolorCost c₁ c₃ ≤ recolorCost c₁ c₂ + recolorCost c₂ c₃ := by
  unfold recolorCost
  calc (Finset.univ.filter fun v ↦ c₁ v ≠ c₃ v).card
      ≤ ((Finset.univ.filter fun v ↦ c₁ v ≠ c₂ v) ∪
          (Finset.univ.filter fun v ↦ c₂ v ≠ c₃ v)).card := by
        refine Finset.card_le_card fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        by_contra! h
        exact hv (h.1.trans h.2)
    _ ≤ _ := Finset.card_union_le _ _

/-- Hit cost is 1-Lipschitz with respect to recoloring (Hamming) distance. -/
theorem hitCost_le_add_recolorCost (c₁ c₂ : Coloring n) (e : ZMod n) :
    hitCost c₁ e ≤ hitCost c₂ e + recolorCost c₁ c₂ := by
  unfold hitCost
  split_ifs with h1 h2
  · omega
  · push Not at h2
    have hne : c₁ e ≠ c₂ e ∨ c₁ (e + 1) ≠ c₂ (e + 1) := by
      by_contra! h
      exact h1 (h.1.trans (h2.trans h.2.symm))
    have hpos : 1 ≤ recolorCost c₁ c₂ := by
      rcases hne with he | he1
      · exact Finset.card_pos.mpr ⟨e, by simp [he]⟩
      · exact Finset.card_pos.mpr ⟨e + 1, by simp [he1]⟩
    omega
  · omega
  · omega

/-- Single-step color count change is bounded by the recoloring cost. -/
theorem redCount_sub_le_recolorCost (c₁ c₂ : Coloring n) :
    redCount c₁ ≤ redCount c₂ + recolorCost c₁ c₂ := by
  unfold redCount recolorCost
  calc (Finset.univ.filter fun v ↦ c₁ v = true).card
      ≤ ((Finset.univ.filter fun v ↦ c₂ v = true) ∪
          (Finset.univ.filter fun v ↦ c₁ v ≠ c₂ v)).card := by
        refine Finset.card_le_card fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        by_cases h2 : c₂ v = true
        · exact Or.inl h2
        · exact Or.inr (fun heq ↦ h2 (heq ▸ hv))
    _ ≤ _ := Finset.card_union_le _ _

theorem blueCount_sub_le_recolorCost (c₁ c₂ : Coloring n) :
    blueCount c₁ ≤ blueCount c₂ + recolorCost c₁ c₂ := by
  rw [← redCount_flipColoring, ← redCount_flipColoring]
  have hrc : recolorCost (flipColoring c₁) (flipColoring c₂) = recolorCost c₁ c₂ := by
    unfold recolorCost flipColoring
    congr 1; ext v; cases c₁ v <;> cases c₂ v <;> simp
  rw [← hrc]
  exact redCount_sub_le_recolorCost (flipColoring c₁) (flipColoring c₂)

/-! ### Online bisection problem and schedule decomposition -/

end BasicColoring

/-- The `α`-augmented online bisection problem with ring demands on `n` nodes, packaged as a
`Cslib.DataStructure.Online.Problem`. -/
@[expose]
def onlineBisectionProblem (n : ℕ) [NeZero n] (α : ℝ) : Problem where
  State := Coloring n
  Req := ZMod n
  ValidInit c := IsBalanced 1 c
  ValidStep _ _ c' := IsBalanced α c'
  stepCost c e c' := hitCost c e + recolorCost c c'

section ScheduleDecomposition

variable {n : ℕ} [NeZero n]

/-- Total hit cost of a schedule `states` serving requests `reqs` starting from `c₀`. -/
def scheduleHitCost (c₀ : Coloring n) : List (ZMod n) → List (Coloring n) → ℕ
  | [], [] => 0
  | r :: rs, c' :: cs => hitCost c₀ r + scheduleHitCost c' rs cs
  | _, _ => 0

omit [NeZero n] in
@[simp]
theorem scheduleHitCost_nil (c₀ : Coloring n) : scheduleHitCost c₀ [] [] = 0 := by rfl

omit [NeZero n] in
@[simp]
theorem scheduleHitCost_cons (c₀ c' : Coloring n) (r : ZMod n)
    (rs : List (ZMod n)) (cs : List (Coloring n)) :
    scheduleHitCost c₀ (r :: rs) (c' :: cs) = hitCost c₀ r + scheduleHitCost c' rs cs := by rfl

/-- Total recoloring cost of a schedule `states` serving requests `reqs` starting from `c₀`. -/
def scheduleRecolorCost (c₀ : Coloring n) : List (ZMod n) → List (Coloring n) → ℕ
  | [], [] => 0
  | _ :: rs, c' :: cs => recolorCost c₀ c' + scheduleRecolorCost c' rs cs
  | _, _ => 0

@[simp]
theorem scheduleRecolorCost_nil (c₀ : Coloring n) : scheduleRecolorCost c₀ [] [] = 0 := by rfl

@[simp]
theorem scheduleRecolorCost_cons (c₀ c' : Coloring n) (r : ZMod n)
    (rs : List (ZMod n)) (cs : List (Coloring n)) :
    scheduleRecolorCost c₀ (r :: rs) (c' :: cs) =
      recolorCost c₀ c' + scheduleRecolorCost c' rs cs := by rfl

theorem scheduleCost_eq_hit_add_recolor (α : ℝ) (c₀ : Coloring n)
    (reqs : List (ZMod n)) (states : List (Coloring n)) :
    (onlineBisectionProblem n α).scheduleCost c₀ reqs states =
      scheduleHitCost c₀ reqs states + scheduleRecolorCost c₀ reqs states := by
  induction reqs generalizing c₀ states with
  | nil => cases states <;> rfl
  | cons r rs ih =>
    cases states with
    | nil => rfl
    | cons c' cs =>
      change (hitCost c₀ r + recolorCost c₀ c') +
          (onlineBisectionProblem n α).scheduleCost c' rs cs =
        (hitCost c₀ r + scheduleHitCost c' rs cs) +
          (recolorCost c₀ c' + scheduleRecolorCost c' rs cs)
      rw [ih c' cs]
      omega

/-- A coloring belongs to the restricted state space $\mathcal{S}(n, k, \alpha)$ if it is
`α`-balanced and has at most `2 * k` cut-edges. -/
def InRestrictedSpace (k : ℕ) (α : ℝ) (c : Coloring n) : Prop :=
  IsBalanced α c ∧ (cutEdges c).card ≤ 2 * k

theorem inRestrictedSpace_iff (k : ℕ) (α : ℝ) (c : Coloring n) :
    InRestrictedSpace k α c ↔ IsBalanced α c ∧ (cutEdges c).card ≤ 2 * k := by rfl

/-- Total cost of an offline schedule in class $\mathcal{A}^k_\alpha$ that begins by moving from
`c₀` to the globally rebalanced coloring `cInit` and then traverses `states` inside
`InRestrictedSpace k α`. -/
def classScheduleCost (c₀ cInit : Coloring n)
    (reqs : List (ZMod n)) (states : List (Coloring n)) : ℕ :=
  recolorCost c₀ cInit + scheduleHitCost cInit reqs states + scheduleRecolorCost cInit reqs states

theorem classScheduleCost_eq (c₀ cInit : Coloring n)
    (reqs : List (ZMod n)) (states : List (Coloring n)) :
    classScheduleCost c₀ cInit reqs states =
      recolorCost c₀ cInit + scheduleHitCost cInit reqs states +
        scheduleRecolorCost cInit reqs states := by rfl

/-- Validity predicate for an offline schedule in $\mathcal{A}^k_\alpha$ (given initial
rebalanced state `cInit`). -/
def IsValidClassSchedule (k : ℕ) (α : ℝ) (cInit : Coloring n)
    (reqs : List (ZMod n)) (states : List (Coloring n)) : Prop :=
  InRestrictedSpace k α cInit ∧
    states.length = reqs.length ∧
    ∀ c ∈ states, InRestrictedSpace k α c

theorem isValidClassSchedule_iff (k : ℕ) (α : ℝ) (cInit : Coloring n)
    (reqs : List (ZMod n)) (states : List (Coloring n)) :
    IsValidClassSchedule k α cInit reqs states ↔
      InRestrictedSpace k α cInit ∧
        states.length = reqs.length ∧
        ∀ c ∈ states, InRestrictedSpace k α c := by rfl

end ScheduleDecomposition

end Papers.arxiv_2602_10337

end
