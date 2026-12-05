module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Papers.arxiv_2606_08581.MomentOfInertia
public import Papers.arxiv_2606_08581.Process

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Level-Set Geometry and Cut Moments of Inertia

Formalizes the one-dimensional cyclic arc geometry of level sets and cut-coordinate moments of
inertia for the pile process on `SimpleGraph.cycleGraph n` (Sections 2 and 3 of *The Pile Process
on a Cycle*):

* `openFwdArc` and `closedFwdArc`: open and closed forward cyclic arcs on `Fin n`, with
  disjointness, four-way cycle partition, cardinality, and edge-adjacency properties.
* `IsValidPileState`: reachable cycle configurations (`totalParticles η = n` satisfying the
  two-vertex separation property whenever `1 < min (η x) (η y)`), preserved under initial pile
  creation (`isValidPileState_initialPile`) and every legal pile transition
  (`isValidPileState_step`, Lemma `\label{sec:geometry}`).
* `cutCoord` and `cor_diameter`: linear cut coordinate `(v - h₀).val` relative to a reference
  vertex `h₀` and the level-set diameter bound `diam(L_H) < 2 n / H` for `H ≥ 2`
  (Corollary `\label{cor:diameter}`).
* `levelMultisetAt`, `levelMomentInertia`, `holeMultisetAt`, `holeMomentInertia`: well-defined
  cycle moments of inertia `I_H` (`H ≥ 2`) and `I_0` independent of the chosen cut point up to
  translation, together with the single-hole structure lemma
  `exists_unique_hole_and_two_of_holeCount_eq_one`.

## Main declarations

* `Papers.arxiv_2606_08581.openFwdArc`, `Papers.arxiv_2606_08581.closedFwdArc`: cyclic open and
  closed forward arcs on `Fin n`.
* `Papers.arxiv_2606_08581.IsValidPileState`,
  `Papers.arxiv_2606_08581.isValidPileState_initialPile`,
  `Papers.arxiv_2606_08581.isValidPileState_step`: cycle separation invariant and step
  preservation.
* `Papers.arxiv_2606_08581.cutCoord`, `Papers.arxiv_2606_08581.cor_diameter_nat`,
  `Papers.arxiv_2606_08581.cor_diameter`: linear cut coordinates and Corollary
  `\label{cor:diameter}`.
* `Papers.arxiv_2606_08581.levelMultisetAt`, `Papers.arxiv_2606_08581.levelMomentInertia`,
  `Papers.arxiv_2606_08581.holeMultisetAt`, `Papers.arxiv_2606_08581.holeMomentInertia`:
  cycle cut moments of inertia `I_H` and `I_0`.
* `Papers.arxiv_2606_08581.exists_unique_hole_and_two_of_holeCount_eq_one`: characterization of
  single-hole states (`M_0 = 1`).

## Source correspondence

* `\label{sec:geometry}` (Lemma separation and Corollary `\label{cor:diameter}`) and
  `\label{sec:moment}` (definitions of `I_H` and `I_0`) in
  `Pile2.tex` (`arXiv:2606.08581`).

## Formalization Notes

None.
-/

public section

open Finset Multiset SimpleGraph

namespace Papers.arxiv_2606_08581

section FinCycleArithmetic

private lemma fin_sub_val_cases {n : ℕ} (a b : Fin n) :
    (b.val ≤ a.val ∧ (a - b).val = a.val - b.val) ∨
      (a.val < b.val ∧ (a - b).val = n + a.val - b.val) := by
  rcases le_or_gt b.val a.val with h | h
  · exact Or.inl ⟨h, Fin.sub_val_of_le h⟩
  · exact Or.inr ⟨h, Fin.coe_sub_iff_lt.mpr h⟩

private lemma fin_sub_self_val {n : ℕ} (a : Fin n) : (a - a).val = 0 := by
  rcases fin_sub_val_cases a a with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

private lemma fin_sub_val_eq_zero_iff {n : ℕ} (a b : Fin n) :
    (a - b).val = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.ext_iff]
  rcases fin_sub_val_cases a b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma fin_sub_right_inj {n : ℕ} {a b x : Fin n} (h : (a - x).val = (b - x).val) :
    a = b := by
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  rw [Fin.ext_iff]
  rcases fin_sub_val_cases a x with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases fin_sub_val_cases b x with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma fin_add_sub_self_val {n : ℕ} (x : Fin n) {k : ℕ} (hk : k < n) :
    (x + ⟨k, hk⟩ - x).val = k := by
  have hx := x.isLt
  have hadd : (x + ⟨k, hk⟩).val = (x.val + k) % n := Fin.val_add _ _
  rcases le_or_gt n (x.val + k) with hge | hlt
  · have hmod : (x.val + k) % n = x.val + k - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rcases fin_sub_val_cases (x + ⟨k, hk⟩) x with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  · have hmod : (x.val + k) % n = x.val + k := Nat.mod_eq_of_lt hlt
    rcases fin_sub_val_cases (x + ⟨k, hk⟩) x with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

private lemma fin_sub_val_add_symm {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (y - x).val + (x - y).val = n := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  rcases fin_sub_val_cases y x with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases fin_sub_val_cases x y with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega

private lemma fin_sub_val_triangle {n : ℕ} (x y z : Fin n) :
    ((y - x).val + (z - y).val < n ∧ (z - x).val = (y - x).val + (z - y).val) ∨
      (n ≤ (y - x).val + (z - y).val ∧ (z - x).val + n = (y - x).val + (z - y).val) := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  rcases fin_sub_val_cases y x with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases fin_sub_val_cases z y with ⟨_, h4⟩ | ⟨_, h4⟩ <;>
    rcases fin_sub_val_cases z x with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

private lemma fin_sub_val_step_of_eq_one {n : ℕ} {u v : Fin n} (huv : (u - v).val = 1) (x : Fin n) :
    ((v - x).val + 1 < n ∧ (u - x).val = (v - x).val + 1) ∨
      ((v - x).val + 1 = n ∧ u = x) := by
  have hu := u.isLt
  have hv := v.isLt
  have hx := x.isLt
  rw [Fin.ext_iff]
  rcases fin_sub_val_cases u v with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases fin_sub_val_cases v x with ⟨_, h4⟩ | ⟨_, h4⟩ <;>
    rcases fin_sub_val_cases u x with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

end FinCycleArithmetic

section CyclicArcs

/-- Open forward cyclic arc from `x` to `y` on `Fin n`: all `z` strictly between `x` and `y` in
clockwise order `0 < (z - x).val < (y - x).val`. -/
def openFwdArc (n : ℕ) (x y : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun z ↦ 0 < (z - x).val ∧ (z - x).val < (y - x).val

/-- Definitional unfolding of `openFwdArc`. -/
theorem openFwdArc_def (n : ℕ) (x y : Fin n) :
    openFwdArc n x y = Finset.univ.filter fun z ↦ 0 < (z - x).val ∧ (z - x).val < (y - x).val := by
  dsimp only [openFwdArc]

/-- Membership characterization for `openFwdArc`. -/
@[simp]
theorem mem_openFwdArc {n : ℕ} {x y z : Fin n} :
    z ∈ openFwdArc n x y ↔ 0 < (z - x).val ∧ (z - x).val < (y - x).val := by
  simp [openFwdArc]

/-- Closed forward cyclic arc from `x` to `y` on `Fin n`: all `z` with `(z - x).val ≤ (y - x).val`.
-/
def closedFwdArc (n : ℕ) (x y : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun z ↦ (z - x).val ≤ (y - x).val

/-- Definitional unfolding of `closedFwdArc`. -/
theorem closedFwdArc_def (n : ℕ) (x y : Fin n) :
    closedFwdArc n x y = Finset.univ.filter fun z ↦ (z - x).val ≤ (y - x).val := by
  dsimp only [closedFwdArc]

/-- Membership characterization for `closedFwdArc`. -/
@[simp]
theorem mem_closedFwdArc {n : ℕ} {x y z : Fin n} :
    z ∈ closedFwdArc n x y ↔ (z - x).val ≤ (y - x).val := by
  simp [closedFwdArc]

/-- Neither endpoint lies in `openFwdArc n x y`. -/
theorem left_notMem_openFwdArc (n : ℕ) (x y : Fin n) : x ∉ openFwdArc n x y := by
  rw [mem_openFwdArc, fin_sub_self_val]
  omega

/-- Neither endpoint lies in `openFwdArc n x y`. -/
theorem right_notMem_openFwdArc (n : ℕ) (x y : Fin n) : y ∉ openFwdArc n x y := by
  simp

/-- Both endpoints lie in `closedFwdArc n x y`. -/
theorem left_mem_closedFwdArc (n : ℕ) (x y : Fin n) : x ∈ closedFwdArc n x y := by
  rw [mem_closedFwdArc, fin_sub_self_val]
  exact Nat.zero_le _

/-- Both endpoints lie in `closedFwdArc n x y`. -/
theorem right_mem_closedFwdArc (n : ℕ) (x y : Fin n) : y ∈ closedFwdArc n x y := by
  simp

/-- `closedFwdArc n x y` consists of `x`, `y`, and `openFwdArc n x y`. -/
theorem mem_closedFwdArc_iff {n : ℕ} {x y z : Fin n} :
    z ∈ closedFwdArc n x y ↔ z = x ∨ z = y ∨ z ∈ openFwdArc n x y := by
  simp only [mem_closedFwdArc, mem_openFwdArc]
  constructor
  · intro h
    by_cases h0 : (z - x).val = 0
    · exact Or.inl ((fin_sub_val_eq_zero_iff z x).mp h0)
    · by_cases heq : (z - x).val = (y - x).val
      · exact Or.inr (Or.inl (fin_sub_right_inj heq))
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (rfl | rfl | ⟨_, hlt⟩)
    · rw [fin_sub_self_val]; exact Nat.zero_le _
    · exact le_rfl
    · exact le_of_lt hlt

/-- For distinct `x ≠ y`, `z ∈ openFwdArc n y x` iff `(y - x).val < (z - x).val`. -/
theorem mem_openFwdArc_swap_iff {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) :
    z ∈ openFwdArc n y x ↔ (y - x).val < (z - x).val := by
  have hsum := fin_sub_val_add_symm hxy
  have hzlt := (z - x).isLt
  have htri := fin_sub_val_triangle x y z
  rw [mem_openFwdArc]
  constructor
  · intro ⟨hpos, hlt⟩
    rcases htri with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
  · intro hgt
    have hpos : 0 < (z - y).val := by
      rcases htri with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
    have hlt : (z - y).val < (x - y).val := by
      rcases htri with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
    exact ⟨hpos, hlt⟩

/-- For `x ≠ y`, `z ∉ openFwdArc n y x` iff `z ∈ closedFwdArc n x y`. -/
theorem notMem_openFwdArc_swap_iff {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) :
    z ∉ openFwdArc n y x ↔ z ∈ closedFwdArc n x y := by
  rw [mem_openFwdArc_swap_iff hxy, mem_closedFwdArc, not_lt]

/-- `openFwdArc n x y` and `openFwdArc n y x` are disjoint for all `x, y : Fin n`. -/
theorem disjoint_openFwdArc (n : ℕ) (x y : Fin n) :
    Disjoint (openFwdArc n x y) (openFwdArc n y x) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  by_cases hxy : x = y
  · rw [hxy] at hz1
    rw [mem_openFwdArc, fin_sub_self_val] at hz1
    omega
  · rw [mem_openFwdArc] at hz1
    rw [mem_openFwdArc_swap_iff hxy] at hz2
    omega

/-- Four-way partition of `Fin n` induced by `x ≠ y`: `{x}`, `openFwdArc n x y`, `{y}`, and
`openFwdArc n y x`. -/
theorem mem_openFwdArc_or_swap {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (z : Fin n) :
    z = x ∨ z ∈ openFwdArc n x y ∨ z = y ∨ z ∈ openFwdArc n y x := by
  by_cases h1 : z ∈ closedFwdArc n x y
  · rcases mem_closedFwdArc_iff.mp h1 with rfl | rfl | hopen
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl hopen)
  · have hnot : ¬ z ∉ openFwdArc n y x := (notMem_openFwdArc_swap_iff hxy).not.mpr h1
    exact Or.inr (Or.inr (Or.inr (not_not.mp hnot)))

/-- Cardinality of `closedFwdArc n x y` is `(y - x).val + 1`. -/
theorem card_closedFwdArc (n : ℕ) (x y : Fin n) :
    (closedFwdArc n x y).card = (y - x).val + 1 := by
  have hyx : (y - x).val < n := (y - x).isLt
  have hbij : (closedFwdArc n x y).card = (Finset.Iic (y - x).val).card := by
    refine Finset.card_bij (fun z _ ↦ (z - x).val) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_Iic.mpr (mem_closedFwdArc.mp hz)
    · intro z₁ _ z₂ _ h
      exact fin_sub_right_inj h
    · intro k hk
      have hkle : k ≤ (y - x).val := Finset.mem_Iic.mp hk
      have hklt : k < n := lt_of_le_of_lt hkle hyx
      refine ⟨x + ⟨k, hklt⟩, ?_, fin_add_sub_self_val x hklt⟩
      rw [mem_closedFwdArc, fin_add_sub_self_val x hklt]
      exact hkle
  rw [hbij, Nat.card_Iic]

/-- If `(SimpleGraph.cycleGraph n).Adj u v` and `u ∈ openFwdArc n x y`, then `v` lies in
`closedFwdArc n x y` (so `v ∉ openFwdArc n y x`). -/
theorem mem_closedFwdArc_of_adj_of_mem_openFwdArc {n : ℕ} {x y u v : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj u v) (hu : u ∈ openFwdArc n x y) :
    v ∈ closedFwdArc n x y := by
  rw [mem_openFwdArc] at hu
  rw [mem_closedFwdArc]
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with huv | hvu
  · have hstep := fin_sub_val_step_of_eq_one huv x
    rcases hstep with ⟨_, heq⟩ | ⟨_, hux⟩
    · omega
    · rw [hux, fin_sub_self_val] at hu
      omega
  · have hstep := fin_sub_val_step_of_eq_one hvu x
    rcases hstep with ⟨_, heq⟩ | ⟨_, hvx⟩
    · omega
    · rw [hvx, fin_sub_self_val]
      exact Nat.zero_le _

/-- If `(SimpleGraph.cycleGraph n).Adj u v` and `u ∈ openFwdArc n x y` (`x ≠ y`), then
`v ∉ openFwdArc n y x`. -/
theorem notMem_openFwdArc_swap_of_adj_of_mem_openFwdArc {n : ℕ} {x y u v : Fin n}
    (hxy : x ≠ y) (hadj : (SimpleGraph.cycleGraph n).Adj u v) (hu : u ∈ openFwdArc n x y) :
    v ∉ openFwdArc n y x :=
  (notMem_openFwdArc_swap_iff hxy).mpr (mem_closedFwdArc_of_adj_of_mem_openFwdArc hadj hu)

/-- If `(SimpleGraph.cycleGraph n).Adj x y` (`x ≠ y`), then either `openFwdArc n x y = ∅` or
`openFwdArc n y x = ∅`. -/
theorem openFwdArc_eq_empty_or_swap_of_adj {n : ℕ} {x y : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) :
    openFwdArc n x y = ∅ ∨ openFwdArc n y x = ∅ := by
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with hxy | hyx
  · right
    ext z
    simp only [mem_openFwdArc, Finset.notMem_empty, iff_false]
    omega
  · left
    ext z
    simp only [mem_openFwdArc, Finset.notMem_empty, iff_false]
    omega

private lemma adj_of_mem_openFwdArc_left_val {n : ℕ} {x y b : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n x b) :
    (y - x).val = 1 := by
  rw [mem_openFwdArc] at hy
  have hb : (b - x).val < n := (b - x).isLt
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with hxy | hyx
  · have hsum := fin_sub_val_add_symm hadj.ne
    omega
  · exact hyx

private lemma adj_of_mem_openFwdArc_right_val {n : ℕ} {x y b : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n b x) :
    (x - y).val = 1 := by
  rw [mem_openFwdArc] at hy
  have hx : (x - b).val < n := (x - b).isLt
  have hyb : (y - b).val < n := (y - b).isLt
  have htri := fin_sub_val_triangle b y x
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with hxy | hyx
  · exact hxy
  · have hsum := fin_sub_val_add_symm hadj.ne
    rcases htri with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

private lemma mem_openFwdArc_of_adj_left {n : ℕ} {x y b z : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n x b)
    (hz : z ∈ openFwdArc n x b) (hzy : z ≠ y) :
    z ∈ openFwdArc n y b := by
  have hyx_val := adj_of_mem_openFwdArc_left_val hadj hy
  rw [mem_openFwdArc] at hy hz ⊢
  have htri_z := fin_sub_val_triangle x y z
  have htri_b := fin_sub_val_triangle x y b
  have hzlt : (z - x).val < n := (z - x).isLt
  have hblt : (b - x).val < n := (b - x).isLt
  have hzy0 : (z - y).val ≠ 0 := fun h ↦ hzy ((fin_sub_val_eq_zero_iff z y).mp h)
  rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma mem_openFwdArc_swap_of_adj_left {n : ℕ} {x y b z : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n x b)
    (hz : z ∈ openFwdArc n b x) :
    z ∈ openFwdArc n b y := by
  have hxb_ne : x ≠ b := fun h ↦ by
    rw [h, mem_openFwdArc, fin_sub_self_val] at hy
    omega
  have hyb_ne : y ≠ b := fun h ↦ by
    rw [h] at hy
    exact right_notMem_openFwdArc n x b hy
  have hyx_val := adj_of_mem_openFwdArc_left_val hadj hy
  rw [mem_openFwdArc] at hy
  rw [mem_openFwdArc_swap_iff hxb_ne] at hz
  rw [mem_openFwdArc_swap_iff hyb_ne]
  have htri_z := fin_sub_val_triangle x y z
  have htri_b := fin_sub_val_triangle x y b
  have hzlt : (z - x).val < n := (z - x).isLt
  have hblt : (b - x).val < n := (b - x).isLt
  rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma mem_openFwdArc_of_adj_right {n : ℕ} {x y b z : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n b x)
    (hz : z ∈ openFwdArc n x b) :
    z ∈ openFwdArc n y b := by
  have hxb_ne : x ≠ b := fun h ↦ by
    rw [h, mem_openFwdArc, fin_sub_self_val] at hy
    omega
  have hxy_val := adj_of_mem_openFwdArc_right_val hadj hy
  rw [mem_openFwdArc_swap_iff hxb_ne] at hy
  rw [mem_openFwdArc] at hz ⊢
  have htri_z := fin_sub_val_triangle y x z
  have htri_b := fin_sub_val_triangle y x b
  have hzlt : (z - x).val < n := (z - x).isLt
  have hblt : (b - x).val < n := (b - x).isLt
  rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma mem_openFwdArc_swap_of_adj_right {n : ℕ} {x y b z : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n b x)
    (hz : z ∈ openFwdArc n b x) (hzy : z ≠ y) :
    z ∈ openFwdArc n b y := by
  have hxy_val := adj_of_mem_openFwdArc_right_val hadj hy
  rw [mem_openFwdArc] at hy hz ⊢
  have htri_z := fin_sub_val_triangle b y z
  have htri_x := fin_sub_val_triangle b y x
  have hzlt : (z - b).val < n := (z - b).isLt
  have hxlt : (x - b).val < n := (x - b).isLt
  have hzy0 : (z - y).val ≠ 0 := fun h ↦ hzy ((fin_sub_val_eq_zero_iff z y).mp h)
  rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_x with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- When `(SimpleGraph.cycleGraph n).Adj x y` and `y ∈ openFwdArc n x b`, we have
`openFwdArc n y b ⊆ openFwdArc n x b` and `openFwdArc n b y ⊆ insert x (openFwdArc n b x)`. -/
private lemma openFwdArc_adj_split {n : ℕ} {x y b : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n x b) :
    openFwdArc n y b ⊆ openFwdArc n x b ∧
      ∀ z ∈ openFwdArc n b y, z = x ∨ z ∈ openFwdArc n b x := by
  have hyx_val := adj_of_mem_openFwdArc_left_val hadj hy
  have hxb_ne : x ≠ b := fun h ↦ by
    rw [h, mem_openFwdArc, fin_sub_self_val] at hy
    omega
  have hyb_ne : y ≠ b := fun h ↦ by
    rw [h] at hy
    exact right_notMem_openFwdArc n x b hy
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_openFwdArc] at hy hz ⊢
    have htri_z := fin_sub_val_triangle x y z
    have htri_b := fin_sub_val_triangle x y b
    have hzlt : (z - x).val < n := (z - x).isLt
    have hblt : (b - x).val < n := (b - x).isLt
    rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      rw [mem_openFwdArc_swap_iff hyb_ne] at hz
      rw [mem_openFwdArc_swap_iff hxb_ne]
      have htri_z := fin_sub_val_triangle x y z
      have htri_b := fin_sub_val_triangle x y b
      have hzlt : (z - x).val < n := (z - x).isLt
      have hblt : (b - x).val < n := (b - x).isLt
      have hz0 : 0 < (z - x).val :=
        Nat.pos_of_ne_zero (fun h ↦ hzx ((fin_sub_val_eq_zero_iff z x).mp h))
      rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Reverse counterpart of `openFwdArc_adj_split`: when `(SimpleGraph.cycleGraph n).Adj x y` and
`y ∈ openFwdArc n b x`, `openFwdArc n b y ⊆ openFwdArc n b x` and
`openFwdArc n y b ⊆ insert x (openFwdArc n x b)`. -/
private lemma openFwdArc_adj_split_rev {n : ℕ} {x y b : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hy : y ∈ openFwdArc n b x) :
    openFwdArc n b y ⊆ openFwdArc n b x ∧
      ∀ z ∈ openFwdArc n y b, z = x ∨ z ∈ openFwdArc n x b := by
  have hxy_val := adj_of_mem_openFwdArc_right_val hadj hy
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_openFwdArc] at hy hz ⊢
    have htri_z := fin_sub_val_triangle b y z
    have htri_x := fin_sub_val_triangle b y x
    have hzlt : (z - b).val < n := (z - b).isLt
    have hxlt : (x - b).val < n := (x - b).isLt
    rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_x with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      rw [mem_openFwdArc] at hz ⊢
      have htri_z := fin_sub_val_triangle y x z
      have htri_b := fin_sub_val_triangle y x b
      have hzlt : (z - x).val < n := (z - x).isLt
      have hblt : (b - x).val < n := (b - x).isLt
      have hz0 : 0 < (z - x).val :=
        Nat.pos_of_ne_zero (fun h ↦ hzx ((fin_sub_val_eq_zero_iff z x).mp h))
      rcases htri_z with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_b with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

end CyclicArcs

section ValidPileState

/-- A cycle configuration `η : Fin n → ℕ` is a *valid pile state* if `totalParticles η = n` and
every pair of distinct vertices `x ≠ y` with `min (η x) (η y) > 1` splits `Fin n` into one open
arc containing a hole (`η h = 0`) and one open arc where every vertex has height at least
`min (η x) (η y) - 1`. -/
def IsValidPileState (n : ℕ) (η : Fin n → ℕ) : Prop :=
  totalParticles η = n ∧
    ∀ x y : Fin n, x ≠ y → 1 < min (η x) (η y) →
      ((∃ h ∈ openFwdArc n x y, η h = 0) ∧
        ∀ z ∈ openFwdArc n y x, min (η x) (η y) - 1 ≤ η z) ∨
      ((∃ h ∈ openFwdArc n y x, η h = 0) ∧
        ∀ z ∈ openFwdArc n x y, min (η x) (η y) - 1 ≤ η z)

/-- Definitional unfolding of `IsValidPileState`. -/
theorem isValidPileState_def (n : ℕ) (η : Fin n → ℕ) :
    IsValidPileState n η ↔
      totalParticles η = n ∧
        ∀ x y : Fin n, x ≠ y → 1 < min (η x) (η y) →
          ((∃ h ∈ openFwdArc n x y, η h = 0) ∧
            ∀ z ∈ openFwdArc n y x, min (η x) (η y) - 1 ≤ η z) ∨
          ((∃ h ∈ openFwdArc n y x, η h = 0) ∧
            ∀ z ∈ openFwdArc n x y, min (η x) (η y) - 1 ≤ η z) := by
  dsimp only [IsValidPileState]
  exact Iff.rfl

/-- The initial pile `initialPile o = n δ_o` is a valid pile state. -/
theorem isValidPileState_initialPile {n : ℕ} (o : Fin n) :
    IsValidPileState n (initialPile o) := by
  refine ⟨totalParticles_initialPile o, fun x y hxy hmin ↦ ?_⟩
  exfalso
  by_cases hxo : x = o
  · subst x
    have hyo : y ≠ o := Ne.symm hxy
    rw [initialPile_def, Function.update_of_ne hyo] at hmin
    simp at hmin
  · rw [initialPile_def, Function.update_of_ne hxo] at hmin
    simp at hmin

/-- If `totalParticles η = n` and there exist two distinct vertices `x ≠ y` of height at least `2`,
then `2 ≤ holeCount η`. -/
theorem two_le_holeCount_of_exists_two_ge_two {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) {x y : Fin n} (hxy : x ≠ y)
    (hx : 2 ≤ η x) (hy : 2 ≤ η y) :
    2 ≤ holeCount η := by
  rw [holeCount_eq_sum_sub_one hmass]
  have hsub : ({x, y} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ v ∈ ({x, y} : Finset (Fin n)), (η v - 1) ≤ ∑ v : Fin n, (η v - 1) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hxy] at hle
  omega

/-- If `totalParticles η = n` and there exist distinct `x ≠ y` with `3 ≤ η x` and `2 ≤ η y`, then
`3 ≤ holeCount η`. -/
private lemma three_le_holeCount_of_ge_three_two {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) {x y : Fin n} (hxy : x ≠ y)
    (hx : 3 ≤ η x) (hy : 2 ≤ η y) :
    3 ≤ holeCount η := by
  rw [holeCount_eq_sum_sub_one hmass]
  have hsub : ({x, y} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ v ∈ ({x, y} : Finset (Fin n)), (η v - 1) ≤ ∑ v : Fin n, (η v - 1) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hxy] at hle
  omega

private lemma exists_mem_of_three_le_card_subset_insert {n : ℕ} {S A : Finset (Fin n)} {y : Fin n}
    (hS3 : 3 ≤ S.card) (hsub : S ⊆ insert y A) :
    ∃ h ∈ A, h ≠ y ∧ h ∈ S := by
  have hsub' : S.erase y ⊆ A := fun z hz ↦ by
    rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hz)) with rfl | hA
    · exact False.elim ((Finset.ne_of_mem_erase hz) rfl)
    · exact hA
  have hpos : 0 < (S.erase y).card := by
    by_cases hy : y ∈ S
    · have := Finset.card_erase_of_mem hy; omega
    · rw [Finset.erase_eq_of_notMem hy]; omega
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  exact ⟨h, hsub' hh, Finset.ne_of_mem_erase hh, Finset.mem_of_mem_erase hh⟩

private lemma exists_mem_of_two_le_card_subset {n : ℕ} {S A : Finset (Fin n)} {y : Fin n}
    (hS2 : 2 ≤ S.card) (hsub : S ⊆ A) :
    ∃ h ∈ A, h ≠ y ∧ h ∈ S := by
  have hsub' : S.erase y ⊆ A.erase y := Finset.erase_subset_erase y hsub
  have hpos : 0 < (S.erase y).card := by
    by_cases hy : y ∈ S
    · have := Finset.card_erase_of_mem hy; omega
    · rw [Finset.erase_eq_of_notMem hy]; omega
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  have hhA := hsub' hh
  exact ⟨h, Finset.mem_of_mem_erase hhA, Finset.ne_of_mem_erase hhA, Finset.mem_of_mem_erase hh⟩

private def ArcPairProp (n : ℕ) (η : Fin n → ℕ) (a b : Fin n) (m : ℕ) : Prop :=
  ((∃ h ∈ openFwdArc n a b, η h = 0) ∧ ∀ z ∈ openFwdArc n b a, m - 1 ≤ η z) ∨
    ((∃ h ∈ openFwdArc n b a, η h = 0) ∧ ∀ z ∈ openFwdArc n a b, m - 1 ≤ η z)

private lemma arcPairProp_symm {n : ℕ} {η : Fin n → ℕ} {a b : Fin n} {m : ℕ}
    (h : ArcPairProp n η a b m) : ArcPairProp n η b a m := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- **Lemma (`\label{sec:geometry}`, separation)**: every legal pile transition
`η → stepConfig η x y` (`x ∈ F(η)`, `y ∈ M_x(η)`) preserves `IsValidPileState n`. -/
theorem isValidPileState_step {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {x y : Fin n} (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x) :
    IsValidPileState n (stepConfig η x y) := by
  obtain ⟨hmass, hsep⟩ := hvalid
  obtain ⟨hylt, hxy⟩ := lt_of_mem_minNeighbors (SimpleGraph.cycleGraph n) hx hy
  obtain ⟨hadj, _⟩ := (mem_minNeighbors (SimpleGraph.cycleGraph n)).mp hy
  have hxpos : 0 < η x := pos_of_mem_freeVertices (SimpleGraph.cycleGraph n) hx
  have hmass' : totalParticles (stepConfig η x y) = n :=
    (totalParticles_stepConfig hxpos).trans hmass
  refine ⟨hmass', fun a b hab hmin ↦ ?_⟩
  change ArcPairProp n (stepConfig η x y) a b (min (stepConfig η x y a) (stepConfig η x y b))
  suffices hmain : ∀ u v : Fin n, u ≠ v → 1 < min (stepConfig η x y u) (stepConfig η x y v) →
      (u = y ∨ (u ≠ y ∧ v ≠ y)) →
      ArcPairProp n (stepConfig η x y) u v (min (stepConfig η x y u) (stepConfig η x y v)) by
    by_cases hay : a = y
    · exact hmain a b hab hmin (Or.inl hay)
    · by_cases hby : b = y
      · have hmin_ba : 1 < min (stepConfig η x y b) (stepConfig η x y a) := by
          simpa [min_comm] using hmin
        have hres := arcPairProp_symm (hmain b a hab.symm hmin_ba (Or.inl hby))
        simpa [min_comm] using hres
      · exact hmain a b hab hmin (Or.inr ⟨hay, hby⟩)
  intro u v huv hmin' hcase
  rcases hcase with huy_eq | ⟨huy, hvy⟩
  · -- Case 1: `u = y` (the recipient endpoint increased by `1`)
    subst u
    by_cases hvx : v = x
    · -- Subcase 1a: `{u, v} = {y, x}`, adjacent on the cycle so one arc is empty
      subst v
      have hy2 : 2 ≤ stepConfig η x y y := by
        rw [stepConfig_apply_right_of_ne hxy] at hmin' ⊢; omega
      have hx2 : 2 ≤ stepConfig η x y x := by
        rw [stepConfig_apply_left hxy] at hmin' ⊢; omega
      have hholes : 2 ≤ holeCount (stepConfig η x y) :=
        two_le_holeCount_of_exists_two_ge_two hmass' huv hy2 hx2
      have hex_hole : ∃ h : Fin n, stepConfig η x y h = 0 := by
        have hpos : 0 < (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0).card := by
          rw [holeCount_def] at hholes; omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
        exact ⟨h, (Finset.mem_filter.mp hh).2⟩
      obtain ⟨h, hh0⟩ := hex_hole
      have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
      have hhx : h ≠ x := fun heq ↦ by rw [heq] at hh0; omega
      rcases openFwdArc_eq_empty_or_swap_of_adj hadj with hemp1 | hemp2
      · left
        refine ⟨⟨h, ?_, hh0⟩, fun z hz ↦ by simp [hemp1] at hz⟩
        rcases mem_openFwdArc_or_swap huv h with h1 | h2 | h3 | h4
        · exact False.elim (hhy h1)
        · exact h2
        · exact False.elim (hhx h3)
        · simp [hemp1] at h4
      · right
        refine ⟨⟨h, ?_, hh0⟩, fun z hz ↦ by simp [hemp2] at hz⟩
        rcases mem_openFwdArc_or_swap huv h with h1 | h2 | h3 | h4
        · exact False.elim (hhy h1)
        · simp [hemp2] at h2
        · exact False.elim (hhx h3)
        · exact h4
    · -- Subcase 1b: `u = y` and `v ≠ x`, compare `(y, v)` with `(x, v)` in `η`
      have hxv_ne : x ≠ v := Ne.symm hvx
      have hv_eq : stepConfig η x y v = η v := stepConfig_apply_of_ne hvx huv.symm
      have hy_eq : stepConfig η x y y = η y + 1 := stepConfig_apply_right_of_ne hxy
      have hx_eq : stepConfig η x y x = η x - 1 := stepConfig_apply_left hxy
      rw [hy_eq, hv_eq] at hmin'
      have hy_pos : 1 ≤ η y := by omega
      have hx_ge : 2 ≤ η x := by omega
      have hv_ge : 2 ≤ η v := by omega
      have hm0 : 1 < min (η x) (η v) := by omega
      have hm_le : min (stepConfig η x y y) (stepConfig η x y v) - 1 ≤ min (η x) (η v) - 1 := by
        rw [hy_eq, hv_eq]; omega
      rcases mem_openFwdArc_or_swap hxv_ne y with hyx' | hy_in_xv | hyv' | hy_in_vx
      · exact False.elim (hxy.symm hyx')
      · obtain ⟨hsub, hother⟩ := openFwdArc_adj_split hadj hy_in_xv
        rcases hsep x v hxv_ne hm0 with ⟨⟨h, hh, hh0⟩, hall⟩ | ⟨⟨h, hh, hh0⟩, hall⟩
        · left
          have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
          have hhx : h ≠ x := fun heq ↦ left_notMem_openFwdArc n x v (heq ▸ hh)
          refine ⟨⟨h, mem_openFwdArc_of_adj_left hadj hy_in_xv hh hhy, ?_⟩, fun z hz ↦ ?_⟩
          · rw [stepConfig_apply_of_ne hhx hhy]; exact hh0
          · rcases hother z hz with rfl | hz'
            · rw [hx_eq]; omega
            · have hzx : z ≠ x := fun heq ↦ right_notMem_openFwdArc n v x (heq ▸ hz')
              have hzy : z ≠ y := fun heq ↦
                Finset.disjoint_left.mp (disjoint_openFwdArc n x v) hy_in_xv (heq ▸ hz')
              rw [stepConfig_apply_of_ne hzx hzy]
              exact le_trans hm_le (hall z hz')
        · right
          have hhx : h ≠ x := fun heq ↦ right_notMem_openFwdArc n v x (heq ▸ hh)
          have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
          refine ⟨⟨h, mem_openFwdArc_swap_of_adj_left hadj hy_in_xv hh, ?_⟩, fun z hz ↦ ?_⟩
          · rw [stepConfig_apply_of_ne hhx hhy]; exact hh0
          · have hz' := hsub hz
            have hzx : z ≠ x := fun heq ↦ left_notMem_openFwdArc n x v (heq ▸ hz')
            have hzy : z ≠ y := fun heq ↦ left_notMem_openFwdArc n y v (heq ▸ hz)
            rw [stepConfig_apply_of_ne hzx hzy]
            exact le_trans hm_le (hall z hz')
      · exact False.elim (huv hyv')
      · obtain ⟨hsub, hother⟩ := openFwdArc_adj_split_rev hadj hy_in_vx
        rcases hsep x v hxv_ne hm0 with ⟨⟨h, hh, hh0⟩, hall⟩ | ⟨⟨h, hh, hh0⟩, hall⟩
        · left
          have hhx : h ≠ x := fun heq ↦ left_notMem_openFwdArc n x v (heq ▸ hh)
          have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
          refine ⟨⟨h, mem_openFwdArc_of_adj_right hadj hy_in_vx hh, ?_⟩, fun z hz ↦ ?_⟩
          · rw [stepConfig_apply_of_ne hhx hhy]; exact hh0
          · have hz' := hsub hz
            have hzx : z ≠ x := fun heq ↦ right_notMem_openFwdArc n v x (heq ▸ hz')
            have hzy : z ≠ y := fun heq ↦ right_notMem_openFwdArc n v y (heq ▸ hz)
            rw [stepConfig_apply_of_ne hzx hzy]
            exact le_trans hm_le (hall z hz')
        · right
          have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
          have hhx : h ≠ x := fun heq ↦ right_notMem_openFwdArc n v x (heq ▸ hh)
          refine ⟨⟨h, mem_openFwdArc_swap_of_adj_right hadj hy_in_vx hh hhy, ?_⟩, fun z hz ↦ ?_⟩
          · rw [stepConfig_apply_of_ne hhx hhy]; exact hh0
          · rcases hother z hz with rfl | hz'
            · rw [hx_eq]; omega
            · have hzx : z ≠ x := fun heq ↦ left_notMem_openFwdArc n x v (heq ▸ hz')
              have hzy : z ≠ y := fun heq ↦
                Finset.disjoint_left.mp (disjoint_openFwdArc n x v) (heq ▸ hz') hy_in_vx
              rw [stepConfig_apply_of_ne hzx hzy]
              exact le_trans hm_le (hall z hz')
  · -- Case 2: `u ≠ y` and `v ≠ y`
    suffices h_no_y : ∀ a' b' : Fin n, a' ≠ b' → a' ≠ y → b' ≠ y →
        1 < min (stepConfig η x y a') (stepConfig η x y b') →
        (a' = x ∨ (a' ≠ x ∧ b' ≠ x)) →
        ArcPairProp n (stepConfig η x y) a' b' (min (stepConfig η x y a') (stepConfig η x y b')) by
      by_cases hux : u = x
      · exact h_no_y u v huv huy hvy hmin' (Or.inl hux)
      · by_cases hvx : v = x
        · have hmin_vu : 1 < min (stepConfig η x y v) (stepConfig η x y u) := by
            simpa [min_comm] using hmin'
          have hres := arcPairProp_symm (h_no_y v u huv.symm hvy huy hmin_vu (Or.inl hvx))
          simpa [min_comm] using hres
        · exact h_no_y u v huv huy hvy hmin' (Or.inr ⟨hux, hvx⟩)
    intro a' b' hab' hay' hby' hmin'' hcase2
    rcases hcase2 with ha'_eq | ⟨hax', hbx'⟩
    · -- Subcase 2a: `a' = x` (lowered endpoint), `b' ≠ x, y`
      have hxb'_ne : x ≠ b' := ha'_eq ▸ hab'
      rw [ha'_eq] at hmin'' ⊢
      have hx_eq : stepConfig η x y x = η x - 1 := stepConfig_apply_left hxy
      have hb_eq : stepConfig η x y b' = η b' := stepConfig_apply_of_ne hxb'_ne.symm hby'
      rw [hx_eq, hb_eq] at hmin''
      have hx3 : 3 ≤ η x := by omega
      have hb2 : 2 ≤ η b' := by omega
      have hm0 : 1 < min (η x) (η b') := by omega
      have hm_le : min (stepConfig η x y x) (stepConfig η x y b') - 1 ≤ min (η x) (η b') - 1 := by
        rw [hx_eq, hb_eq]; omega
      have hholes3 : 3 ≤ holeCount η := three_le_holeCount_of_ge_three_two hmass hxb'_ne hx3 hb2
      rcases hsep x b' hxb'_ne hm0 with ⟨⟨_, _, _⟩, hall⟩ | ⟨⟨_, _, _⟩, hall⟩
      · left
        have hsub_holes : (Finset.univ.filter fun z : Fin n ↦ η z = 0) ⊆
            insert y (openFwdArc n x b') := by
          intro z hz
          have hz0 : η z = 0 := (Finset.mem_filter.mp hz).2
          rcases mem_openFwdArc_or_swap hxb'_ne z with h1 | h2 | h3 | h4
          · rw [h1] at hz0; omega
          · exact Finset.mem_insert_of_mem h2
          · rw [h3] at hz0; omega
          · have := hall z h4; omega
        obtain ⟨h', hh'arc, hh'y, hh'S⟩ :=
          exists_mem_of_three_le_card_subset_insert hholes3 hsub_holes
        have hh'x : h' ≠ x := fun heq ↦ left_notMem_openFwdArc n x b' (heq ▸ hh'arc)
        have hh'0 : η h' = 0 := (Finset.mem_filter.mp hh'S).2
        refine ⟨⟨h', hh'arc, ?_⟩, fun z hz ↦ ?_⟩
        · rw [stepConfig_apply_of_ne hh'x hh'y]; exact hh'0
        · by_cases hzy : z = y
          · rw [hzy, stepConfig_apply_right_of_ne hxy]
            have := hall y (hzy ▸ hz)
            omega
          · have hzx : z ≠ x := fun heq ↦ right_notMem_openFwdArc n b' x (heq ▸ hz)
            rw [stepConfig_apply_of_ne hzx hzy]
            exact le_trans hm_le (hall z hz)
      · right
        have hsub_holes : (Finset.univ.filter fun z : Fin n ↦ η z = 0) ⊆
            insert y (openFwdArc n b' x) := by
          intro z hz
          have hz0 : η z = 0 := (Finset.mem_filter.mp hz).2
          rcases mem_openFwdArc_or_swap hxb'_ne z with h1 | h2 | h3 | h4
          · rw [h1] at hz0; omega
          · have := hall z h2; omega
          · rw [h3] at hz0; omega
          · exact Finset.mem_insert_of_mem h4
        obtain ⟨h', hh'arc, hh'y, hh'S⟩ :=
          exists_mem_of_three_le_card_subset_insert hholes3 hsub_holes
        have hh'x : h' ≠ x := fun heq ↦ right_notMem_openFwdArc n b' x (heq ▸ hh'arc)
        have hh'0 : η h' = 0 := (Finset.mem_filter.mp hh'S).2
        refine ⟨⟨h', hh'arc, ?_⟩, fun z hz ↦ ?_⟩
        · rw [stepConfig_apply_of_ne hh'x hh'y]; exact hh'0
        · by_cases hzy : z = y
          · rw [hzy, stepConfig_apply_right_of_ne hxy]
            have := hall y (hzy ▸ hz)
            omega
          · have hzx : z ≠ x := fun heq ↦ left_notMem_openFwdArc n x b' (heq ▸ hz)
            rw [stepConfig_apply_of_ne hzx hzy]
            exact le_trans hm_le (hall z hz)
    · -- Subcase 2b: `{a', b'} ∩ {x, y} = ∅` (neither endpoint moved)
      have ha_eq : stepConfig η x y a' = η a' := stepConfig_apply_of_ne hax' hay'
      have hb_eq : stepConfig η x y b' = η b' := stepConfig_apply_of_ne hbx' hby'
      have hm_eq : min (stepConfig η x y a') (stepConfig η x y b') = min (η a') (η b') := by
        rw [ha_eq, hb_eq]
      rw [hm_eq] at hmin'' ⊢
      suffices h_neither : ∀ p q : Fin n, p ≠ q → p ≠ x → q ≠ x → p ≠ y → q ≠ y →
          1 < min (η p) (η q) →
          ((∃ h ∈ openFwdArc n p q, η h = 0) ∧ ∀ z ∈ openFwdArc n q p, min (η p) (η q) - 1 ≤ η z) →
          ArcPairProp n (stepConfig η x y) p q (min (η p) (η q)) by
        rcases hsep a' b' hab' hmin'' with h1 | h2
        · exact h_neither a' b' hab' hax' hbx' hay' hby' hmin'' h1
        · have hmin_ba : 1 < min (η b') (η a') := by simpa [min_comm] using hmin''
          have h2' : (∃ h ∈ openFwdArc n b' a', η h = 0) ∧
              ∀ z ∈ openFwdArc n a' b', min (η b') (η a') - 1 ≤ η z := by
            simpa [min_comm] using h2
          have hres := arcPairProp_symm
            (h_neither b' a' hab'.symm hbx' hax' hby' hay' hmin_ba h2')
          simpa [min_comm] using hres
      intro p q hpq hpx hqx hpy hqy hmpq ⟨⟨h, hh, hh0⟩, hall⟩
      left
      refine ⟨?_, ?_⟩
      · by_cases hhy : h = y
        · -- `h = y` was filled by the move `x → y`; find another hole in `openFwdArc n p q`
          have hy_in_pq : y ∈ openFwdArc n p q := hhy ▸ hh
          have hx_not_qp : x ∉ openFwdArc n q p :=
            notMem_openFwdArc_swap_of_adj_of_mem_openFwdArc hpq hadj.symm hy_in_pq
          have hx_in_pq : x ∈ openFwdArc n p q := by
            rcases mem_openFwdArc_or_swap hpq x with h1 | h2 | h3 | h4
            · exact False.elim (hpx h1.symm)
            · exact h2
            · exact False.elim (hqx h3.symm)
            · exact False.elim (hx_not_qp h4)
          by_cases hx1 : η x = 1
          · refine ⟨x, hx_in_pq, ?_⟩
            rw [stepConfig_apply_left hxy, hx1]
          · have hx2 : 2 ≤ η x := by omega
            have hp2 : 2 ≤ η p := by omega
            have hholes2 : 2 ≤ holeCount η :=
              two_le_holeCount_of_exists_two_ge_two hmass hpx hp2 hx2
            have hsub_holes : (Finset.univ.filter fun z : Fin n ↦ η z = 0) ⊆ openFwdArc n p q := by
              intro z hz
              have hz0 : η z = 0 := (Finset.mem_filter.mp hz).2
              rcases mem_openFwdArc_or_swap hpq z with h1 | h2 | h3 | h4
              · rw [h1] at hz0; omega
              · exact h2
              · rw [h3] at hz0; omega
              · have := hall z h4; omega
            obtain ⟨h', hh'arc, hh'y, hh'S⟩ :=
              exists_mem_of_two_le_card_subset (y := y) hholes2 hsub_holes
            have hh'0 : η h' = 0 := (Finset.mem_filter.mp hh'S).2
            have hh'x : h' ≠ x := fun heq ↦ by rw [heq] at hh'0; omega
            refine ⟨h', hh'arc, ?_⟩
            rw [stepConfig_apply_of_ne hh'x hh'y]; exact hh'0
        · have hhx : h ≠ x := fun heq ↦ by rw [heq] at hh0; omega
          refine ⟨h, hh, ?_⟩
          rw [stepConfig_apply_of_ne hhx hhy]; exact hh0
      · intro z hz
        by_cases hzx : z = x
        · have hy_closed : y ∈ closedFwdArc n q p :=
            mem_closedFwdArc_of_adj_of_mem_openFwdArc hadj (hzx ▸ hz)
          have hy_in_qp : y ∈ openFwdArc n q p := by
            rcases mem_closedFwdArc_iff.mp hy_closed with h1 | h2 | hopen
            · exact False.elim (hqy h1.symm)
            · exact False.elim (hpy h2.symm)
            · exact hopen
          have hy_ge : min (η p) (η q) - 1 ≤ η y := hall y hy_in_qp
          rw [hzx, stepConfig_apply_left hxy]
          omega
        · by_cases hzy : z = y
          · rw [hzy, stepConfig_apply_right_of_ne hxy]
            have := hall y (hzy ▸ hz)
            omega
          · rw [stepConfig_apply_of_ne hzx hzy]
            exact hall z hz

end ValidPileState

section Diameter

/-- Linear cut coordinate `(v - h₀).val` of `v : Fin n` after cutting the cycle at `h₀ : Fin n`.
-/
def cutCoord (n : ℕ) (h₀ v : Fin n) : ℕ :=
  (v - h₀).val

/-- Definitional unfolding of `cutCoord`. -/
theorem cutCoord_def (n : ℕ) (h₀ v : Fin n) : cutCoord n h₀ v = (v - h₀).val := by
  dsimp only [cutCoord]

/-- Evaluation of `cutCoord` at `h₀`. -/
@[simp]
theorem cutCoord_self (n : ℕ) (h₀ : Fin n) : cutCoord n h₀ h₀ = 0 := by
  dsimp only [cutCoord]
  exact fin_sub_self_val h₀

/-- `cutCoord n h₀ v < n` for all `v : Fin n`. -/
theorem cutCoord_lt (n : ℕ) (h₀ v : Fin n) : cutCoord n h₀ v < n :=
  (v - h₀).isLt

/-- **Corollary (`\label{cor:diameter}`, integer bound)**: for `IsValidPileState n η`, `2 ≤ H`,
any hole `h₀` (`η h₀ = 0`), and any `x, y ∈ levelSet H η`, the cut-coordinate distance `d` along
the high arc satisfies `d * (H - 1) < n`. -/
theorem cor_diameter_nat {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {H : ℕ} (hH : 2 ≤ H) {h₀ x y : Fin n} (hh₀ : η h₀ = 0)
    (hx : x ∈ levelSet H η) (hy : y ∈ levelSet H η) :
    Int.natAbs ((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ)) * (H - 1) < n := by
  have hn : 0 < n := Nat.zero_lt_of_lt h₀.isLt
  by_cases hxy : x = y
  · subst x
    simp [hn]
  · rw [mem_levelSet] at hx hy
    have hmin : 1 < min (η x) (η y) := by omega
    have hxh₀ : x ≠ h₀ := fun heq ↦ by rw [heq] at hx; omega
    have hyh₀ : y ≠ h₀ := fun heq ↦ by rw [heq] at hy; omega
    suffices hdir : ∀ a b : Fin n, a ≠ b → H ≤ η a → H ≤ η b →
        h₀ ∈ openFwdArc n a b → (∀ z ∈ openFwdArc n b a, min (η a) (η b) - 1 ≤ η z) →
        Int.natAbs ((cutCoord n h₀ a : ℤ) - (cutCoord n h₀ b : ℤ)) * (H - 1) < n by
      rcases hvalid.2 x y hxy hmin with ⟨⟨_, _, _⟩, hall⟩ | ⟨⟨_, _, _⟩, hall⟩
      · have hh₀_in : h₀ ∈ openFwdArc n x y := by
          rcases mem_openFwdArc_or_swap hxy h₀ with h1 | h2 | h3 | h4
          · exact False.elim (hxh₀ h1.symm)
          · exact h2
          · exact False.elim (hyh₀ h3.symm)
          · have := hall h₀ h4; omega
        exact hdir x y hxy hx hy hh₀_in hall
      · have hh₀_in : h₀ ∈ openFwdArc n y x := by
          rcases mem_openFwdArc_or_swap hxy h₀ with h1 | h2 | h3 | h4
          · exact False.elim (hxh₀ h1.symm)
          · have := hall h₀ h2; omega
          · exact False.elim (hyh₀ h3.symm)
          · exact h4
        have hall' : ∀ z ∈ openFwdArc n x y, min (η y) (η x) - 1 ≤ η z := by
          simpa [min_comm] using hall
        have hsym := hdir y x (Ne.symm hxy) hy hx hh₀_in hall'
        have habs_symm : Int.natAbs ((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ)) =
            Int.natAbs ((cutCoord n h₀ y : ℤ) - (cutCoord n h₀ x : ℤ)) := by
          rw [← Int.natAbs_neg]; ring_nf
        rwa [habs_symm]
    intro a b hab ha hb hh₀_in hall
    rw [mem_openFwdArc] at hh₀_in
    have hsum_ab := fin_sub_val_add_symm hab
    have htri_b := fin_sub_val_triangle a h₀ b
    have htri_a := fin_sub_val_triangle h₀ b a
    have hh₀a_lt : (h₀ - a).val < n := (h₀ - a).isLt
    have hbh₀_lt : (b - h₀).val < n := (b - h₀).isLt
    have hah₀_lt : (a - h₀).val < n := (a - h₀).isLt
    have hcoord_diff : (cutCoord n h₀ a : ℤ) - (cutCoord n h₀ b : ℤ) = ((a - b).val : ℤ) := by
      dsimp only [cutCoord]
      rcases htri_b with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases htri_a with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    have habs_eq : Int.natAbs ((cutCoord n h₀ a : ℤ) - (cutCoord n h₀ b : ℤ)) = (a - b).val := by
      rw [hcoord_diff, Int.natAbs_natCast]
    rw [habs_eq]
    have hlow : ∀ z ∈ closedFwdArc n b a, H - 1 ≤ η z := by
      intro z hz
      rcases mem_closedFwdArc_iff.mp hz with rfl | rfl | hopen
      · omega
      · omega
      · have := hall z hopen; omega
    have hsum_ge : ((a - b).val + 1) * (H - 1) ≤ ∑ z ∈ closedFwdArc n b a, η z := by
      calc ((a - b).val + 1) * (H - 1)
          = ∑ _z ∈ closedFwdArc n b a, (H - 1) := by
            rw [Finset.sum_const, card_closedFwdArc, smul_eq_mul]
        _ ≤ ∑ z ∈ closedFwdArc n b a, η z := Finset.sum_le_sum hlow
    have hsum_le : ∑ z ∈ closedFwdArc n b a, η z ≤ n := by
      calc ∑ z ∈ closedFwdArc n b a, η z
          ≤ ∑ z : Fin n, η z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = n := hvalid.1
    have hprod : ((a - b).val + 1) * (H - 1) ≤ n := le_trans hsum_ge hsum_le
    nlinarith

/-- **Corollary**: for `IsValidPileState n η`, `2 ≤ H`, any hole `h₀`
(`η h₀ = 0`), and any `x, y ∈ levelSet H η`,
`|(cutCoord n h₀ x : ℝ) - (cutCoord n h₀ y : ℝ)| < 2 * (n : ℝ) / (H : ℝ)`. -/
theorem cor_diameter {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {H : ℕ} (hH : 2 ≤ H) {h₀ x y : Fin n} (hh₀ : η h₀ = 0)
    (hx : x ∈ levelSet H η) (hy : y ∈ levelSet H η) :
    |(cutCoord n h₀ x : ℝ) - (cutCoord n h₀ y : ℝ)| < 2 * (n : ℝ) / (H : ℝ) := by
  have hnat := cor_diameter_nat hvalid hH hh₀ hx hy
  set d := Int.natAbs ((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ))
  have hd_cast : |(cutCoord n h₀ x : ℝ) - (cutCoord n h₀ y : ℝ)| = (d : ℝ) := by
    have h1 : (((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ) : ℤ) : ℝ) =
        (cutCoord n h₀ x : ℝ) - (cutCoord n h₀ y : ℝ) := by push_cast; rfl
    rw [← h1]
    have h2 : |(((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ) : ℤ) : ℝ)| =
        ((Int.natAbs ((cutCoord n h₀ x : ℤ) - (cutCoord n h₀ y : ℤ)) : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact h2
  rw [hd_cast]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH_ge : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hnat_real : (d : ℝ) * ((H : ℝ) - 1) < (n : ℝ) := by
    have hcast : ((d * (H - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnat
    have hsub : (((H - 1 : ℕ) : ℝ)) = (H : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
    rw [Nat.cast_mul, hsub] at hcast
    exact hcast
  rw [lt_div_iff₀ hH_pos]
  nlinarith

end Diameter

section CutMoments

/-- Multiset of cut coordinates of `levelSet H η` after cutting the cycle at `h₀ : Fin n`. -/
def levelMultisetAt {n : ℕ} (h₀ : Fin n) (H : ℕ) (η : Fin n → ℕ) : Multiset ℝ :=
  (levelSet H η).val.map fun v ↦ (cutCoord n h₀ v : ℝ)

/-- Definitional unfolding of `levelMultisetAt`. -/
theorem levelMultisetAt_def {n : ℕ} (h₀ : Fin n) (H : ℕ) (η : Fin n → ℕ) :
    levelMultisetAt h₀ H η = (levelSet H η).val.map fun v ↦ (cutCoord n h₀ v : ℝ) := by
  dsimp only [levelMultisetAt]

/-- Cardinality of `levelMultisetAt h₀ H η` equals `levelCount H η`. -/
@[simp]
theorem card_levelMultisetAt {n : ℕ} (h₀ : Fin n) (H : ℕ) (η : Fin n → ℕ) :
    (levelMultisetAt h₀ H η).card = levelCount H η := by
  rw [levelCount_def]
  dsimp only [levelMultisetAt]
  rw [Multiset.card_map, Finset.card_def]

private lemma cutCoord_eq_add_of_mem_openFwdArc {n : ℕ} {h₁ h₂ v : Fin n}
    (h12 : h₁ ≠ h₂) (hv : v ∈ openFwdArc n h₁ h₂) :
    (cutCoord n h₂ v : ℝ) = (cutCoord n h₁ v : ℝ) + ((h₁ - h₂).val : ℝ) := by
  rw [mem_openFwdArc] at hv
  have hsum := fin_sub_val_add_symm h12
  have htri := fin_sub_val_triangle h₁ h₂ v
  have hv1_lt : (v - h₁).val < n := (v - h₁).isLt
  have hv2_lt : (v - h₂).val < n := (v - h₂).isLt
  have hnat : cutCoord n h₂ v = cutCoord n h₁ v + (h₁ - h₂).val := by
    dsimp only [cutCoord]
    rcases htri with ⟨_, e1⟩ | ⟨_, e1⟩ <;> omega
  exact_mod_cast hnat

private lemma openFwdArc_crossing_left {n : ℕ} {h₁ h₂ x y : Fin n}
    (h12 : h₁ ≠ h₂) (hy : y ∈ openFwdArc n h₁ h₂) (hx : x ∈ openFwdArc n h₂ h₁) :
    h₁ ∈ openFwdArc n x y := by
  have hsum := fin_sub_val_add_symm h12
  rw [mem_openFwdArc] at hy hx ⊢
  have htri1 := fin_sub_val_triangle x h₁ y
  have htri2 := fin_sub_val_triangle h₂ x h₁
  have hh1x_lt : (h₁ - x).val < n := (h₁ - x).isLt
  have hyx_lt : (y - x).val < n := (y - x).isLt
  rcases htri1 with ⟨_, e1⟩ | ⟨_, e1⟩ <;> rcases htri2 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega

/-- For `IsValidPileState n η` and `2 ≤ H`, `momentInertia (levelMultisetAt h₀ H η)` is
independent of the chosen hole `h₀` (`η h₀ = 0`). -/
theorem momentInertia_levelMultisetAt_eq {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) {H : ℕ} (hH : 2 ≤ H) {h₁ h₂ : Fin n}
    (hh₁ : η h₁ = 0) (hh₂ : η h₂ = 0) :
    momentInertia (levelMultisetAt h₁ H η) = momentInertia (levelMultisetAt h₂ H η) := by
  by_cases h12 : h₁ = h₂
  · subst h12; rfl
  · have hsame_arc : (∀ v ∈ levelSet H η, v ∈ openFwdArc n h₁ h₂) ∨
        (∀ v ∈ levelSet H η, v ∈ openFwdArc n h₂ h₁) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨x, hx, hx_not⟩, ⟨y, hy, hy_not⟩⟩ := hboth
      rw [mem_levelSet] at hx hy
      have hxh1 : x ≠ h₁ := fun heq ↦ by rw [heq] at hx; omega
      have hxh2 : x ≠ h₂ := fun heq ↦ by rw [heq] at hx; omega
      have hyh1 : y ≠ h₁ := fun heq ↦ by rw [heq] at hy; omega
      have hyh2 : y ≠ h₂ := fun heq ↦ by rw [heq] at hy; omega
      have hx_in : x ∈ openFwdArc n h₂ h₁ := by
        rcases mem_openFwdArc_or_swap h12 x with h1 | h2 | h3 | h4
        · exact False.elim (hxh1 h1)
        · exact False.elim (hx_not h2)
        · exact False.elim (hxh2 h3)
        · exact h4
      have hy_in : y ∈ openFwdArc n h₁ h₂ := by
        rcases mem_openFwdArc_or_swap h12 y with h1 | h2 | h3 | h4
        · exact False.elim (hyh1 h1)
        · exact h2
        · exact False.elim (hyh2 h3)
        · exact False.elim (hy_not h4)
      have hxy : x ≠ y := fun heq ↦
        Finset.disjoint_left.mp (disjoint_openFwdArc n h₁ h₂) hy_in (heq ▸ hx_in)
      have hh1_in_xy : h₁ ∈ openFwdArc n x y := openFwdArc_crossing_left h12 hy_in hx_in
      have hh2_in_yx : h₂ ∈ openFwdArc n y x :=
        openFwdArc_crossing_left (Ne.symm h12) hx_in hy_in
      have hmin : 1 < min (η x) (η y) := by omega
      rcases hvalid.2 x y hxy hmin with ⟨_, hall⟩ | ⟨_, hall⟩
      · have := hall h₂ hh2_in_yx; omega
      · have := hall h₁ hh1_in_xy; omega
    rcases hsame_arc with hall12 | hall21
    · have hmap : levelMultisetAt h₂ H η =
          (levelMultisetAt h₁ H η).map (· + ((h₁ - h₂).val : ℝ)) := by
        dsimp only [levelMultisetAt]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun v hv ↦ ?_
        exact cutCoord_eq_add_of_mem_openFwdArc h12 (hall12 v hv)
      rw [hmap, momentInertia_map_add]
    · have hmap : levelMultisetAt h₁ H η =
          (levelMultisetAt h₂ H η).map (· + ((h₂ - h₁).val : ℝ)) := by
        dsimp only [levelMultisetAt]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun v hv ↦ ?_
        exact cutCoord_eq_add_of_mem_openFwdArc (Ne.symm h12) (hall21 v hv)
      rw [hmap, momentInertia_map_add]

/-- Moment of inertia `I_H(η)` of the level set `L_H(η)` on the cycle (`0` when no hole exists).
-/
noncomputable def levelMomentInertia {n : ℕ} (H : ℕ) (η : Fin n → ℕ) : ℝ :=
  let holes := Finset.univ.filter fun v : Fin n ↦ η v = 0
  if h : holes.Nonempty then
    momentInertia (levelMultisetAt h.choose H η)
  else 0

/-- Definitional unfolding of `levelMomentInertia`. -/
theorem levelMomentInertia_def {n : ℕ} (H : ℕ) (η : Fin n → ℕ) :
    levelMomentInertia H η =
      let holes := Finset.univ.filter fun v : Fin n ↦ η v = 0
      if h : holes.Nonempty then
        momentInertia (levelMultisetAt h.choose H η)
      else 0 := by
  dsimp only [levelMomentInertia]

/-- `0 ≤ levelMomentInertia H η` for all `H` and `η`. -/
theorem levelMomentInertia_nonneg {n : ℕ} (H : ℕ) (η : Fin n → ℕ) :
    0 ≤ levelMomentInertia H η := by
  dsimp only [levelMomentInertia]
  split_ifs
  · exact momentInertia_nonneg _
  · exact le_rfl

/-- When `levelSet H η = ∅`, `levelMomentInertia H η = 0`. -/
theorem levelMomentInertia_eq_zero_of_levelSet_empty {n : ℕ} {H : ℕ} {η : Fin n → ℕ}
    (hemp : levelSet H η = ∅) :
    levelMomentInertia H η = 0 := by
  dsimp only [levelMomentInertia]
  split_ifs
  · simp [levelMultisetAt, hemp]
  · rfl

/-- For `IsValidPileState n η`, `2 ≤ H`, and any hole `h₀` (`η h₀ = 0`),
`levelMomentInertia H η = momentInertia (levelMultisetAt h₀ H η)`. -/
theorem levelMomentInertia_eq_of_hole {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {H : ℕ} (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0) :
    levelMomentInertia H η = momentInertia (levelMultisetAt h₀ H η) := by
  have hne : (Finset.univ.filter fun v : Fin n ↦ η v = 0).Nonempty :=
    ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, hh₀⟩⟩
  dsimp only [levelMomentInertia]
  split_ifs
  exact momentInertia_levelMultisetAt_eq hvalid hH (Finset.mem_filter.mp hne.choose_spec).2 hh₀

/-- Upper bound `levelMomentInertia H η ≤ levelCount H η * (2 * n / H)^2` for `IsValidPileState n η`
and `2 ≤ H`. -/
theorem levelMomentInertia_le_of_isValidPileState {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) {H : ℕ} (hH : 2 ≤ H) :
    levelMomentInertia H η ≤ (levelCount H η : ℝ) * (2 * (n : ℝ) / (H : ℝ)) ^ 2 := by
  by_cases hemp : levelSet H η = ∅
  · rw [levelMomentInertia_eq_zero_of_levelSet_empty hemp]
    positivity
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hx₀_ge : 2 ≤ η x₀ := le_trans hH (mem_levelSet.mp hx₀)
    have hhole_pos : 0 < holeCount η := by
      rw [holeCount_eq_sum_sub_one hvalid.1]
      have h1 : η x₀ - 1 ≤ ∑ v : Fin n, (η v - 1) :=
        Finset.single_le_sum (f := fun v ↦ η v - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
      omega
    obtain ⟨h₀, hh₀_mem⟩ := Finset.card_pos.mp hhole_pos
    have hh₀ : η h₀ = 0 := (Finset.mem_filter.mp hh₀_mem).2
    rw [levelMomentInertia_eq_of_hole hvalid hH hh₀]
    set A := levelMultisetAt h₀ H η with hA_def
    have hA_ne : A ≠ 0 := by
      intro h0
      have hc : A.card = levelCount H η := by rw [hA_def]; exact card_levelMultisetAt h₀ H η
      rw [h0, Multiset.card_zero, levelCount_def] at hc
      exact hemp (Finset.card_eq_zero.mp hc.symm)
    set D : ℝ := 2 * (n : ℝ) / (H : ℝ)
    have hdiam : ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ D := by
      intro a ha b hb
      obtain ⟨va, hva, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨vb, hvb, rfl⟩ := Multiset.mem_map.mp hb
      exact le_of_lt (cor_diameter hvalid hH hh₀ hva hvb)
    rw [momentInertia_def]
    have hmap_const : ((A.map fun a ↦ (a - multisetMean A) ^ 2).map fun _ ↦ D ^ 2) =
        A.map fun _ ↦ D ^ 2 := by
      rw [Multiset.map_map]
      rfl
    calc (A.map fun a ↦ (a - multisetMean A) ^ 2).sum
        ≤ ((A.map fun a ↦ (a - multisetMean A) ^ 2).map fun _ ↦ D ^ 2).sum := by
          refine Multiset.sum_le_sum_map (fun _ ↦ D ^ 2) fun y hy ↦ ?_
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
          have hlo : ∀ b ∈ A, a - D ≤ b := fun b hb ↦ by
            have h := abs_sub_le_iff.mp (hdiam a ha b hb)
            linarith
          have hhi : ∀ b ∈ A, b ≤ a + D := fun b hb ↦ by
            have h := abs_sub_le_iff.mp (hdiam b hb a ha)
            linarith
          obtain ⟨hmean_lo, hmean_hi⟩ := multisetMean_mem_Icc hA_ne hlo hhi
          have habs : |a - multisetMean A| ≤ D := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (a - multisetMean A), sq_abs (a - multisetMean A)]
      _ = (A.map fun _ ↦ D ^ 2).sum := by rw [hmap_const]
      _ = (A.card : ℝ) * D ^ 2 := by
          induction A using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one, ih]
            ring
      _ = (levelCount H η : ℝ) * D ^ 2 := by rw [hA_def, card_levelMultisetAt]

/-- Multiset of cut coordinates of all holes `{v : Fin n | η v = 0}` after cutting the cycle at
`v₀ : Fin n`. -/
def holeMultisetAt {n : ℕ} (v₀ : Fin n) (η : Fin n → ℕ) : Multiset ℝ :=
  (Finset.univ.filter fun v ↦ η v = 0).val.map fun v ↦ (cutCoord n v₀ v : ℝ)

/-- Definitional unfolding of `holeMultisetAt`. -/
theorem holeMultisetAt_def {n : ℕ} (v₀ : Fin n) (η : Fin n → ℕ) :
    holeMultisetAt v₀ η =
      (Finset.univ.filter fun v ↦ η v = 0).val.map fun v ↦ (cutCoord n v₀ v : ℝ) := by
  dsimp only [holeMultisetAt]

/-- Cardinality of `holeMultisetAt v₀ η` equals `holeCount η`. -/
@[simp]
theorem card_holeMultisetAt {n : ℕ} (v₀ : Fin n) (η : Fin n → ℕ) :
    (holeMultisetAt v₀ η).card = holeCount η := by
  rw [holeCount_def]
  dsimp only [holeMultisetAt]
  rw [Multiset.card_map, Finset.card_def]

/-- For `IsValidPileState n η`, `momentInertia (holeMultisetAt v₀ η)` is independent of the chosen
reference vertex `v₀` of height at least `2`. -/
theorem momentInertia_holeMultisetAt_eq {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) {v₁ v₂ : Fin n} (hv₁ : 2 ≤ η v₁) (hv₂ : 2 ≤ η v₂) :
    momentInertia (holeMultisetAt v₁ η) = momentInertia (holeMultisetAt v₂ η) := by
  by_cases h12 : v₁ = v₂
  · subst v₁; rfl
  · have hmin : 1 < min (η v₁) (η v₂) := by omega
    rcases hvalid.2 v₁ v₂ h12 hmin with ⟨_, hall⟩ | ⟨_, hall⟩
    · have hmap : holeMultisetAt v₂ η =
          (holeMultisetAt v₁ η).map (· + ((v₁ - v₂).val : ℝ)) := by
        dsimp only [holeMultisetAt]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun h hh ↦ ?_
        have hh_mem : h ∈ Finset.univ.filter fun v : Fin n ↦ η v = 0 := hh
        have hh0 : η h = 0 := (Finset.mem_filter.mp hh_mem).2
        have hh1 : h ≠ v₁ := fun heq ↦ by rw [heq] at hh0; omega
        have hh2 : h ≠ v₂ := fun heq ↦ by rw [heq] at hh0; omega
        have h_in : h ∈ openFwdArc n v₁ v₂ := by
          rcases mem_openFwdArc_or_swap h12 h with h1 | h2 | h3 | h4
          · exact False.elim (hh1 h1)
          · exact h2
          · exact False.elim (hh2 h3)
          · have := hall h h4; omega
        exact cutCoord_eq_add_of_mem_openFwdArc h12 h_in
      rw [hmap, momentInertia_map_add]
    · have hmap : holeMultisetAt v₁ η =
          (holeMultisetAt v₂ η).map (· + ((v₂ - v₁).val : ℝ)) := by
        dsimp only [holeMultisetAt]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun h hh ↦ ?_
        have hh_mem : h ∈ Finset.univ.filter fun v : Fin n ↦ η v = 0 := hh
        have hh0 : η h = 0 := (Finset.mem_filter.mp hh_mem).2
        have hh1 : h ≠ v₁ := fun heq ↦ by rw [heq] at hh0; omega
        have hh2 : h ≠ v₂ := fun heq ↦ by rw [heq] at hh0; omega
        have h_in : h ∈ openFwdArc n v₂ v₁ := by
          rcases mem_openFwdArc_or_swap h12 h with h1 | h2 | h3 | h4
          · exact False.elim (hh1 h1)
          · have := hall h h2; omega
          · exact False.elim (hh2 h3)
          · exact h4
        exact cutCoord_eq_add_of_mem_openFwdArc (Ne.symm h12) h_in
      rw [hmap, momentInertia_map_add]

/-- Moment of inertia `I_0(η)` of the hole set on the cycle (`0` when no vertex has height `≥ 2`).
-/
noncomputable def holeMomentInertia {n : ℕ} (η : Fin n → ℕ) : ℝ :=
  let high := Finset.univ.filter fun v : Fin n ↦ 2 ≤ η v
  if h : high.Nonempty then
    momentInertia (holeMultisetAt h.choose η)
  else 0

/-- Definitional unfolding of `holeMomentInertia`. -/
theorem holeMomentInertia_def {n : ℕ} (η : Fin n → ℕ) :
    holeMomentInertia η =
      let high := Finset.univ.filter fun v : Fin n ↦ 2 ≤ η v
      if h : high.Nonempty then
        momentInertia (holeMultisetAt h.choose η)
      else 0 := by
  dsimp only [holeMomentInertia]

/-- `0 ≤ holeMomentInertia η` for all `η`. -/
theorem holeMomentInertia_nonneg {n : ℕ} (η : Fin n → ℕ) : 0 ≤ holeMomentInertia η := by
  dsimp only [holeMomentInertia]
  split_ifs
  · exact momentInertia_nonneg _
  · exact le_rfl

/-- When `holeCount η ≤ 1`, `holeMomentInertia η = 0`. -/
theorem holeMomentInertia_eq_zero_of_holeCount_le_one {n : ℕ} {η : Fin n → ℕ}
    (hle : holeCount η ≤ 1) :
    holeMomentInertia η = 0 := by
  dsimp only [holeMomentInertia]
  split_ifs with h
  · have hcard : (holeMultisetAt h.choose η).card ≤ 1 := by
      rw [card_holeMultisetAt]; exact hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · rw [Multiset.card_eq_zero.mp hc0, momentInertia_zero]
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
      rw [ha, momentInertia_singleton]
  · rfl

/-- For `IsValidPileState n η` and any `v₀ : Fin n` with `2 ≤ η v₀`,
`holeMomentInertia η = momentInertia (holeMultisetAt v₀ η)`. -/
theorem holeMomentInertia_eq_of_ge_two {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) {v₀ : Fin n} (hv₀ : 2 ≤ η v₀) :
    holeMomentInertia η = momentInertia (holeMultisetAt v₀ η) := by
  have hne : (Finset.univ.filter fun v : Fin n ↦ 2 ≤ η v).Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  dsimp only [holeMomentInertia]
  split_ifs
  exact momentInertia_holeMultisetAt_eq hvalid (Finset.mem_filter.mp hne.choose_spec).2 hv₀

/-- Crude global bound `holeMomentInertia η ≤ n ^ 3` for any `η : Fin n → ℕ`. -/
theorem holeMomentInertia_le_cube {n : ℕ} (η : Fin n → ℕ) :
    holeMomentInertia η ≤ (n : ℝ) ^ 3 := by
  dsimp only [holeMomentInertia]
  split_ifs with h
  · set A := holeMultisetAt h.choose η with hA_def
    by_cases hA : A = 0
    · rw [hA, momentInertia_zero]; positivity
    · have hlo : ∀ a ∈ A, (0 : ℝ) ≤ a := fun a ha ↦ by
        obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.cast_nonneg _
      have hhi : ∀ a ∈ A, a ≤ (n : ℝ) := fun a ha ↦ by
        obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
        exact le_of_lt (Nat.cast_lt.mpr (cutCoord_lt n h.choose v))
      obtain ⟨hmean_lo, hmean_hi⟩ := multisetMean_mem_Icc hA hlo hhi
      have hcard_le : (A.card : ℝ) ≤ (n : ℝ) := by
        rw [hA_def, card_holeMultisetAt]
        exact Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (by simp))
      rw [momentInertia_def]
      have hmap_const : ((A.map fun a ↦ (a - multisetMean A) ^ 2).map fun _ ↦ (n : ℝ) ^ 2) =
          A.map fun _ ↦ (n : ℝ) ^ 2 := by
        rw [Multiset.map_map]
        rfl
      calc (A.map fun a ↦ (a - multisetMean A) ^ 2).sum
          ≤ ((A.map fun a ↦ (a - multisetMean A) ^ 2).map fun _ ↦ (n : ℝ) ^ 2).sum := by
            refine Multiset.sum_le_sum_map (fun _ ↦ (n : ℝ) ^ 2) fun y hy ↦ ?_
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
            have ha0 := hlo a ha
            have han := hhi a ha
            have habs : |a - multisetMean A| ≤ (n : ℝ) :=
              abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
            nlinarith [abs_nonneg (a - multisetMean A), sq_abs (a - multisetMean A)]
        _ = (A.map fun _ ↦ (n : ℝ) ^ 2).sum := by rw [hmap_const]
        _ = (A.card : ℝ) * (n : ℝ) ^ 2 := by
            induction A using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
                Nat.cast_one, ih]
              ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := by nlinarith
        _ = (n : ℝ) ^ 3 := by ring
  · positivity

/-- Single-hole structure lemma (`M_0 = 1`): whenever `totalParticles η = n` and `holeCount η = 1`,
there exist unique distinct vertices `u ≠ v` with `η u = 0`, `η v = 2`, and `η z = 1` for all
`z ∉ {u, v}`. -/
theorem exists_unique_hole_and_two_of_holeCount_eq_one {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) (hhole : holeCount η = 1) :
    ∃ u v : Fin n, u ≠ v ∧ η u = 0 ∧ η v = 2 ∧ ∀ z : Fin n, z ≠ u → z ≠ v → η z = 1 := by
  rw [holeCount_def] at hhole
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hhole
  have hu0 : η u = 0 := by
    have hmem : u ∈ Finset.univ.filter fun x : Fin n ↦ η x = 0 := by rw [hu_eq]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hpos_of_ne : ∀ z : Fin n, z ≠ u → 1 ≤ η z := by
    intro z hzu
    by_contra hlt
    have hz0 : η z = 0 := by omega
    have hmem : z ∈ Finset.univ.filter fun x : Fin n ↦ η x = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz0⟩
    rw [hu_eq, Finset.mem_singleton] at hmem
    exact hzu hmem
  have hsum1 : ∑ z : Fin n, (η z - 1) = 1 := by
    rw [← holeCount_eq_sum_sub_one hmass, holeCount_def]
    exact hhole
  have hsum_erase_u : ∑ z ∈ Finset.univ.erase u, (η z - 1) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun z ↦ η z - 1) (Finset.mem_univ u), hu0] at hsum1
    simpa using hsum1
  have hex_v : ∃ v ∈ Finset.univ.erase u, 2 ≤ η v := by
    by_contra hall_le
    push Not at hall_le
    have hzero : ∑ z ∈ Finset.univ.erase u, (η z - 1) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by have := hall_le z hz; omega
    omega
  obtain ⟨v, hv_mem, hv2⟩ := hex_v
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv_mem
  have hsum_erase_uv :
      (η v - 1) + ∑ z ∈ (Finset.univ.erase u).erase v, (η z - 1) = 1 := by
    rw [Finset.add_sum_erase (Finset.univ.erase u) (fun z ↦ η z - 1) hv_mem]
    exact hsum_erase_u
  have hv_eq : η v = 2 := by omega
  have hrest_zero : ∑ z ∈ (Finset.univ.erase u).erase v, (η z - 1) = 0 := by omega
  refine ⟨u, v, hvu.symm, hu0, hv_eq, fun z hzu hzv ↦ ?_⟩
  have hz_mem : z ∈ (Finset.univ.erase u).erase v :=
    Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
  have hterm : η z - 1 = 0 :=
    (Finset.sum_eq_zero_iff.mp hrest_zero) z hz_mem
  have hz1 : 1 ≤ η z := hpos_of_ne z hzu
  omega

end CutMoments

end Papers.arxiv_2606_08581
