module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2610_09565.DynamicColoring
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fin.VecNotation

/-!
# Exceptional Claw-Free Cubic Graphs and Small Diamond Insertions

This module formalizes the four exceptional Hamiltonian claw-free cubic graphs satisfying
$\chi_3^d(G) = 6$, proves that they are pairwise non-isomorphic, and proves that inserting one
diamond into the triangular prism $C_3 \square K_2$ or inserting two diamonds into inter-triangle
edges of $X_{12}$ yields a graph with $\chi_3^d \le 5$.

## Main declarations

- **Diamond insertion**: `insertDiamond`, `insertDiamondSymmIso`, `insertDiamondIso`,
  `insertDiamondSeriesLeftRightIso`, `insertDiamondTwoDisjointCommIso`,
  `insertDiamond_isRegularOfDegree_three`, `insertDiamond_isClawFree`,
  `insertDiamond_isHamiltonian`, `isDynamicColoring_insertDiamond`,
  `dynamicColorable_insertDiamond`, `dynamicChromaticNumber_insertDiamond_le`.
- **Triangular prism $C_3 \square K_2$**: `triangularPrism`, `triangularPrism_def`,
  `triangularPrism_adj`, `isRegularOfDegree_three_triangularPrism`, `isClawFree_triangularPrism`,
  `isHamiltonian_triangularPrism`, `square_triangularPrism`,
  `not_dynamicColorable_triangularPrism_three_five`, `dynamicChromaticNumber_triangularPrism`.
- **Graph $X_{12}$**: `graphX12`, `graphX12InterEdges`, `isRegularOfDegree_three_graphX12`,
  `isClawFree_graphX12`, `isHamiltonian_graphX12`, `not_dynamicColorable_graphX12_three_five`,
  `dynamicChromaticNumber_graphX12`.
- **Graphs $X_{16}^1$ and $X_{16}^2$**: `graphX16One`, `graphX16Two`,
  `isRegularOfDegree_three_graphX16One`, `isRegularOfDegree_three_graphX16Two`,
  `isClawFree_graphX16One`, `isClawFree_graphX16Two`, `isHamiltonian_graphX16One`,
  `isHamiltonian_graphX16Two`, `insertDiamond_graphX12_iso`,
  `isEmpty_iso_graphX16One_graphX16Two`, `not_dynamicColorable_graphX16One_three_five`,
  `dynamicChromaticNumber_graphX16One`, `not_dynamicColorable_graphX16Two_three_five`,
  `dynamicChromaticNumber_graphX16Two`.
- **Small diamond insertions**: `prismOneDiamond`,
  `dynamicChromaticNumber_prismOneDiamond_le_five`,
  `dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five`,
  `graphX12TwoDiamondsE0E0`, `graphX12TwoDiamondsE0E1`, `graphX12TwoDiamondsE0E2`,
  `graphX12TwoDiamondsE0E4`, `graphX12TwoDiamondsE1E1`, `graphX12TwoDiamondsE1E3`,
  `dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five`,
  `dynamicChromaticNumber_insertTwoDiamonds_graphX12_distinct_le_five`.

## Source correspondence

Corresponds to `sections/cubic.tex` (lines 266–317, 461–463),
`sections/appendix.tex` (lines 1–53), and
`Figures/fig-X12-two-diamonds.tex`:
- `sections/cubic.tex` lines 266–274: `triangularPrism`, `square_triangularPrism`,
  `dynamicChromaticNumber_triangularPrism`.
- `sections/cubic.tex` lines 288–294 & `sections/appendix.tex` lines 31–38: `graphX12`,
  `graphX16One`, `graphX16Two`.
- `sections/cubic.tex` lines 296–303,
  `sections/appendix.tex` lines 9–50, and `Figures/fig-X12-two-diamonds.tex`:
  `dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five`,
  `dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five`,
  `dynamicChromaticNumber_insertTwoDiamonds_graphX12_distinct_le_five`.
- `sections/cubic.tex` lines 461–463: `dynamicChromaticNumber_graphX12`,
  `dynamicChromaticNumber_graphX16One`, `dynamicChromaticNumber_graphX16Two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

/-! ### 1. Diamond Insertion and Isomorphism Utilities -/

section IsomorphismUtils

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isRegularOfDegree_of_iso (e : G ≃g H) {d : ℕ} [G.LocallyFinite] [H.LocallyFinite]
    (hG : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := fun w ↦ by
  have heq : H.degree w = G.degree (e.symm w) := by
    rw [← H.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.symm.mapNeighborSet w)
  rw [heq]
  exact hG (e.symm w)

private lemma isHamiltonian_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (hG : G.IsHamiltonian) : H.IsHamiltonian := fun hW ↦ by
  have hcard : Fintype.card V ≠ 1 := fun h ↦ hW (e.card_eq.symm.trans h)
  obtain ⟨a, p, hp⟩ := hG hcard
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private lemma isDynamicColoring_of_iso {r : ℕ} {α : Type*} (e : G ≃g H) {c : V → α}
    (hc : IsDynamicColoring G r c) : IsDynamicColoring H r (c ∘ e.symm) :=
  (isDynamicColoring_comp_iso_iff e.symm).mpr hc

private lemma dynamicChromaticNumber_le_of_iso (e : G ≃g H) {r k : ℕ}
    (hk : dynamicChromaticNumber G r ≤ k) : dynamicChromaticNumber H r ≤ k := by
  rwa [← dynamicChromaticNumber_congr e r]

private lemma dynamicChromaticNumber_le_of_iso_symm (e : G ≃g H) {r k : ℕ}
    (hk : dynamicChromaticNumber H r ≤ k) : dynamicChromaticNumber G r ≤ k :=
  dynamicChromaticNumber_le_of_iso e.symm hk

end IsomorphismUtils

section DiamondInsertion

variable {V W : Type*}

/-- Insert a diamond `K₄ - e` (`diamondGraph` on `Fin 4`) into a graph `G` along the oriented
pair `(u, v)`, deleting `{u, v}` from `G` and joining `u` to `0` (`p`) and `v` to `3` (`q`). -/
def insertDiamond (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ ¬ (x = u ∧ y = v ∨ x = v ∧ y = u)
    | .inr a, .inr b => diamondGraph.Adj a b
    | .inl x, .inr a => (x = u ∧ a = 0) ∨ (x = v ∧ a = 3)
    | .inr a, .inl x => (x = u ∧ a = 0) ∨ (x = v ∧ a = 3)
  symm := ⟨fun a b hab ↦ by
    cases a <;> cases b <;> simp only at hab ⊢
    · exact ⟨hab.1.symm, fun h ↦ hab.2 (h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
        (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩))⟩
    · exact hab
    · exact hab
    · exact hab.symm⟩
  loopless := ⟨fun a ha ↦ by
    cases a with
    | inl x => exact G.loopless.irrefl x ha.1
    | inr a => exact diamondGraph.loopless.irrefl a ha⟩

instance instDecidableRelInsertDiamond (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) : DecidableRel (insertDiamond G u v).Adj
  | .inl x, .inl y =>
      inferInstanceAs (Decidable (G.Adj x y ∧ ¬ (x = u ∧ y = v ∨ x = v ∧ y = u)))
  | .inr a, .inr b => inferInstanceAs (Decidable (diamondGraph.Adj a b))
  | .inl x, .inr a => inferInstanceAs (Decidable ((x = u ∧ a = 0) ∨ (x = v ∧ a = 3)))
  | .inr a, .inl x => inferInstanceAs (Decidable ((x = u ∧ a = 0) ∨ (x = v ∧ a = 3)))

/-- Definitional expansion of `insertDiamond`. -/
theorem insertDiamond_def (G : SimpleGraph V) (u v : V) :
    insertDiamond G u v =
      { Adj := fun
          | .inl x, .inl y => G.Adj x y ∧ ¬ (x = u ∧ y = v ∨ x = v ∧ y = u)
          | .inr a, .inr b => diamondGraph.Adj a b
          | .inl x, .inr a => (x = u ∧ a = 0) ∨ (x = v ∧ a = 3)
          | .inr a, .inl x => (x = u ∧ a = 0) ∨ (x = v ∧ a = 3)
        symm := (insertDiamond G u v).symm
        loopless := (insertDiamond G u v).loopless } :=
  rfl

@[simp, grind =]
lemma insertDiamond_adj_inl_inl (G : SimpleGraph V) (u v x y : V) :
    (insertDiamond G u v).Adj (.inl x) (.inl y) ↔
      G.Adj x y ∧ ¬ (x = u ∧ y = v ∨ x = v ∧ y = u) :=
  Iff.rfl

@[simp, grind =]
lemma insertDiamond_adj_inr_inr (G : SimpleGraph V) (u v : V) (a b : Fin 4) :
    (insertDiamond G u v).Adj (.inr a) (.inr b) ↔ diamondGraph.Adj a b :=
  Iff.rfl

@[simp, grind =]
lemma insertDiamond_adj_inl_inr (G : SimpleGraph V) (u v x : V) (a : Fin 4) :
    (insertDiamond G u v).Adj (.inl x) (.inr a) ↔ (x = u ∧ a = 0) ∨ (x = v ∧ a = 3) :=
  Iff.rfl

@[simp, grind =]
lemma insertDiamond_adj_inr_inl (G : SimpleGraph V) (u v : V) (a : Fin 4) (x : V) :
    (insertDiamond G u v).Adj (.inr a) (.inl x) ↔ (x = u ∧ a = 0) ∨ (x = v ∧ a = 3) :=
  Iff.rfl

private lemma fin4SwapZeroThree_diamondGraph {a b : Fin 4} :
    diamondGraph.Adj (![3, 1, 2, 0] a) (![3, 1, 2, 0] b) ↔ diamondGraph.Adj a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Reversing the endpoint pair `(u, v)` to `(v, u)` yields an isomorphic diamond insertion. -/
def insertDiamondSymmIso (G : SimpleGraph V) (u v : V) :
    insertDiamond G u v ≃g insertDiamond G v u where
  toEquiv := Equiv.sumCongr (Equiv.refl V)
    ⟨![3, 1, 2, 0], ![3, 1, 2, 0], fun a ↦ by fin_cases a <;> rfl, fun a ↦ by fin_cases a <;> rfl⟩
  map_rel_iff' := by
    intro a b
    cases a <;> cases b
    · simp [or_comm]
    · rename_i d; fin_cases d <;> simp [or_comm]
    · rename_i d _; fin_cases d <;> simp [or_comm]
    · exact fin4SwapZeroThree_diamondGraph

/-- Graph isomorphisms commute with `insertDiamond`. -/
def insertDiamondIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    insertDiamond G u v ≃g insertDiamond H (e u) (e v) where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin 4))
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [e.map_adj_iff]

/-- Inserting a second diamond at the left endpoint `(.inl u, .inr 0)` vs the right endpoint
`(.inr 3, .inl v)` of the first diamond produces isomorphic graphs. -/
def insertDiamondSeriesLeftRightIso (G : SimpleGraph V) (u v : V) :
    insertDiamond (insertDiamond G u v) (.inl u) (.inr 0) ≃g
      insertDiamond (insertDiamond G u v) (.inr 3) (.inl v) where
  toEquiv :=
    { toFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr a) => .inr a
        | .inr b => .inl (.inr b)
      invFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr b) => .inr b
        | .inr a => .inl (.inr a)
      left_inv := fun x ↦ by rcases x with (x | a) | b <;> rfl
      right_inv := fun x ↦ by rcases x with (x | b) | a <;> rfl }
  map_rel_iff' := by
    intro a b
    rcases a with (x | d1) | d2 <;> rcases b with (y | e1) | e2
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inl, Sum.inl.injEq, reduceCtorEq,
        and_false, false_and, or_self, not_false_eq_true, and_true]
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inr, insertDiamond_adj_inl_inl,
        Sum.inl.injEq, reduceCtorEq, false_and, and_false]; fin_cases e1 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inl, insertDiamond_adj_inl_inr,
        Sum.inl.injEq, reduceCtorEq, false_and, and_false]; fin_cases e2 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inr_inl, insertDiamond_adj_inl_inl,
        Sum.inl.injEq, reduceCtorEq, false_and, and_false]; fin_cases d1 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inr_inr, insertDiamond_adj_inl_inl,
        Sum.inr.injEq]; fin_cases d1 <;> fin_cases e1 <;> simp [diamondGraph_adj]
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inr_inl, insertDiamond_adj_inl_inr,
        Sum.inr.injEq, reduceCtorEq, false_and]; fin_cases d1 <;> fin_cases e2 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inl, insertDiamond_adj_inr_inl,
        Sum.inl.injEq, reduceCtorEq, false_and, and_false]; fin_cases d2 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inr, insertDiamond_adj_inr_inl,
        Sum.inr.injEq, reduceCtorEq, false_and]; fin_cases d2 <;> fin_cases e1 <;> simp
    · simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inl, insertDiamond_adj_inr_inr,
        Sum.inr.injEq]; fin_cases d2 <;> fin_cases e2 <;> simp [diamondGraph_adj]

/-- Inserting two diamonds at pairs `(u₁, v₁)` and `(u₂, v₂)` commutes up to graph isomorphism. -/
def insertDiamondTwoDisjointCommIso (G : SimpleGraph V) (u₁ v₁ u₂ v₂ : V) :
    insertDiamond (insertDiamond G u₁ v₁) (.inl u₂) (.inl v₂) ≃g
      insertDiamond (insertDiamond G u₂ v₂) (.inl u₁) (.inl v₁) where
  toEquiv :=
    { toFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr a) => .inr a
        | .inr b => .inl (.inr b)
      invFun := fun
        | .inl (.inl x) => .inl (.inl x)
        | .inl (.inr b) => .inr b
        | .inr a => .inl (.inr a)
      left_inv := fun x ↦ by rcases x with (x | a) | b <;> rfl
      right_inv := fun x ↦ by rcases x with (x | b) | a <;> rfl }
  map_rel_iff' := by
    intro a b
    rcases a with (x | d1) | d2 <;> rcases b with (y | e1) | e2 <;>
      simp only [Equiv.coe_fn_mk, insertDiamond_adj_inl_inl, insertDiamond_adj_inl_inr,
        insertDiamond_adj_inr_inl, insertDiamond_adj_inr_inr, Sum.inl.injEq, reduceCtorEq,
        false_and, and_false, or_self, not_false_eq_true, and_true]
    · tauto

private def insertDiamondNbrs [DecidableEq V] (nbrs : V → List V) (u v : V) :
    V ⊕ Fin 4 → List (V ⊕ Fin 4)
  | .inl w =>
      ((nbrs w).filter (fun z ↦ !decide (w = u ∧ z = v ∨ w = v ∧ z = u))).map .inl ++
        (if w = u then [.inr 0] else []) ++ (if w = v then [.inr 3] else [])
  | .inr 0 => [.inl u, .inr 1, .inr 2]
  | .inr 1 => [.inr 0, .inr 2, .inr 3]
  | .inr 2 => [.inr 0, .inr 1, .inr 3]
  | .inr 3 => [.inl v, .inr 1, .inr 2]

private lemma insertDiamond_adj_iff_mem_nbrs [DecidableEq V] {G : SimpleGraph V}
    {nbrs : V → List V} (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x) (u v : V) :
    ∀ x y : V ⊕ Fin 4, (insertDiamond G u v).Adj x y ↔ y ∈ insertDiamondNbrs nbrs u v x := by
  intro x y
  cases x with
  | inl w =>
    cases y with
    | inl z =>
      simp only [insertDiamond_adj_inl_inl, insertDiamondNbrs, List.mem_append, List.mem_map,
        List.mem_filter, Sum.inl.injEq, exists_eq_right, Bool.not_eq_true', decide_eq_false_iff_not,
        ← hnbr]
      constructor
      · intro h
        exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact h
        · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp at h
    | inr d =>
      fin_cases d <;> simp [insertDiamondNbrs]
  | inr a =>
    fin_cases a <;> cases y with
    | inl z => simp [insertDiamondNbrs]
    | inr d => fin_cases d <;> simp [insertDiamondNbrs, diamondGraph_adj]

private lemma insertDiamondNbrs_nodup [DecidableEq V] {nbrs : V → List V}
    (hnd : ∀ x : V, (nbrs x).Nodup) (u v : V) :
    ∀ x : V ⊕ Fin 4, (insertDiamondNbrs nbrs u v x).Nodup := by
  intro x
  cases x with
  | inl w =>
    simp only [insertDiamondNbrs]
    have h1 : (((nbrs w).filter (fun z ↦ !decide (w = u ∧ z = v ∨ w = v ∧ z = u))).map
        (Sum.inl : V → V ⊕ Fin 4)).Nodup :=
      ((hnd w).filter _).map Sum.inl_injective
    refine ((h1.append (by split_ifs <;> simp) ?_).append (by split_ifs <;> simp) ?_)
    · intro a ha ha2
      rcases List.mem_map.mp ha with ⟨z, _, rfl⟩
      split_ifs at ha2 <;> simp at ha2
    · intro a ha ha3
      split_ifs at ha3
      · simp only [List.mem_singleton] at ha3; subst ha3
        simp only [List.mem_append, List.mem_map] at ha
        rcases ha with ⟨_, _, hz⟩ | ha2 <;> [simp at hz; (split_ifs at ha2 <;> simp at ha2)]
      · simp at ha3
  | inr a => fin_cases a <;> simp [insertDiamondNbrs]

private lemma insertDiamondNbrs_length [DecidableEq V] {G : SimpleGraph V} {nbrs : V → List V}
    (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x) (hnd : ∀ x : V, (nbrs x).Nodup)
    (hlen : ∀ x : V, (nbrs x).length = 3) {u v : V} (huv : G.Adj u v) :
    ∀ x : V ⊕ Fin 4, (insertDiamondNbrs nbrs u v x).length = 3 := by
  intro x
  have hne : u ≠ v := huv.ne
  have hfilt_len : ∀ {a b : V} (hne' : a ≠ b) (hb : b ∈ nbrs a),
      ((nbrs a).filter (fun z ↦ !decide (a = a ∧ z = b ∨ a = b ∧ z = a))).length = 2 := by
    intro a b hne' hb
    have hf : (nbrs a).filter (fun z ↦ !decide (a = a ∧ z = b ∨ a = b ∧ z = a)) =
        (nbrs a).erase b := by
      rw [(hnd a).erase_eq_filter]
      exact List.filter_congr fun z _ ↦ by by_cases hzb : z = b <;> simp [hzb, hne']
    rw [hf, List.length_erase_of_mem hb, hlen a]
  cases x with
  | inl w =>
    simp only [insertDiamondNbrs, List.length_append, List.length_map]
    by_cases hwu : w = u <;> by_cases hwv : w = v
    · exact absurd (hwu.symm.trans hwv) hne
    · subst hwu; rw [hfilt_len hne ((hnbr w v).mp huv)]; simp [hwv]
    · subst hwv
      have hcomm : (nbrs w).filter (fun z ↦ !decide (w = u ∧ z = w ∨ w = w ∧ z = u)) =
          (nbrs w).filter (fun z ↦ !decide (w = w ∧ z = u ∨ w = u ∧ z = w)) :=
        List.filter_congr fun z _ ↦ by simp [or_comm]
      rw [hcomm, hfilt_len hne.symm ((hnbr w u).mp huv.symm)]; simp [hwu]
    · have hf : (nbrs w).filter (fun z ↦ !decide (w = u ∧ z = v ∨ w = v ∧ z = u)) = nbrs w :=
        List.filter_eq_self.mpr fun z _ ↦ by simp [hwu, hwv]
      rw [hf, hlen w]; simp [hwu, hwv]
  | inr a => fin_cases a <;> rfl

private lemma isRegularOfDegree_three_of_nbrs {G : SimpleGraph V}
    [G.LocallyFinite] {nbrs : V → List V} (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x)
    (hnd : ∀ x : V, (nbrs x).Nodup) (hlen : ∀ x : V, (nbrs x).length = 3) :
    G.IsRegularOfDegree 3 := fun v ↦ by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hfin : G.neighborFinset v = (nbrs v).toFinset := by
    ext w
    rw [G.mem_neighborFinset, List.mem_toFinset, hnbr v w]
  rw [hfin, List.toFinset_card_of_nodup (hnd v), hlen v]

private lemma isDynamicColoring_three_of_nbrs {G : SimpleGraph V} [G.LocallyFinite]
    {nbrs : V → List V} (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x)
    (hnd : ∀ x : V, (nbrs x).Nodup) (hlen : ∀ x : V, (nbrs x).length = 3) {α : Type*}
    {c : V → α} (hc : ∀ x : V, (∀ y ∈ nbrs x, c x ≠ c y) ∧ ((nbrs x).map c).Nodup) :
    IsDynamicColoring G 3 c := by
  classical
  have hreg : G.IsRegularOfDegree 3 :=
    isRegularOfDegree_three_of_nbrs hnbr hnd hlen
  rw [isDynamicColoring_iff_finset]
  refine ⟨fun u v huv ↦ (hc u).1 v ((hnbr u v).mp huv), fun v ↦ ?_⟩
  rw [hreg v, min_self]
  have hfin : G.neighborFinset v = (nbrs v).toFinset := by
    ext w
    rw [G.mem_neighborFinset, List.mem_toFinset, hnbr v w]
  rw [hfin]
  have hmap : (nbrs v).toFinset.image c = ((nbrs v).map c).toFinset := by
    ext a
    simp
  rw [hmap, List.toFinset_card_of_nodup (hc v).2, List.length_map, hlen v]

private lemma insertDiamond_degree_inl_left {G : SimpleGraph V} [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) [(insertDiamond G u v).LocallyFinite] :
    (insertDiamond G u v).degree (.inl u) = G.degree u := by
  classical
  have hne : u ≠ v := huv.ne
  have hset : (insertDiamond G u v).neighborFinset (.inl u) =
      ((G.neighborFinset u).erase v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {.inr 0} := by
    ext y
    cases y with
    | inl z =>
      simp only [mem_neighborFinset, insertDiamond_adj_inl_inl, Finset.mem_union, Finset.mem_map,
        Finset.mem_erase, Function.Embedding.coeFn_mk, Sum.inl.injEq, Finset.mem_singleton,
        reduceCtorEq, or_false]
      refine ⟨fun ⟨hwz, hnot⟩ ↦ ⟨z, ⟨fun hzv ↦ hnot (Or.inl (by simp [hzv])), hwz⟩, rfl⟩, ?_⟩
      rintro ⟨a, ⟨hav, hwa⟩, haz⟩
      subst a
      exact ⟨hwa, fun h ↦ h.elim (fun h1 ↦ hav h1.2) (fun h1 ↦ hne h1.1)⟩
    | inr d => simp [hne]
  rw [← (insertDiamond G u v).card_neighborFinset_eq_degree, hset,
    Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Finset.card_map,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    G.card_neighborFinset_eq_degree u]
  have hpos : 0 < (G.neighborFinset u).card :=
    Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  rw [G.card_neighborFinset_eq_degree u] at hpos
  omega

private lemma insertDiamond_degree_inl {G : SimpleGraph V} [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) [(insertDiamond G u v).LocallyFinite] (w : V) :
    (insertDiamond G u v).degree (.inl w) = G.degree w := by
  classical
  rcases eq_or_ne w u with rfl | hwu
  · exact insertDiamond_degree_inl_left huv
  · rcases eq_or_ne v w with rfl | hvw
    · let instLF : (insertDiamond G v u).LocallyFinite := fun x ↦
        Fintype.ofEquiv _ ((insertDiamondSymmIso G u v).symm.mapNeighborSet x).symm
      have heq : (insertDiamond G u v).degree (.inl v) =
          @SimpleGraph.degree _ (insertDiamond G v u) (.inl v) (instLF (.inl v)) := by
        rw [← (insertDiamond G u v).card_neighborSet_eq_degree,
          ← @SimpleGraph.card_neighborSet_eq_degree _ (insertDiamond G v u) (.inl v)
            (instLF (.inl v))]
        exact Fintype.card_congr ((insertDiamondSymmIso G u v).mapNeighborSet (.inl v))
      exact heq.trans (@insertDiamond_degree_inl_left _ G _ v u huv.symm instLF)
    · have hset : (insertDiamond G u v).neighborFinset (.inl w) =
          (G.neighborFinset w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext y; cases y <;> simp [hwu, hvw.symm]
      rw [← (insertDiamond G u v).card_neighborFinset_eq_degree, hset, Finset.card_map,
        G.card_neighborFinset_eq_degree w]

private lemma insertDiamond_degree_inr {G : SimpleGraph V} (u v : V)
    [(insertDiamond G u v).LocallyFinite] (a : Fin 4) :
    (insertDiamond G u v).degree (.inr a) = 3 := by
  classical
  have hdeg3 : ∀ {b : Fin 4} (p q r : V ⊕ Fin 4), p ≠ q → q ≠ r → p ≠ r →
      (insertDiamond G u v).neighborFinset (.inr b) = {p, q, r} →
      (insertDiamond G u v).degree (.inr b) = 3 := by
    intro b p q r hpq hqr hpr hset
    rw [← (insertDiamond G u v).card_neighborFinset_eq_degree, hset,
      Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  fin_cases a
  · exact hdeg3 (.inl u) (.inr 1) (.inr 2) (by simp) (by simp) (by simp) (by
      ext y; cases y with
      | inl z => simp [eq_comm]
      | inr d => fin_cases d <;> simp [diamondGraph_adj])
  · exact hdeg3 (.inr 0) (.inr 2) (.inr 3) (by simp) (by simp) (by simp) (by
      ext y; cases y with | inl z => simp | inr d => fin_cases d <;> simp [diamondGraph_adj])
  · exact hdeg3 (.inr 0) (.inr 1) (.inr 3) (by simp) (by simp) (by simp) (by
      ext y; cases y with | inl z => simp | inr d => fin_cases d <;> simp [diamondGraph_adj])
  · exact hdeg3 (.inl v) (.inr 1) (.inr 2) (by simp) (by simp) (by simp) (by
      ext y; cases y with
      | inl z => simp [eq_comm]
      | inr d => fin_cases d <;> simp [diamondGraph_adj])

/-- Inserting a diamond along an edge `G.Adj u v` of a `3`-regular graph preserves
`3`-regularity. -/
theorem insertDiamond_isRegularOfDegree_three {G : SimpleGraph V} [G.LocallyFinite]
    {u v : V} [(insertDiamond G u v).LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (huv : G.Adj u v) :
    (insertDiamond G u v).IsRegularOfDegree 3 := by
  intro x
  cases x with
  | inl w => exact (insertDiamond_degree_inl huv w).trans (hreg w)
  | inr a => exact insertDiamond_degree_inr u v a

private lemma indepSetFreeOn_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} {x : V} (h : G.IndepSetFreeOn (G.neighborSet x) n) :
    H.IndepSetFreeOn (H.neighborSet (e x)) n := by
  intro t ht hnt
  let t' : Finset V := t.map e.symm.toEquiv.toEmbedding
  refine h (t := t') (fun y hy ↦ ?_) ⟨fun a ha b hb hab hadj ↦ ?_, (Finset.card_map _).trans hnt.2⟩
  · rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
    simpa using e.symm.map_rel_iff.mpr (ht hw)
  · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hnt.1 ha' hb' (fun h' ↦ hab (congrArg e.symm h')) (e.symm.map_rel_iff.mp hadj)

private lemma insertDiamond_isClawFree_inl_u {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hu : G.IsClique (G.neighborSet u \ {v})) :
    (insertDiamond G u v).IndepSetFreeOn ((insertDiamond G u v).neighborSet (.inl u)) 3 := by
  let C : Fin 2 → Set (V ⊕ Fin 4) := fun | 0 => {.inr 0} | 1 => Sum.inl '' (G.neighborSet u \ {v})
  refine indepSetFreeOn_neighborSet_of_subset_iUnion_isClique (C := C) ?_ fun y hy ↦ ?_
  · intro i; fin_cases i
    · exact isClique_singleton (Sum.inr 0 : V ⊕ Fin 4)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      refine ⟨hu ha hb (fun h ↦ hab (congrArg Sum.inl h)), fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hb.2 rfl; exact ha.2 rfl]
  · cases y with
    | inl z => exact Set.mem_iUnion.mpr ⟨1, z, ⟨hy.1, fun hzv ↦ hy.2 (Or.inl ⟨rfl, hzv⟩)⟩, rfl⟩
    | inr d =>
      rcases hy with ⟨_, rfl⟩ | ⟨huv', _⟩
      · exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩
      · exact absurd huv' huv.ne

/-- Inserting a diamond along a triangle-free edge `G.Adj u v` (`∀ w, ¬ (G.Adj w u ∧ G.Adj w v)`)
preserves claw-freeness whenever the remaining neighbors of `u` (other than `v`) and of `v`
(other than `u`) form cliques in `G`. -/
theorem insertDiamond_isClawFree {G : SimpleGraph V} (hcf : G.IsClawFree) {u v : V}
    (huv : G.Adj u v) (hcommon : ∀ w, ¬ (G.Adj w u ∧ G.Adj w v))
    (hu : G.IsClique (G.neighborSet u \ {v})) (hv : G.IsClique (G.neighborSet v \ {u})) :
    (insertDiamond G u v).IsClawFree := by
  intro x
  cases x with
  | inl w =>
    by_cases hwu : w = u
    · subst w; exact insertDiamond_isClawFree_inl_u huv hu
    · by_cases hwv : w = v
      · subst w
        simpa [insertDiamondSymmIso] using indepSetFreeOn_of_iso (insertDiamondSymmIso G v u)
          (insertDiamond_isClawFree_inl_u huv.symm hv)
      · intro t ht hnt
        let t' : Finset V := t.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
        have hcard : t'.card = t.card := by
          refine Finset.card_bij (fun z _ ↦ Sum.inl z) (fun _ hz ↦ Finset.mem_preimage.mp hz)
            (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun y hy ↦ ?_)
          cases y with
          | inl z => exact ⟨z, Finset.mem_preimage.mpr hy, rfl⟩
          | inr d =>
            rcases (show (insertDiamond G u v).Adj (.inl w) (.inr d) from ht hy) with
              ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact absurd rfl hwu; exact absurd rfl hwv]
        refine hcf w (t := t') (fun _ hz ↦ (ht (Finset.mem_preimage.mp hz)).1)
          ⟨fun a ha b hb hab hadj ↦ ?_, hcard.trans hnt.2⟩
        refine hnt.1 (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
          (fun h ↦ hab (Sum.inl.inj h)) ⟨hadj, fun h ↦ ?_⟩
        have haw : G.Adj w a := (ht (Finset.mem_preimage.mp ha)).1
        have hbw : G.Adj w b := (ht (Finset.mem_preimage.mp hb)).1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact hcommon w ⟨haw, hbw⟩; exact hcommon w ⟨hbw, haw⟩]
  | inr a =>
    have hsplit : ∀ {b : Fin 4} {p : V ⊕ Fin 4} {d₁ d₂ : Fin 4}, diamondGraph.Adj d₁ d₂ →
        ((insertDiamond G u v).neighborSet (.inr b) ⊆ {p, .inr d₁, .inr d₂}) →
        (insertDiamond G u v).IndepSetFreeOn ((insertDiamond G u v).neighborSet (.inr b)) 3 := by
      intro b p d₁ d₂ hd hsub
      let C : Fin 2 → Set (V ⊕ Fin 4) := fun | 0 => {p} | 1 => {.inr d₁, .inr d₂}
      refine indepSetFreeOn_neighborSet_of_subset_iUnion_isClique (C := C) ?_ fun y hy ↦ ?_
      · intro i; fin_cases i
        · exact isClique_singleton p
        · intro x hx y hy hxy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
            | exact absurd rfl hxy | exact hd | exact hd.symm
      · rcases hsub hy with rfl | rfl | rfl <;> simp [C]
    fin_cases a
    · refine hsplit (p := .inl u) (d₁ := 1) (d₂ := 2) (by decide) fun y hy ↦ ?_
      cases y with
      | inl z =>
        rcases hy with ⟨rfl, _⟩ | ⟨_, h03⟩ <;> [exact Or.inl rfl; exact absurd h03 (by decide)]
      | inr d =>
        have hd : diamondGraph.Adj 0 d := hy
        fin_cases d <;> first | exact absurd hd (by decide) | simp
    · refine hsplit (p := .inr 3) (d₁ := 0) (d₂ := 2) (by decide) fun y hy ↦ ?_
      cases y with
      | inl z => rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      | inr d =>
        have hd : diamondGraph.Adj 1 d := hy
        fin_cases d <;> first | exact absurd hd (by decide) | simp
    · refine hsplit (p := .inr 3) (d₁ := 0) (d₂ := 1) (by decide) fun y hy ↦ ?_
      cases y with
      | inl z => rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      | inr d =>
        have hd : diamondGraph.Adj 2 d := hy
        fin_cases d <;> first | exact absurd hd (by decide) | simp
    · refine hsplit (p := .inl v) (d₁ := 1) (d₂ := 2) (by decide) fun y hy ↦ ?_
      cases y with
      | inl z => rcases hy with ⟨_, h⟩ | ⟨rfl, _⟩ <;> [exact absurd h (by decide); exact Or.inl rfl]
      | inr d =>
        have hd : diamondGraph.Adj 3 d := hy
        fin_cases d <;> first | exact absurd hd (by decide) | simp

private lemma insertDiamond_adj_of_notMem_edges {V : Type*} {G : SimpleGraph V} {u v x z : V}
    {y : V} (h : G.Adj x z) (w : G.Walk z y) (hnot : s(u, v) ∉ (Walk.cons h w).edges) :
    (insertDiamond G u v).Adj (.inl x) (.inl z) :=
  (insertDiamond_adj_inl_inl G u v x z).mpr ⟨h, fun hxy ↦ hnot (by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self
    · simp [Sym2.eq_swap])⟩

private def liftWalkWithoutEdge {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {x y : V} (w : G.Walk x y), s(u, v) ∉ w.edges →
      (insertDiamond G u v).Walk (.inl x) (.inl y)
  | _, _, .nil, _ => .nil
  | _, _, .cons h w, hnot =>
    .cons (insertDiamond_adj_of_notMem_edges h w hnot)
      (liftWalkWithoutEdge w fun hm ↦ hnot (List.mem_cons_of_mem _ hm))

private lemma support_liftWalkWithoutEdge {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {x y : V} (w : G.Walk x y) (hnot : s(u, v) ∉ w.edges),
      (liftWalkWithoutEdge w hnot).support = w.support.map Sum.inl
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hnot => by simp [liftWalkWithoutEdge, support_liftWalkWithoutEdge w]

private lemma length_liftWalkWithoutEdge {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {x y : V} (w : G.Walk x y) (hnot : s(u, v) ∉ w.edges),
      (liftWalkWithoutEdge w hnot).length = w.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hnot => by simp [liftWalkWithoutEdge, length_liftWalkWithoutEdge w]

/-- If `G` admits a Hamiltonian cycle containing the edge `s(u, v)`, then `insertDiamond G u v`
is Hamiltonian. -/
theorem insertDiamond_isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : V}
    {p : G.Walk a a} (hp : p.IsHamiltonianCycle) {u v : V} (huv : s(u, v) ∈ p.edges) :
    (insertDiamond G u v).IsHamiltonian := by
  have extract : ∀ p₀ : G.Walk u u, p₀.IsHamiltonianCycle → v = p₀.snd →
      ∃ q : G.Walk v u, q.IsHamiltonian ∧ s(u, v) ∉ q.edges := by
    intro p₀ hp₀ hsnd
    cases p₀ with
    | nil => exact absurd .nil hp₀.not_nil
    | @cons _ w _ _ q =>
      simp only [Walk.snd_cons] at hsnd; subst w
      have hnd := hp₀.isCycle.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact ⟨q, by simpa using hp₀.isHamiltonian_tail, hnd.1⟩
  have h1 : ∃ q : G.Walk v u, q.IsHamiltonian ∧ s(u, v) ∉ q.edges := by
    obtain ⟨p₁, hp₁, he₁⟩ : ∃ p₁ : G.Walk u u, p₁.IsHamiltonianCycle ∧ s(u, v) ∈ p₁.edges :=
      ⟨p.rotate u (hp.mem_support u), hp.rotate (hp.mem_support u),
        (p.rotate_edges u (hp.mem_support u)).mem_iff.mpr huv⟩
    rcases hp₁.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he₁ with
      hsnd | hpen
    · exact extract p₁ hp₁ hsnd
    · exact extract p₁.reverse hp₁.reverse (by simpa using hpen)
  obtain ⟨q, hq, hnot⟩ := h1
  let dWalk : (insertDiamond G u v).Walk (.inl u) (.inl v) :=
    .cons (v := .inr 0) (by simp) (.cons (v := .inr 1) (by simp [diamondGraph_adj])
      (.cons (v := .inr 2) (by simp [diamondGraph_adj])
        (.cons (v := .inr 3) (by simp [diamondGraph_adj]) (.cons (v := .inl v) (by simp) .nil))))
  let C : (insertDiamond G u v).Walk (.inl u) (.inl u) :=
    dWalk.append (liftWalkWithoutEdge q hnot)
  have hC_tail_path : C.tail.IsPath := by
    rw [Walk.isPath_def]
    have hsup : C.tail.support = [.inr 0, .inr 1, .inr 2, .inr 3] ++ q.support.map Sum.inl := by
      simp [C, dWalk, support_liftWalkWithoutEdge q hnot]
    rw [hsup, List.nodup_append]
    refine ⟨by simp, hq.isPath.support_nodup.map Sum.inl_injective, ?_⟩
    rintro x hx y hy rfl
    rcases List.mem_map.mp hy with ⟨w, _, hxw⟩
    rw [← hxw] at hx; simp at hx
  have hC_len : C.length = Fintype.card (V ⊕ Fin 4) := by
    have hqlen : q.length + 1 = Fintype.card V := by simpa using hq.length_support
    simp [C, dWalk, length_liftWalkWithoutEdge q hnot, Fintype.card_sum]; omega
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hC_tail_path, by
      rw [hC_len, Fintype.card_sum, Fintype.card_fin]; omega⟩, hC_len⟩).isHamiltonian

/-- Extending a `3`-dynamic coloring of a subcubic graph `G` across an inserted diamond on
`G.Adj u v` without introducing new colors (when `4 ≤ k`). -/
theorem isDynamicColoring_insertDiamond {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hk : 4 ≤ k) (hdeg : ∀ w : V, G.degree w ≤ 3) {u v : V} (huv : G.Adj u v)
    [(insertDiamond G u v).LocallyFinite] {c : V → Fin k} (hc : IsDynamicColoring G 3 c) :
    ∃ c' : V ⊕ Fin 4 → Fin k, IsDynamicColoring (insertDiamond G u v) 3 c' := by
  classical
  have hcuv : c u ≠ c v := hc.adj_ne huv
  have hrem : 2 ≤ (Finset.univ \ ({c u, c v} : Finset (Fin k))).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hcuv]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrem
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht_card
  have ha_mem := ht_sub (Finset.mem_insert_self a {b})
  have hb_mem := ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at ha_mem hb_mem
  have hau : a ≠ c u := ha_mem.1; have hav : a ≠ c v := ha_mem.2
  have hbu : b ≠ c u := hb_mem.1; have hbv : b ≠ c v := hb_mem.2
  let c' : V ⊕ Fin 4 → Fin k := fun
    | .inl w => c w | .inr 0 => c v | .inr 1 => a | .inr 2 => b | .inr 3 => c u
  refine ⟨c', ?_⟩
  have hsq : ∀ ⦃x y : V⦄, G.square.Adj x y → c x ≠ c y :=
    (isDynamicColoring_iff_square_coloring_of_forall_degree_le hdeg c).mp hc
  have hdeg' : ∀ z : V ⊕ Fin 4, (insertDiamond G u v).degree z ≤ 3 := fun z ↦ by
    cases z with
    | inl w => exact (insertDiamond_degree_inl huv w).trans_le (hdeg w)
    | inr d => exact (insertDiamond_degree_inr u v d).le
  have hc'_inr_inj : ∀ {d₁ d₂ : Fin 4}, d₁ ≠ d₂ → c' (.inr d₁) ≠ c' (.inr d₂) := by
    intro d₁ d₂ hd
    fin_cases d₁ <;> fin_cases d₂ <;> first
      | exact absurd rfl hd | exact hav | exact hav.symm | exact hbv | exact hbv.symm
      | exact hcuv | exact hcuv.symm | exact hab | exact hab.symm
      | exact hau | exact hau.symm | exact hbu | exact hbu.symm
  have h_inl_inr : ∀ (wx : V) (dy : Fin 4) (z : V ⊕ Fin 4),
      (insertDiamond G u v).Adj (.inl wx) z → (insertDiamond G u v).Adj z (.inr dy) →
      c' (.inl wx) ≠ c' (.inr dy) := by
    intro wx dy z hxz hzy
    cases z with
    | inl wz =>
      simp only [insertDiamond_adj_inl_inr] at hzy
      rcases hzy with ⟨hwz, rfl⟩ | ⟨hwz, rfl⟩
      · have hne' : wx ≠ v := fun h ↦ by subst h; exact hxz.2 (Or.inr ⟨rfl, hwz⟩)
        exact hsq ((square_adj_iff G wx v).mpr ⟨hne', Or.inr ⟨u, hwz ▸ hxz.1, huv⟩⟩)
      · have hne' : wx ≠ u := fun h ↦ by subst h; exact hxz.2 (Or.inl ⟨rfl, hwz⟩)
        exact hsq ((square_adj_iff G wx u).mpr ⟨hne', Or.inr ⟨v, hwz ▸ hxz.1, huv.symm⟩⟩)
    | inr dz =>
      simp only [insertDiamond_adj_inl_inr] at hxz
      simp only [insertDiamond_adj_inr_inr] at hzy
      rcases hxz with ⟨hwx, rfl⟩ | ⟨hwx, rfl⟩ <;> rw [hwx] <;> fin_cases dy <;> first
        | exact absurd rfl (diamondGraph.ne_of_adj hzy.symm) | exact absurd hzy (by decide)
        | exact hau.symm | exact hbu.symm | exact hav.symm | exact hbv.symm
  rw [isDynamicColoring_iff_square_coloring_of_forall_degree_le hdeg']
  intro x y hxy
  rcases (square_adj_iff _ x y).mp hxy with ⟨hne, hadj1 | ⟨z, hxz, hzy⟩⟩
  · cases x <;> cases y
    · exact hsq (G.le_square hadj1.1)
    · simp only [insertDiamond_adj_inl_inr] at hadj1
      rcases hadj1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcuv; exact hcuv.symm]
    · simp only [insertDiamond_adj_inr_inl] at hadj1
      rcases hadj1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcuv.symm; exact hcuv]
    · exact hc'_inr_inj fun h ↦ hne (congrArg Sum.inr h)
  · cases x with
    | inl wx =>
      cases y with
      | inl wy =>
        cases z with
        | inl wz => exact hsq ((square_adj_iff G wx wy).mpr
            ⟨fun h ↦ hne (congrArg Sum.inl h), Or.inr ⟨wz, hxz.1, hzy.1⟩⟩)
        | inr dz =>
          simp only [insertDiamond_adj_inl_inr] at hxz
          simp only [insertDiamond_adj_inr_inl] at hzy
          rcases hxz with ⟨hwx, rfl⟩ | ⟨hwx, rfl⟩ <;>
              rcases hzy with ⟨hwy, h0⟩ | ⟨hwy, h3⟩ <;> first
            | exact absurd (congrArg Sum.inl (hwx.trans hwy.symm)) hne
            | exact absurd h3 (by decide) | exact absurd h0 (by decide)
      | inr dy => exact h_inl_inr wx dy z hxz hzy
    | inr dx =>
      cases y with
      | inl wy => exact (h_inl_inr wy dx z hzy.symm hxz.symm).symm
      | inr dy => exact hc'_inr_inj fun h ↦ hne (congrArg Sum.inr h)

/-- Inserting a diamond along an edge of a `3`-regular graph preserves `(3, k)`-dynamic
colorability for `4 ≤ k`. -/
theorem dynamicColorable_insertDiamond {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hk : 4 ≤ k) (hdeg : ∀ w : V, G.degree w ≤ 3) {u v : V} (huv : G.Adj u v)
    [(insertDiamond G u v).LocallyFinite]
    (hc : DynamicColorable G 3 k) : DynamicColorable (insertDiamond G u v) 3 k :=
  let ⟨_, hcol⟩ := hc
  isDynamicColoring_insertDiamond hk hdeg huv hcol

/-- Inserting a diamond along an edge of a finite nonempty cubic graph does not increase the
`3`-dynamic chromatic number. -/
theorem dynamicChromaticNumber_insertDiamond_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] {u v : V} [(insertDiamond G u v).LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (huv : G.Adj u v) :
    dynamicChromaticNumber (insertDiamond G u v) 3 ≤ dynamicChromaticNumber G 3 := by
  have h4 : 4 ≤ dynamicChromaticNumber G 3 :=
    IsRegularOfDegree.add_one_le_dynamicChromaticNumber hreg
  have hc : DynamicColorable G 3 (dynamicChromaticNumber G 3) :=
    (dynamicChromaticNumber_le_iff_dynamicColorable G 3 _).mp le_rfl
  exact (dynamicChromaticNumber_le_iff_dynamicColorable _ 3 _).mpr
    (dynamicColorable_insertDiamond h4 (fun w ↦ (hreg w).le) huv hc)

end DiamondInsertion

/-! ### 2. Finite Graph Verification Helpers and Triangular Prism $C_3 \square K_2$ -/

section VerificationHelpers

variable {V W : Type*}

private lemma isClawFree_of_nbrs_le_three {G : SimpleGraph V}
    {nbrs : V → List V} (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x)
    (hlen : ∀ v : V, (nbrs v).length ≤ 3)
    (hedge : ∀ v : V, ∃ a ∈ nbrs v, ∃ b ∈ nbrs v, G.Adj a b) : G.IsClawFree := by
  classical
  intro v t ht hnt
  have hsub : t ⊆ (nbrs v).toFinset := fun x hx ↦
    List.mem_toFinset.mpr ((hnbr v x).mp (ht hx))
  have hcard : (nbrs v).toFinset.card ≤ 3 := (List.toFinset_card_le _).trans (hlen v)
  have ht3 : t.card = 3 := hnt.2
  have heq : t = (nbrs v).toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := hedge v
  exact hnt.1 (heq ▸ List.mem_toFinset.mpr ha) (heq ▸ List.mem_toFinset.mpr hb) hab.ne hab

private lemma adj_iff_map_nbrs {n : ℕ} {G : SimpleGraph V} (e : V ≃ Fin n)
    {nbrs : V → List V} (hnbr : ∀ x y : V, G.Adj x y ↔ y ∈ nbrs x) (x y : Fin n) :
    G.Adj (e.symm x) (e.symm y) ↔ y ∈ (nbrs (e.symm x)).map e := by
  rw [hnbr, List.mem_map]
  exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
    fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, e.symm_apply_apply]; exact hz⟩

private def sqNbrsOfNbrs {n : ℕ} (nbrs : Fin n → List (Fin n)) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v ↦
    v != u && (v ∈ nbrs u || (nbrs u).any fun w ↦ v ∈ nbrs w)

private lemma adj_square_of_mem_sqNbrs {n : ℕ} {G : SimpleGraph V}
    (e : V ≃ Fin n) {nbrs : Fin n → List (Fin n)}
    (hnbr : ∀ x y : Fin n, G.Adj (e.symm x) (e.symm y) ↔ y ∈ nbrs x)
    {u v : Fin n} (hmem : v ∈ sqNbrsOfNbrs nbrs u) :
    G.square.Adj (e.symm u) (e.symm v) := by
  simp only [sqNbrsOfNbrs, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.any_eq_true] at hmem
  rcases hmem with ⟨hne, huv⟩
  refine (square_adj_iff G _ _).mpr ⟨fun h ↦ hne (e.symm.injective h).symm, ?_⟩
  rcases huv with huv | ⟨w, hw1, hw2⟩
  · exact Or.inl ((hnbr u v).mpr huv)
  · exact Or.inr ⟨e.symm w, (hnbr u w).mpr hw1, (hnbr w v).mpr hw2⟩

private def initFiveCol {n : ℕ} (s : Fin 5 → Fin n) (x : Fin n) : Option (Fin 5) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).find? fun i ↦ s i == x

private def canExtendFiveCol {n : ℕ} (sq : Fin n → List (Fin n)) :
    (Fin n → Option (Fin 5)) → List (Fin n) → Bool
  | _, [] => true
  | col, v :: vs =>
    ([0, 1, 2, 3, 4] : List (Fin 5)).any fun k ↦
      ((sq v).all fun w ↦ col w != some k) &&
        canExtendFiveCol sq (fun x ↦ if x = v then some k else col x) vs

private lemma canExtendFiveCol_sound {n : ℕ} {sq : Fin n → List (Fin n)}
    {c : Fin n → Fin 5} (hc : ∀ u : Fin n, ∀ w ∈ sq u, c u ≠ c w) :
    ∀ (col : Fin n → Option (Fin 5)) (vs : List (Fin n)),
      (∀ x k, col x = some k → c x = k) → canExtendFiveCol sq col vs = true
  | _, [], _ => rfl
  | col, v :: vs, hcol => by
    simp only [canExtendFiveCol, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
      bne_iff_ne, ne_eq]
    have hmem : ∀ k : Fin 5, k ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
    refine ⟨c v, hmem (c v), ⟨fun w hw heq ↦ ?_, ?_⟩⟩
    · cases hcw : col w with
      | none => simp [hcw] at heq
      | some m =>
        rw [hcw, Option.some.injEq] at heq
        exact hc v w hw ((hcol w m hcw).trans heq).symm
    · refine canExtendFiveCol_sound hc _ vs fun x k hx ↦ ?_
      split_ifs at hx with hxv
      · exact hxv ▸ Option.some.inj hx
      · exact hcol x k hx

private lemma not_dynamicColorable_of_fiveClique {n : ℕ}
    {G : SimpleGraph V} [G.LocallyFinite] (e : V ≃ Fin n)
    (nbrs : Fin n → List (Fin n))
    (hnbr : ∀ x y : Fin n, G.Adj (e.symm x) (e.symm y) ↔ y ∈ nbrs x)
    (hdeg : ∀ x : V, G.degree x ≤ 3) (s : Fin 5 → Fin n)
    (hs : ∀ i j : Fin 5, i ≠ j → s j ∈ sqNbrsOfNbrs nbrs (s i))
    (order : List (Fin n))
    (hfalse : canExtendFiveCol (sqNbrsOfNbrs nbrs) (initFiveCol s) order = false) :
    ¬ DynamicColorable G 3 5 := by
  rintro ⟨c, hc⟩
  have hsqG := (isDynamicColoring_iff_square_coloring_of_forall_degree_le hdeg c).mp hc
  have hinj : Function.Injective (fun i ↦ c (e.symm (s i))) := fun i j hij ↦ by
    by_contra hne
    exact hsqG (adj_square_of_mem_sqNbrs e hnbr (hs i j hne)) hij
  let σ := Equiv.ofBijective (fun i ↦ c (e.symm (s i)))
    (Finite.injective_iff_bijective.mp hinj)
  let c' : Fin n → Fin 5 := fun x ↦ σ.symm (c (e.symm x))
  have hc' : ∀ u : Fin n, ∀ w ∈ sqNbrsOfNbrs nbrs u, c' u ≠ c' w := fun u w hw heq ↦
    hsqG (adj_square_of_mem_sqNbrs e hnbr hw) (σ.symm.injective heq)
  have hinit : ∀ x k, initFiveCol s x = some k → c' x = k := by
    intro x k hk
    simp only [initFiveCol, List.find?_eq_some_iff_append, beq_iff_eq] at hk
    rw [← hk.1]
    exact σ.left_inv k
  have htrue := canExtendFiveCol_sound hc' (initFiveCol s) order hinit
  rw [htrue] at hfalse
  cases hfalse

private lemma isEmpty_iso_of_card_ne [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hne : Fintype.card V ≠ Fintype.card W) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hne (Fintype.card_congr e.toEquiv)⟩

end VerificationHelpers

section TriangularPrism

/-- The **triangular prism** graph $C_3 \square K_2$ on vertex set `Fin 3 × Fin 2`. -/
def triangularPrism : SimpleGraph (Fin 3 × Fin 2) :=
  (cycleGraph 3) □ (⊤ : SimpleGraph (Fin 2))

/-- Definitional expansion of `triangularPrism`. -/
theorem triangularPrism_def :
    triangularPrism = (cycleGraph 3) □ (⊤ : SimpleGraph (Fin 2)) := rfl

/-- Adjacency characterization for `triangularPrism`. -/
@[simp, grind =]
lemma triangularPrism_adj (x y : Fin 3 × Fin 2) :
    triangularPrism.Adj x y ↔ ((cycleGraph 3).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((⊤ : SimpleGraph (Fin 2)).Adj x.2 y.2 ∧ x.1 = y.1) :=
  boxProd_adj

instance instDecidableRelTriangularPrism : DecidableRel triangularPrism.Adj := fun x y ↦
  decidable_of_iff (((cycleGraph 3).Adj x.1 y.1 ∧ x.2 = y.2) ∨
    ((⊤ : SimpleGraph (Fin 2)).Adj x.2 y.2 ∧ x.1 = y.1)) (triangularPrism_adj x y).symm

private def triangularPrismNbrs : Fin 3 × Fin 2 → List (Fin 3 × Fin 2)
  | (i, j) => [(i + 1, j), (i + 2, j), (i, 1 - j)]

private lemma triangularPrism_adj_iff_mem_nbrs (x y : Fin 3 × Fin 2) :
    triangularPrism.Adj x y ↔ y ∈ triangularPrismNbrs x := by
  rcases x with ⟨i, j⟩; rcases y with ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide

/-- The triangular prism $C_3 \square K_2$ is `3`-regular. -/
theorem isRegularOfDegree_three_triangularPrism :
    triangularPrism.IsRegularOfDegree 3 :=
  isRegularOfDegree_three_of_nbrs triangularPrism_adj_iff_mem_nbrs
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)

/-- The triangular prism $C_3 \square K_2$ is claw-free. -/
theorem isClawFree_triangularPrism : triangularPrism.IsClawFree :=
  isClawFree_of_nbrs_le_three triangularPrism_adj_iff_mem_nbrs
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)

private def triangularPrismCycle : triangularPrism.Walk (0, 0) (0, 0) :=
  .cons (v := (1, 0)) (by decide) (.cons (v := (2, 0)) (by decide)
    (.cons (v := (2, 1)) (by decide) (.cons (v := (1, 1)) (by decide)
      (.cons (v := (0, 1)) (by decide) (.cons (v := (0, 0)) (by decide) .nil)))))

/-- The triangular prism $C_3 \square K_2$ is Hamiltonian. -/
theorem isHamiltonian_triangularPrism : triangularPrism.IsHamiltonian :=
  (show triangularPrismCycle.IsHamiltonianCycle from
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩, rfl⟩).isHamiltonian

/-- The square of the triangular prism is the complete graph $K_6$. -/
theorem square_triangularPrism : triangularPrism.square = ⊤ := by
  ext x y; rw [square_adj_iff, top_adj]
  refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩; revert x y hne; decide

/-- The triangular prism is not `(3, 5)`-dynamic colorable. -/
theorem not_dynamicColorable_triangularPrism_three_five :
    ¬ DynamicColorable triangularPrism 3 5 := by
  rintro ⟨c, hc⟩
  have hsq := (isDynamicColoring_iff_square_coloring_of_forall_degree_le
    (fun v ↦ (isRegularOfDegree_three_triangularPrism v).le) c).mp hc
  have hinj : Function.Injective c := fun x y hxy ↦ by
    by_contra hne
    exact hsq (by rw [square_triangularPrism, top_adj]; exact hne) hxy
  have hle := Fintype.card_le_of_injective c hinj; simp at hle

/-- Exact `3`-dynamic chromatic number of the triangular prism: $\chi_3^d(C_3 \square K_2) = 6$. -/
theorem dynamicChromaticNumber_triangularPrism :
    dynamicChromaticNumber triangularPrism 3 = 6 :=
  le_antisymm (by simpa using dynamicChromaticNumber_le_card triangularPrism 3)
    ((le_dynamicChromaticNumber_iff_not_dynamicColorable triangularPrism 3 5).mpr
      not_dynamicColorable_triangularPrism_three_five)

end TriangularPrism

/-! ### 3. The Exceptional Graphs $X_{12}$, $X_{16}^1$, and $X_{16}^2$ -/

section ExceptionalX

/-- The `12`-vertex claw-free cubic graph $X_{12}$ obtained from the `4`-cycle with two opposite
edges doubled by replacing each vertex with a triangle `(i, 0), (i, 1), (i, 2)` (`i : Fin 4`). -/
def graphX12 : SimpleGraph (Fin 4 × Fin 3) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.2 = 1 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1 + 1) ∨
      (x.2 = 2 ∧ y.2 = 2 ∧
        ((x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
          (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2)))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, by tauto⟩))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨_, _, ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> simp_all⟩

instance instDecidableRelGraphX12 : DecidableRel graphX12.Adj := fun x y ↦
  decidable_of_iff
    ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.2 = 1 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1 + 1) ∨
      (x.2 = 2 ∧ y.2 = 2 ∧
        ((x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
          (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2)))) Iff.rfl

/-- The six inter-triangle edges $e_0, \dots, e_5$ of $X_{12}$ corresponding to the edges of the
underlying `4`-vertex cubic multigraph (`e_0, e_4` and `e_2, e_5` are parallel pairs; `e_1, e_3`
are simple edges). -/
def graphX12InterEdges : Fin 6 → (Fin 4 × Fin 3) × (Fin 4 × Fin 3)
  | 0 => ((0, 1), (1, 0)) | 1 => ((1, 1), (2, 0)) | 2 => ((2, 1), (3, 0))
  | 3 => ((3, 1), (0, 0)) | 4 => ((0, 2), (1, 2)) | 5 => ((2, 2), (3, 2))

private lemma graphX12InterEdges_adj (i : Fin 6) :
    graphX12.Adj (graphX12InterEdges i).1 (graphX12InterEdges i).2 := by
  fin_cases i <;> decide

private def graphX12Nbrs : Fin 4 × Fin 3 → List (Fin 4 × Fin 3)
  | (i, 0) => [(i, 1), (i, 2), (i + 3, 1)]
  | (i, 1) => [(i, 0), (i, 2), (i + 1, 0)]
  | (0, 2) => [(0, 0), (0, 1), (1, 2)] | (1, 2) => [(1, 0), (1, 1), (0, 2)]
  | (2, 2) => [(2, 0), (2, 1), (3, 2)] | (3, 2) => [(3, 0), (3, 1), (2, 2)]

private lemma graphX12_adj_iff_mem_nbrs (x y : Fin 4 × Fin 3) :
    graphX12.Adj x y ↔ y ∈ graphX12Nbrs x := by
  rcases x with ⟨i, j⟩; rcases y with ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide

/-- The graph $X_{12}$ is `3`-regular. -/
theorem isRegularOfDegree_three_graphX12 : graphX12.IsRegularOfDegree 3 :=
  isRegularOfDegree_three_of_nbrs graphX12_adj_iff_mem_nbrs
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)

/-- The graph $X_{12}$ is claw-free. -/
theorem isClawFree_graphX12 : graphX12.IsClawFree :=
  isClawFree_of_nbrs_le_three graphX12_adj_iff_mem_nbrs
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)

private def graphX12Cycle : graphX12.Walk (0, 0) (0, 0) :=
  .cons (v := (0, 2)) (by decide) (.cons (v := (0, 1)) (by decide)
    (.cons (v := (1, 0)) (by decide) (.cons (v := (1, 2)) (by decide)
      (.cons (v := (1, 1)) (by decide) (.cons (v := (2, 0)) (by decide)
        (.cons (v := (2, 2)) (by decide) (.cons (v := (2, 1)) (by decide)
          (.cons (v := (3, 0)) (by decide) (.cons (v := (3, 2)) (by decide)
            (.cons (v := (3, 1)) (by decide) (.cons (v := (0, 0)) (by decide) .nil)))))))))))

private lemma isHamiltonianCycle_graphX12Cycle : graphX12Cycle.IsHamiltonianCycle :=
  Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩, rfl⟩

/-- The graph $X_{12}$ is Hamiltonian. -/
theorem isHamiltonian_graphX12 : graphX12.IsHamiltonian :=
  isHamiltonianCycle_graphX12Cycle.isHamiltonian

private def finFourProdFinThreeEquiv : (Fin 4 × Fin 3) ≃ Fin 12 where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  right_inv k := by fin_cases k <;> decide

private def graphX12FinNbrs (k : Fin 12) : List (Fin 12) :=
  (graphX12Nbrs (finFourProdFinThreeEquiv.symm k)).map finFourProdFinThreeEquiv

private lemma graphX12_adj_iff_finNbrs (x y : Fin 12) :
    graphX12.Adj (finFourProdFinThreeEquiv.symm x) (finFourProdFinThreeEquiv.symm y) ↔
      y ∈ graphX12FinNbrs x :=
  adj_iff_map_nbrs finFourProdFinThreeEquiv graphX12_adj_iff_mem_nbrs x y

/-- The graph $X_{12}$ is not `(3, 5)`-dynamic colorable. -/
theorem not_dynamicColorable_graphX12_three_five :
    ¬ DynamicColorable graphX12 3 5 :=
  not_dynamicColorable_of_fiveClique finFourProdFinThreeEquiv graphX12FinNbrs
    graphX12_adj_iff_finNbrs (fun v ↦ (isRegularOfDegree_three_graphX12 v).le)
    ![0, 1, 2, 3, 5] (by decide) [4, 6, 7, 8, 9, 10, 11] (by decide)

private def graphX12SixCol : Fin 4 × Fin 3 → Fin 6
  | (i, j) => ⟨j.1 + if i.1 % 2 = 0 then 0 else 3, by have := j.2; split_ifs <;> omega⟩

/-- Exact `3`-dynamic chromatic number of $X_{12}$: $\chi_3^d(X_{12}) = 6$. -/
theorem dynamicChromaticNumber_graphX12 : dynamicChromaticNumber graphX12 3 = 6 :=
  le_antisymm ((dynamicChromaticNumber_le_iff_dynamicColorable graphX12 3 6).mpr
    ⟨graphX12SixCol, isDynamicColoring_three_of_nbrs graphX12_adj_iff_mem_nbrs
      (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)⟩)
    ((le_dynamicChromaticNumber_iff_not_dynamicColorable graphX12 3 5).mpr
      not_dynamicColorable_graphX12_three_five)

/-- The `16`-vertex graph $X_{16}^1$, obtained from $X_{12}$ by inserting a diamond into an edge
belonging to a parallel pair (`e_0 = ((0, 1), (1, 0))`). -/
abbrev graphX16One : SimpleGraph ((Fin 4 × Fin 3) ⊕ Fin 4) :=
  insertDiamond graphX12 (0, 1) (1, 0)

/-- The `16`-vertex graph $X_{16}^2$, obtained from $X_{12}$ by inserting a diamond into a simple
edge (`e_1 = ((1, 1), (2, 0))`). -/
abbrev graphX16Two : SimpleGraph ((Fin 4 × Fin 3) ⊕ Fin 4) :=
  insertDiamond graphX12 (1, 1) (2, 0)

/-- The graph $X_{16}^1$ is `3`-regular. -/
theorem isRegularOfDegree_three_graphX16One : graphX16One.IsRegularOfDegree 3 :=
  insertDiamond_isRegularOfDegree_three isRegularOfDegree_three_graphX12 (by decide)

/-- The graph $X_{16}^2$ is `3`-regular. -/
theorem isRegularOfDegree_three_graphX16Two : graphX16Two.IsRegularOfDegree 3 :=
  insertDiamond_isRegularOfDegree_three isRegularOfDegree_three_graphX12 (by decide)

/-- The graph $X_{16}^1$ is claw-free. -/
theorem isClawFree_graphX16One : graphX16One.IsClawFree :=
  insertDiamond_isClawFree isClawFree_graphX12 (by decide) (by decide)
    (fun x hx y hy hxy ↦ by revert x y hx hy hxy; decide)
    (fun x hx y hy hxy ↦ by revert x y hx hy hxy; decide)

/-- The graph $X_{16}^2$ is claw-free. -/
theorem isClawFree_graphX16Two : graphX16Two.IsClawFree :=
  insertDiamond_isClawFree isClawFree_graphX12 (by decide) (by decide)
    (fun x hx y hy hxy ↦ by revert x y hx hy hxy; decide)
    (fun x hx y hy hxy ↦ by revert x y hx hy hxy; decide)

/-- The graph $X_{16}^1$ is Hamiltonian. -/
theorem isHamiltonian_graphX16One : graphX16One.IsHamiltonian :=
  insertDiamond_isHamiltonian isHamiltonianCycle_graphX12Cycle (by decide)

/-- The graph $X_{16}^2$ is Hamiltonian. -/
theorem isHamiltonian_graphX16Two : graphX16Two.IsHamiltonian :=
  insertDiamond_isHamiltonian isHamiltonianCycle_graphX12Cycle (by decide)

private def mkGraphX12InvolIso (f : Fin 4 × Fin 3 → Fin 4 × Fin 3)
    (hinv : ∀ x, f (f x) = x) (hadj : ∀ x y, graphX12.Adj (f x) (f y) ↔ graphX12.Adj x y) :
    graphX12 ≃g graphX12 where
  toEquiv := ⟨f, f, hinv, hinv⟩
  map_rel_iff' := hadj _ _

private def graphX12Swap01 : graphX12 ≃g graphX12 :=
  mkGraphX12InvolIso (fun x ↦ match x with
    | (0, 1) => (0, 2) | (0, 2) => (0, 1) | (1, 0) => (1, 2) | (1, 2) => (1, 0) | p => p)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun ⟨i, j⟩ ⟨i', j'⟩ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide)

private def graphX12Swap23 : graphX12 ≃g graphX12 :=
  mkGraphX12InvolIso (fun x ↦ match x with
    | (2, 1) => (2, 2) | (2, 2) => (2, 1) | (3, 0) => (3, 2) | (3, 2) => (3, 0) | p => p)
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun ⟨i, j⟩ ⟨i', j'⟩ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide)

private def graphX12HalfIso : graphX12 ≃g graphX12 :=
  mkGraphX12InvolIso (fun (i, j) ↦ (i + 2, j))
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun ⟨i, j⟩ ⟨i', j'⟩ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide)

private def graphX12ReflectIso : graphX12 ≃g graphX12 :=
  mkGraphX12InvolIso (fun
    | (0, 0) => (1, 1) | (0, 1) => (1, 0) | (0, 2) => (1, 2)
    | (1, 0) => (0, 1) | (1, 1) => (0, 0) | (1, 2) => (0, 2)
    | (2, 0) => (3, 1) | (2, 1) => (3, 0) | (2, 2) => (3, 2)
    | (3, 0) => (2, 1) | (3, 1) => (2, 0) | (3, 2) => (2, 2))
    (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun ⟨i, j⟩ ⟨i', j'⟩ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide)

/-- Inserting a diamond along any inter-triangle edge `graphX12InterEdges i` produces a graph
isomorphic to `graphX16One` (`i ∈ {0, 2, 4, 5}`) or `graphX16Two` (`i ∈ {1, 3}`). -/
theorem insertDiamond_graphX12_iso (i : Fin 6) :
    Nonempty (insertDiamond graphX12 (graphX12InterEdges i).1 (graphX12InterEdges i).2 ≃g
      graphX16One) ∨
    Nonempty (insertDiamond graphX12 (graphX12InterEdges i).1 (graphX12InterEdges i).2 ≃g
      graphX16Two) := by
  have mk : ∀ (e : graphX12 ≃g graphX12) {u v u' v' : Fin 4 × Fin 3}, e u = u' → e v = v' →
      Nonempty (insertDiamond graphX12 u v ≃g insertDiamond graphX12 u' v') := by
    intro e u v u' v' hu hv; exact ⟨by rw [← hu, ← hv]; exact insertDiamondIso e u v⟩
  fin_cases i <;> dsimp [graphX12InterEdges]
  · exact Or.inl ⟨RelIso.refl _⟩
  · exact Or.inr ⟨RelIso.refl _⟩
  · exact Or.inl (mk graphX12HalfIso (by decide) (by decide))
  · exact Or.inr (mk graphX12HalfIso (by decide) (by decide))
  · exact Or.inl (mk graphX12Swap01 (by decide) (by decide))
  · exact Or.inl (mk (graphX12HalfIso.trans graphX12Swap01) (by decide) (by decide))

private def twoCommonNbrPairsCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ 2 ≤ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card).card

private lemma twoCommonNbrPairsCount_congr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    twoCommonNbrPairsCount G = twoCommonNbrPairsCount H := by
  have hcard : ∀ x y : V, (H.neighborFinset (e x) ∩ H.neighborFinset (e y)).card =
      (G.neighborFinset x ∩ G.neighborFinset y).card := fun x y ↦
    Finset.card_bij (fun z _ ↦ e.symm z) (fun z hz ↦ by
      simp only [Finset.mem_inter, mem_neighborFinset] at hz ⊢
      exact ⟨e.map_adj_iff.mp (by simpa using hz.1), e.map_adj_iff.mp (by simpa using hz.2)⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun z hz ↦ by
      simp only [Finset.mem_inter, mem_neighborFinset] at hz ⊢
      exact ⟨e z, ⟨e.map_adj_iff.mpr hz.1, e.map_adj_iff.mpr hz.2⟩, e.symm_apply_apply z⟩)
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Prod.ext_iff.mp h).1)
      (e.injective (Prod.ext_iff.mp h).2)) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h ↦ hp.1 (e.injective h), by rw [hcard]; exact hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨(e.symm q.1, e.symm q.2), ⟨fun h ↦ hq.1 (e.symm.injective h), ?_⟩,
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
    have hc := hcard (e.symm q.1) (e.symm q.2)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hc; exact hc ▸ hq.2

/-- The graphs $X_{16}^1$ and $X_{16}^2$ are not isomorphic. -/
theorem isEmpty_iso_graphX16One_graphX16Two : IsEmpty (graphX16One ≃g graphX16Two) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := twoCommonNbrPairsCount_congr e
  have h1 : twoCommonNbrPairsCount graphX16One = 8 := by decide
  have h2 : twoCommonNbrPairsCount graphX16Two = 12 := by decide
  omega

/-- All pairwise isomorphism types among `{triangularPrism, graphX12, graphX16One, graphX16Two}`
are distinct. -/
theorem isEmpty_iso_exceptionalGraphs :
    IsEmpty (triangularPrism ≃g graphX12) ∧ IsEmpty (triangularPrism ≃g graphX16One) ∧
      IsEmpty (triangularPrism ≃g graphX16Two) ∧ IsEmpty (graphX12 ≃g graphX16One) ∧
      IsEmpty (graphX12 ≃g graphX16Two) ∧ IsEmpty (graphX16One ≃g graphX16Two) :=
  ⟨isEmpty_iso_of_card_ne (by decide), isEmpty_iso_of_card_ne (by decide),
    isEmpty_iso_of_card_ne (by decide), isEmpty_iso_of_card_ne (by decide),
    isEmpty_iso_of_card_ne (by decide), isEmpty_iso_graphX16One_graphX16Two⟩

private def x16EquivFin16 : ((Fin 4 × Fin 3) ⊕ Fin 4) ≃ Fin 16 where
  toFun
    | .inl p => ⟨(finFourProdFinThreeEquiv p).1, by omega⟩
    | .inr d => ⟨12 + d.1, by omega⟩
  invFun k := if hk : k.1 < 12 then
      .inl (finFourProdFinThreeEquiv.symm ⟨k.1, hk⟩)
    else .inr ⟨k.1 - 12, by omega⟩
  left_inv x := by
    rcases x with p | d
    · rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
    · fin_cases d <;> decide
  right_inv k := by fin_cases k <;> decide

private def graphX16OneFinNbrs (k : Fin 16) : List (Fin 16) :=
  (insertDiamondNbrs graphX12Nbrs (0, 1) (1, 0) (x16EquivFin16.symm k)).map x16EquivFin16

private def graphX16TwoFinNbrs (k : Fin 16) : List (Fin 16) :=
  (insertDiamondNbrs graphX12Nbrs (1, 1) (2, 0) (x16EquivFin16.symm k)).map x16EquivFin16

private lemma graphX16One_adj_iff_finNbrs (x y : Fin 16) :
    graphX16One.Adj (x16EquivFin16.symm x) (x16EquivFin16.symm y) ↔ y ∈ graphX16OneFinNbrs x :=
  adj_iff_map_nbrs x16EquivFin16
    (insertDiamond_adj_iff_mem_nbrs graphX12_adj_iff_mem_nbrs (0, 1) (1, 0)) x y

private lemma graphX16Two_adj_iff_finNbrs (x y : Fin 16) :
    graphX16Two.Adj (x16EquivFin16.symm x) (x16EquivFin16.symm y) ↔ y ∈ graphX16TwoFinNbrs x :=
  adj_iff_map_nbrs x16EquivFin16
    (insertDiamond_adj_iff_mem_nbrs graphX12_adj_iff_mem_nbrs (1, 1) (2, 0)) x y

/-- The graph $X_{16}^1$ is not `(3, 5)`-dynamic colorable. -/
theorem not_dynamicColorable_graphX16One_three_five :
    ¬ DynamicColorable graphX16One 3 5 :=
  not_dynamicColorable_of_fiveClique x16EquivFin16 graphX16OneFinNbrs
    graphX16One_adj_iff_finNbrs (fun v ↦ (isRegularOfDegree_three_graphX16One v).le)
    ![6, 7, 8, 9, 11] (by decide) [10, 0, 1, 2, 5, 3, 4, 15, 13, 14, 12] (by decide)

/-- Exact `3`-dynamic chromatic number of $X_{16}^1$: $\chi_3^d(X_{16}^1) = 6$. -/
theorem dynamicChromaticNumber_graphX16One : dynamicChromaticNumber graphX16One 3 = 6 := by
  refine le_antisymm ?_ ?_
  · exact (dynamicChromaticNumber_insertDiamond_le isRegularOfDegree_three_graphX12
      (by decide)).trans dynamicChromaticNumber_graphX12.le
  · exact (le_dynamicChromaticNumber_iff_not_dynamicColorable graphX16One 3 5).mpr
      not_dynamicColorable_graphX16One_three_five

/-- The graph $X_{16}^2$ is not `(3, 5)`-dynamic colorable. -/
theorem not_dynamicColorable_graphX16Two_three_five :
    ¬ DynamicColorable graphX16Two 3 5 :=
  not_dynamicColorable_of_fiveClique x16EquivFin16 graphX16TwoFinNbrs
    graphX16Two_adj_iff_finNbrs (fun v ↦ (isRegularOfDegree_three_graphX16Two v).le)
    ![6, 7, 8, 9, 11] (by decide) [10, 0, 1, 2, 5, 3, 4, 15, 13, 14, 12] (by decide)

/-- Exact `3`-dynamic chromatic number of $X_{16}^2$: $\chi_3^d(X_{16}^2) = 6$. -/
theorem dynamicChromaticNumber_graphX16Two : dynamicChromaticNumber graphX16Two 3 = 6 := by
  refine le_antisymm ?_ ?_
  · exact (dynamicChromaticNumber_insertDiamond_le isRegularOfDegree_three_graphX12
      (by decide)).trans dynamicChromaticNumber_graphX12.le
  · exact (le_dynamicChromaticNumber_iff_not_dynamicColorable graphX16Two 3 5).mpr
      not_dynamicColorable_graphX16Two_three_five

end ExceptionalX

/-! ### 4. Small Diamond Insertions -/

section SmallDiamondInsertions

/-- Inserting a diamond into one inter-triangle rung `((2, 0), (2, 1))` of $C_3 \square K_2$. -/
abbrev prismOneDiamond : SimpleGraph ((Fin 3 × Fin 2) ⊕ Fin 4) :=
  insertDiamond triangularPrism (2, 0) (2, 1)

private def prismOneDiamondCol : (Fin 3 × Fin 2) ⊕ Fin 4 → Fin 5
  | .inl (0, 0) => 1 | .inl (1, 0) => 2 | .inl (2, 0) => 0
  | .inl (0, 1) => 3 | .inl (1, 1) => 4 | .inl (2, 1) => 0
  | .inr 0 => 3 | .inr 1 => 2 | .inr 2 => 4 | .inr 3 => 1

/-- The `10`-vertex prism with one diamond inserted satisfies $\chi_3^d \le 5$. -/
theorem dynamicChromaticNumber_prismOneDiamond_le_five :
    dynamicChromaticNumber prismOneDiamond 3 ≤ 5 := by
  refine (dynamicChromaticNumber_le_iff_dynamicColorable prismOneDiamond 3 5).mpr
    ⟨prismOneDiamondCol, isDynamicColoring_three_of_nbrs
      (insertDiamond_adj_iff_mem_nbrs triangularPrism_adj_iff_mem_nbrs (2, 0) (2, 1))
      (insertDiamondNbrs_nodup (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
        (2, 0) (2, 1))
      (insertDiamondNbrs_length triangularPrism_adj_iff_mem_nbrs
        (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide)
        (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
      fun x ↦ ?_⟩
  rcases x with ⟨i, j⟩ | d
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases d <;> decide

private def prismRotIso (k : Fin 3) : triangularPrism ≃g triangularPrism where
  toEquiv := ⟨fun (i, j) ↦ (i + k, j), fun (i, j) ↦ (i - k, j),
    fun (i, j) ↦ by simp, fun (i, j) ↦ by simp⟩
  map_rel_iff' := by
    intro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide

/-- Inserting a diamond into any inter-triangle rung `((i, 0), (i, 1))` of $C_3 \square K_2$ yields
a graph with $\chi_3^d \le 5$. -/
theorem dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five (i : Fin 3) :
    dynamicChromaticNumber (insertDiamond triangularPrism (i, 0) (i, 1)) 3 ≤ 5 := by
  have mk : ∀ (k : Fin 3) (u' v' : Fin 3 × Fin 2),
      prismRotIso k (i, 0) = u' → prismRotIso k (i, 1) = v' →
      dynamicChromaticNumber (insertDiamond triangularPrism u' v') 3 ≤ 5 →
      dynamicChromaticNumber (insertDiamond triangularPrism (i, 0) (i, 1)) 3 ≤ 5 := by
    intro k u' v' h0 h1 h
    rw [← h0, ← h1] at h
    exact dynamicChromaticNumber_le_of_iso_symm (insertDiamondIso (prismRotIso k) (i, 0) (i, 1)) h
  fin_cases i
  · exact mk 2 (2, 0) (2, 1) rfl rfl dynamicChromaticNumber_prismOneDiamond_le_five
  · exact mk 1 (2, 0) (2, 1) rfl rfl dynamicChromaticNumber_prismOneDiamond_le_five
  · exact dynamicChromaticNumber_prismOneDiamond_le_five

/-- Two diamonds inserted in series on $e_0$ of $X_{12}$ (`fig-X12-two-diamonds(a)`). -/
abbrev graphX12TwoDiamondsE0E0 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (0, 1) (1, 0)) (.inr 3) (.inl (1, 0))
/-- Two diamonds inserted on $e_0$ and $e_1$ of $X_{12}$ (`fig-X12-two-diamonds(b)`). -/
abbrev graphX12TwoDiamondsE0E1 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (0, 1) (1, 0)) (.inl (1, 1)) (.inl (2, 0))
/-- Two diamonds inserted on $e_0$ and $e_2$ of $X_{12}$ (`fig-X12-two-diamonds(c)`). -/
abbrev graphX12TwoDiamondsE0E2 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (0, 1) (1, 0)) (.inl (2, 1)) (.inl (3, 0))
/-- Two diamonds inserted on parallel edges $e_0$ and $e_4$ of $X_{12}$ (`(d)`). -/
abbrev graphX12TwoDiamondsE0E4 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (0, 1) (1, 0)) (.inl (0, 2)) (.inl (1, 2))
/-- Two diamonds inserted in series on $e_1$ of $X_{12}$ (`fig-X12-two-diamonds(e)`). -/
abbrev graphX12TwoDiamondsE1E1 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (1, 1) (2, 0)) (.inr 3) (.inl (2, 0))
/-- Two diamonds inserted on $e_1$ and $e_3$ of $X_{12}$ (`fig-X12-two-diamonds(f)`). -/
abbrev graphX12TwoDiamondsE1E3 : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4) :=
  insertDiamond (insertDiamond graphX12 (1, 1) (2, 0)) (.inl (3, 1)) (.inl (0, 0))

private def mkTwoDCol (f : Fin 12 → Fin 5) (d1 d2 : Fin 4 → Fin 5) :
    ((Fin 4 × Fin 3) ⊕ Fin 4) ⊕ Fin 4 → Fin 5
  | .inl (.inl p) => f (finFourProdFinThreeEquiv p) | .inl (.inr a) => d1 a | .inr b => d2 b

private lemma insertTwoDiamonds_x12_le_five {u₁ v₁ : Fin 4 × Fin 3}
    {u₂ v₂ : (Fin 4 × Fin 3) ⊕ Fin 4} (h1 : graphX12.Adj u₁ v₁)
    (h2 : (insertDiamond graphX12 u₁ v₁).Adj u₂ v₂)
    (f : Fin 12 → Fin 5) (d1 d2 : Fin 4 → Fin 5)
    (h12 : ∀ (i : Fin 4) (j : Fin 3), let c := mkTwoDCol f d1 d2
      let nb := insertDiamondNbrs (insertDiamondNbrs graphX12Nbrs u₁ v₁) u₂ v₂ (.inl (.inl (i, j)))
      (∀ y ∈ nb, c (.inl (.inl (i, j))) ≠ c y) ∧ (nb.map c).Nodup)
    (hd1 : ∀ a : Fin 4, let c := mkTwoDCol f d1 d2
      let nb := insertDiamondNbrs (insertDiamondNbrs graphX12Nbrs u₁ v₁) u₂ v₂ (.inl (.inr a))
      (∀ y ∈ nb, c (.inl (.inr a)) ≠ c y) ∧ (nb.map c).Nodup)
    (hd2 : ∀ b : Fin 4, let c := mkTwoDCol f d1 d2
      let nb := insertDiamondNbrs (insertDiamondNbrs graphX12Nbrs u₁ v₁) u₂ v₂ (.inr b)
      (∀ y ∈ nb, c (.inr b) ≠ c y) ∧ (nb.map c).Nodup) :
    dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u₁ v₁) u₂ v₂) 3 ≤ 5 := by
  have hnd0 : ∀ x, (graphX12Nbrs x).Nodup := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> decide
  have hlen0 : ∀ x, (graphX12Nbrs x).length = 3 :=
    fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hnbr1 := insertDiamond_adj_iff_mem_nbrs graphX12_adj_iff_mem_nbrs u₁ v₁
  refine (dynamicChromaticNumber_le_iff_dynamicColorable _ 3 5).mpr
    ⟨mkTwoDCol f d1 d2, isDynamicColoring_three_of_nbrs
      (insertDiamond_adj_iff_mem_nbrs hnbr1 u₂ v₂)
      (insertDiamondNbrs_nodup (insertDiamondNbrs_nodup hnd0 u₁ v₁) u₂ v₂)
      (insertDiamondNbrs_length hnbr1 (insertDiamondNbrs_nodup hnd0 u₁ v₁)
        (insertDiamondNbrs_length graphX12_adj_iff_mem_nbrs hnd0 hlen0 h1) h2) ?_⟩
  rintro ((⟨i, j⟩ | a) | b); exacts [h12 i j, hd1 a, hd2 b]

private lemma le_five_e0e0 : dynamicChromaticNumber graphX12TwoDiamondsE0E0 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,1,2, 0,1,3, 4,0,2, 1,4,3] ![3,0,4,2] ![1,3,4,2] (by decide) (by decide) (by decide)
private lemma le_five_e0e1 : dynamicChromaticNumber graphX12TwoDiamondsE0E1 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,1,2, 0,4,3, 3,0,2, 1,3,4] ![3,2,4,1] ![1,0,2,4] (by decide) (by decide) (by decide)
private lemma le_five_e0e2 : dynamicChromaticNumber graphX12TwoDiamondsE0E2 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,1,2, 0,4,3, 1,2,0, 1,3,4] ![3,2,4,1] ![3,0,4,2] (by decide) (by decide) (by decide)
private lemma le_five_e0e4 : dynamicChromaticNumber graphX12TwoDiamondsE0E4 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,1,2, 0,4,2, 3,0,2, 1,3,4] ![3,2,4,1] ![3,0,4,1] (by decide) (by decide) (by decide)
private lemma le_five_e1e1 : dynamicChromaticNumber graphX12TwoDiamondsE1E1 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,2,3, 1,0,4, 1,0,4, 2,1,3] ![2,3,4,0] ![1,3,4,2] (by decide) (by decide) (by decide)
private lemma le_five_e1e3 : dynamicChromaticNumber graphX12TwoDiamondsE1E3 3 ≤ 5 :=
  insertTwoDiamonds_x12_le_five (by decide) (by decide)
    ![0,1,2, 3,0,4, 0,1,2, 3,0,4] ![1,2,3,4] ![1,2,4,3] (by decide) (by decide) (by decide)

/-- Inserting two diamonds in series on any inter-triangle edge `graphX12InterEdges i` of
$X_{12}$ yields a graph with $\chi_3^d \le 5$. -/
theorem dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five (i : Fin 6) :
    dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (graphX12InterEdges i).1
      (graphX12InterEdges i).2) (.inl (graphX12InterEdges i).1) (.inr 0)) 3 ≤ 5 ∧
    dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (graphX12InterEdges i).1
      (graphX12InterEdges i).2) (.inr 3) (.inl (graphX12InterEdges i).2)) 3 ≤ 5 := by
  have hr : ∀ u v : Fin 4 × Fin 3,
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u v) (.inr 3) (.inl v)) 3 ≤ 5 →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u v) (.inl u) (.inr 0)) 3 ≤ 5 ∧
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u v) (.inr 3) (.inl v)) 3 ≤
        5 := fun u v h ↦
    ⟨dynamicChromaticNumber_le_of_iso (insertDiamondSeriesLeftRightIso graphX12 u v).symm h, h⟩
  refine hr _ _ ?_
  have tr : ∀ (e : graphX12 ≃g graphX12) (u v u' v' : Fin 4 × Fin 3),
      e u = u' → e v = v' →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u' v') (.inr 3)
        (.inl v')) 3 ≤ 5 →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u v) (.inr 3) (.inl v)) 3 ≤
        5 := by
    intro e u v u' v' hu hv h; rw [← hu, ← hv] at h
    exact dynamicChromaticNumber_le_of_iso_symm
      (insertDiamondIso (insertDiamondIso e u v) (.inr 3) (.inl v)) h
  fin_cases i <;> dsimp [graphX12InterEdges]
  · exact le_five_e0e0
  · exact le_five_e1e1
  · exact tr graphX12HalfIso (2, 1) (3, 0) (0, 1) (1, 0) rfl rfl le_five_e0e0
  · exact tr graphX12HalfIso (3, 1) (0, 0) (1, 1) (2, 0) rfl rfl le_five_e1e1
  · exact tr graphX12Swap01 (0, 2) (1, 2) (0, 1) (1, 0) (by decide) (by decide) le_five_e0e0
  · exact tr (graphX12HalfIso.trans graphX12Swap01) (2, 2) (3, 2) (0, 1) (1, 0)
      (by decide) (by decide) le_five_e0e0

/-- Inserting two diamonds into any two distinct inter-triangle edges `graphX12InterEdges i` and
`graphX12InterEdges j` (`i ≠ j`) of $X_{12}$ yields a graph with $\chi_3^d \le 5$. -/
theorem dynamicChromaticNumber_insertTwoDiamonds_graphX12_distinct_le_five {i j : Fin 6}
    (hne : i ≠ j) :
    dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (graphX12InterEdges i).1
      (graphX12InterEdges i).2) (.inl (graphX12InterEdges j).1)
      (.inl (graphX12InterEdges j).2)) 3 ≤ 5 := by
  have tr : ∀ (e : graphX12 ≃g graphX12) (u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : Fin 4 × Fin 3),
      e u₁ = u₁' → e v₁ = v₁' → e u₂ = u₂' → e v₂ = v₂' →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u₁' v₁')
        (.inl u₂') (.inl v₂')) 3 ≤ 5 →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u₁ v₁)
        (.inl u₂) (.inl v₂)) 3 ≤ 5 := by
    intro e u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' h1 h2 h3 h4 h
    rw [← h1, ← h2, ← h3, ← h4] at h
    exact dynamicChromaticNumber_le_of_iso_symm
      (insertDiamondIso (insertDiamondIso e u₁ v₁) (.inl u₂) (.inl v₂)) h
  have comm : ∀ u₁ v₁ u₂ v₂ : Fin 4 × Fin 3,
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u₂ v₂)
        (.inl u₁) (.inl v₁)) 3 ≤ 5 →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u₁ v₁)
        (.inl u₂) (.inl v₂)) 3 ≤ 5 := fun u₁ v₁ u₂ v₂ h ↦
    dynamicChromaticNumber_le_of_iso_symm (insertDiamondTwoDisjointCommIso graphX12 u₁ v₁ u₂ v₂) h
  have hlt : ∀ {a b : Fin 6}, a < b →
      dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (graphX12InterEdges a).1
        (graphX12InterEdges a).2) (.inl (graphX12InterEdges b).1)
        (.inl (graphX12InterEdges b).2)) 3 ≤ 5 := by
    intro a b hab
    have hflip1 : dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (1, 0) (0, 1))
        (.inl (1, 1)) (.inl (2, 0))) 3 ≤ 5 := dynamicChromaticNumber_le_of_iso_symm
      (insertDiamondIso (insertDiamondSymmIso graphX12 (1, 0) (0, 1)) (.inl (1, 1)) (.inl (2, 0)))
      le_five_e0e1
    have hflip2 : dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (1, 0) (0, 1))
        (.inl (2, 0)) (.inl (1, 1))) 3 ≤ 5 := dynamicChromaticNumber_le_of_iso_symm
      (insertDiamondSymmIso (insertDiamond graphX12 (1, 0) (0, 1)) (.inl (2, 0)) (.inl (1, 1)))
      hflip1
    have h03 : dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (0, 1) (1, 0))
        (.inl (3, 1)) (.inl (0, 0))) 3 ≤ 5 :=
      tr graphX12ReflectIso (0, 1) (1, 0) (3, 1) (0, 0) (1, 0) (0, 1) (2, 0) (1, 1)
        (by decide) (by decide) (by decide) (by decide) hflip2
    have h12 : dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 (1, 1) (2, 0))
        (.inl (2, 1)) (.inl (3, 0))) 3 ≤ 5 :=
      tr graphX12HalfIso (1, 1) (2, 0) (2, 1) (3, 0) (3, 1) (0, 0) (0, 1) (1, 0) rfl rfl rfl rfl
        (comm _ _ _ _ h03)
    fin_cases a <;> fin_cases b <;> dsimp [graphX12InterEdges] at hab ⊢ <;>
      first
      | exact absurd hab (by decide)
      | exact le_five_e0e1 | exact le_five_e0e2 | exact h03 | exact le_five_e0e4
      | exact tr graphX12Swap23 (0, 1) (1, 0) (2, 2) (3, 2) (0, 1) (1, 0) (2, 1) (3, 0)
          (by decide) (by decide) (by decide) (by decide) le_five_e0e2
      | exact h12 | exact le_five_e1e3
      | exact tr graphX12Swap01 (1, 1) (2, 0) (0, 2) (1, 2) (1, 1) (2, 0) (0, 1) (1, 0)
          (by decide) (by decide) (by decide) (by decide) (comm _ _ _ _ le_five_e0e1)
      | exact tr graphX12Swap23 (1, 1) (2, 0) (2, 2) (3, 2) (1, 1) (2, 0) (2, 1) (3, 0)
          (by decide) (by decide) (by decide) (by decide) h12
      | exact tr graphX12HalfIso (2, 1) (3, 0) (3, 1) (0, 0) (0, 1) (1, 0) (1, 1) (2, 0)
          rfl rfl rfl rfl le_five_e0e1
      | exact tr graphX12Swap01 (2, 1) (3, 0) (0, 2) (1, 2) (2, 1) (3, 0) (0, 1) (1, 0)
          (by decide) (by decide) (by decide) (by decide) (comm _ _ _ _ le_five_e0e2)
      | exact tr graphX12HalfIso (2, 1) (3, 0) (2, 2) (3, 2) (0, 1) (1, 0) (0, 2) (1, 2)
          rfl rfl rfl rfl le_five_e0e4
      | exact tr graphX12Swap01 (3, 1) (0, 0) (0, 2) (1, 2) (3, 1) (0, 0) (0, 1) (1, 0)
          (by decide) (by decide) (by decide) (by decide) (comm _ _ _ _ h03)
      | exact tr (graphX12Swap23.trans graphX12HalfIso) (3, 1) (0, 0) (2, 2) (3, 2)
          (1, 1) (2, 0) (0, 1) (1, 0) (by decide) (by decide) (by decide) (by decide)
          (comm _ _ _ _ le_five_e0e1)
      | exact tr (graphX12Swap01.trans graphX12Swap23) (0, 2) (1, 2) (2, 2) (3, 2)
          (0, 1) (1, 0) (2, 1) (3, 0) (by decide) (by decide) (by decide) (by decide) le_five_e0e2
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij
  · exact absurd rfl hne
  · exact comm _ _ _ _ (hlt hji)

end SmallDiamondInsertions

end Papers.arxiv_2610_09565
