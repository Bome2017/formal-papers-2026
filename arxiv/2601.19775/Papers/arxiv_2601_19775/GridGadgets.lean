module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.CylindricalStarClosure
public import PaperLib.Combinatorics.PowerDomination.Basic
public import Mathlib.Data.Fintype.BigOperators

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cylindrical Grid Gadgets and Bounded Observance

Formalizes Sections 2.1 and 2.2 (plus Figure 3) of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Construction 1 (`gridGadget`)**: the $\boxplus^{a}_{\ell,2m}$-gadget on `GadgetVertex a ℓ m`
  comprising `P_ℓ □ C_{2m}`, layers `L_1`, `L_2`, `L_3`, and `a` affix vertices.
- **Construction 2 (`affixGrid`, `multiAffixGrid`)**: affixing one or multiple grid gadgets to
  `G₀`, including `affixGrid_iso_of_equiv` and induced-grid isomorphism `gridBlockIso`.
- **Forcing & cylindrical star-closure tools**: Lemmas 2.1, 2.2, and 2.3 wrappers plus the
  counterexample to the literal `|T|` column bound of Lemma 2.3.
- **Lemma 2.4 & Claim 2.5**: observance dichotomy on each affixed gadget block under `4s < ℓ ≤ m`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Construction 1: Grid Gadgets (`GadgetBody`, `GadgetVertex`, `gridGadget`) -/

section GridGadgetConstruction

/-- Non-affix vertices of $\boxplus^{a}_{\ell,2m}$: grid vertices, `L_1`, `L_2`, and `L_3`. -/
inductive GadgetBody (a ℓ m : ℕ) : Type
  | grid (p : Fin ℓ × Fin (2 * m))
  | l1 (t : Fin ℓ) (c : Fin 2)
  | l2 (t : Fin ℓ) (c : Fin 2)
  | l3 (i : Fin a) (t : Fin ℓ) (c : Fin 2)
  deriving DecidableEq

/-- Equivalence between `GadgetBody a ℓ m` and a disjoint sum of products. -/
def gadgetBodyEquivSum (a ℓ m : ℕ) :
    GadgetBody a ℓ m ≃
      (Fin ℓ × Fin (2 * m)) ⊕ (Fin ℓ × Fin 2) ⊕ (Fin ℓ × Fin 2) ⊕ (Fin a × Fin ℓ × Fin 2) where
  toFun
    | .grid p => .inl p
    | .l1 t c => .inr (.inl (t, c))
    | .l2 t c => .inr (.inr (.inl (t, c)))
    | .l3 i t c => .inr (.inr (.inr (i, t, c)))
  invFun
    | .inl p => .grid p
    | .inr (.inl (t, c)) => .l1 t c
    | .inr (.inr (.inl (t, c))) => .l2 t c
    | .inr (.inr (.inr (i, t, c))) => .l3 i t c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | (⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩) <;> rfl

instance instFintypeGadgetBody (a ℓ m : ℕ) : Fintype (GadgetBody a ℓ m) :=
  Fintype.ofEquiv _ (gadgetBodyEquivSum a ℓ m).symm

/-- Exact vertex count of `GadgetBody a ℓ m`: `2 * ℓ * (a + 2) + 2 * m * ℓ`. -/
@[simp]
theorem card_gadgetBody (a ℓ m : ℕ) :
    Fintype.card (GadgetBody a ℓ m) = 2 * ℓ * (a + 2) + 2 * m * ℓ := by
  rw [Fintype.card_congr (gadgetBodyEquivSum a ℓ m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The induced graph on `GadgetBody a ℓ m`. -/
def gadgetBodyGraph (a ℓ m : ℕ) : SimpleGraph (GadgetBody a ℓ m) where
  Adj u v := match u, v with
    | .grid p, .grid q => (pathGraph ℓ □ cycleGraph (2 * m)).Adj p q
    | .grid p, .l1 t c => p.1 = t ∧ p.2.val = c.val
    | .l1 t c, .grid p => p.1 = t ∧ p.2.val = c.val
    | .l1 t c, .l2 t' c' => t = t' ∧ c = c'
    | .l2 t' c', .l1 t c => t = t' ∧ c = c'
    | .l2 t c, .l3 _ t' c' => t = t' ∧ c = c'
    | .l3 _ t' c', .l2 t c => t = t' ∧ c = c'
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by
    cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | grid p => exact (pathGraph ℓ □ cycleGraph (2 * m)).loopless.irrefl p h
    | _ => exact h⟩

@[simp] theorem gadgetBodyGraph_adj_grid_grid (a ℓ m : ℕ) (p q : Fin ℓ × Fin (2 * m)) :
    (gadgetBodyGraph a ℓ m).Adj (.grid p) (.grid q) ↔
      (pathGraph ℓ □ cycleGraph (2 * m)).Adj p q := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_grid_l1 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m))
    (t : Fin ℓ) (c : Fin 2) :
    (gadgetBodyGraph a ℓ m).Adj (.grid p) (.l1 t c) ↔ p.1 = t ∧ p.2.val = c.val := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_l1_grid (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) :
    (gadgetBodyGraph a ℓ m).Adj (.l1 t c) (.grid p) ↔ p.1 = t ∧ p.2.val = c.val := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_l1_l2 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gadgetBodyGraph a ℓ m).Adj (.l1 t c) (.l2 t' c') ↔ t = t' ∧ c = c' := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_l2_l1 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gadgetBodyGraph a ℓ m).Adj (.l2 t c) (.l1 t' c') ↔ t' = t ∧ c' = c := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_l2_l3 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) (i : Fin a) :
    (gadgetBodyGraph a ℓ m).Adj (.l2 t c) (.l3 i t' c') ↔ t = t' ∧ c = c' := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_l3_l2 (a ℓ m : ℕ) (i : Fin a) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gadgetBodyGraph a ℓ m).Adj (.l3 i t c) (.l2 t' c') ↔ t' = t ∧ c' = c := Iff.rfl
@[simp] theorem gadgetBodyGraph_adj_grid_l2 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m)) (t : Fin ℓ)
    (c : Fin 2) : ¬ (gadgetBodyGraph a ℓ m).Adj (.grid p) (.l2 t c) := id
@[simp] theorem gadgetBodyGraph_adj_l2_grid (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) : ¬ (gadgetBodyGraph a ℓ m).Adj (.l2 t c) (.grid p) := id
@[simp] theorem gadgetBodyGraph_adj_grid_l3 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m)) (i : Fin a)
    (t : Fin ℓ) (c : Fin 2) : ¬ (gadgetBodyGraph a ℓ m).Adj (.grid p) (.l3 i t c) := id
@[simp] theorem gadgetBodyGraph_adj_l3_grid (a ℓ m : ℕ) (i : Fin a) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) : ¬ (gadgetBodyGraph a ℓ m).Adj (.l3 i t c) (.grid p) := id
@[simp] theorem gadgetBodyGraph_adj_l1_l1 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gadgetBodyGraph a ℓ m).Adj (.l1 t c) (.l1 t' c') := id
@[simp] theorem gadgetBodyGraph_adj_l1_l3 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) (i : Fin a) :
    ¬ (gadgetBodyGraph a ℓ m).Adj (.l1 t c) (.l3 i t' c') := id
@[simp] theorem gadgetBodyGraph_adj_l3_l1 (a ℓ m : ℕ) (i : Fin a) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gadgetBodyGraph a ℓ m).Adj (.l3 i t c) (.l1 t' c') := id
@[simp] theorem gadgetBodyGraph_adj_l2_l2 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gadgetBodyGraph a ℓ m).Adj (.l2 t c) (.l2 t' c') := id
@[simp] theorem gadgetBodyGraph_adj_l3_l3 (a ℓ m : ℕ) (i j : Fin a) (t t' : Fin ℓ)
    (c c' : Fin 2) : ¬ (gadgetBodyGraph a ℓ m).Adj (.l3 i t c) (.l3 j t' c') := id

instance instDecidableRelGadgetBodyGraphAdj (a ℓ m : ℕ) :
    DecidableRel (gadgetBodyGraph a ℓ m).Adj
  | .grid p, .grid q =>
      decidable_of_iff
        (((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
          (((p.2 - q.2).val = 1 ∨ (q.2 - p.2).val = 1) ∧ p.1 = q.1))
        (by rw [gadgetBodyGraph_adj_grid_grid, boxProd_adj, pathGraph_adj, cycleGraph_adj'])
  | .grid p, .l1 t c => decidable_of_iff _ (gadgetBodyGraph_adj_grid_l1 a ℓ m p t c).symm
  | .l1 t c, .grid p => decidable_of_iff _ (gadgetBodyGraph_adj_l1_grid a ℓ m t c p).symm
  | .l1 t c, .l2 t' c' => decidable_of_iff _ (gadgetBodyGraph_adj_l1_l2 a ℓ m t t' c c').symm
  | .l2 t c, .l1 t' c' => decidable_of_iff _ (gadgetBodyGraph_adj_l2_l1 a ℓ m t t' c c').symm
  | .l2 t c, .l3 i t' c' => decidable_of_iff _ (gadgetBodyGraph_adj_l2_l3 a ℓ m t t' c c' i).symm
  | .l3 i t c, .l2 t' c' => decidable_of_iff _ (gadgetBodyGraph_adj_l3_l2 a ℓ m i t t' c c').symm
  | .grid p, .l2 t c => isFalse (gadgetBodyGraph_adj_grid_l2 a ℓ m p t c)
  | .l2 t c, .grid p => isFalse (gadgetBodyGraph_adj_l2_grid a ℓ m t c p)
  | .grid p, .l3 i t c => isFalse (gadgetBodyGraph_adj_grid_l3 a ℓ m p i t c)
  | .l3 i t c, .grid p => isFalse (gadgetBodyGraph_adj_l3_grid a ℓ m i t c p)
  | .l1 t c, .l1 t' c' => isFalse (gadgetBodyGraph_adj_l1_l1 a ℓ m t t' c c')
  | .l1 t c, .l3 i t' c' => isFalse (gadgetBodyGraph_adj_l1_l3 a ℓ m t t' c c' i)
  | .l3 i t c, .l1 t' c' => isFalse (gadgetBodyGraph_adj_l3_l1 a ℓ m i t t' c c')
  | .l2 t c, .l2 t' c' => isFalse (gadgetBodyGraph_adj_l2_l2 a ℓ m t t' c c')
  | .l3 i t c, .l3 j t' c' => isFalse (gadgetBodyGraph_adj_l3_l3 a ℓ m i j t t' c c')

/-- Vertex set of the standalone grid gadget $\boxplus^{a}_{\ell,2m}$ (Construction 1). -/
inductive GadgetVertex (a ℓ m : ℕ) : Type
  | grid (p : Fin ℓ × Fin (2 * m))
  | l1 (t : Fin ℓ) (c : Fin 2)
  | l2 (t : Fin ℓ) (c : Fin 2)
  | l3 (i : Fin a) (t : Fin ℓ) (c : Fin 2)
  | affix (i : Fin a)
  deriving DecidableEq

/-- Equivalence between `GadgetVertex a ℓ m` and `GadgetBody a ℓ m ⊕ Fin a`. -/
def gadgetVertexEquivSum (a ℓ m : ℕ) :
    GadgetVertex a ℓ m ≃ GadgetBody a ℓ m ⊕ Fin a where
  toFun
    | .grid p => .inl (.grid p)
    | .l1 t c => .inl (.l1 t c)
    | .l2 t c => .inl (.l2 t c)
    | .l3 i t c => .inl (.l3 i t c)
    | .affix i => .inr i
  invFun
    | .inl (.grid p) => .grid p
    | .inl (.l1 t c) => .l1 t c
    | .inl (.l2 t c) => .l2 t c
    | .inl (.l3 i t c) => .l3 i t c
    | .inr i => .affix i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩) | i <;> rfl

instance instFintypeGadgetVertex (a ℓ m : ℕ) : Fintype (GadgetVertex a ℓ m) :=
  Fintype.ofEquiv _ (gadgetVertexEquivSum a ℓ m).symm

/-- Exact vertex count of `GadgetVertex a ℓ m`: `2 * ℓ * (a + 2) + 2 * m * ℓ + a`. -/
@[simp]
theorem card_gadgetVertex (a ℓ m : ℕ) :
    Fintype.card (GadgetVertex a ℓ m) = 2 * ℓ * (a + 2) + 2 * m * ℓ + a := by
  rw [Fintype.card_congr (gadgetVertexEquivSum a ℓ m), Fintype.card_sum, card_gadgetBody,
    Fintype.card_fin]

/-- **Construction 1**: the grid gadget $\boxplus^{a}_{\ell,2m}$ on `GadgetVertex a ℓ m`. -/
def gridGadget (a ℓ m : ℕ) : SimpleGraph (GadgetVertex a ℓ m) where
  Adj u v := match u, v with
    | .grid p, .grid q => (pathGraph ℓ □ cycleGraph (2 * m)).Adj p q
    | .grid p, .l1 t c => p.1 = t ∧ p.2.val = c.val
    | .l1 t c, .grid p => p.1 = t ∧ p.2.val = c.val
    | .l1 t c, .l2 t' c' => t = t' ∧ c = c'
    | .l2 t' c', .l1 t c => t = t' ∧ c = c'
    | .l2 t c, .l3 _ t' c' => t = t' ∧ c = c'
    | .l3 _ t' c', .l2 t c => t = t' ∧ c = c'
    | .l3 i _ _, .affix j => i = j
    | .affix j, .l3 i _ _ => i = j
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | grid p => exact (pathGraph ℓ □ cycleGraph (2 * m)).loopless.irrefl p h
    | _ => exact h⟩

@[simp] theorem gridGadget_adj_grid_grid (a ℓ m : ℕ) (p q : Fin ℓ × Fin (2 * m)) :
    (gridGadget a ℓ m).Adj (.grid p) (.grid q) ↔
      (pathGraph ℓ □ cycleGraph (2 * m)).Adj p q := Iff.rfl
@[simp] theorem gridGadget_adj_grid_l1 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m))
    (t : Fin ℓ) (c : Fin 2) :
    (gridGadget a ℓ m).Adj (.grid p) (.l1 t c) ↔ p.1 = t ∧ p.2.val = c.val := Iff.rfl
@[simp] theorem gridGadget_adj_l1_grid (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) :
    (gridGadget a ℓ m).Adj (.l1 t c) (.grid p) ↔ p.1 = t ∧ p.2.val = c.val := Iff.rfl
@[simp] theorem gridGadget_adj_l1_l2 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gridGadget a ℓ m).Adj (.l1 t c) (.l2 t' c') ↔ t = t' ∧ c = c' := Iff.rfl
@[simp] theorem gridGadget_adj_l2_l1 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gridGadget a ℓ m).Adj (.l2 t c) (.l1 t' c') ↔ t' = t ∧ c' = c := Iff.rfl
@[simp] theorem gridGadget_adj_l2_l3 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) (i : Fin a) :
    (gridGadget a ℓ m).Adj (.l2 t c) (.l3 i t' c') ↔ t = t' ∧ c = c' := Iff.rfl
@[simp] theorem gridGadget_adj_l3_l2 (a ℓ m : ℕ) (i : Fin a) (t t' : Fin ℓ) (c c' : Fin 2) :
    (gridGadget a ℓ m).Adj (.l3 i t c) (.l2 t' c') ↔ t' = t ∧ c' = c := Iff.rfl
@[simp] theorem gridGadget_adj_l3_affix (a ℓ m : ℕ) (i j : Fin a) (t : Fin ℓ) (c : Fin 2) :
    (gridGadget a ℓ m).Adj (.l3 i t c) (.affix j) ↔ i = j := Iff.rfl
@[simp] theorem gridGadget_adj_affix_l3 (a ℓ m : ℕ) (j i : Fin a) (t : Fin ℓ) (c : Fin 2) :
    (gridGadget a ℓ m).Adj (.affix j) (.l3 i t c) ↔ i = j := Iff.rfl
@[simp] theorem gridGadget_adj_grid_l2 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m)) (t : Fin ℓ)
    (c : Fin 2) : ¬ (gridGadget a ℓ m).Adj (.grid p) (.l2 t c) := id
@[simp] theorem gridGadget_adj_l2_grid (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) : ¬ (gridGadget a ℓ m).Adj (.l2 t c) (.grid p) := id
@[simp] theorem gridGadget_adj_grid_l3 (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m)) (i : Fin a)
    (t : Fin ℓ) (c : Fin 2) : ¬ (gridGadget a ℓ m).Adj (.grid p) (.l3 i t c) := id
@[simp] theorem gridGadget_adj_l3_grid (a ℓ m : ℕ) (i : Fin a) (t : Fin ℓ) (c : Fin 2)
    (p : Fin ℓ × Fin (2 * m)) : ¬ (gridGadget a ℓ m).Adj (.l3 i t c) (.grid p) := id
@[simp] theorem gridGadget_adj_grid_affix (a ℓ m : ℕ) (p : Fin ℓ × Fin (2 * m)) (j : Fin a) :
    ¬ (gridGadget a ℓ m).Adj (.grid p) (.affix j) := id
@[simp] theorem gridGadget_adj_affix_grid (a ℓ m : ℕ) (j : Fin a) (p : Fin ℓ × Fin (2 * m)) :
    ¬ (gridGadget a ℓ m).Adj (.affix j) (.grid p) := id
@[simp] theorem gridGadget_adj_l1_l1 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.l1 t c) (.l1 t' c') := id
@[simp] theorem gridGadget_adj_l1_l3 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) (i : Fin a) :
    ¬ (gridGadget a ℓ m).Adj (.l1 t c) (.l3 i t' c') := id
@[simp] theorem gridGadget_adj_l3_l1 (a ℓ m : ℕ) (i : Fin a) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.l3 i t c) (.l1 t' c') := id
@[simp] theorem gridGadget_adj_l1_affix (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2) (j : Fin a) :
    ¬ (gridGadget a ℓ m).Adj (.l1 t c) (.affix j) := id
@[simp] theorem gridGadget_adj_affix_l1 (a ℓ m : ℕ) (j : Fin a) (t : Fin ℓ) (c : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.affix j) (.l1 t c) := id
@[simp] theorem gridGadget_adj_l2_l2 (a ℓ m : ℕ) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.l2 t c) (.l2 t' c') := id
@[simp] theorem gridGadget_adj_l2_affix (a ℓ m : ℕ) (t : Fin ℓ) (c : Fin 2) (j : Fin a) :
    ¬ (gridGadget a ℓ m).Adj (.l2 t c) (.affix j) := id
@[simp] theorem gridGadget_adj_affix_l2 (a ℓ m : ℕ) (j : Fin a) (t : Fin ℓ) (c : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.affix j) (.l2 t c) := id
@[simp] theorem gridGadget_adj_l3_l3 (a ℓ m : ℕ) (i j : Fin a) (t t' : Fin ℓ) (c c' : Fin 2) :
    ¬ (gridGadget a ℓ m).Adj (.l3 i t c) (.l3 j t' c') := id
@[simp] theorem gridGadget_adj_affix_affix (a ℓ m : ℕ) (i j : Fin a) :
    ¬ (gridGadget a ℓ m).Adj (.affix i) (.affix j) := id

instance instDecidableRelGridGadgetAdj (a ℓ m : ℕ) :
    DecidableRel (gridGadget a ℓ m).Adj
  | .grid p, .grid q =>
      decidable_of_iff
        (((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
          (((p.2 - q.2).val = 1 ∨ (q.2 - p.2).val = 1) ∧ p.1 = q.1))
        (by rw [gridGadget_adj_grid_grid, boxProd_adj, pathGraph_adj, cycleGraph_adj'])
  | .grid p, .l1 t c => decidable_of_iff _ (gridGadget_adj_grid_l1 a ℓ m p t c).symm
  | .l1 t c, .grid p => decidable_of_iff _ (gridGadget_adj_l1_grid a ℓ m t c p).symm
  | .l1 t c, .l2 t' c' => decidable_of_iff _ (gridGadget_adj_l1_l2 a ℓ m t t' c c').symm
  | .l2 t c, .l1 t' c' => decidable_of_iff _ (gridGadget_adj_l2_l1 a ℓ m t t' c c').symm
  | .l2 t c, .l3 i t' c' => decidable_of_iff _ (gridGadget_adj_l2_l3 a ℓ m t t' c c' i).symm
  | .l3 i t c, .l2 t' c' => decidable_of_iff _ (gridGadget_adj_l3_l2 a ℓ m i t t' c c').symm
  | .l3 i t c, .affix j => decidable_of_iff _ (gridGadget_adj_l3_affix a ℓ m i j t c).symm
  | .affix j, .l3 i t c => decidable_of_iff _ (gridGadget_adj_affix_l3 a ℓ m j i t c).symm
  | .grid p, .l2 t c => isFalse (gridGadget_adj_grid_l2 a ℓ m p t c)
  | .l2 t c, .grid p => isFalse (gridGadget_adj_l2_grid a ℓ m t c p)
  | .grid p, .l3 i t c => isFalse (gridGadget_adj_grid_l3 a ℓ m p i t c)
  | .l3 i t c, .grid p => isFalse (gridGadget_adj_l3_grid a ℓ m i t c p)
  | .grid p, .affix j => isFalse (gridGadget_adj_grid_affix a ℓ m p j)
  | .affix j, .grid p => isFalse (gridGadget_adj_affix_grid a ℓ m j p)
  | .l1 t c, .l1 t' c' => isFalse (gridGadget_adj_l1_l1 a ℓ m t t' c c')
  | .l1 t c, .l3 i t' c' => isFalse (gridGadget_adj_l1_l3 a ℓ m t t' c c' i)
  | .l3 i t c, .l1 t' c' => isFalse (gridGadget_adj_l3_l1 a ℓ m i t t' c c')
  | .l1 t c, .affix j => isFalse (gridGadget_adj_l1_affix a ℓ m t c j)
  | .affix j, .l1 t c => isFalse (gridGadget_adj_affix_l1 a ℓ m j t c)
  | .l2 t c, .l2 t' c' => isFalse (gridGadget_adj_l2_l2 a ℓ m t t' c c')
  | .l2 t c, .affix j => isFalse (gridGadget_adj_l2_affix a ℓ m t c j)
  | .affix j, .l2 t c => isFalse (gridGadget_adj_affix_l2 a ℓ m j t c)
  | .l3 i t c, .l3 j t' c' => isFalse (gridGadget_adj_l3_l3 a ℓ m i j t t' c c')
  | .affix i, .affix j => isFalse (gridGadget_adj_affix_affix a ℓ m i j)

end GridGadgetConstruction

/-! ### 2. Construction 2: Single and Simultaneous Gadget Affix Operations -/

section AffixConstruction

private def multiAffixCrossAdj {V ι : Type*} (A : ι → Finset V)
    (e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)) (ℓ m : ι → ℕ) (u : V) :
    (Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) → Prop
  | ⟨k, .l3 i _ _⟩ => u = (e k i).1
  | ⟨_, _⟩ => False

private def affixCrossAdj {V : Type*} {A : Finset V} (e : Fin A.card ≃ (A : Set V)) {ℓ m : ℕ}
    (u : V) : GadgetBody A.card ℓ m → Prop
  | .l3 i _ _ => u = (e i).1
  | _ => False

/-- **Simultaneous Affix Operation**: affixes a family of grid gadgets
`⊞^{(A k).card}_{ℓ k, 2 * m k}` to `G₀` along `A k ⊆ V` via bijections `e k`. -/
def multiAffixGrid {V : Type*} (G₀ : SimpleGraph V) {ι : Type*} (A : ι → Finset V)
    (e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)) (ℓ m : ι → ℕ) :
    SimpleGraph (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) where
  Adj u v := match u, v with
    | .inl x, .inl y => G₀.Adj x y
    | .inl x, .inr q => multiAffixCrossAdj A e ℓ m x q
    | .inr p, .inl y => multiAffixCrossAdj A e ℓ m y p
    | .inr ⟨k₁, b₁⟩, .inr ⟨k₂, b₂⟩ =>
        ∃ h : k₁ = k₂, (gadgetBodyGraph (A k₂).card (ℓ k₂) (m k₂)).Adj (h ▸ b₁) b₂
  symm := ⟨fun {u v} hadj ↦ by
    rcases u with x | ⟨k₁, b₁⟩ <;> rcases v with y | ⟨k₂, b₂⟩
    · exact hadj.symm
    · exact hadj
    · exact hadj
    · rcases hadj with ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩⟩
  loopless := ⟨fun u hadj ↦ by
    rcases u with x | ⟨k, b⟩
    · exact G₀.loopless.irrefl x hadj
    · rcases hadj with ⟨h, h'⟩
      have heq : h = rfl := rfl
      rw [heq] at h'
      exact (gadgetBodyGraph (A k).card (ℓ k) (m k)).loopless.irrefl b h'⟩

@[simp] theorem multiAffixGrid_adj_inl_inl {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (x y : V) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inl x) (.inl y) ↔ G₀.Adj x y := Iff.rfl
@[simp] theorem multiAffixGrid_adj_inl_inr_l3 {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (x : V)
    (k : ι) (i : Fin (A k).card) (t : Fin (ℓ k)) (c : Fin 2) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inl x) (.inr ⟨k, .l3 i t c⟩) ↔ x = (e k i).1 := Iff.rfl
@[simp] theorem multiAffixGrid_adj_inr_l3_inl {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (k : ι)
    (i : Fin (A k).card) (t : Fin (ℓ k)) (c : Fin 2) (y : V) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k, .l3 i t c⟩) (.inl y) ↔ y = (e k i).1 := Iff.rfl
@[simp] theorem multiAffixGrid_adj_inl_inr_grid {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (x : V)
    (k : ι) (p : Fin (ℓ k) × Fin (2 * m k)) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inl x) (.inr ⟨k, .grid p⟩) := id
@[simp] theorem multiAffixGrid_adj_inr_grid_inl {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (k : ι)
    (p : Fin (ℓ k) × Fin (2 * m k)) (y : V) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k, .grid p⟩) (.inl y) := id
@[simp] theorem multiAffixGrid_adj_inl_inr_l1 {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (x : V)
    (k : ι) (t : Fin (ℓ k)) (c : Fin 2) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inl x) (.inr ⟨k, .l1 t c⟩) := id
@[simp] theorem multiAffixGrid_adj_inr_l1_inl {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (k : ι)
    (t : Fin (ℓ k)) (c : Fin 2) (y : V) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k, .l1 t c⟩) (.inl y) := id
@[simp] theorem multiAffixGrid_adj_inl_inr_l2 {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (x : V)
    (k : ι) (t : Fin (ℓ k)) (c : Fin 2) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inl x) (.inr ⟨k, .l2 t c⟩) := id
@[simp] theorem multiAffixGrid_adj_inr_l2_inl {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (k : ι)
    (t : Fin (ℓ k)) (c : Fin 2) (y : V) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k, .l2 t c⟩) (.inl y) := id
@[simp] theorem multiAffixGrid_adj_inr_inr_same {V ι : Type*} {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (k : ι)
    (b₁ b₂ : GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k, b₁⟩) (.inr ⟨k, b₂⟩) ↔
      (gadgetBodyGraph (A k).card (ℓ k) (m k)).Adj b₁ b₂ :=
  ⟨fun ⟨h, h'⟩ ↦ by have : h = rfl := rfl; rw [this] at h'; exact h', fun h ↦ ⟨rfl, h⟩⟩

theorem multiAffixGrid_adj_inr_inr_ne {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₁ k₂ : ι} (hne : k₁ ≠ k₂)
    (b₁ : GadgetBody (A k₁).card (ℓ k₁) (m k₁))
    (b₂ : GadgetBody (A k₂).card (ℓ k₂) (m k₂)) :
    ¬ (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₁, b₁⟩) (.inr ⟨k₂, b₂⟩) :=
  fun ⟨h, _⟩ ↦ hne h

/-- **Construction 2**: affixes a single grid gadget $\boxplus^{|A|}_{\ell,2m}$ to `G₀` at `A`. -/
def affixGrid {V : Type*} (G₀ : SimpleGraph V) (A : Finset V) (e : Fin A.card ≃ (A : Set V))
    (ℓ m : ℕ) : SimpleGraph (V ⊕ GadgetBody A.card ℓ m) where
  Adj u v := match u, v with
    | .inl x, .inl y => G₀.Adj x y
    | .inl x, .inr b => affixCrossAdj e x b
    | .inr b, .inl y => affixCrossAdj e y b
    | .inr b₁, .inr b₂ => (gadgetBodyGraph A.card ℓ m).Adj b₁ b₂
  symm := ⟨fun {u v} hadj ↦ by
    rcases u with x | b₁ <;> rcases v with y | b₂
    · exact hadj.symm
    · exact hadj
    · exact hadj
    · exact hadj.symm⟩
  loopless := ⟨fun u hadj ↦ by
    rcases u with x | b
    · exact G₀.loopless.irrefl x hadj
    · exact (gadgetBodyGraph A.card ℓ m).loopless.irrefl b hadj⟩

@[simp] theorem affixGrid_adj_inl_inl {V : Type*} {G₀ : SimpleGraph V} {A : Finset V}
    {e : Fin A.card ≃ (A : Set V)} {ℓ m : ℕ} (x y : V) :
    (affixGrid G₀ A e ℓ m).Adj (.inl x) (.inl y) ↔ G₀.Adj x y := Iff.rfl
@[simp] theorem affixGrid_adj_inl_inr_l3 {V : Type*} {G₀ : SimpleGraph V} {A : Finset V}
    {e : Fin A.card ≃ (A : Set V)} {ℓ m : ℕ} (x : V) (i : Fin A.card) (t : Fin ℓ) (c : Fin 2) :
    (affixGrid G₀ A e ℓ m).Adj (.inl x) (.inr (.l3 i t c)) ↔ x = (e i).1 := Iff.rfl
@[simp] theorem affixGrid_adj_inr_l3_inl {V : Type*} {G₀ : SimpleGraph V} {A : Finset V}
    {e : Fin A.card ≃ (A : Set V)} {ℓ m : ℕ} (i : Fin A.card) (t : Fin ℓ) (c : Fin 2) (y : V) :
    (affixGrid G₀ A e ℓ m).Adj (.inr (.l3 i t c)) (.inl y) ↔ y = (e i).1 := Iff.rfl
@[simp] theorem affixGrid_adj_inr_inr {V : Type*} {G₀ : SimpleGraph V} {A : Finset V}
    {e : Fin A.card ≃ (A : Set V)} {ℓ m : ℕ} (b₁ b₂ : GadgetBody A.card ℓ m) :
    (affixGrid G₀ A e ℓ m).Adj (.inr b₁) (.inr b₂) ↔
      (gadgetBodyGraph A.card ℓ m).Adj b₁ b₂ := Iff.rfl

/-- Canonical isomorphism between `affixGrid` and the `Unit`-indexed `multiAffixGrid`. -/
def affixGridIsoMultiAffix {V : Type*} (G₀ : SimpleGraph V) (A : Finset V)
    (e : Fin A.card ≃ (A : Set V)) (ℓ m : ℕ) :
    affixGrid G₀ A e ℓ m ≃g
      multiAffixGrid G₀ (fun _ : Unit ↦ A) (fun _ ↦ e) (fun _ ↦ ℓ) (fun _ ↦ m) where
  toFun
    | .inl x => .inl x
    | .inr b => .inr ⟨(), b⟩
  invFun
    | .inl x => .inl x
    | .inr ⟨_, b⟩ => .inr b
  left_inv u := by rcases u with x | b <;> rfl
  right_inv u := by rcases u with x | ⟨⟨⟩, b⟩ <;> rfl
  map_rel_iff' {u v} := by
    rcases u with x | b₁ <;> rcases v with y | b₂
    · rfl
    · cases b₂ <;> rfl
    · cases b₁ <;> rfl
    · exact multiAffixGrid_adj_inr_inr_same (G₀ := G₀) (A := fun _ : Unit ↦ A)
        (e := fun _ ↦ e) (ℓ := fun _ ↦ ℓ) (m := fun _ ↦ m) () b₁ b₂

/-- Changing the bijection identifying `A` with affix indices yields an isomorphic graph. -/
def affixGrid_iso_of_equiv {V : Type*} (G₀ : SimpleGraph V) (A : Finset V)
    (e₁ e₂ : Fin A.card ≃ (A : Set V)) (ℓ m : ℕ) :
    affixGrid G₀ A e₁ ℓ m ≃g affixGrid G₀ A e₂ ℓ m where
  toFun
    | .inl x => .inl x
    | .inr (.grid p) => .inr (.grid p)
    | .inr (.l1 t c) => .inr (.l1 t c)
    | .inr (.l2 t c) => .inr (.l2 t c)
    | .inr (.l3 i t c) => .inr (.l3 (e₂.symm (e₁ i)) t c)
  invFun
    | .inl x => .inl x
    | .inr (.grid p) => .inr (.grid p)
    | .inr (.l1 t c) => .inr (.l1 t c)
    | .inr (.l2 t c) => .inr (.l2 t c)
    | .inr (.l3 i t c) => .inr (.l3 (e₁.symm (e₂ i)) t c)
  left_inv u := by rcases u with x | (p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩) <;> simp
  right_inv u := by rcases u with x | (p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩) <;> simp
  map_rel_iff' {u v} := by
    rcases u with x | (p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩) <;>
      rcases v with y | (q | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨j, t', c'⟩) <;>
      simp [affixGrid, affixCrossAdj]

/-- Total vertex count of `affixGrid`. -/
theorem card_affixGrid {V : Type*} [Fintype V] (A : Finset V) (ℓ m : ℕ) :
    Fintype.card (V ⊕ GadgetBody A.card ℓ m) =
      Fintype.card V + (2 * ℓ * (A.card + 2) + 2 * m * ℓ) := by
  rw [Fintype.card_sum, card_gadgetBody]

/-- Total vertex count of `multiAffixGrid`. -/
theorem card_multiAffixGrid {V ι : Type*} [Fintype V] [Fintype ι] (A : ι → Finset V)
    (ℓ m : ι → ℕ) :
    Fintype.card (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) =
      Fintype.card V + ∑ k : ι, (2 * ℓ k * ((A k).card + 2) + 2 * m k * ℓ k) := by
  simp [Fintype.card_sum, Fintype.card_sigma]

/-- Vertex block of gadget `k₀` inside `multiAffixGrid`. -/
def gadgetBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :=
  {v | ∃ b : GadgetBody (A k₀).card (ℓ k₀) (m k₀), v = .inr ⟨k₀, b⟩}

/-- Grid vertex subset of gadget `k₀` inside `multiAffixGrid`. -/
def gridBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :=
  {v | ∃ p : Fin (ℓ k₀) × Fin (2 * m k₀), v = .inr ⟨k₀, .grid p⟩}

/-- Non-grid (`L_1 ∪ L_2 ∪ L_3`) vertex subset of gadget `k₀` inside `multiAffixGrid`. -/
def nonGridBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :=
  gadgetBlock A ℓ m k₀ \ gridBlock A ℓ m k₀

/-- Vertex block of the affixed gadget inside `affixGrid`. -/
def affixGadgetBlock {V : Type*} (A : Finset V) (ℓ m : ℕ) :
    Set (V ⊕ GadgetBody A.card ℓ m) :=
  {v | ∃ b : GadgetBody A.card ℓ m, v = .inr b}

/-- Grid vertex subset inside `affixGrid`. -/
def affixGridBlock {V : Type*} (A : Finset V) (ℓ m : ℕ) :
    Set (V ⊕ GadgetBody A.card ℓ m) :=
  {v | ∃ p : Fin ℓ × Fin (2 * m), v = .inr (.grid p)}

theorem gridBlock_subset_gadgetBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    gridBlock A ℓ m k₀ ⊆ gadgetBlock A ℓ m k₀ := by
  rintro _ ⟨p, rfl⟩; exact ⟨.grid p, rfl⟩

theorem gadgetBlock_eq_nonGridBlock_union_gridBlock {V ι : Type*} (A : ι → Finset V)
    (ℓ m : ι → ℕ) (k₀ : ι) :
    gadgetBlock A ℓ m k₀ = nonGridBlock A ℓ m k₀ ∪ gridBlock A ℓ m k₀ := by
  rw [nonGridBlock, Set.sdiff_union_of_subset (gridBlock_subset_gadgetBlock A ℓ m k₀)]

theorem disjoint_gadgetBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ)
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂) :
    Disjoint (gadgetBlock A ℓ m k₁) (gadgetBlock A ℓ m k₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
    have h := h₁.symm.trans h₂
    injection h with hs
    exact hne (Sigma.ext_iff.mp hs).1

theorem ncard_gadgetBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    (gadgetBlock A ℓ m k₀).ncard = 2 * ℓ k₀ * ((A k₀).card + 2) + 2 * m k₀ * ℓ k₀ := by
  have hinj : Function.Injective
      (fun b : GadgetBody (A k₀).card (ℓ k₀) (m k₀) ↦
        (Sum.inr ⟨k₀, b⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := fun _ _ h ↦ by
    injection h with hs; exact eq_of_heq (Sigma.ext_iff.mp hs).2
  have heq : gadgetBlock A ℓ m k₀ = Set.range
      (fun b : GadgetBody (A k₀).card (ℓ k₀) (m k₀) ↦
        (Sum.inr ⟨k₀, b⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := by
    ext v; simp [gadgetBlock, eq_comm]
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_gadgetBody]

theorem ncard_gridBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    (gridBlock A ℓ m k₀).ncard = 2 * m k₀ * ℓ k₀ := by
  have hinj : Function.Injective
      (fun p : Fin (ℓ k₀) × Fin (2 * m k₀) ↦
        (Sum.inr ⟨k₀, .grid p⟩ :
          V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := fun _ _ h ↦ by
    injection h with hs
    have h2 : GadgetBody.grid _ = GadgetBody.grid _ := eq_of_heq (Sigma.ext_iff.mp hs).2
    injection h2
  have heq : gridBlock A ℓ m k₀ = Set.range
      (fun p : Fin (ℓ k₀) × Fin (2 * m k₀) ↦
        (Sum.inr ⟨k₀, .grid p⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := by
    ext v; simp [gridBlock, eq_comm]
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

theorem ncard_nonGridBlock {V ι : Type*} (A : ι → Finset V) (ℓ m : ι → ℕ) (k₀ : ι) :
    (nonGridBlock A ℓ m k₀).ncard = 2 * ℓ k₀ * ((A k₀).card + 2) := by
  have hfin_gad : (gadgetBlock A ℓ m k₀).Finite := by
    have heq : gadgetBlock A ℓ m k₀ = Set.range
        (fun b : GadgetBody (A k₀).card (ℓ k₀) (m k₀) ↦
          (Sum.inr ⟨k₀, b⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) := by
      ext v; simp [gadgetBlock, eq_comm]
    rw [heq]; exact Set.finite_range _
  have hfin_grid : (gridBlock A ℓ m k₀).Finite :=
    hfin_gad.subset (gridBlock_subset_gadgetBlock A ℓ m k₀)
  have hdisj : Disjoint (gridBlock A ℓ m k₀) (nonGridBlock A ℓ m k₀) :=
    disjoint_sdiff_self_right
  have hsum := Set.ncard_union_eq hdisj hfin_grid hfin_gad.sdiff
  have hunion : gridBlock A ℓ m k₀ ∪ nonGridBlock A ℓ m k₀ = gadgetBlock A ℓ m k₀ := by
    rw [nonGridBlock, Set.union_sdiff_cancel (gridBlock_subset_gadgetBlock A ℓ m k₀)]
  rw [hunion, ncard_gadgetBlock, ncard_gridBlock] at hsum
  omega

private def extractGrid {V ι : Type*} {A : ι → Finset V} {ℓ m : ι → ℕ} {k₀ : ι}
    (v : gridBlock A ℓ m k₀) : Fin (ℓ k₀) × Fin (2 * m k₀) :=
  match hv : v.1 with
  | .inl _ => False.elim (by obtain ⟨p, hp⟩ := v.2; simp [hv] at hp)
  | .inr ⟨k, .grid p⟩ =>
    have hk : k = k₀ := by
      obtain ⟨q, hq⟩ := v.2
      have := hq ▸ hv
      injection this with h1
      exact (Sigma.ext_iff.mp h1).1.symm
    hk ▸ p
  | .inr ⟨_, .l1 _ _⟩ => False.elim (by
      obtain ⟨p, hp⟩ := v.2; have := hp ▸ hv; injection this with h1
      rcases Sigma.ext_iff.mp h1 with ⟨hk, h2⟩; cases hk; simp at h2)
  | .inr ⟨_, .l2 _ _⟩ => False.elim (by
      obtain ⟨p, hp⟩ := v.2; have := hp ▸ hv; injection this with h1
      rcases Sigma.ext_iff.mp h1 with ⟨hk, h2⟩; cases hk; simp at h2)
  | .inr ⟨_, .l3 _ _ _⟩ => False.elim (by
      obtain ⟨p, hp⟩ := v.2; have := hp ▸ hv; injection this with h1
      rcases Sigma.ext_iff.mp h1 with ⟨hk, h2⟩; cases hk; simp at h2)

/-- Graph isomorphism between the induced grid block of `multiAffixGrid` and
`pathGraph (ℓ k₀) □ cycleGraph (2 * m k₀)`. -/
def gridBlockIso {V ι : Type*} (G₀ : SimpleGraph V) (A : ι → Finset V)
    (e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)) (ℓ m : ι → ℕ) (k₀ : ι) :
    (multiAffixGrid G₀ A e ℓ m).induce (gridBlock A ℓ m k₀) ≃g
      pathGraph (ℓ k₀) □ cycleGraph (2 * m k₀) where
  toFun v := extractGrid v
  invFun p := ⟨.inr ⟨k₀, .grid p⟩, p, rfl⟩
  left_inv v := by obtain ⟨_, p, rfl⟩ := v; rfl
  right_inv p := rfl
  map_rel_iff' {u v} := by
    obtain ⟨_, p, rfl⟩ := u; obtain ⟨_, q, rfl⟩ := v
    exact (multiAffixGrid_adj_inr_inr_same (G₀ := G₀) (e := e) k₀ (.grid p) (.grid q)).symm

@[simp]
theorem gridBlockIso_symm_apply {V ι : Type*} (G₀ : SimpleGraph V) (A : ι → Finset V)
    (e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)) (ℓ m : ι → ℕ) (k₀ : ι)
    (p : Fin (ℓ k₀) × Fin (2 * m k₀)) :
    ((gridBlockIso G₀ A e ℓ m k₀).symm p).1 = .inr ⟨k₀, .grid p⟩ := by
  rfl

end AffixConstruction

/-! ### 3. Lemmas 2.1, 2.2, and 2.3 Wrappers and Counterexample -/

section ForcingAndCylinderWrappers

/-- **Lemma 2.1**: on a finite bipartite graph `(V₁, V₂)` with minimum degree at least `2`,
`G.zeroForcingClosure T ⊆ G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂)`. -/
theorem lemma_2_1_zeroForcingClosure_bipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {V₁ V₂ : Set V} (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) (T : Set V) :
    G.zeroForcingClosure T ⊆ G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂) :=
  G.zeroForcingClosure_subset_starClosure_union_bipartite_of_degree hbip hdeg T

/-- **Lemma 2.2**: chronological induced-subgraph forcing bound. -/
theorem lemma_2_2_zeroForcingClosure_induce {V : Type*} {G : SimpleGraph V} {X F Y : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq F L)
    (hcov : G.zeroForcingClosure F ⊆ F ∪ {v | v ∈ L.map Prod.snd})
    (hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y) :
    G.zeroForcingClosure F ∩ X ⊆
      Subtype.val '' (G.induce X).zeroForcingClosure (Subtype.val ⁻¹' ((F ∩ X) ∪ Y)) :=
  zeroForcingClosure_inter_subset_induce hL hcov hcross

/-- **Lemma 2.3 (repaired column-projection bound)**: when `2 ≤ n ≤ m` and `T` is a nonempty
monochromatic subset of `P_n □ C_{2m}` with `T.ncard < n`, `starClosure T` occupies at most
`2 * T.ncard - 1` columns. -/
theorem lemma_2_3_starClosure_cols_bound {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) (hTne : T.Nonempty) :
    (Prod.snd '' (pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ 2 * T.ncard - 1 :=
  starClosure_boxProd_pathGraph_cycleGraph_cols_le hn hm hT hcard hTne

/-- **Lemma 2.3 (cardinality bound)**: when `2 ≤ n ≤ m` and `T` is a monochromatic subset of
`P_n □ C_{2m}` with `T.ncard < n`, `((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤
n * T.ncard`. -/
theorem lemma_2_3_starClosure_cylinder_bound {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) :
    ((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ n * T.ncard :=
  starClosure_boxProd_pathGraph_cycleGraph_ncard_le_mul hn hm hT hcard

/-- **Counterexample to the literal `|T|` column bound of Lemma 2.3**: on `P₃ □ C₆`,
`T = {(0, 0), (0, 2)}` has `T.ncard = 2 < 3`, yet its star closure intersects `3` columns. -/
theorem lemma_2_3_cols_counterexample :
    let T : Set (Fin 3 × Fin 6) := {((0 : Fin 3), (0 : Fin 6)), (0, 2)}
    T ⊆ cylinderEvenPart 3 3 ∧ T.ncard = 2 ∧
      (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard = 3 ∧
      ¬ (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard ≤ T.ncard :=
  not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six

end ForcingAndCylinderWrappers

/-! ### 4. Lemma 2.4 and Claim 2.5 on `multiAffixGrid` and `affixGrid` -/

section BoundedObservance

private lemma mem_powerDomClosure_of_unique {W : Type*} [Finite W] {G : SimpleGraph W}
    {S : Set W} {u v : W} (hu : u ∈ G.powerDomClosure S) (huv : G.Adj u v)
    (huniq : ∀ w, G.Adj u w → w ≠ v → w ∈ G.powerDomClosure S) :
    v ∈ G.powerDomClosure S := by
  by_cases hv : v ∈ G.powerDomClosure S
  · exact hv
  · rw [← G.zeroForcingStep_powerDomClosure S, mem_zeroForcingStep]
    exact Or.inr ⟨u, (zeroForces_iff G _ u v).mpr ⟨hu, hv, huv, fun w haw hw ↦ by
      by_contra hne; exact hw (huniq w haw hne)⟩⟩

private lemma multiAffixGrid_adj_inl_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} (a : V)
    (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inl a) u ↔
      (∃ y : V, u = .inl y ∧ G₀.Adj a y) ∨
        ∃ (k : ι) (i : Fin (A k).card) (t : Fin (ℓ k)) (c : Fin 2),
          u = .inr ⟨k, .l3 i t c⟩ ∧ a = (e k i).1 := by
  constructor
  · intro hadj
    rcases u with y | ⟨k, b⟩
    · exact Or.inl ⟨y, rfl, hadj⟩
    · rcases b with p | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩
      · exact absurd hadj (multiAffixGrid_adj_inl_inr_grid a k p)
      · exact absurd hadj (multiAffixGrid_adj_inl_inr_l1 a k t c)
      · exact absurd hadj (multiAffixGrid_adj_inl_inr_l2 a k t c)
      · exact Or.inr ⟨k, i, t, c, rfl, (multiAffixGrid_adj_inl_inr_l3 a k i t c).mp hadj⟩
  · rintro (⟨y, rfl, hadj⟩ | ⟨k, i, t, c, rfl, ha⟩)
    · exact hadj
    · exact (multiAffixGrid_adj_inl_inr_l3 a k i t c).mpr ha

private lemma multiAffixGrid_adj_inr_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι}
    (b : GadgetBody (A k₀).card (ℓ k₀) (m k₀))
    (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₀, b⟩) u ↔
      (∃ x : V, u = .inl x ∧ multiAffixCrossAdj A e ℓ m x ⟨k₀, b⟩) ∨
        ∃ b' : GadgetBody (A k₀).card (ℓ k₀) (m k₀),
          u = .inr ⟨k₀, b'⟩ ∧ (gadgetBodyGraph (A k₀).card (ℓ k₀) (m k₀)).Adj b b' := by
  rcases u with x | ⟨k, b'⟩
  · constructor
    · intro h; left; exact ⟨x, rfl, h⟩
    · rintro (⟨y, hy, h⟩ | ⟨_, h, _⟩)
      · cases hy; exact h
      · cases h
  · constructor
    · rintro ⟨rfl, h⟩; right; exact ⟨b', rfl, h⟩
    · rintro (⟨_, h, _⟩ | ⟨b'', hb, h⟩)
      · cases h
      · injection hb with hs; rcases Sigma.ext_iff.mp hs with ⟨rfl, h'⟩
        cases eq_of_heq h'; exact ⟨rfl, h⟩

private lemma multiAffixGrid_adj_l1_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι} (t : Fin (ℓ k₀))
    (c : Fin 2) (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₀, .l1 t c⟩) u ↔
      u = .inr ⟨k₀, .l2 t c⟩ ∨
        ∃ hc : c.val < 2 * m k₀, u = .inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ := by
  rw [multiAffixGrid_adj_inr_iff]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨b', rfl, h⟩)
    · exact False.elim h
    · rcases b' with ⟨t', j⟩ | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i, t', c'⟩
      · obtain ⟨rfl, hj⟩ := h
        have hp : (t', ⟨c.val, hj ▸ j.isLt⟩) = (t', j) := Prod.ext rfl (Fin.ext hj.symm)
        exact Or.inr ⟨hj ▸ j.isLt, by rw [hp]⟩
      · exact absurd h (by simp)
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inl rfl
      · exact absurd h (by simp)
  · rintro (rfl | ⟨hc, rfl⟩)
    · exact Or.inr ⟨.l2 t c, rfl, by simp⟩
    · exact Or.inr ⟨.grid (t, ⟨c.val, hc⟩), rfl, by simp⟩

private lemma multiAffixGrid_adj_l2_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι} (t : Fin (ℓ k₀))
    (c : Fin 2) (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₀, .l2 t c⟩) u ↔
      u = .inr ⟨k₀, .l1 t c⟩ ∨ ∃ i : Fin (A k₀).card, u = .inr ⟨k₀, .l3 i t c⟩ := by
  rw [multiAffixGrid_adj_inr_iff]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨b', rfl, h⟩)
    · exact False.elim h
    · rcases b' with p | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i, t', c'⟩
      · exact absurd h (by simp)
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inl rfl
      · exact absurd h (by simp)
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inr ⟨.l1 t c, rfl, by simp⟩
    · exact Or.inr ⟨.l3 i t c, rfl, by simp⟩

private lemma multiAffixGrid_adj_l3_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι}
    (i : Fin (A k₀).card) (t : Fin (ℓ k₀)) (c : Fin 2)
    (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₀, .l3 i t c⟩) u ↔
      u = .inl (e k₀ i).1 ∨ u = .inr ⟨k₀, .l2 t c⟩ := by
  rw [multiAffixGrid_adj_inr_iff]
  constructor
  · rintro (⟨x, rfl, h⟩ | ⟨b', rfl, h⟩)
    · change x = (e k₀ i).1 at h
      exact Or.inl (congrArg Sum.inl h)
    · rcases b' with p | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨j, t', c'⟩
      · exact False.elim h
      · exact False.elim h
      · obtain ⟨rfl, rfl⟩ := h; exact Or.inr rfl
      · exact False.elim h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨(e k₀ i).1, rfl, rfl⟩
    · exact Or.inr ⟨.l2 t c, rfl, by simp⟩

private lemma multiAffixGrid_adj_grid_iff {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι}
    (p : Fin (ℓ k₀) × Fin (2 * m k₀))
    (u : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :
    (multiAffixGrid G₀ A e ℓ m).Adj (.inr ⟨k₀, .grid p⟩) u ↔
      (∃ q : Fin (ℓ k₀) × Fin (2 * m k₀),
          u = .inr ⟨k₀, .grid q⟩ ∧ (pathGraph (ℓ k₀) □ cycleGraph (2 * m k₀)).Adj p q) ∨
        ∃ c : Fin 2, p.2.val = c.val ∧ u = .inr ⟨k₀, .l1 p.1 c⟩ := by
  rw [multiAffixGrid_adj_inr_iff]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨b', rfl, h⟩)
    · exact False.elim h
    · rcases b' with q | ⟨t', c'⟩ | ⟨t', c'⟩ | ⟨i, t', c'⟩
      · exact Or.inl ⟨q, rfl, h⟩
      · obtain ⟨rfl, hp2⟩ := h; exact Or.inr ⟨c', hp2, rfl⟩
      · exact False.elim h
      · exact False.elim h
  · rintro (⟨q, rfl, h⟩ | ⟨c, hval, rfl⟩)
    · exact Or.inr ⟨.grid q, rfl, h⟩
    · exact Or.inr ⟨.l1 p.1 c, rfl, by simp [hval]⟩

/-- **Lemma 2.4 (Part 1, general block version)**: if `A k₀` is nonempty, `1 ≤ m k₀`, and
`Sum.inl '' A k₀ ⊆ S`, then every vertex of `gadgetBlock A ℓ m k₀` is observed by `S`. -/
theorem gadgetBlock_subset_powerDomClosure_of_subset {V ι : Type*} [Finite V] [Finite ι]
    {G₀ : SimpleGraph V} {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)}
    {ℓ m : ι → ℕ} {k₀ : ι} (hA_ne : (A k₀).Nonempty) (hm : 1 ≤ m k₀)
    {S : Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))}
    (hsub : Sum.inl '' (A k₀ : Set V) ⊆ S) :
    gadgetBlock A ℓ m k₀ ⊆ (multiAffixGrid G₀ A e ℓ m).powerDomClosure S := by
  let G := multiAffixGrid G₀ A e ℓ m
  let Obs := G.powerDomClosure S
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let i₀ : Fin (A k₀).card := (e k₀).symm ⟨a₀, ha₀⟩
  have hl3 : ∀ (i : Fin (A k₀).card) (t : Fin (ℓ k₀)) (c : Fin 2),
      Sum.inr ⟨k₀, .l3 i t c⟩ ∈ Obs := fun i t c ↦
    G.setClosedNeighborSet_subset_powerDomClosure S <|
      (G.mem_setClosedNeighborSet S _).mpr
        (Or.inr ⟨.inl (e k₀ i).1, hsub ⟨(e k₀ i).1, (e k₀ i).2, rfl⟩, by simp [G]⟩)
  have hl2 : ∀ (t : Fin (ℓ k₀)) (c : Fin 2), Sum.inr ⟨k₀, .l2 t c⟩ ∈ Obs := fun t c ↦ by
    refine mem_powerDomClosure_of_unique (hl3 i₀ t c) (by simp [G]) fun w haw hne ↦ ?_
    rw [multiAffixGrid_adj_l3_iff] at haw
    rcases haw with rfl | rfl
    · exact G.subset_powerDomClosure S (hsub ⟨(e k₀ i₀).1, (e k₀ i₀).2, rfl⟩)
    · exact absurd rfl hne
  have hl1 : ∀ (t : Fin (ℓ k₀)) (c : Fin 2), Sum.inr ⟨k₀, .l1 t c⟩ ∈ Obs := fun t c ↦ by
    refine mem_powerDomClosure_of_unique (hl2 t c) (by simp [G]) fun w haw hne ↦ ?_
    rw [multiAffixGrid_adj_l2_iff] at haw
    rcases haw with rfl | ⟨i, rfl⟩
    · exact absurd rfl hne
    · exact hl3 i t c
  have hgrid01 : ∀ (t : Fin (ℓ k₀)) (c : Fin 2) (hc : c.val < 2 * m k₀),
      Sum.inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ ∈ Obs := fun t c hc ↦ by
    refine mem_powerDomClosure_of_unique (hl1 t c) (by simp [G]) fun w haw hne ↦ ?_
    rw [multiAffixGrid_adj_l1_iff] at haw
    rcases haw with rfl | ⟨hc', rfl⟩
    · exact hl2 t c
    · exact absurd rfl hne
  have hgrid : ∀ (j : ℕ) (hj : j < 2 * m k₀) (t : Fin (ℓ k₀)),
      Sum.inr ⟨k₀, .grid (t, ⟨j, hj⟩)⟩ ∈ Obs := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj t
      by_cases hj2 : j < 2
      · exact hgrid01 t ⟨j, hj2⟩ hj
      · have hj'lt : j - 1 < j := by omega
        have hj'bound : j - 1 < 2 * m k₀ := by omega
        have : NeZero (2 * m k₀) := ⟨by omega⟩
        have h1val : (1 : Fin (2 * m k₀)).val = 1 := Fin.val_one_of_two_le (by omega)
        have heq : (⟨j - 1, hj'bound⟩ + 1 : Fin (2 * m k₀)) = ⟨j, hj⟩ := by
          ext; simp only [Fin.val_add, h1val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine mem_powerDomClosure_of_unique (ih (j - 1) hj'lt hj'bound t)
          ?_ fun w haw hne ↦ ?_
        · simp only [G, multiAffixGrid_adj_inr_inr_same, gadgetBodyGraph_adj_grid_grid,
            boxProd_adj, and_true]
          right
          exact heq ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨j - 1, hj'bound⟩
        · rw [multiAffixGrid_adj_grid_iff] at haw
          rcases haw with ⟨⟨t', q'⟩, rfl, hadj⟩ | ⟨c, _, rfl⟩
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨_, rfl⟩ | ⟨hcyc, rfl⟩
            · exact ih (j - 1) hj'lt hj'bound t'
            · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with hq | hq
              · dsimp only at hq hne
                cases hq.trans heq
                exact absurd rfl hne
              · have hqlt : q'.val < j - 1 := by
                  dsimp only at hq
                  have hqv := congrArg Fin.val hq
                  simp only [Fin.val_add, h1val] at hqv
                  by_cases hwrap : q'.val + 1 < 2 * m k₀
                  · rw [Nat.mod_eq_of_lt hwrap] at hqv; omega
                  · have hmod : q'.val + 1 = 2 * m k₀ := by omega
                    rw [hmod, Nat.mod_self] at hqv; omega
                exact ih q'.val (hqlt.trans hj'lt) q'.isLt t
          · exact hl1 t c
  rintro _ ⟨b, rfl⟩
  rcases b with ⟨t, j⟩ | ⟨t, c⟩ | ⟨t, c⟩ | ⟨i, t, c⟩
  · exact hgrid j.val j.isLt t
  · exact hl1 t c
  · exact hl2 t c
  · exact hl3 i t c

/-- **Claim 2.5**: in `multiAffixGrid` with `A k₀ ⊈ S` and `s + 1` external leaves at each vertex
of `A k₀` (where `S.card ≤ s`), if a grid vertex `(t, c)` (`c : Fin 2`) is dominated or forced by
`l1 t c`, then `S` meets `N[l2 t c]`. -/
theorem claim_2_5_multiAffixGrid {V ι : Type*} {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι} {s : ℕ}
    (hleaves : ∀ a ∈ A k₀, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k)
    {S : Finset (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))} (hS : S.card ≤ s)
    (hnot : ¬ (Sum.inl '' (A k₀ : Set V) :
      Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _))
    {L : List ((V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) ×
        (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)))}
    (hL : (multiAffixGrid G₀ A e ℓ m).IsForcingSeq
      ((multiAffixGrid G₀ A e ℓ m).setClosedNeighborSet (S : Set _)) L)
    (t : Fin (ℓ k₀)) (c : Fin 2) (hc : c.val < 2 * m k₀)
    (hobs : (Sum.inr ⟨k₀, .l1 t c⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) ∈
        (S : Set _) ∨
      ((Sum.inr ⟨k₀, .l1 t c⟩ : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)),
        .inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩) ∈ L) :
    ∃ u ∈ (S : Set _),
      u ∈ (multiAffixGrid G₀ A e ℓ m).closedNeighborSet (Sum.inr ⟨k₀, .l2 t c⟩) := by
  let G := multiAffixGrid G₀ A e ℓ m
  let F := G.setClosedNeighborSet (S : Set _)
  let x : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k) := .inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩
  let y : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k) := .inr ⟨k₀, .l1 t c⟩
  let z : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k) := .inr ⟨k₀, .l2 t c⟩
  by_contra hnone
  push Not at hnone
  have hyS : y ∉ (S : Set _) := fun hy ↦ hnone y hy (by simp [mem_closedNeighborSet, y])
  have hzS : z ∉ (S : Set _) := fun hz ↦ hnone z hz (G.self_mem_closedNeighborSet z)
  obtain ⟨i₁, hi₁, hLi₁⟩ := List.getElem_of_mem (hobs.resolve_left hyS)
  have hzf₁ : G.ZeroForces (forcingPrefix F L i₁) y x := by
    have htmp := (isForcingSeq_iff G F L).mp hL ⟨i₁, hi₁⟩
    change G.ZeroForces (forcingPrefix F L i₁) L[i₁].1 L[i₁].2 at htmp
    rwa [hLi₁] at htmp
  rw [zeroForces_iff] at hzf₁
  have hy_not_F : y ∉ F := by
    rintro hyF
    rcases (G.mem_setClosedNeighborSet (S : Set _) y).mp hyF with hy' | ⟨u, huS, huy⟩
    · exact hyS hy'
    · rw [G.adj_comm, multiAffixGrid_adj_l1_iff] at huy
      rcases huy with rfl | ⟨hc', rfl⟩
      · exact hzS huS
      · exact hzf₁.2.1 ((mem_forcingPrefix F L i₁ _).mpr
          (Or.inl ((G.mem_setClosedNeighborSet (S : Set _) _).mpr (Or.inl huS))))
  obtain ⟨_, hi₂_take, hLi₂⟩ :=
    List.mem_map.mp (((mem_forcingPrefix F L i₁ y).mp hzf₁.1).resolve_left hy_not_F)
  obtain ⟨j₂, hj₂_take, rfl⟩ := List.mem_take_iff_getElem.mp hi₂_take
  have hj₂_lt_i₁ : j₂ < i₁ := Nat.lt_of_lt_of_le (by omega) (by simp)
  have hj₂_lt : j₂ < L.length := hj₂_lt_i₁.trans hi₁
  have hzf₂ : G.ZeroForces (forcingPrefix F L j₂) L[j₂].1 y := by
    have htmp := (isForcingSeq_iff G F L).mp hL ⟨j₂, hj₂_lt⟩
    change G.ZeroForces (forcingPrefix F L j₂) L[j₂].1 L[j₂].2 at htmp
    rwa [hLi₂] at htmp
  rw [zeroForces_iff] at hzf₂
  have hLz : L[j₂].1 = z := by
    have hadj : G.Adj y L[j₂].1 := hzf₂.2.2.1.symm
    rw [multiAffixGrid_adj_l1_iff] at hadj
    rcases hadj with h | ⟨_, h⟩
    · exact h
    · change L[j₂].1 = x at h
      exact absurd (forcingPrefix_mono F L hj₂_lt_i₁.le (by rw [← h]; exact hzf₂.1)) hzf₁.2.1
  obtain ⟨_, ⟨a, haA, rfl⟩, haS⟩ := Set.not_subset.mp hnot
  let idx : Fin (A k₀).card := (e k₀).symm ⟨a, haA⟩
  have hidx : (e k₀ idx).1 = a := congrArg Subtype.val ((e k₀).apply_symm_apply ⟨a, haA⟩)
  let w : V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k) := .inr ⟨k₀, .l3 idx t c⟩
  have hw_prefix2 : w ∈ forcingPrefix F L j₂ := by
    by_contra hw_not
    have hwy : w = y := hzf₂.2.2.2 w (hLz ▸ by simp [G, z, w]) hw_not
    simp [w, y] at hwy
  have hwS : w ∉ (S : Set _) := fun hw ↦
    hnone w hw ((G.mem_closedNeighborSet z w).mpr (Or.inr (by simp [G, z, w])))
  have hw_not_F : w ∉ F := by
    rintro hwF
    rcases (G.mem_setClosedNeighborSet (S : Set _) w).mp hwF with hw' | ⟨u, huS, huw⟩
    · exact hwS hw'
    · rw [G.adj_comm, multiAffixGrid_adj_l3_iff] at huw
      rcases huw with rfl | rfl
      · exact haS (hidx ▸ huS)
      · exact hzS huS
  obtain ⟨_, hi₃_take, hLi₃⟩ :=
    List.mem_map.mp (((mem_forcingPrefix F L j₂ w).mp hw_prefix2).resolve_left hw_not_F)
  obtain ⟨j₃, hj₃_take, rfl⟩ := List.mem_take_iff_getElem.mp hi₃_take
  have hj₃_lt_j₂ : j₃ < j₂ := by omega
  have hj₃_lt : j₃ < L.length := hj₃_lt_j₂.trans hj₂_lt
  have hzf₃ : G.ZeroForces (forcingPrefix F L j₃) L[j₃].1 w := by
    have htmp := (isForcingSeq_iff G F L).mp hL ⟨j₃, hj₃_lt⟩
    change G.ZeroForces (forcingPrefix F L j₃) L[j₃].1 L[j₃].2 at htmp
    rwa [hLi₃] at htmp
  rw [zeroForces_iff] at hzf₃
  have hLa : L[j₃].1 = .inl a := by
    have hadj : G.Adj w L[j₃].1 := hzf₃.2.2.1.symm
    rw [multiAffixGrid_adj_l3_iff] at hadj
    rcases hadj with h | h
    · exact hidx ▸ h
    · have hy_eq : y = w := hzf₃.2.2.2 y (h ▸ by simp [G, y]) fun hyP ↦
        hzf₂.2.1 (forcingPrefix_mono F L hj₃_lt_j₂.le hyP)
      simp [y, w] at hy_eq
  obtain ⟨Leaves, hLeaves_card, hLeaves⟩ := hleaves a haA
  have hnot_sub : ¬ Leaves.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ S := fun hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans hS
    rw [Finset.card_map] at hle; omega
  obtain ⟨_, hqL, hqS⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨ℓ', hℓ'L, rfl⟩ := Finset.mem_map.mp hqL
  obtain ⟨haℓ', huniq_ℓ', hnotA_ℓ'⟩ := hLeaves ℓ' hℓ'L
  have hq_prefix3 : Sum.inl ℓ' ∈ forcingPrefix F L j₃ := by
    by_contra hq_not
    have hqw : Sum.inl ℓ' = w := hzf₃.2.2.2 (.inl ℓ') (hLa ▸ haℓ') hq_not
    simp [w] at hqw
  have hq_not_F : Sum.inl ℓ' ∉ F := by
    rintro hqF
    rcases (G.mem_setClosedNeighborSet (S : Set _) _).mp hqF with hq' | ⟨u, huS, huq⟩
    · exact hqS hq'
    · rw [G.adj_comm, multiAffixGrid_adj_inl_iff] at huq
      rcases huq with ⟨u', rfl, hu'ℓ'⟩ | ⟨k, i', _, _, rfl, hℓ'eq⟩
      · exact haS ((huniq_ℓ' u' hu'ℓ') ▸ huS)
      · exact hnotA_ℓ' k (hℓ'eq ▸ (e k i').2)
  obtain ⟨_, hi₄_take, hLi₄⟩ :=
    List.mem_map.mp (((mem_forcingPrefix F L j₃ _).mp hq_prefix3).resolve_left hq_not_F)
  obtain ⟨j₄, hj₄_take, rfl⟩ := List.mem_take_iff_getElem.mp hi₄_take
  have hj₄_lt_j₃ : j₄ < j₃ := by omega
  have hj₄_lt : j₄ < L.length := hj₄_lt_j₃.trans hj₃_lt
  have hzf₄ : G.ZeroForces (forcingPrefix F L j₄) L[j₄].1 (.inl ℓ') := by
    have htmp := (isForcingSeq_iff G F L).mp hL ⟨j₄, hj₄_lt⟩
    change G.ZeroForces (forcingPrefix F L j₄) L[j₄].1 L[j₄].2 at htmp
    rwa [hLi₄] at htmp
  rw [zeroForces_iff] at hzf₄
  have hLa₄ : L[j₄].1 = .inl a := by
    have hadj : G.Adj (.inl ℓ') L[j₄].1 := hzf₄.2.2.1.symm
    rw [multiAffixGrid_adj_inl_iff] at hadj
    rcases hadj with ⟨u', heq, hℓ'u'⟩ | ⟨k, i', _, _, _, hℓ'eq⟩
    · rw [heq, huniq_ℓ' u' hℓ'u']
    · exact absurd (hℓ'eq ▸ (e k i').2) (hnotA_ℓ' k)
  have hwq : w = Sum.inl ℓ' := hzf₄.2.2.2 w (hLa₄ ▸ by simp [G, w, ← hidx]) fun hwP ↦
    hzf₃.2.1 (forcingPrefix_mono F L hj₄_lt_j₃.le hwP)
  simp [w] at hwq

private lemma degree_pathGraph_le_two (n : ℕ) (r : Fin n) : (pathGraph n).degree r ≤ 2 := by
  classical
  have hsub : (pathGraph n).neighborFinset r ⊆
      ({⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩,
        ⟨min (r.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := fun x hx ↦ by
    rw [mem_neighborFinset, pathGraph_adj] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with hx | hx
    · right; ext; simp only; omega
    · left; ext; simp only; omega
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma closedNeighborSet_cylinder_ncard_le {n m : ℕ} (hm : 2 ≤ m)
    (q₀ : Fin n × Fin (2 * m)) :
    ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀ ∩ cylinderEvenPart n m).ncard ≤ 4 ∧
      ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀ ∩ cylinderOddPart n m).ncard ≤ 4 ∧
      ((pathGraph n □ cycleGraph (2 * m)).closedNeighborSet q₀).ncard ≤ 5 := by
  let H := pathGraph n □ cycleGraph (2 * m)
  let U₁ := cylinderEvenPart n m
  let U₂ := cylinderOddPart n m
  have hbip := isBipartiteWith_boxProd_pathGraph_cycleGraph n m
  have hdeg : H.degree q₀ ≤ 4 := by
    rw [degree_boxProd]
    have hpath := degree_pathGraph_le_two n q₀.1
    have hcyc_aux : ∀ {N : ℕ}, 3 ≤ N → ∀ x : Fin N, (cycleGraph N).degree x = 2 :=
      fun {N} hN x ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
        exact cycleGraph_degree_three_le
    have hcyc : (cycleGraph (2 * m)).degree q₀.2 = 2 := hcyc_aux (by omega) q₀.2
    omega
  have hsub_deg : (H.neighborSet q₀).ncard ≤ 4 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]; exact hdeg
  have hclosed_le : (H.closedNeighborSet q₀).ncard ≤ 5 := by
    rw [closedNeighborSet_def]
    exact (Set.ncard_insert_le q₀ (H.neighborSet q₀)).trans (Nat.succ_le_succ hsub_deg)
  by_cases hq₁ : q₀ ∈ U₁
  · have h1 : H.closedNeighborSet q₀ ∩ U₁ ⊆ {q₀} := by
      rintro x ⟨hx, hxU₁⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact Set.mem_singleton _
      · exact absurd (hbip.mem_of_mem_adj hq₁ hadj) (Set.disjoint_left.mp hbip.disjoint hxU₁)
    have h2 : H.closedNeighborSet q₀ ∩ U₂ ⊆ H.neighborSet q₀ := by
      rintro x ⟨hx, hxU₂⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact absurd hq₁ (Set.disjoint_left.mp hbip.disjoint.symm hxU₂)
      · exact hadj
    exact ⟨(Set.ncard_le_ncard h1 (Set.toFinite _)).trans (by simp),
      (Set.ncard_le_ncard h2 (Set.toFinite _)).trans hsub_deg, hclosed_le⟩
  · have h1 : H.closedNeighborSet q₀ ∩ U₁ ⊆ H.neighborSet q₀ := by
      rintro x ⟨hx, hxU₁⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact absurd hxU₁ hq₁
      · exact hadj
    have h2 : H.closedNeighborSet q₀ ∩ U₂ ⊆ {q₀} := by
      rintro x ⟨hx, hxU₂⟩
      rcases (H.mem_closedNeighborSet q₀ x).mp hx with rfl | hadj
      · exact Set.mem_singleton _
      · exact absurd (hbip.mem_of_mem_adj' hxU₂ hadj) hq₁
    exact ⟨(Set.ncard_le_ncard h1 (Set.toFinite _)).trans hsub_deg,
      (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (by simp), hclosed_le⟩

private def l123Coord {a ℓ m : ℕ} : GadgetBody a ℓ m → Option (Fin ℓ × Fin (2 * m))
  | .grid _ => none
  | .l1 t c => if hc : c.val < 2 * m then some (t, ⟨c.val, hc⟩) else none
  | .l2 t c => if hc : c.val < 2 * m then some (t, ⟨c.val, hc⟩) else none
  | .l3 _ t c => if hc : c.val < 2 * m then some (t, ⟨c.val, hc⟩) else none

private lemma ncard_biUnion_finset_le {α β : Type*} (S : Finset α) (f : α → Set β) (B : ℕ)
    (hf : ∀ u ∈ S, (f u).ncard ≤ B) : (⋃ u ∈ (S : Set α), f u).ncard ≤ B * S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S' ha ih =>
    have hunion : (⋃ u ∈ ((insert a S' : Finset α) : Set α), f u) =
        f a ∪ ⋃ u ∈ (S' : Set α), f u := by ext x; simp
    rw [hunion, Finset.card_insert_of_notMem ha, Nat.mul_succ, Nat.add_comm (B * S'.card) B]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hf a (Finset.mem_insert_self a S'))
      (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)))

/-- **Lemma 2.4 (Part 2, general block version)**: if `A k₀ ⊈ S`, `S.card ≤ s`, every `a ∈ A k₀`
has at least `s + 1` external leaves in `G₀`, and `4 * s < ℓ k₀ ≤ m k₀`, then `S` observes at
most `2 * ℓ k₀ * ((A k₀).card + 3 * s + 2)` vertices of `gadgetBlock A ℓ m k₀`. -/
theorem lemma_2_4_multiAffixGrid_not_subset_le {V ι : Type*} [Finite V] [Finite ι]
    {G₀ : SimpleGraph V} {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)}
    {ℓ m : ι → ℕ} {k₀ : ι} {s : ℕ}
    (hleaves : ∀ a ∈ A k₀, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k)
    (hℓ : 4 * s < ℓ k₀) (hm : ℓ k₀ ≤ m k₀)
    {S : Finset (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))} (hS : S.card ≤ s)
    (hnot : ¬ (Sum.inl '' (A k₀ : Set V) :
      Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _)) :
    ((multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
      gadgetBlock A ℓ m k₀).ncard ≤ 2 * ℓ k₀ * ((A k₀).card + 3 * s + 2) := by
  classical
  let G := multiAffixGrid G₀ A e ℓ m
  let Obs := G.powerDomClosure (S : Set _)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSempty; simp
  have hℓ2 : 2 ≤ ℓ k₀ := by omega
  have hm2 : 2 ≤ m k₀ := by omega
  have hsplit : Obs ∩ gadgetBlock A ℓ m k₀ =
      (Obs ∩ nonGridBlock A ℓ m k₀) ∪ (Obs ∩ gridBlock A ℓ m k₀) := by
    rw [gadgetBlock_eq_nonGridBlock_union_gridBlock, Set.inter_union_distrib_left]
  have hnonGrid : (Obs ∩ nonGridBlock A ℓ m k₀).ncard ≤ 2 * ℓ k₀ * ((A k₀).card + 2) :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
      (ncard_nonGridBlock A ℓ m k₀)
  let F := G.setClosedNeighborSet (S : Set _)
  let X := gridBlock A ℓ m k₀
  obtain ⟨L, hL, _, _, hcov⟩ := exists_isForcingSeq_zeroForcingClosure G F
  let Y : Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) :=
    {v | ∃ (t : Fin (ℓ k₀)) (c : Fin 2) (hc : c.val < 2 * m k₀),
      v = .inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ ∧
        ∃ u ∈ (S : Set _), u ∈ G.closedNeighborSet (.inr ⟨k₀, .l2 t c⟩)}
  have hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y := by
    rintro ⟨u, v⟩ hp huX ⟨q, rfl⟩
    obtain ⟨idx, hidx, hLp⟩ := List.getElem_of_mem hp
    have hzf := (isForcingSeq_iff G F L).mp hL ⟨idx, hidx⟩
    change G.ZeroForces (forcingPrefix F L idx) L[idx].1 L[idx].2 at hzf
    rw [hLp, zeroForces_iff] at hzf
    have hadj : G.Adj (.inr ⟨k₀, .grid q⟩) u := hzf.2.2.1.symm
    rw [multiAffixGrid_adj_grid_iff] at hadj
    rcases hadj with ⟨q', rfl, _⟩ | ⟨c, hval, rfl⟩
    · exact absurd ⟨q', rfl⟩ huX
    · have hc : c.val < 2 * m k₀ := hval ▸ q.2.isLt
      have hqeq : q = (q.1, ⟨c.val, hc⟩) := by ext <;> simp [hval]
      rw [hqeq] at hp ⊢
      exact ⟨q.1, c, hc, rfl,
        claim_2_5_multiAffixGrid hleaves hS hnot hL q.1 c hc (Or.inr hp)⟩
  have hind := lemma_2_2_zeroForcingClosure_induce hL hcov.superset hcross
  let H := pathGraph (ℓ k₀) □ cycleGraph (2 * m k₀)
  let eG := gridBlockIso G₀ A e ℓ m k₀
  let T : Set (Fin (ℓ k₀) × Fin (2 * m k₀)) := eG '' (Subtype.val ⁻¹' ((F ∩ X) ∪ Y))
  have hObsX_le : (Obs ∩ X).ncard ≤ (H.zeroForcingClosure T).ncard := by
    have himg : Obs ∩ X ⊆ Subtype.val '' (eG.symm '' H.zeroForcingClosure T) := by
      rw [show Obs = G.zeroForcingClosure F from G.powerDomClosure_def (S : Set _)]
      refine hind.trans ?_
      rintro v ⟨v', hv', rfl⟩
      refine ⟨v', ?_, rfl⟩
      have hTimg : eG.symm '' T = Subtype.val ⁻¹' ((F ∩ X) ∪ Y) := by
        ext w; constructor
        · rintro ⟨_, ⟨v₀, hv₀, rfl⟩, rfl⟩; rw [eG.symm_apply_apply v₀]; exact hv₀
        · intro hw; exact ⟨eG w, ⟨w, hw, rfl⟩, eG.symm_apply_apply w⟩
      rw [eG.symm.image_zeroForcingClosure T, hTimg]
      exact hv'
    refine (Set.ncard_le_ncard himg (Set.toFinite _)).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ eG.symm.injective]
  let U₁ := cylinderEvenPart (ℓ k₀) (m k₀)
  let U₂ := cylinderOddPart (ℓ k₀) (m k₀)
  have hzf_sub : H.zeroForcingClosure T ⊆ H.starClosure (T ∩ U₁) ∪ H.starClosure (T ∩ U₂) :=
    lemma_2_1_zeroForcingClosure_bipartite
      (isBipartiteWith_boxProd_pathGraph_cycleGraph (ℓ k₀) (m k₀))
      (two_le_degree_boxProd_pathGraph_cycleGraph hℓ2 hm2) T
  let contrib : (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) →
      Set (Fin (ℓ k₀) × Fin (2 * m k₀)) := fun u ↦ match u with
    | .inr ⟨k, .grid p⟩ => if hk : k = k₀ then H.closedNeighborSet (hk ▸ p) else ∅
    | .inr ⟨k, b⟩ => if hk : k = k₀ then {p | l123Coord (hk ▸ b) = some p} else ∅
    | .inl _ => ∅
  have hT_sub : T ⊆ ⋃ u ∈ (S : Set _), contrib u := by
    rintro p ⟨v', hv', rfl⟩
    have hveq : Sum.inr ⟨k₀, .grid (eG v')⟩ = v'.1 :=
      (gridBlockIso_symm_apply G₀ A e ℓ m k₀ (eG v')).symm.trans
        (congrArg Subtype.val (eG.symm_apply_apply v'))
    rcases hv' with ⟨hvF, _⟩ | ⟨t, c, hc, hvY, u, huS, huN⟩
    · rcases (G.mem_setClosedNeighborSet (S : Set _) v'.1).mp hvF with hvS | ⟨u, huS, huv⟩
      · refine Set.mem_iUnion₂.mpr ⟨v'.1, hvS, ?_⟩
        rw [← hveq]; simp [contrib, H.self_mem_closedNeighborSet]
      · rw [← hveq, G.adj_comm, multiAffixGrid_adj_grid_iff] at huv
        refine Set.mem_iUnion₂.mpr ⟨u, huS, ?_⟩
        rcases huv with ⟨q', rfl, hadj⟩ | ⟨c, hval, rfl⟩
        · simpa [contrib] using
            (H.mem_closedNeighborSet q' (eG v')).mpr (Or.inr hadj.symm)
        · have hc : c.val < 2 * m k₀ := hval ▸ (eG v').2.isLt
          have heq : eG v' = ((eG v').1, ⟨c.val, hc⟩) := by ext <;> simp [hval]
          rw [heq]; simp [contrib, l123Coord, hc]
    · have hp_eq : eG v' = (t, ⟨c.val, hc⟩) := by
        have h1 : Sum.inr ⟨k₀, .grid (eG v')⟩ =
            (Sum.inr ⟨k₀, .grid (t, ⟨c.val, hc⟩)⟩ :
              V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k)) := hveq.trans hvY
        injection h1 with hs
        have hg : GadgetBody.grid (eG v') = GadgetBody.grid (t, ⟨c.val, hc⟩) :=
          eq_of_heq (Sigma.ext_iff.mp hs).2
        injection hg
      rw [hp_eq]
      refine Set.mem_iUnion₂.mpr ⟨u, huS, ?_⟩
      rcases (G.mem_closedNeighborSet _ u).mp huN with rfl | hzu
      · simp [contrib, l123Coord, hc]
      · rw [multiAffixGrid_adj_l2_iff] at hzu
        rcases hzu with rfl | ⟨i, rfl⟩ <;> simp [contrib, l123Coord, hc]
  have hsing : ∀ p : Fin (ℓ k₀) × Fin (2 * m k₀),
      ({p} ∩ U₁).ncard ≤ 4 ∧ ({p} ∩ U₂).ncard ≤ 4 ∧ ({p} : Set _).ncard ≤ 5 := fun p ↦
    ⟨(Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (by simp),
     (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (by simp), by simp⟩
  have hcontrib_bnd : ∀ u, (contrib u ∩ U₁).ncard ≤ 4 ∧
      (contrib u ∩ U₂).ncard ≤ 4 ∧ (contrib u).ncard ≤ 5 := by
    intro u
    rcases u with x | ⟨k, b⟩
    · simp [contrib]
    · rcases eq_or_ne k k₀ with rfl | hk
      · cases b with
        | grid p => simpa [contrib] using closedNeighborSet_cylinder_ncard_le hm2 p
        | l1 t c =>
          by_cases hc : c.val < 2 * m k
          · simpa [contrib, l123Coord, hc, eq_comm] using hsing (t, ⟨c.val, hc⟩)
          · simp [contrib, l123Coord, hc]
        | l2 t c =>
          by_cases hc : c.val < 2 * m k
          · simpa [contrib, l123Coord, hc, eq_comm] using hsing (t, ⟨c.val, hc⟩)
          · simp [contrib, l123Coord, hc]
        | l3 _ t c =>
          by_cases hc : c.val < 2 * m k
          · simpa [contrib, l123Coord, hc, eq_comm] using hsing (t, ⟨c.val, hc⟩)
          · simp [contrib, l123Coord, hc]
      · cases b <;> simp [contrib, hk]
  have hTU₁_le : (T ∩ U₁).ncard ≤ 4 * s := by
    have hsub₁ : T ∩ U₁ ⊆ ⋃ u ∈ (S : Set _), (contrib u ∩ U₁) := fun x ⟨hxT, hxU⟩ ↦ by
      obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hT_sub hxT)
      exact Set.mem_iUnion₂.mpr ⟨u, huS, hxu, hxU⟩
    exact (Set.ncard_le_ncard hsub₁ (Set.toFinite _)).trans
      ((ncard_biUnion_finset_le S (fun u ↦ contrib u ∩ U₁) 4 fun u _ ↦ (hcontrib_bnd u).1).trans
        (Nat.mul_le_mul_left 4 hS))
  have hTU₂_le : (T ∩ U₂).ncard ≤ 4 * s := by
    have hsub₂ : T ∩ U₂ ⊆ ⋃ u ∈ (S : Set _), (contrib u ∩ U₂) := fun x ⟨hxT, hxU⟩ ↦ by
      obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hT_sub hxT)
      exact Set.mem_iUnion₂.mpr ⟨u, huS, hxu, hxU⟩
    exact (Set.ncard_le_ncard hsub₂ (Set.toFinite _)).trans
      ((ncard_biUnion_finset_le S (fun u ↦ contrib u ∩ U₂) 4 fun u _ ↦
        (hcontrib_bnd u).2.1).trans (Nat.mul_le_mul_left 4 hS))
  have hT_le : T.ncard ≤ 5 * s :=
    (Set.ncard_le_ncard hT_sub (Set.toFinite _)).trans
      ((ncard_biUnion_finset_le S contrib 5 fun u _ ↦ (hcontrib_bnd u).2.2).trans
        (Nat.mul_le_mul_left 5 hS))
  have hstar₁ := lemma_2_3_starClosure_cylinder_bound hℓ2 hm (Or.inl Set.inter_subset_right)
    (hTU₁_le.trans_lt hℓ)
  have hstar₂ := lemma_2_3_starClosure_cylinder_bound hℓ2 hm (Or.inr Set.inter_subset_right)
    (hTU₂_le.trans_lt hℓ)
  have hpart_sum : (T ∩ U₁).ncard + (T ∩ U₂).ncard = T.ncard := by
    have hdisj : Disjoint (T ∩ U₁) (T ∩ U₂) :=
      (disjoint_cylinderEvenPart_cylinderOddPart (ℓ k₀) (m k₀)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hunion : (T ∩ U₁) ∪ (T ∩ U₂) = T := by
      rw [← Set.inter_union_distrib_left, cylinderEvenPart_union_cylinderOddPart, Set.inter_univ]
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have hObsX_bnd : (Obs ∩ X).ncard ≤ 6 * s * ℓ k₀ := by
    calc (Obs ∩ X).ncard
        ≤ (H.zeroForcingClosure T).ncard := hObsX_le
      _ ≤ (H.starClosure (T ∩ U₁) ∪ H.starClosure (T ∩ U₂)).ncard :=
          Set.ncard_le_ncard hzf_sub (Set.toFinite _)
      _ ≤ (H.starClosure (T ∩ U₁)).ncard + (H.starClosure (T ∩ U₂)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ ℓ k₀ * (T ∩ U₁).ncard + ℓ k₀ * (T ∩ U₂).ncard := Nat.add_le_add hstar₁ hstar₂
      _ = ℓ k₀ * T.ncard := by rw [← Nat.mul_add, hpart_sum]
      _ ≤ ℓ k₀ * (5 * s) := Nat.mul_le_mul_left _ hT_le
      _ ≤ 6 * s * ℓ k₀ := by nlinarith
  calc (Obs ∩ gadgetBlock A ℓ m k₀).ncard
      ≤ (Obs ∩ nonGridBlock A ℓ m k₀).ncard + (Obs ∩ X).ncard := by
        rw [hsplit]; exact Set.ncard_union_le _ _
    _ ≤ 2 * ℓ k₀ * ((A k₀).card + 2) + 6 * s * ℓ k₀ := Nat.add_le_add hnonGrid hObsX_bnd
    _ = 2 * ℓ k₀ * ((A k₀).card + 3 * s + 2) := by ring

/-- **Lemma 2.4 (combined `multiAffixGrid` form)**: under `(hA_ne : (A k₀).Nonempty)`, the
external-leaf condition on `A k₀`, `4 * s < ℓ k₀ ≤ m k₀`, and `S.card ≤ s`:
1. if `Sum.inl '' A k₀ ⊆ S`, then `gadgetBlock A ℓ m k₀ ⊆ Obs(G; S)`;
2. otherwise, `|(Obs(G; S) ∩ gadgetBlock A ℓ m k₀)| ≤ 2 * ℓ k₀ * ((A k₀).card + 3 * s + 2)`. -/
theorem lemma_2_4_multiAffixGrid {V ι : Type*} [Finite V] [Finite ι] {G₀ : SimpleGraph V}
    {A : ι → Finset V} {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι}
    {s : ℕ} (hA_ne : (A k₀).Nonempty)
    (hleaves : ∀ a ∈ A k₀, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k)
    (hℓ : 4 * s < ℓ k₀) (hm : ℓ k₀ ≤ m k₀)
    {S : Finset (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))} (hS : S.card ≤ s) :
    ((Sum.inl '' (A k₀ : Set V) :
        Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _) →
        gadgetBlock A ℓ m k₀ ⊆ (multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _)) ∧
      (¬ (Sum.inl '' (A k₀ : Set V) :
          Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _) →
        ((multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
          gadgetBlock A ℓ m k₀).ncard ≤ 2 * ℓ k₀ * ((A k₀).card + 3 * s + 2)) :=
  ⟨fun hsub ↦ gadgetBlock_subset_powerDomClosure_of_subset hA_ne (by omega) hsub,
   fun hnot ↦ lemma_2_4_multiAffixGrid_not_subset_le hleaves hℓ hm hS hnot⟩

/-- Corollary of Lemma 2.4: when `4 * s < ℓ k₀ ≤ m k₀`, no set `S` with `S.card ≤ s` and
`Sum.inl '' A k₀ ⊈ S` can observe all of `gadgetBlock A ℓ m k₀`. -/
theorem not_gadgetBlock_subset_powerDomClosure_of_not_subset {V ι : Type*} [Finite V]
    [Finite ι] {G₀ : SimpleGraph V} {A : ι → Finset V}
    {e : ∀ k : ι, Fin (A k).card ≃ (A k : Set V)} {ℓ m : ι → ℕ} {k₀ : ι} {s : ℕ}
    (hleaves : ∀ a ∈ A k₀, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ ∀ k : ι, w ∉ A k)
    (hℓ : 4 * s < ℓ k₀) (hm : ℓ k₀ ≤ m k₀)
    {S : Finset (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))} (hS : S.card ≤ s)
    (hnot : ¬ (Sum.inl '' (A k₀ : Set V) :
      Set (V ⊕ Σ k : ι, GadgetBody (A k).card (ℓ k) (m k))) ⊆ (S : Set _)) :
    ¬ gadgetBlock A ℓ m k₀ ⊆
      (multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) := by
  intro hsub
  have hle := lemma_2_4_multiAffixGrid_not_subset_le (e := e) hleaves hℓ hm hS hnot
  have heq : (multiAffixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
      gadgetBlock A ℓ m k₀ = gadgetBlock A ℓ m k₀ := Set.inter_eq_right.mpr hsub
  rw [heq, ncard_gadgetBlock] at hle
  have hℓ_pos : 0 < ℓ k₀ := by omega
  nlinarith

/-- **Lemma 2.4 (Part 1 on `affixGrid`)**: if `A` is nonempty, `1 ≤ m`, and `Sum.inl '' A ⊆ S`,
then every vertex of `affixGadgetBlock A ℓ m` is observed by `S`. -/
theorem lemma_2_4_affixGrid_all_observed {V : Type*} [Finite V] {G₀ : SimpleGraph V}
    {A : Finset V} {e : Fin A.card ≃ (A : Set V)} {ℓ m : ℕ} (hA_ne : A.Nonempty) (hm : 1 ≤ m)
    {S : Set (V ⊕ GadgetBody A.card ℓ m)} (hsub : Sum.inl '' (A : Set V) ⊆ S) :
    affixGadgetBlock A ℓ m ⊆ (affixGrid G₀ A e ℓ m).powerDomClosure S := by
  let φ := affixGridIsoMultiAffix G₀ A e ℓ m
  have hsub' : Sum.inl '' (A : Set V) ⊆ (φ '' S) := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨.inl a, hsub ⟨a, ha, rfl⟩, rfl⟩
  have hblock := gadgetBlock_subset_powerDomClosure_of_subset
    (G₀ := G₀) (A := fun _ : Unit ↦ A) (e := fun _ ↦ e) (ℓ := fun _ ↦ ℓ) (m := fun _ ↦ m)
    (k₀ := ()) hA_ne hm hsub'
  rw [← φ.powerDomClosure S] at hblock
  rintro _ ⟨b, rfl⟩
  obtain ⟨w, hw, hwφ⟩ := hblock ⟨b, rfl⟩
  have hw' : w = .inr b := φ.injective hwφ
  exact hw' ▸ hw

/-- **Lemma 2.4 (Part 2 on `affixGrid`)**: if `A ⊈ S`, `S.card ≤ s`, every vertex of `A` is
adjacent to at least `s + 1` leaves in `V \ A`, and `4 * s < ℓ ≤ m`, then `S` observes at most
`2 * ℓ * (A.card + 3 * s + 2)` vertices of `affixGadgetBlock A ℓ m`. -/
theorem lemma_2_4_affixGrid_not_subset_le {V : Type*} [Finite V] {G₀ : SimpleGraph V}
    {A : Finset V} {e : Fin A.card ≃ (A : Set V)} {ℓ m s : ℕ}
    (hleaves : ∀ a ∈ A, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ w ∉ A)
    (hℓ : 4 * s < ℓ) (hm : ℓ ≤ m) {S : Finset (V ⊕ GadgetBody A.card ℓ m)} (hS : S.card ≤ s)
    (hnot : ¬ (Sum.inl '' (A : Set V) : Set (V ⊕ GadgetBody A.card ℓ m)) ⊆ (S : Set _)) :
    ((affixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
      affixGadgetBlock A ℓ m).ncard ≤ 2 * ℓ * (A.card + 3 * s + 2) := by
  classical
  let φ := affixGridIsoMultiAffix G₀ A e ℓ m
  let S' := S.map φ.toEquiv.toEmbedding
  have hS' : S'.card ≤ s := by simpa [S'] using hS
  have hleaves' : ∀ a ∈ (fun _ : Unit ↦ A) (), ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ ∀ k : Unit, w ∉ A :=
    fun a ha ↦ let ⟨L, hc, hL⟩ := hleaves a ha; ⟨L, hc, fun w hw ↦
      ⟨(hL w hw).1, (hL w hw).2.1, fun _ ↦ (hL w hw).2.2⟩⟩
  have hnot' : ¬ (Sum.inl '' (A : Set V) :
      Set (V ⊕ Σ _ : Unit, GadgetBody A.card ℓ m)) ⊆ (S' : Set _) := by
    intro hsub; refine hnot ?_; rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, hwφ⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hsub ⟨a, ha, rfl⟩))
    rcases w with x | b
    · have hx : Sum.inl x = (Sum.inl a : V ⊕ GadgetBody A.card ℓ m) := φ.injective hwφ
      exact hx ▸ hw
    · simp [φ, affixGridIsoMultiAffix] at hwφ
  have hmain := lemma_2_4_multiAffixGrid_not_subset_le (G₀ := G₀) (A := fun _ : Unit ↦ A)
    (e := fun _ ↦ e) (ℓ := fun _ ↦ ℓ) (m := fun _ ↦ m) (k₀ := ()) hleaves' hℓ hm hS' hnot'
  have hcoe : (S' : Set _) = φ '' (S : Set _) := by ext x; simp [S']
  have himg_block : φ '' affixGadgetBlock A ℓ m =
      gadgetBlock (fun _ : Unit ↦ A) (fun _ ↦ ℓ) (fun _ ↦ m) () := by
    ext x; rcases x with v | ⟨⟨⟩, b⟩
    · simp [affixGadgetBlock, gadgetBlock, φ, affixGridIsoMultiAffix]
    · simp only [Set.mem_image, affixGadgetBlock, gadgetBlock, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨b', rfl⟩, h⟩ ↦ ⟨b', h.symm⟩, fun ⟨b', h⟩ ↦ ⟨.inr b', ⟨b', rfl⟩, h.symm⟩⟩
  rw [hcoe, ← φ.powerDomClosure (S : Set _), ← himg_block,
    ← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective] at hmain
  exact hmain

/-- **Lemma 2.4 (repaired statement on `affixGrid`)**: for `s : ℕ`, `S.card = s`, `4 * s < ℓ ≤ m`,
and `s + 1` external leaves at every vertex of `A`, together with the explicit guard
`(hA_ne : A.Nonempty)` (needed when `s = 0` so `L₃` is nonempty; see
`erratum_lemma_2_4_empty_affix`): if `Sum.inl '' A ⊆ S`, `S` observes the entire affixed gadget;
otherwise `S` observes at most `2 * ℓ * (A.card + 3 * s + 2)` vertices of the affixed gadget. -/
theorem lemma_2_4_bounded_observance_in_grid_gadget {V : Type*} [Finite V] {G₀ : SimpleGraph V}
    {A : Finset V} {e : Fin A.card ≃ (A : Set V)} {ℓ m s : ℕ} (hA_ne : A.Nonempty)
    (hleaves : ∀ a ∈ A, ∃ L : Finset V, s + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : V, G₀.Adj w u → u = a) ∧ w ∉ A)
    (hℓ : 4 * s < ℓ) (hm : ℓ ≤ m) {S : Finset (V ⊕ GadgetBody A.card ℓ m)} (hS : S.card = s) :
    ((Sum.inl '' (A : Set V) : Set (V ⊕ GadgetBody A.card ℓ m)) ⊆ (S : Set _) →
        affixGadgetBlock A ℓ m ⊆ (affixGrid G₀ A e ℓ m).powerDomClosure (S : Set _)) ∧
      (¬ (Sum.inl '' (A : Set V) : Set (V ⊕ GadgetBody A.card ℓ m)) ⊆ (S : Set _) →
        ((affixGrid G₀ A e ℓ m).powerDomClosure (S : Set _) ∩
          affixGadgetBlock A ℓ m).ncard ≤ 2 * ℓ * (A.card + 3 * s + 2)) :=
  ⟨fun hsub ↦ lemma_2_4_affixGrid_all_observed hA_ne (by omega) hsub,
   fun hnot ↦ lemma_2_4_affixGrid_not_subset_le hleaves hℓ hm hS.le hnot⟩

/-- **Erratum witness (Lemma 2.4 missing `A.Nonempty`)**: on `G₀ = ⊥ : SimpleGraph (Fin 1)` with
`A = ∅`, `s = 0`, `ℓ = 5`, `m = 5`, and `S = ∅`, all unguarded hypotheses of Lemma 2.4 hold
(including `Sum.inl '' A ⊆ S` vacuously), yet `affixGadgetBlock A 5 5` is not contained in
`(affixGrid G₀ A e 5 5).powerDomClosure S`. -/
theorem erratum_lemma_2_4_empty_affix :
    let G₀ : SimpleGraph (Fin 1) := ⊥
    let A : Finset (Fin 1) := ∅
    let e : Fin A.card ≃ (A : Set (Fin 1)) :=
      ⟨fun i ↦ Fin.elim0 i, fun x ↦ False.elim (by simpa [A] using x.2),
       fun i ↦ Fin.elim0 i, fun x ↦ False.elim (by simpa [A] using x.2)⟩
    let S : Finset (Fin 1 ⊕ GadgetBody A.card 5 5) := ∅
    (∀ a ∈ A, ∃ L : Finset (Fin 1), 0 + 1 ≤ L.card ∧
      ∀ w ∈ L, G₀.Adj a w ∧ (∀ u : Fin 1, G₀.Adj w u → u = a) ∧ w ∉ A) ∧
      4 * 0 < 5 ∧ 5 ≤ 5 ∧ S.card = 0 ∧
      (Sum.inl '' (A : Set (Fin 1)) : Set (Fin 1 ⊕ GadgetBody A.card 5 5)) ⊆ (S : Set _) ∧
      ¬ affixGadgetBlock A 5 5 ⊆ (affixGrid G₀ A e 5 5).powerDomClosure (S : Set _) := by
  refine ⟨by simp, by omega, by omega, rfl, ?_, fun hsub ↦ ?_⟩
  · intro x ⟨a, ha, _⟩; exact False.elim (Finset.notMem_empty a ha)
  · have hmem := hsub ⟨GadgetBody.l1 ⟨0, by omega⟩ 0, rfl⟩
    simp only [Finset.coe_empty, SimpleGraph.powerDomClosure_empty,
      Set.mem_empty_iff_false] at hmem

end BoundedObservance

end Papers.arxiv_2601_19775
