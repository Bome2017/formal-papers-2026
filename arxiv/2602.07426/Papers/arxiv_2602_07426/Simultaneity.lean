module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07426.Trees
public import Papers.arxiv_2602_07426.LabeledHistories
public import Papers.arxiv_2602_07426.Huffman
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tie-Permitting Labeled Histories, Conjecture 20, and Non-Uniqueness Witnesses

This module formalizes Section 7 (`\label{app:withsim}`) of Emily H. Dickey and Noah A.
Rosenberg, *"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`),
in Lean with standard axioms.

## Main declarations

- `TieLabeledHistory`, `MonotoneHistory`: tie-permitting labeled histories with `z` events
  (surjective descendant-monotone maps `V⁰(t) → Fin z`) and unrestricted descendant-monotone
  assignments into `Fin m`.
- `PlanarLabeledTree.numTieLabeledHistoriesZ`, `UnlabeledTopology.numTieLabeledHistoriesZ`,
  `LabeledTopology.numTieLabeledHistoriesZ`, `UnlabeledTopology.numTotalTieLabeledHistories`,
  `LabeledTopology.numTotalTieLabeledHistories`.
- `UnlabeledTopology.height`, `UnlabeledTopology.leafCount_le_pow_height`,
  `UnlabeledTopology.numTieLabeledHistoriesZ_eq_zero_of_lt_clog`,
  `UnlabeledTopology.numTieLabeledHistoriesZ_internalCount`.
- `SimultaneityConjecturePart1`, `SimultaneityConjecturePart2`, `SimultaneityConjecture`
  (Conjecture 20, `\label{conj:max_r_sim}`), and `simultaneity_part2_implies_part1_of_strictMax`.
- `nonUniqueTree1`, `nonUniqueTree2`, `nonUniqueTree1_eq_hTreeShape`,
  `nonUniqueTree1_ne_nonUniqueTree2`, `numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2`,
  `fig3_nonUnique_23_3_witness`, `erratum_nonUniqueTree_k4_r3`, `erratum_nonUniqueTree_four_le_k`,
  and `table1_base_values_r3`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 7 (`\label{app:withsim}`): `TieLabeledHistory`, `numTieLabeledHistoriesZ`,
    `numTotalTieLabeledHistories`, `SimultaneityConjecture` (`\label{conj:max_r_sim}`),
    `simultaneity_part2_implies_part1_of_strictMax`, `nonUniqueTree1`, `nonUniqueTree2`,
    `fig3_nonUnique_23_3_witness`, `table1_base_values_r3`.

## Formalization notes

- For `r ≥ 3` and `k ≥ 4`, `appendix_paper.tex` (lines 492–494) claims that `T₁(r, k)` and
  `T₂(r, k)` both produce `1` tie-permitting labeled history at `z = k`. In fact, their
  common count equals `1` at `k = 3`, while for every `r ≥ 3` and `k ≥ 4` it is strictly greater
  than `1` (e.g. `4` at `(r, k) = (3, 4)`), proved in `erratum_nonUniqueTree_k4_r3` and
  `erratum_nonUniqueTree_four_le_k`.
- In Table 1 (`appendix_paper.tex`, lines 505–520), for `r = 3` and `n = 5, 7, 9`, the `z = 1`
  entry is reported as `1` (and for `n = 5`, `z = 2` as `0`; for `n = 9`, `z = 2` as `6`; and row
  `Total` for `n = 7, 9` as `4, 19`), whereas `E(U₃*, 1) = 1`, `E(U₅*, 1) = 0`, `E(U₅*, 2) = 1`,
  `E(U₇*, 1) = 0`, `E(U₇*, 2) = 1`, `E(U₇*, 3) = 2`, `E(U₉*, 1) = 0`, `E(U₉*, 2) = 1`,
  `E(U₉*, 3) = 6`, `E(U₉*, 4) = 6` with true totals `1, 1, 3, 13` (`table1_base_values_r3`; see
  also `table1_printed_totals_erratum` in `MainTheorem.lean` for `n = 19..29`).
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Tie-Permitting Labeled Histories and Monotone Histories -/

/-- A tie-permitting labeled history for a planar labeled $r$-furcating tree `t` with `z` events
is a surjective map `V⁰(t) → Fin z` that strictly decreases toward proper descendants. -/
structure TieLabeledHistory {r : ℕ} {α : Type*} (t : PlanarLabeledTree r α) (z : ℕ) where
  /-- Assignment of each internal node of `t` to an event index in `Fin z`. -/
  toFun : t.internalAddrs → Fin z
  /-- Every event index in `Fin z` is realized by at least one internal node. -/
  surj : Function.Surjective toFun
  /-- Strict descendant monotonicity: proper descendants receive strictly smaller indices. -/
  mono' : ∀ {u v : t.internalAddrs}, IsStrictPrefix v.1 u.1 → toFun u < toFun v

namespace TieLabeledHistory
variable {r : ℕ} {α : Type*} {t : PlanarLabeledTree r α} {z : ℕ}

instance : CoeFun (TieLabeledHistory t z) (fun _ ↦ t.internalAddrs → Fin z) := ⟨fun f ↦ f.toFun⟩

@[ext] theorem ext {f g : TieLabeledHistory t z} (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr 1; exact funext h

noncomputable instance instFintype : Fintype (TieLabeledHistory t z) := by
  classical
  exact Fintype.ofEquiv
    { f : t.internalAddrs → Fin z //
      Function.Surjective f ∧ ∀ u v : t.internalAddrs, IsStrictPrefix v.1 u.1 → f u < f v }
    { toFun := fun f ↦ ⟨f.1, f.2.1, fun h ↦ f.2.2 _ _ h⟩,
      invFun := fun f ↦ ⟨f.1, f.surj, fun _ _ h ↦ f.mono' h⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
end TieLabeledHistory

/-- A strictly descendant-monotone assignment of internal nodes of `t` into `Fin m`, without
requiring surjectivity onto `Fin m`. -/
structure MonotoneHistory {r : ℕ} {α : Type*} (t : PlanarLabeledTree r α) (m : ℕ) where
  /-- Assignment of each internal node of `t` to a bounded index in `Fin m`. -/
  toFun : t.internalAddrs → Fin m
  /-- Strict descendant monotonicity: proper descendants receive strictly smaller indices. -/
  mono' : ∀ {u v : t.internalAddrs}, IsStrictPrefix v.1 u.1 → toFun u < toFun v

namespace MonotoneHistory
variable {r : ℕ} {α : Type*} {t : PlanarLabeledTree r α} {m : ℕ}

instance : CoeFun (MonotoneHistory t m) (fun _ ↦ t.internalAddrs → Fin m) := ⟨fun f ↦ f.toFun⟩

@[ext] theorem ext {f g : MonotoneHistory t m} (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr 1; exact funext h

noncomputable instance instFintype : Fintype (MonotoneHistory t m) := by
  classical
  exact Fintype.ofEquiv
    { f : t.internalAddrs → Fin m //
      ∀ u v : t.internalAddrs, IsStrictPrefix v.1 u.1 → f u < f v }
    { toFun := fun f ↦ ⟨f.1, fun h ↦ f.2 _ _ h⟩,
      invFun := fun f ↦ ⟨f.1, fun _ _ h ↦ f.mono' h⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
end MonotoneHistory

namespace PlanarLabeledTree
variable {r : ℕ} {α β : Type*}

/-- Number of tie-permitting labeled histories of `t` with exactly `z` events. -/
noncomputable def numTieLabeledHistoriesZ (t : PlanarLabeledTree r α) (z : ℕ) : ℕ :=
  Fintype.card (TieLabeledHistory t z)

theorem numTieLabeledHistoriesZ_def (t : PlanarLabeledTree r α) (z : ℕ) :
    t.numTieLabeledHistoriesZ z = Fintype.card (TieLabeledHistory t z) := by
  rw [numTieLabeledHistoriesZ]

/-- Number of strictly descendant-monotone maps from `V⁰(t)` into `Fin m`. -/
noncomputable def numMonotoneHistories (t : PlanarLabeledTree r α) (m : ℕ) : ℕ :=
  Fintype.card (MonotoneHistory t m)

theorem numMonotoneHistories_def (t : PlanarLabeledTree r α) (m : ℕ) :
    t.numMonotoneHistories m = Fintype.card (MonotoneHistory t m) := by
  rw [numMonotoneHistories]

/-- Mapping leaf labels preserves tie-permitting labeled histories up to canonical equivalence. -/
def tieLabeledHistoryMapEquiv (f : α → β) (t : PlanarLabeledTree r α) (z : ℕ) :
    TieLabeledHistory (t.map f) z ≃ TieLabeledHistory t z where
  toFun h := ⟨h.toFun ∘ (Equiv.subtypeEquivRight fun _ ↦ by simp).symm,
    h.surj.comp (Equiv.surjective _), fun huv ↦ h.mono' huv⟩
  invFun h := ⟨h.toFun ∘ (Equiv.subtypeEquivRight fun _ ↦ by simp),
    h.surj.comp (Equiv.surjective _), fun huv ↦ h.mono' huv⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp] theorem numTieLabeledHistoriesZ_map (f : α → β) (t : PlanarLabeledTree r α) (z : ℕ) :
    (t.map f).numTieLabeledHistoriesZ z = t.numTieLabeledHistoriesZ z :=
  Fintype.card_congr (tieLabeledHistoryMapEquiv f t z)

@[simp] theorem numTieLabeledHistoriesZ_shape (t : PlanarLabeledTree r α) (z : ℕ) :
    t.shape.numTieLabeledHistoriesZ z = t.numTieLabeledHistoriesZ z :=
  numTieLabeledHistoriesZ_map _ t z

private def monotoneHistoryMapEquiv (f : α → β) (t : PlanarLabeledTree r α) (m : ℕ) :
    MonotoneHistory (t.map f) m ≃ MonotoneHistory t m where
  toFun h := ⟨h.toFun ∘ (Equiv.subtypeEquivRight fun _ ↦ by simp).symm, fun huv ↦ h.mono' huv⟩
  invFun h := ⟨h.toFun ∘ (Equiv.subtypeEquivRight fun _ ↦ by simp), fun huv ↦ h.mono' huv⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp] theorem numMonotoneHistories_map (f : α → β) (t : PlanarLabeledTree r α) (m : ℕ) :
    (t.map f).numMonotoneHistories m = t.numMonotoneHistories m :=
  Fintype.card_congr (monotoneHistoryMapEquiv f t m)

@[simp] theorem numMonotoneHistories_shape (t : PlanarLabeledTree r α) (m : ℕ) :
    t.shape.numMonotoneHistories m = t.numMonotoneHistories m := numMonotoneHistories_map _ t m

/-- Height (maximum number of internal nodes along a root-to-leaf path) of a planar tree. -/
def height : PlanarLabeledTree r α → ℕ
  | .leaf _ => 0
  | .node cs => 1 + Finset.univ.sup fun i ↦ (cs i).height

@[simp, grind =] theorem height_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).height = 0 := by rw [height]
@[simp, grind =] theorem height_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).height = 1 + Finset.univ.sup fun i ↦ (cs i).height := by
  rw [height]
@[simp] theorem height_map (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).height = t.height := by
  induction t with | leaf _ => simp | node _ ih => simp [height_node, ih]
@[simp] theorem height_shape (t : PlanarLabeledTree r α) : t.shape.height = t.height :=
  height_map _ t
end PlanarLabeledTree

namespace SameTopology
variable {r : ℕ} {α : Type*}

private def StrictPrefixIso (t₁ t₂ : PlanarLabeledTree r α) : Type _ :=
  { e : t₁.internalAddrs ≃ t₂.internalAddrs //
    ∀ u v : t₁.internalAddrs, IsStrictPrefix (e v).1 (e u).1 ↔ IsStrictPrefix v.1 u.1 }

private theorem nonempty_strictPrefixIso {t₁ t₂ : PlanarLabeledTree r α}
    (h : SameTopology t₁ t₂) : Nonempty (StrictPrefixIso t₁ t₂) := by
  induction h with
  | leaf a => exact ⟨⟨Equiv.refl _, fun _ _ ↦ Iff.rfl⟩⟩
  | @node cs₁ cs₂ σ _ ih =>
    let e : ∀ i, (cs₁ i).internalAddrs ≃ (cs₂ (σ i)).internalAddrs :=
      fun i ↦ (Classical.choice (ih i)).1
    have he : ∀ i u v, IsStrictPrefix (e i v).1 (e i u).1 ↔ IsStrictPrefix v.1 u.1 :=
      fun i ↦ (Classical.choice (ih i)).2
    let invChild : ∀ j : Fin r, (cs₂ j).internalAddrs → (cs₁ (σ.symm j)).internalAddrs :=
      fun j y ↦ (e (σ.symm j)).symm ⟨y.1, by rw [σ.apply_symm_apply]; exact y.2⟩
    have hinvL : ∀ i (v : (cs₁ i).internalAddrs),
        (invChild (σ i) ⟨(e i v).1, (e i v).2⟩).1 = v.1 := fun i v ↦ by
      have hc : ∀ (j : Fin r) (hj : j = i) (y : (cs₂ (σ j)).internalAddrs)
          (hy : y.1 = (e i v).1), ((e j).symm y).1 = v.1 := by
        intro j hj y hy; subst hj; rw [Subtype.ext hy, Equiv.symm_apply_apply]
      exact hc _ (σ.symm_apply_apply i) _ rfl
    have hinvR : ∀ j (w : (cs₂ j).internalAddrs), (e (σ.symm j) (invChild j w)).1 = w.1 :=
      fun j w ↦ congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    let E : (PlanarLabeledTree.node cs₁).internalAddrs ≃
        (PlanarLabeledTree.node cs₂).internalAddrs :=
      { toFun := fun
          | ⟨[], _⟩ => ⟨[], PlanarLabeledTree.nil_mem_internalAddrs_node cs₂⟩
          | ⟨i :: v, hu⟩ =>
            let w := e i ⟨v, (PlanarLabeledTree.cons_mem_internalAddrs_node cs₁ i v).mp hu⟩
            ⟨σ i :: w.1, (PlanarLabeledTree.cons_mem_internalAddrs_node cs₂ (σ i) w.1).mpr w.2⟩
        invFun := fun
          | ⟨[], _⟩ => ⟨[], PlanarLabeledTree.nil_mem_internalAddrs_node cs₁⟩
          | ⟨j :: w, hv⟩ =>
            let v := invChild j ⟨w, (PlanarLabeledTree.cons_mem_internalAddrs_node cs₂ j w).mp hv⟩
            ⟨σ.symm j :: v.1,
              (PlanarLabeledTree.cons_mem_internalAddrs_node cs₁ (σ.symm j) v.1).mpr v.2⟩
        left_inv := fun ⟨u, _⟩ ↦ by
          cases u with | nil => rfl | cons i v =>
            exact Subtype.ext
              ((List.cons.injEq _ _ _ _).mpr ⟨σ.symm_apply_apply i, hinvL i ⟨v, _⟩⟩)
        right_inv := fun ⟨u, _⟩ ↦ by
          cases u with | nil => rfl | cons j w =>
            exact Subtype.ext
              ((List.cons.injEq _ _ _ _).mpr ⟨σ.apply_symm_apply j, hinvR j ⟨w, _⟩⟩) }
    refine ⟨⟨E, fun u v ↦ ?_⟩⟩
    rcases u with ⟨_ | ⟨i₁, u'⟩, hu⟩ <;> rcases v with ⟨_ | ⟨i₂, v'⟩, hv⟩
    · change IsStrictPrefix [] [] ↔ IsStrictPrefix [] []; simp
    · change IsStrictPrefix (σ i₂ :: _) [] ↔ IsStrictPrefix (i₂ :: v') []; simp
    · change IsStrictPrefix [] (σ i₁ :: _) ↔ IsStrictPrefix [] (i₁ :: u'); simp
    · change IsStrictPrefix
          (σ i₂ :: (e i₂ ⟨v', (PlanarLabeledTree.cons_mem_internalAddrs_node cs₁ i₂ v').mp hv⟩).1)
          (σ i₁ :: (e i₁ ⟨u',
            (PlanarLabeledTree.cons_mem_internalAddrs_node cs₁ i₁ u').mp hu⟩).1) ↔
        IsStrictPrefix (i₂ :: v') (i₁ :: u')
      simp only [cons_isStrictPrefix_cons, σ.injective.eq_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by subst h1; exact (he i₂ _ _).mp h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, by subst h1; exact (he i₂ _ _).mpr h2⟩⟩

/-- `SameTopology` preserves the number of tie-permitting labeled histories with `z` events. -/
theorem numTieLabeledHistoriesZ_eq {t₁ t₂ : PlanarLabeledTree r α}
    (h : SameTopology t₁ t₂) (z : ℕ) :
    t₁.numTieLabeledHistoriesZ z = t₂.numTieLabeledHistoriesZ z := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_strictPrefixIso h
  rw [PlanarLabeledTree.numTieLabeledHistoriesZ_def,
    PlanarLabeledTree.numTieLabeledHistoriesZ_def]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨f.toFun ∘ e.symm, f.surj.comp e.symm.surjective,
        fun huv ↦ f.mono' ((he _ _).mp (by simpa using huv))⟩
      invFun := fun f ↦ ⟨f.toFun ∘ e, f.surj.comp e.surjective,
        fun huv ↦ f.mono' ((he _ _).mpr huv)⟩
      left_inv := fun _ ↦ TieLabeledHistory.ext fun _ ↦ by simp
      right_inv := fun _ ↦ TieLabeledHistory.ext fun _ ↦ by simp }

/-- `SameTopology` preserves the number of monotone histories into `Fin m`. -/
theorem numMonotoneHistories_eq {t₁ t₂ : PlanarLabeledTree r α}
    (h : SameTopology t₁ t₂) (m : ℕ) :
    t₁.numMonotoneHistories m = t₂.numMonotoneHistories m := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_strictPrefixIso h
  rw [PlanarLabeledTree.numMonotoneHistories_def, PlanarLabeledTree.numMonotoneHistories_def]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨f.toFun ∘ e.symm, fun huv ↦ f.mono' ((he _ _).mp (by simpa using huv))⟩
      invFun := fun f ↦ ⟨f.toFun ∘ e, fun huv ↦ f.mono' ((he _ _).mpr huv)⟩
      left_inv := fun _ ↦ MonotoneHistory.ext fun _ ↦ by simp
      right_inv := fun _ ↦ MonotoneHistory.ext fun _ ↦ by simp }

/-- `SameTopology` preserves tree height. -/
theorem height_eq {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.height = t₂.height := by
  induction h with | leaf _ => rfl | @node cs₁ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.height_node]; congr 1; apply le_antisymm
    · exact Finset.sup_le fun i _ ↦ (ih i).le.trans
        (Finset.le_sup (f := fun j ↦ (cs₂ j).height) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun j _ ↦ ?_
      have hj : (cs₂ j).height = (cs₁ (σ.symm j)).height := by
        have := (ih (σ.symm j)).symm; rwa [σ.apply_symm_apply] at this
      exact hj.le.trans (Finset.le_sup (f := fun i ↦ (cs₁ i).height) (Finset.mem_univ (σ.symm j)))
end SameTopology

namespace UnlabeledTopology
variable {r : ℕ}

/-- Number $E(U, z)$ of tie-permitting labeled histories with `z` events for an unlabeled
$r$-furcating topology `U`. -/
noncomputable def numTieLabeledHistoriesZ (U : UnlabeledTopology r) (z : ℕ) : ℕ :=
  Quotient.lift (fun t : PlanarTree r ↦ t.numTieLabeledHistoriesZ z)
    (fun _ _ h ↦ SameTopology.numTieLabeledHistoriesZ_eq h z) U

@[simp, grind =] theorem numTieLabeledHistoriesZ_mk (t : PlanarTree r) (z : ℕ) :
    UnlabeledTopology.numTieLabeledHistoriesZ
      (Quotient.mk (sameTopologySetoid r Unit) t) z = t.numTieLabeledHistoriesZ z := by
  rw [numTieLabeledHistoriesZ, Quotient.lift_mk]

/-- Total number of tie-permitting labeled histories of `U`, summed over `0 ≤ z ≤ w(U)`. -/
noncomputable def numTotalTieLabeledHistories (U : UnlabeledTopology r) : ℕ :=
  ∑ z ∈ Finset.range (U.internalCount + 1), U.numTieLabeledHistoriesZ z

theorem numTotalTieLabeledHistories_def (U : UnlabeledTopology r) :
    U.numTotalTieLabeledHistories =
      ∑ z ∈ Finset.range (U.internalCount + 1), U.numTieLabeledHistoriesZ z := by
  rw [numTotalTieLabeledHistories]

/-- Number of strictly descendant-monotone maps from `V⁰(U)` into `Fin m`. -/
noncomputable def numMonotoneHistories (U : UnlabeledTopology r) (m : ℕ) : ℕ :=
  Quotient.lift (fun t : PlanarTree r ↦ t.numMonotoneHistories m)
    (fun _ _ h ↦ SameTopology.numMonotoneHistories_eq h m) U

@[simp, grind =] theorem numMonotoneHistories_mk (t : PlanarTree r) (m : ℕ) :
    UnlabeledTopology.numMonotoneHistories
      (Quotient.mk (sameTopologySetoid r Unit) t) m = t.numMonotoneHistories m := by
  rw [numMonotoneHistories, Quotient.lift_mk]

/-- Height (maximum number of internal nodes along a root-to-leaf path) of `U`. -/
def height : UnlabeledTopology r → ℕ :=
  Quotient.lift PlanarLabeledTree.height (fun _ _ h ↦ SameTopology.height_eq h)

@[simp, grind =] theorem height_mk (t : PlanarTree r) :
    UnlabeledTopology.height (Quotient.mk (sameTopologySetoid r Unit) t) = t.height := by
  rw [height, Quotient.lift_mk]
@[simp, grind =] theorem height_leaf : (leaf : UnlabeledTopology r).height = 0 := by
  rw [leaf, height_mk, PlanarLabeledTree.height_leaf]
@[simp, grind =] theorem height_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).height = 1 + Finset.univ.sup fun i ↦ (cs i).height := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, height_mk, PlanarLabeledTree.height_node]; rfl

private theorem finset_sup_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.sup f) = (List.ofFn f).foldr max 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    exact congrArg (max (f 0)) (ih (fun j ↦ f j.succ))

@[simp] theorem height_ofChildList (cs : List (UnlabeledTopology r)) (h : cs.length = r) :
    (ofChildList cs h).height = 1 + (cs.map height).foldr max 0 := by
  rw [ofChildList_def, height_node]; congr 1
  have hsup : (Finset.univ.sup fun i : Fin r ↦ (cs[i.1]'(by omega)).height) =
      Finset.univ.sup fun j : Fin cs.length ↦ cs[j.1].height :=
    le_antisymm (Finset.sup_le fun i _ ↦ Finset.le_sup
      (f := fun j : Fin cs.length ↦ cs[j.1].height) (Finset.mem_univ (finCongr h.symm i)))
      (Finset.sup_le fun j _ ↦ Finset.le_sup
      (f := fun i : Fin r ↦ (cs[i.1]'(by omega)).height) (Finset.mem_univ (finCongr h j)))
  rw [hsup, list_map_eq_ofFn, finset_sup_ofFn]
end UnlabeledTopology

namespace LabeledTopology
variable {r : ℕ} {α : Type*}

/-- Number $E(T, z)$ of tie-permitting labeled histories with `z` events for a leaf-labeled
$r$-furcating topology `L`. -/
noncomputable def numTieLabeledHistoriesZ (L : LabeledTopology r α) (z : ℕ) : ℕ :=
  Quotient.lift (fun t ↦ t.1.numTieLabeledHistoriesZ z)
    (fun _ _ h ↦ SameTopology.numTieLabeledHistoriesZ_eq h z) L

@[simp] theorem numTieLabeledHistoriesZ_eq_shape (L : LabeledTopology r α) (z : ℕ) :
    L.numTieLabeledHistoriesZ z = L.shape.numTieLabeledHistoriesZ z := by
  refine Quotient.inductionOn L fun t ↦ ?_
  have hshape : shape (Quotient.mk (leafNodupSetoid r α) t) =
      Quotient.mk (sameTopologySetoid r Unit) t.1.shape := shape_mk t.1 t.2
  rw [hshape, numTieLabeledHistoriesZ, Quotient.lift_mk,
    UnlabeledTopology.numTieLabeledHistoriesZ_mk, PlanarLabeledTree.numTieLabeledHistoriesZ_shape]

theorem numTieLabeledHistoriesZ_eq_of_shape_eq {β : Type*}
    {L₁ : LabeledTopology r α} {L₂ : LabeledTopology r β} (h : L₁.shape = L₂.shape) (z : ℕ) :
    L₁.numTieLabeledHistoriesZ z = L₂.numTieLabeledHistoriesZ z := by
  rw [L₁.numTieLabeledHistoriesZ_eq_shape, L₂.numTieLabeledHistoriesZ_eq_shape, h]

/-- Total number of tie-permitting labeled histories of `L`, summed over `0 ≤ z ≤ w(L)`. -/
noncomputable def numTotalTieLabeledHistories (L : LabeledTopology r α) : ℕ :=
  ∑ z ∈ Finset.range (L.internalCount + 1), L.numTieLabeledHistoriesZ z

theorem numTotalTieLabeledHistories_def (L : LabeledTopology r α) :
    L.numTotalTieLabeledHistories =
      ∑ z ∈ Finset.range (L.internalCount + 1), L.numTieLabeledHistoriesZ z := by
  rw [numTotalTieLabeledHistories]

@[simp] theorem numTotalTieLabeledHistories_eq_shape (L : LabeledTopology r α) :
    L.numTotalTieLabeledHistories = L.shape.numTotalTieLabeledHistories := by
  simp only [numTotalTieLabeledHistories_def, UnlabeledTopology.numTotalTieLabeledHistories_def,
    L.internalCount_shape]
  exact Finset.sum_congr rfl fun z _ ↦ L.numTieLabeledHistoriesZ_eq_shape z
end LabeledTopology

/-! ### 2. Height Bounds, Recursive Monotone-History Formulas, Edge Cases, and Top Layer -/

namespace PlanarLabeledTree
variable {r : ℕ} {α : Type*}

private def monotoneChild {cs : Fin r → PlanarLabeledTree r α} {m : ℕ}
    (f : MonotoneHistory (.node cs) m) (i : Fin r) :
    MonotoneHistory (cs i) (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩).1 where
  toFun v := ⟨(f.toFun ⟨i :: v.1, (cons_mem_internalAddrs_node cs i v.1).mpr v.2⟩).1,
    f.mono' (nil_isStrictPrefix_cons i v.1)⟩
  mono' {u v} huv := Fin.mk_lt_mk.mpr
    (f.mono' ((cons_isStrictPrefix_cons i i v.1 u.1).mpr ⟨rfl, huv⟩))

private theorem numMonotoneHistories_leaf (a : α) (m : ℕ) :
    (.leaf a : PlanarLabeledTree r α).numMonotoneHistories m = 1 := by
  rw [numMonotoneHistories_def, Fintype.card_eq_one_iff]
  exact ⟨⟨fun u ↦ (Finset.notMem_empty u.1 u.2).elim,
      fun {u} ↦ (Finset.notMem_empty u.1 u.2).elim⟩,
    fun _ ↦ MonotoneHistory.ext fun u ↦ (Finset.notMem_empty u.1 u.2).elim⟩

private theorem numMonotoneHistories_node_zero (cs : Fin r → PlanarLabeledTree r α) :
    (PlanarLabeledTree.node cs).numMonotoneHistories 0 = 0 := by
  rw [numMonotoneHistories_def, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ Fin.elim0 (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩)⟩

private def monotoneNodeSuccEquiv (cs : Fin r → PlanarLabeledTree r α) (m : ℕ) :
    MonotoneHistory (PlanarLabeledTree.node cs) (m + 1) ≃
      Σ j : Fin (m + 1), ∀ i : Fin r, MonotoneHistory (cs i) j.1 where
  toFun f := ⟨f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩, monotoneChild f⟩
  invFun
    | ⟨j, g⟩ =>
      { toFun := fun
          | ⟨[], _⟩ => j
          | ⟨i :: v, hu⟩ => ⟨(g i ⟨v, (cons_mem_internalAddrs_node cs i v).mp hu⟩).1,
              Nat.lt_trans (Fin.isLt _) j.isLt⟩
        mono' := fun {u v} huv ↦ by
          rcases u with ⟨_ | ⟨i₁, u'⟩, hu⟩ <;> rcases v with ⟨_ | ⟨i₂, v'⟩, hv⟩ <;>
            try exact False.elim (not_isStrictPrefix_nil _ huv)
          · exact Fin.mk_lt_mk.mpr (g i₁ ⟨u', (cons_mem_internalAddrs_node cs i₁ u').mp hu⟩).isLt
          · rcases (cons_isStrictPrefix_cons i₂ i₁ v' u').mp huv with ⟨rfl, huv'⟩
            exact Fin.mk_lt_mk.mpr ((g i₂).mono' huv') }
  left_inv f := MonotoneHistory.ext fun ⟨u, _⟩ ↦ by cases u <;> rfl
  right_inv | ⟨_, _⟩ => Sigma.ext rfl (heq_of_eq (funext fun _ ↦ MonotoneHistory.ext fun _ ↦ rfl))

private theorem numMonotoneHistories_node_succ (cs : Fin r → PlanarLabeledTree r α) (m : ℕ) :
    (PlanarLabeledTree.node cs).numMonotoneHistories (m + 1) =
      ∑ j : Fin (m + 1), ∏ i : Fin r, (cs i).numMonotoneHistories j.1 := by
  rw [numMonotoneHistories_def, Fintype.card_congr (monotoneNodeSuccEquiv cs m),
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.card_pi]; rfl

private theorem height_le_of_monotoneHistory {t : PlanarLabeledTree r α} {m : ℕ}
    (f : MonotoneHistory t m) : t.height ≤ m := by
  induction t generalizing m with | leaf _ => simp | node cs ih =>
    rw [height_node]
    have hsup : (Finset.univ.sup fun i ↦ (cs i).height) ≤
        (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩).1 :=
      Finset.sup_le fun i _ ↦ ih i (monotoneChild f i)
    have hj : (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩).1 < m := Fin.isLt _; omega

private theorem monotoneHistory_surjective_of_height_eq :
    ∀ (t : PlanarLabeledTree r α) (f : MonotoneHistory t t.height), Function.Surjective f.toFun
  | .leaf _, _ => fun y ↦ Fin.elim0 y
  | .node cs, f => fun y ↦ by
    have hht : (PlanarLabeledTree.node cs).height =
        1 + Finset.univ.sup fun i ↦ (cs i).height := height_node cs
    have hj_lt : (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩).1 <
        1 + Finset.univ.sup fun i ↦ (cs i).height := hht ▸ Fin.isLt _
    have hy_lt0 : y.1 < 1 + Finset.univ.sup fun i ↦ (cs i).height := hht ▸ y.isLt
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hsup : (Finset.univ.sup fun i : Fin 0 ↦ (cs i).height) = 0 := by simp
      rw [hsup] at hj_lt hy_lt0; exact ⟨⟨[], nil_mem_internalAddrs_node cs⟩, Fin.ext (by omega)⟩
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r))
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ (cs i).height)
      have hle_j := height_le_of_monotoneHistory (monotoneChild f i₀)
      have hsup_eq : (cs i₀).height = (f.toFun ⟨[], nil_mem_internalAddrs_node cs⟩).1 := by omega
      by_cases hy : y.1 = (cs i₀).height
      · exact ⟨⟨[], nil_mem_internalAddrs_node cs⟩, Fin.ext (hsup_eq.symm.trans hy.symm)⟩
      · have hy_lt : y.1 < (cs i₀).height := by rw [hi₀] at hy_lt0; omega
        let f₀' : MonotoneHistory (cs i₀) (cs i₀).height :=
          { toFun := fun v ↦ ⟨((monotoneChild f i₀).toFun v).1,
              by rw [hsup_eq]; exact ((monotoneChild f i₀).toFun v).isLt⟩
            mono' := fun huv ↦ Fin.mk_lt_mk.mpr ((monotoneChild f i₀).mono' huv) }
        obtain ⟨v, hv⟩ := monotoneHistory_surjective_of_height_eq (cs i₀) f₀' ⟨y.1, hy_lt⟩
        refine ⟨⟨i₀ :: v.1, (cons_mem_internalAddrs_node cs i₀ v.1).mpr v.2⟩, Fin.ext ?_⟩
        simpa [f₀', monotoneChild] using congrArg Fin.val hv

private def tieEquivMonotoneOfHeight (t : PlanarLabeledTree r α) :
    TieLabeledHistory t t.height ≃ MonotoneHistory t t.height where
  toFun f := ⟨f.toFun, fun huv ↦ f.mono' huv⟩
  invFun f := ⟨f.toFun, monotoneHistory_surjective_of_height_eq t f, fun huv ↦ f.mono' huv⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def tieInternalCountEquivLabeledHistory (t : PlanarLabeledTree r α) :
    TieLabeledHistory t t.internalCount ≃ LabeledHistory t where
  toFun f :=
    have hbij : Function.Bijective f.toFun :=
      (Fintype.bijective_iff_surjective_and_card f.toFun).mpr
        ⟨f.surj, by rw [Fintype.card_coe, card_internalAddrs, Fintype.card_fin]⟩
    { toEquiv := Equiv.ofBijective f.toFun hbij, mono' := fun huv ↦ f.mono' huv }
  invFun f := { toFun := f.toEquiv, surj := f.toEquiv.surjective, mono' := fun huv ↦ f.mono' huv }
  left_inv _ := TieLabeledHistory.ext fun _ ↦ rfl
  right_inv _ := LabeledHistory.ext fun _ ↦ rfl
end PlanarLabeledTree

namespace UnlabeledTopology
variable {r : ℕ}

@[simp] theorem numMonotoneHistories_leaf (m : ℕ) :
    (leaf : UnlabeledTopology r).numMonotoneHistories m = 1 := by
  rw [leaf, numMonotoneHistories_mk, PlanarLabeledTree.numMonotoneHistories_leaf]
@[simp] theorem numMonotoneHistories_node_zero (cs : Fin r → UnlabeledTopology r) :
    (node cs).numMonotoneHistories 0 = 0 := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, numMonotoneHistories_mk, PlanarLabeledTree.numMonotoneHistories_node_zero]
theorem numMonotoneHistories_node_succ (cs : Fin r → UnlabeledTopology r) (m : ℕ) :
    (node cs).numMonotoneHistories (m + 1) =
      ∑ j : Fin (m + 1), ∏ i : Fin r, (cs i).numMonotoneHistories j.1 := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, numMonotoneHistories_mk, PlanarLabeledTree.numMonotoneHistories_node_succ]
  rfl
theorem numMonotoneHistories_node_succ_range (cs : Fin r → UnlabeledTopology r) (m : ℕ) :
    (node cs).numMonotoneHistories (m + 1) =
      ∑ j ∈ Finset.range (m + 1), ∏ i : Fin r, (cs i).numMonotoneHistories j := by
  rw [numMonotoneHistories_node_succ]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ ∏ i : Fin r, (cs i).numMonotoneHistories j) (m + 1)
@[simp] theorem numMonotoneHistories_ofChildList_zero (cs : List (UnlabeledTopology r))
    (h : cs.length = r) : (ofChildList cs h).numMonotoneHistories 0 = 0 := by
  rw [ofChildList_def, numMonotoneHistories_node_zero]
theorem numMonotoneHistories_ofChildList_succ (cs : List (UnlabeledTopology r))
    (h : cs.length = r) (m : ℕ) :
    (ofChildList cs h).numMonotoneHistories (m + 1) =
      ∑ j ∈ Finset.range (m + 1), (cs.map fun T ↦ T.numMonotoneHistories j).prod := by
  rw [ofChildList_def, numMonotoneHistories_node_succ_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (∏ i : Fin r, (cs[i.1]'(by omega)).numMonotoneHistories j) =
      ∏ k : Fin cs.length, cs[k.1].numMonotoneHistories j := by
    simpa using Equiv.prod_comp (finCongr h.symm)
      (fun k : Fin cs.length ↦ cs[k.1].numMonotoneHistories j)
  rw [hp, list_map_eq_ofFn, list_prod_ofFn]

/-- Any `r`-furcating topology with `1 ≤ r` satisfies `|U| ≤ r ^ U.height`. -/
theorem leafCount_le_pow_height (hr : 1 ≤ r) (U : UnlabeledTopology r) :
    U.leafCount ≤ r ^ U.height := by
  induction U using UnlabeledTopology.ind with | leaf => simp | node cs ih =>
    rw [leafCount_node, height_node, pow_add, pow_one]
    calc ∑ i : Fin r, (cs i).leafCount
        ≤ ∑ i : Fin r, r ^ (cs i).height := Finset.sum_le_sum fun i _ ↦ ih i
      _ ≤ ∑ _i : Fin r, r ^ (Finset.univ.sup fun j ↦ (cs j).height) :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right hr
            (Finset.le_sup (f := fun j ↦ (cs j).height) (Finset.mem_univ i))
      _ = r * r ^ (Finset.univ.sup fun j ↦ (cs j).height) := by simp

theorem numMonotoneHistories_eq_zero_of_lt_height {U : UnlabeledTopology r} {m : ℕ}
    (hm : m < U.height) : U.numMonotoneHistories m = 0 := by
  refine Quotient.inductionOn U (fun t hm ↦ ?_) hm
  rw [height_mk, numMonotoneHistories_mk, PlanarLabeledTree.numMonotoneHistories_def,
    Fintype.card_eq_zero_iff] at *
  exact ⟨fun f ↦ absurd (PlanarLabeledTree.height_le_of_monotoneHistory f) (by omega)⟩

/-- When the number of events equals `U.height`, every strictly descendant-monotone map into
`Fin U.height` is automatically surjective, so
`E(U, U.height) = numMonotoneHistories U U.height`. -/
theorem numTieLabeledHistoriesZ_height (U : UnlabeledTopology r) :
    U.numTieLabeledHistoriesZ U.height = U.numMonotoneHistories U.height := by
  refine Quotient.inductionOn U fun t ↦ ?_
  rw [height_mk, numTieLabeledHistoriesZ_mk, numMonotoneHistories_mk,
    PlanarLabeledTree.numTieLabeledHistoriesZ_def, PlanarLabeledTree.numMonotoneHistories_def]
  exact Fintype.card_congr (PlanarLabeledTree.tieEquivMonotoneOfHeight t)

@[simp] theorem numTieLabeledHistoriesZ_leaf_zero :
    (leaf : UnlabeledTopology r).numTieLabeledHistoriesZ 0 = 1 := by
  rw [← height_leaf (r := r), numTieLabeledHistoriesZ_height, numMonotoneHistories_leaf]

private theorem numTieZ_eq_zero_of_isEmpty {U : UnlabeledTopology r} {z : ℕ}
    (h : ∀ t : PlanarTree r,
      Quotient.mk (sameTopologySetoid r Unit) t = U → IsEmpty (TieLabeledHistory t z)) :
    U.numTieLabeledHistoriesZ z = 0 := by
  induction U using Quotient.inductionOn with | h t =>
    rw [numTieLabeledHistoriesZ_mk, PlanarLabeledTree.numTieLabeledHistoriesZ_def,
      Fintype.card_eq_zero_iff]
    exact h t rfl

@[simp] theorem numTieLabeledHistoriesZ_leaf_succ (z : ℕ) :
    (leaf : UnlabeledTopology r).numTieLabeledHistoriesZ (z + 1) = 0 :=
  numTieZ_eq_zero_of_isEmpty fun t ht ↦ ⟨fun f ↦ by
    have h0 : (leaf : UnlabeledTopology r).internalCount = 0 := internalCount_leaf
    rw [← ht, internalCount_mk] at h0
    have hle := Fintype.card_le_of_surjective f.toFun f.surj
    rw [Fintype.card_fin, Fintype.card_coe, PlanarLabeledTree.card_internalAddrs, h0] at hle
    omega⟩

@[simp] theorem numTotalTieLabeledHistories_leaf :
    (leaf : UnlabeledTopology r).numTotalTieLabeledHistories = 1 := by
  simp [numTotalTieLabeledHistories_def]

/-- If `z > w(U)`, no surjective map from `V⁰(U)` to `Fin z` exists, so `E(U, z) = 0`. -/
theorem numTieLabeledHistoriesZ_eq_zero_of_lt {U : UnlabeledTopology r} {z : ℕ}
    (hz : U.internalCount < z) : U.numTieLabeledHistoriesZ z = 0 :=
  numTieZ_eq_zero_of_isEmpty fun t ht ↦ ⟨fun f ↦ by
    rw [← ht, internalCount_mk] at hz
    have hle := Fintype.card_le_of_surjective f.toFun f.surj
    rw [Fintype.card_fin, Fintype.card_coe, PlanarLabeledTree.card_internalAddrs] at hle; omega⟩

/-- If `1 ≤ w(U)`, then `E(U, 0) = 0`. -/
theorem numTieLabeledHistoriesZ_zero_of_internalCount_pos {U : UnlabeledTopology r}
    (hU : 1 ≤ U.internalCount) : U.numTieLabeledHistoriesZ 0 = 0 :=
  numTieZ_eq_zero_of_isEmpty fun t ht ↦ ⟨fun f ↦ by
    rw [← ht, internalCount_mk] at hU
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [PlanarLabeledTree.card_internalAddrs]; omega : 0 < t.internalAddrs.card)
    exact Fin.elim0 (f.toFun ⟨u, hu⟩)⟩

/-- If `2 ≤ w(U)`, then `E(U, 1) = 0`. -/
theorem numTieLabeledHistoriesZ_one_of_two_le_internalCount {U : UnlabeledTopology r}
    (hU : 2 ≤ U.internalCount) : U.numTieLabeledHistoriesZ 1 = 0 :=
  numTieZ_eq_zero_of_isEmpty fun t ht ↦ ⟨fun f ↦ by
    rw [← ht, internalCount_mk] at hU
    cases t with | leaf _ => simp at hU | node cs =>
      have hcard_pos : 0 < ((PlanarLabeledTree.node cs).internalAddrs.erase []).card := by
        have hcard := PlanarLabeledTree.card_internalAddrs (PlanarLabeledTree.node cs)
        rw [Finset.card_erase_of_mem (PlanarLabeledTree.nil_mem_internalAddrs_node cs), hcard]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
      rcases Finset.mem_erase.mp hu with ⟨hne, hu_mem⟩
      have hlt := f.mono' (u := ⟨u, hu_mem⟩)
        (v := ⟨[], PlanarLabeledTree.nil_mem_internalAddrs_node cs⟩)
        ⟨List.nil_prefix, fun heq ↦ hne heq.symm⟩
      omega⟩

/-- If `z < U.height`, then `E(U, z) = 0`. -/
theorem numTieLabeledHistoriesZ_eq_zero_of_lt_height {U : UnlabeledTopology r} {z : ℕ}
    (hz : z < U.height) : U.numTieLabeledHistoriesZ z = 0 :=
  numTieZ_eq_zero_of_isEmpty fun t ht ↦ ⟨fun f ↦ by
    rw [← ht, height_mk] at hz
    have hle := PlanarLabeledTree.height_le_of_monotoneHistory ⟨f.toFun, fun h ↦ f.mono' h⟩
    omega⟩

/-- If `1 ≤ r` and `r ^ z < |U|`, then `E(U, z) = 0`. -/
theorem numTieLabeledHistoriesZ_eq_zero_of_pow_lt_leafCount (hr : 1 ≤ r)
    {U : UnlabeledTopology r} {z : ℕ} (hz : r ^ z < U.leafCount) :
    U.numTieLabeledHistoriesZ z = 0 := by
  have hpow : r ^ z < r ^ U.height := hz.trans_le (U.leafCount_le_pow_height hr)
  refine numTieLabeledHistoriesZ_eq_zero_of_lt_height ?_
  by_contra hge; exact absurd (Nat.pow_le_pow_right hr (by omega)) (not_le_of_gt hpow)

/-- For `2 ≤ r` and `z < ⌈log_r |U|⌉` (`Nat.clog r U.leafCount`), `E(U, z) = 0`. -/
theorem numTieLabeledHistoriesZ_eq_zero_of_lt_clog (hr : 2 ≤ r)
    {U : UnlabeledTopology r} {z : ℕ} (hz : z < Nat.clog r U.leafCount) :
    U.numTieLabeledHistoriesZ z = 0 :=
  numTieLabeledHistoriesZ_eq_zero_of_pow_lt_leafCount (by omega)
    ((Nat.lt_clog_iff_pow_lt (by omega)).mp hz)

/-- At the top layer `z = w(U)`, tie-permitting labeled histories are bijective with
non-simultaneous labeled histories: `E(U, w(U)) = N(U)`. -/
theorem numTieLabeledHistoriesZ_internalCount (U : UnlabeledTopology r) :
    U.numTieLabeledHistoriesZ U.internalCount = U.numLabeledHistories := by
  refine Quotient.inductionOn U fun t ↦ ?_
  rw [internalCount_mk, numTieLabeledHistoriesZ_mk, numLabeledHistories_mk,
    PlanarLabeledTree.numTieLabeledHistoriesZ_def, PlanarLabeledTree.numLabeledHistories_def]
  exact Fintype.card_congr (PlanarLabeledTree.tieInternalCountEquivLabeledHistory t)

/-- Leaf-count form of `E(U, (|U| - 1) / (r - 1)) = N(U)` for `r ≥ 2`. -/
theorem numTieLabeledHistoriesZ_div_sub_one (hr : 2 ≤ r) (U : UnlabeledTopology r) :
    U.numTieLabeledHistoriesZ ((U.leafCount - 1) / (r - 1)) = U.numLabeledHistories := by
  rw [U.leafCount_eq_internalCount_mul_add_one (by omega), Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega)]
  exact numTieLabeledHistoriesZ_internalCount U
end UnlabeledTopology

/-! ### 3. Conjecture 20 (`\label{conj:max_r_sim}`) and `(ii) → (i)` -/

private theorem huffmanSteps_leafCount_invariant {r k : ℕ}
    {F₀ F : List (ℕ × UnlabeledTopology r)}
    (hF₀ : ∀ p ∈ F₀, p.2.leafCount = p.1) (h : HuffmanSteps r k F₀ F) :
    ∀ p ∈ F, p.2.leafCount = p.1 := by
  induction h with | refl _ => exact hF₀ | step _ h23 ih =>
    have ih' := ih hF₀; rcases h23 with ⟨cs, R, hcs, hF, _, hF'⟩; intro p hp
    rcases (by simpa using hF'.subset hp : p = ((cs.map Prod.fst).sum,
        UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) ∨ p ∈ R) with
      rfl | hpR
    · dsimp only; rw [UnlabeledTopology.leafCount_ofChildList, List.map_map]; congr 1
      exact List.map_congr_left fun c hc ↦ ih' c (hF.symm.subset (List.mem_append_left R hc))
    · exact ih' p (hF.symm.subset (List.mem_append_right cs hpR))

/-- For `r ≥ 2`, `hTreeShape r (w * (r - 1) + 1)` has `w * (r - 1) + 1` leaves. -/
theorem leafCount_hTreeShape {r w : ℕ} (hr : 2 ≤ r) :
    (hTreeShape r (w * (r - 1) + 1)).leafCount = w * (r - 1) + 1 := by
  obtain ⟨_, k, hsteps⟩ := isHTree_hTreeShape hr (w := w)
  have hsum : (List.replicate (w * (r - 1) + 1) 1 : List ℕ).sum = w * (r - 1) + 1 := by simp
  rw [hsum] at hsteps
  have hinit : ∀ p ∈ leafForest r (List.replicate (w * (r - 1) + 1) 1), p.2.leafCount = p.1 := by
    intro p hp; rw [leafForest_def, List.mem_map] at hp
    rcases hp with ⟨_, ha, rfl⟩; obtain rfl := List.eq_of_mem_replicate ha; simp
  exact huffmanSteps_leafCount_invariant hinit hsteps
    (w * (r - 1) + 1, hTreeShape r (w * (r - 1) + 1)) List.mem_cons_self

/-- For `r ≥ 2`, `1 ≤ n`, and `(r - 1) ∣ (n - 1)`, `hTreeShape r n` has `n` leaves. -/
theorem leafCount_hTreeShape_of_dvd {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hdvd : (r - 1) ∣ (n - 1)) : (hTreeShape r n).leafCount = n := by
  rcases hdvd with ⟨w, hw⟩
  rw [show n = w * (r - 1) + 1 by rw [Nat.mul_comm, ← hw]; omega]; exact leafCount_hTreeShape hr

/-- For `r ≥ 2`, `hTreeShape r (w * (r - 1) + 1)` has `w` internal nodes. -/
theorem internalCount_hTreeShape {r w : ℕ} (hr : 2 ≤ r) :
    (hTreeShape r (w * (r - 1) + 1)).internalCount = w := by
  have h1 := (hTreeShape r (w * (r - 1) + 1)).leafCount_eq_internalCount_mul_add_one (by omega)
  rw [leafCount_hTreeShape hr] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) (Nat.add_right_cancel h1).symm

/-- Open Conjecture 20(i) (`\label{conj:max_r_sim}`): among `r`-furcating unlabeled topologies on
`n = w * (r - 1) + 1` leaves, `hTreeShape r n` uniquely maximizes the total number of
tie-permitting labeled histories. -/
def SimultaneityConjecturePart1 (r w : ℕ) : Prop :=
  ∀ U : UnlabeledTopology r, U.leafCount = w * (r - 1) + 1 →
    U.numTotalTieLabeledHistories ≤ (hTreeShape r (w * (r - 1) + 1)).numTotalTieLabeledHistories ∧
      (U.numTotalTieLabeledHistories =
        (hTreeShape r (w * (r - 1) + 1)).numTotalTieLabeledHistories →
        U = hTreeShape r (w * (r - 1) + 1))

theorem simultaneityConjecturePart1_iff (r w : ℕ) :
    SimultaneityConjecturePart1 r w ↔
      ∀ U : UnlabeledTopology r, U.leafCount = w * (r - 1) + 1 →
        U.numTotalTieLabeledHistories ≤
          (hTreeShape r (w * (r - 1) + 1)).numTotalTieLabeledHistories ∧
          (U.numTotalTieLabeledHistories =
            (hTreeShape r (w * (r - 1) + 1)).numTotalTieLabeledHistories →
            U = hTreeShape r (w * (r - 1) + 1)) := Iff.rfl

/-- Open Conjecture 20(ii) (`\label{conj:max_r_sim}`): for every `z` with
`⌈log_r n⌉ ≤ z ≤ w`, `hTreeShape r n` maximizes `E(U, z)` among `r`-furcating unlabeled
topologies on `n = w * (r - 1) + 1` leaves. -/
def SimultaneityConjecturePart2 (r w : ℕ) : Prop :=
  ∀ z : ℕ, Nat.clog r (w * (r - 1) + 1) ≤ z → z ≤ w →
    ∀ U : UnlabeledTopology r, U.leafCount = w * (r - 1) + 1 →
      U.numTieLabeledHistoriesZ z ≤ (hTreeShape r (w * (r - 1) + 1)).numTieLabeledHistoriesZ z

theorem simultaneityConjecturePart2_iff (r w : ℕ) :
    SimultaneityConjecturePart2 r w ↔
      ∀ z : ℕ, Nat.clog r (w * (r - 1) + 1) ≤ z → z ≤ w →
        ∀ U : UnlabeledTopology r, U.leafCount = w * (r - 1) + 1 →
          U.numTieLabeledHistoriesZ z ≤
            (hTreeShape r (w * (r - 1) + 1)).numTieLabeledHistoriesZ z := Iff.rfl

/-- Combined Open Conjecture 20 (`\label{conj:max_r_sim}`) for all `r ≥ 2` and `w ≥ 1`. -/
def SimultaneityConjecture : Prop :=
  ∀ r w : ℕ, 2 ≤ r → 1 ≤ w → SimultaneityConjecturePart1 r w ∧ SimultaneityConjecturePart2 r w

theorem simultaneityConjecture_iff :
    SimultaneityConjecture ↔
      ∀ r w : ℕ, 2 ≤ r → 1 ≤ w →
        SimultaneityConjecturePart1 r w ∧ SimultaneityConjecturePart2 r w := Iff.rfl

/-- Section 7 bridge (`(ii) → (i)`): assuming Conjecture 20(ii) and strict maximality of
`hTreeShape r (w * (r - 1) + 1)` for non-simultaneous labeled histories `N(U)`, Conjecture 20(i)
follows because `E(U, w) = N(U)` at the non-simultaneous top layer `z = w`. -/
theorem simultaneity_part2_implies_part1_of_strictMax {r w : ℕ} (hr : 2 ≤ r)
    (hpart2 : SimultaneityConjecturePart2 r w)
    (hmax : ∀ U : UnlabeledTopology r,
      U.leafCount = w * (r - 1) + 1 →
      U ≠ hTreeShape r (w * (r - 1) + 1) →
      U.numLabeledHistories < (hTreeShape r (w * (r - 1) + 1)).numLabeledHistories) :
    SimultaneityConjecturePart1 r w := by
  intro U hU; set S := hTreeShape r (w * (r - 1) + 1)
  have hUw : U.internalCount = w := by
    have h1 := U.leafCount_eq_internalCount_mul_add_one (by omega); rw [hU] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) (Nat.add_right_cancel h1).symm
  have hSw : S.internalCount = w := internalCount_hTreeShape hr
  have hterm_le : ∀ z ∈ Finset.range (w + 1),
      U.numTieLabeledHistoriesZ z ≤ S.numTieLabeledHistoriesZ z := fun z hz ↦ by
    have hzw : z ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    by_cases hlog : z < Nat.clog r (w * (r - 1) + 1)
    · rw [← hU] at hlog; rw [U.numTieLabeledHistoriesZ_eq_zero_of_lt_clog hr hlog]
      exact Nat.zero_le _
    · exact hpart2 z (by omega) hzw U hU
  have hsum_le : U.numTotalTieLabeledHistories ≤ S.numTotalTieLabeledHistories := by
    rw [UnlabeledTopology.numTotalTieLabeledHistories_def,
      UnlabeledTopology.numTotalTieLabeledHistories_def, hUw, hSw]
    exact Finset.sum_le_sum hterm_le
  refine ⟨hsum_le, fun heq ↦ ?_⟩; by_contra hne
  have hw_lt : U.numTieLabeledHistoriesZ w < S.numTieLabeledHistoriesZ w := by
    conv_lhs => rw [← hUw, U.numTieLabeledHistoriesZ_internalCount]
    conv_rhs => rw [← hSw, S.numTieLabeledHistoriesZ_internalCount]
    exact hmax U hU hne
  have hsum_lt : U.numTotalTieLabeledHistories < S.numTotalTieLabeledHistories := by
    rw [UnlabeledTopology.numTotalTieLabeledHistories_def,
      UnlabeledTopology.numTotalTieLabeledHistories_def, hUw, hSw]
    exact Finset.sum_lt_sum hterm_le ⟨w, Finset.mem_range.mpr (Nat.lt_succ_self w), hw_lt⟩
  omega

/-! ### 4. Non-Uniqueness Family (`T₁(r, k), T₂(r, k)`), Fig. 3, `k ≥ 4` Erratum, and Table 1 -/

/-- First non-uniqueness topology `T₁(r, k)` on `(r - 1) * r^(k - 1) + r^(k - 2) + (r - 1)`
leaves: `(r - 1)` copies of `hTreeShape r (r^(k - 1))` and `1` copy of
`hTreeShape r (r^(k - 2) + (r - 1))` when `2 ≤ r` (`leaf` otherwise). -/
def nonUniqueTree1 (r k : ℕ) : UnlabeledTopology r :=
  if hr : 2 ≤ r then
    UnlabeledTopology.ofChildList
      (List.replicate (r - 1) (hTreeShape r (r ^ (k - 1))) ++
        [hTreeShape r (r ^ (k - 2) + (r - 1))]) (by simp; omega)
  else UnlabeledTopology.leaf

theorem nonUniqueTree1_def (r k : ℕ) :
    nonUniqueTree1 r k = if hr : 2 ≤ r then UnlabeledTopology.ofChildList
        (List.replicate (r - 1) (hTreeShape r (r ^ (k - 1))) ++
          [hTreeShape r (r ^ (k - 2) + (r - 1))]) (by simp; omega)
      else UnlabeledTopology.leaf := by rw [nonUniqueTree1]

@[simp] theorem nonUniqueTree1_of_two_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    nonUniqueTree1 r k = UnlabeledTopology.ofChildList
        (List.replicate (r - 1) (hTreeShape r (r ^ (k - 1))) ++
          [hTreeShape r (r ^ (k - 2) + (r - 1))]) (by simp; omega) := by
  rw [nonUniqueTree1_def, dite_eq_left hr]

/-- Second non-uniqueness topology `T₂(r, k)` on `(r - 1) * r^(k - 1) + r^(k - 2) + (r - 1)`
leaves: `(r - 2)` copies of `hTreeShape r (r^(k - 1))`, `1` copy of
`hTreeShape r (r^(k - 1) - (r - 1))`, and `1` copy of `hTreeShape r (r^(k - 2) + 2 * (r - 1))`
when `2 ≤ r` (`leaf` otherwise). -/
def nonUniqueTree2 (r k : ℕ) : UnlabeledTopology r :=
  if hr : 2 ≤ r then
    UnlabeledTopology.ofChildList
      (List.replicate (r - 2) (hTreeShape r (r ^ (k - 1))) ++
        [hTreeShape r (r ^ (k - 1) - (r - 1)), hTreeShape r (r ^ (k - 2) + 2 * (r - 1))])
      (by simp; omega)
  else UnlabeledTopology.leaf

theorem nonUniqueTree2_def (r k : ℕ) :
    nonUniqueTree2 r k = if hr : 2 ≤ r then UnlabeledTopology.ofChildList
        (List.replicate (r - 2) (hTreeShape r (r ^ (k - 1))) ++
          [hTreeShape r (r ^ (k - 1) - (r - 1)), hTreeShape r (r ^ (k - 2) + 2 * (r - 1))])
        (by simp; omega)
      else UnlabeledTopology.leaf := by rw [nonUniqueTree2]

@[simp] theorem nonUniqueTree2_of_two_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    nonUniqueTree2 r k = UnlabeledTopology.ofChildList
        (List.replicate (r - 2) (hTreeShape r (r ^ (k - 1))) ++
          [hTreeShape r (r ^ (k - 1) - (r - 1)), hTreeShape r (r ^ (k - 2) + 2 * (r - 1))])
        (by simp; omega) := by
  rw [nonUniqueTree2_def, dite_eq_left hr]

private theorem sub_one_dvd_pow_sub_one (r m : ℕ) : (r - 1) ∣ (r ^ m - 1) := by
  induction m with | zero => simp | succ m ih =>
    rcases eq_or_ne r 0 with rfl | hr0; · simp
    have hp1 : 1 ≤ r ^ m := Nat.one_le_pow m r (Nat.pos_of_ne_zero hr0)
    have hsplit : r ^ (m + 1) - 1 = r * (r ^ m - 1) + (r - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have : r ≤ r * r ^ m := Nat.le_mul_of_pos_right r hp1; omega
    rw [hsplit]; exact dvd_add (dvd_mul_of_dvd_right ih r) dvd_rfl

private theorem dvd_add_mul_sub_one {r m c : ℕ} (hr : 1 ≤ r) :
    1 ≤ r ^ m + c * (r - 1) ∧ (r - 1) ∣ ((r ^ m + c * (r - 1)) - 1) := by
  have hp1 : 1 ≤ r ^ m := Nat.one_le_pow m r hr
  refine ⟨by omega, ?_⟩
  rw [show (r ^ m + c * (r - 1)) - 1 = (r ^ m - 1) + c * (r - 1) by omega]
  exact dvd_add (sub_one_dvd_pow_sub_one r m) (dvd_mul_left _ _)

private theorem dvd_sub_mul_sub_one {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    1 ≤ r ^ m - (r - 1) ∧ (r - 1) ∣ ((r ^ m - (r - 1)) - 1) := by
  have hr2 : r ^ 2 ≤ r ^ m := Nat.pow_le_pow_right (by omega) hm
  have hr2_ge : r + 1 ≤ r ^ 2 := by nlinarith
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one r m
  have hq_pos : 1 ≤ q := by rcases eq_or_ne q 0 with rfl | _ <;> [simp at hq; omega]; omega
  refine ⟨by omega, q - 1, ?_⟩
  have hq1 : (r - 1) * q = (r - 1) * (q - 1) + (r - 1) := by
    rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
  omega

/-- Leaf count of `nonUniqueTree1 r k` for `r ≥ 3, k ≥ 3`. -/
theorem leafCount_nonUniqueTree1 {r k : ℕ} (hr : 3 ≤ r) (_hk : 3 ≤ k) :
    (nonUniqueTree1 r k).leafCount = (r - 1) * r ^ (k - 1) + r ^ (k - 2) + (r - 1) := by
  rw [nonUniqueTree1_of_two_le (by omega), UnlabeledTopology.leafCount_ofChildList]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
    List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, smul_eq_mul]
  rw [hTreeShape_pow (by omega), leafCount_fullySymmetricTree]
  obtain ⟨h1, hdvd⟩ := dvd_add_mul_sub_one (r := r) (m := k - 2) (c := 1) (by omega)
  rw [one_mul] at h1 hdvd; rw [leafCount_hTreeShape_of_dvd (by omega) h1 hdvd]; omega

/-- Leaf count of `nonUniqueTree2 r k` for `r ≥ 3, k ≥ 3`. -/
theorem leafCount_nonUniqueTree2 {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (nonUniqueTree2 r k).leafCount = (r - 1) * r ^ (k - 1) + r ^ (k - 2) + (r - 1) := by
  rw [nonUniqueTree2_of_two_le (by omega), UnlabeledTopology.leafCount_ofChildList]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
    List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, smul_eq_mul]
  rw [hTreeShape_pow (by omega), leafCount_fullySymmetricTree]
  obtain ⟨h1a, hdvd_a⟩ := dvd_sub_mul_sub_one (r := r) (m := k - 1) (by omega) (by omega)
  obtain ⟨h1b, hdvd_b⟩ := dvd_add_mul_sub_one (r := r) (m := k - 2) (c := 2) (by omega)
  rw [leafCount_hTreeShape_of_dvd (by omega) h1a hdvd_a,
    leafCount_hTreeShape_of_dvd (by omega) h1b hdvd_b]
  have hr2 : r ^ 2 ≤ r ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hr2_ge : r ≤ r ^ 2 := by nlinarith
  have hmul : (r - 2) * r ^ (k - 1) + r ^ (k - 1) = (r - 1) * r ^ (k - 1) := by
    rw [← Nat.add_one_mul, show r - 2 + 1 = r - 1 by omega]
  omega

private theorem pow_add_mul_sub_one_lt {r d c : ℕ} (hr : 2 ≤ r) (hc : c < r ^ d) :
    r ^ d + c * (r - 1) < r ^ (d + 1) := by
  have h1 : c * (r - 1) < r ^ d * (r - 1) := Nat.mul_lt_mul_of_pos_right hc (by omega)
  have h2 : r ^ d + r ^ d * (r - 1) = r ^ (d + 1) := by zify [show 1 ≤ r by omega]; ring
  omega

/-- For `r ≥ 3, k ≥ 3`, `nonUniqueTree1 r k` is the canonical `H`-tree `hTreeShape r n`. -/
theorem nonUniqueTree1_eq_hTreeShape {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    nonUniqueTree1 r k = hTreeShape r ((r - 1) * r ^ (k - 1) + r ^ (k - 2) + (r - 1)) := by
  set n := (r - 1) * r ^ (k - 1) + r ^ (k - 2) + (r - 1)
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one r (k - 2)
  set w := r ^ (k - 1) + q + 1
  have hpow1 : 1 ≤ r ^ (k - 2) := Nat.one_le_pow (k - 2) r (by omega)
  have hn_eq : n = w * (r - 1) + 1 := by
    have hq' : r ^ (k - 2) = q * (r - 1) + 1 := by rw [Nat.mul_comm] at hq; omega
    dsimp only [w, n]; rw [hq']; ring
  have hpow_ge : r ≤ r ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k - 2)
  have hb_lt : r - 1 < r ^ (k - 1) - r ^ (k - 2) := by
    have hlt := pow_add_mul_sub_one_lt (r := r) (d := k - 2) (c := 1) (by omega) (by omega)
    rw [one_mul, show k - 2 + 1 = k - 1 by omega] at hlt; omega
  have hdecomp : w * (r - 1) + 1 =
      1 * r ^ ((k - 1) - 1) + (r - 1) * r ^ (k - 1) + (r - 1) := by
    rw [← hn_eq, show (k - 1) - 1 = k - 2 by omega]; dsimp only [n]; ring
  have hrec := hTreeShape_recurrence (r := r) (w := w) (p := k - 1) (s := 1) (b := r - 1)
    (by omega) (by dsimp only [w]; omega) (by omega) le_rfl (by omega)
    (by rw [show (k - 1) - 1 = k - 2 by omega]; exact hb_lt) hdecomp
  rw [← hn_eq, show (k - 1) - 1 = k - 2 by omega] at hrec
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append] at hrec
  rw [hrec, nonUniqueTree1_of_two_le (by omega)]
  refine UnlabeledTopology.ofChildList_perm ?_ _ _
  rw [hTreeShape_pow (by omega)]; exact List.perm_append_comm

private theorem perm_of_ofChildList_eq {r : ℕ} {cs₁ cs₂ : List (UnlabeledTopology r)}
    {h₁ : cs₁.length = r} {h₂ : cs₂.length = r}
    (heq : UnlabeledTopology.ofChildList cs₁ h₁ = UnlabeledTopology.ofChildList cs₂ h₂) :
    cs₁.Perm cs₂ := by
  classical
  rw [UnlabeledTopology.ofChildList_def, UnlabeledTopology.ofChildList_def] at heq
  obtain ⟨σ, hσ⟩ := UnlabeledTopology.node_eq_node_iff.mp heq
  have hfn : (fun i : Fin r ↦ cs₁[i.1]'(by omega)) =
      (fun i : Fin r ↦ cs₂[(σ i).1]'(by omega)) := funext hσ
  have heq1 : cs₁ = List.ofFn fun i : Fin r ↦ cs₁[i.1]'(by omega) :=
    List.ext_getElem (by simp [h₁]) fun i hi _ ↦ by simp
  have heq2 : cs₂ = List.ofFn fun i : Fin r ↦ cs₂[i.1]'(by omega) :=
    List.ext_getElem (by simp [h₂]) fun i hi _ ↦ by simp
  rw [heq1]; conv_rhs => rw [heq2]
  rw [hfn]; refine List.perm_iff_count.mpr fun x ↦ ?_
  simp only [List.count_ofFn, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hj).2]⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) }

/-- For `r ≥ 3, k ≥ 3`, `nonUniqueTree1 r k ≠ nonUniqueTree2 r k`. -/
theorem nonUniqueTree1_ne_nonUniqueTree2 {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    nonUniqueTree1 r k ≠ nonUniqueTree2 r k := by
  intro heq
  rw [nonUniqueTree1_of_two_le (by omega), nonUniqueTree2_of_two_le (by omega)] at heq
  have hperm := (perm_of_ofChildList_eq heq).map UnlabeledTopology.leafCount
  have hpow_ge : r ≤ r ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k - 2)
  have hlt_b1 : r ^ (k - 2) + (r - 1) < r ^ (k - 1) := by
    have h := pow_add_mul_sub_one_lt (r := r) (d := k - 2) (c := 1) (by omega) (by omega)
    simpa [show k - 2 + 1 = k - 1 by omega] using h
  have hlt_b2 : r ^ (k - 2) + 2 * (r - 1) < r ^ (k - 1) := by
    have h := pow_add_mul_sub_one_lt (r := r) (d := k - 2) (c := 2) (by omega) (by omega)
    simpa [show k - 2 + 1 = k - 1 by omega] using h
  have hlt_sub : r ^ (k - 1) - (r - 1) < r ^ (k - 1) := by
    have : r ^ 2 ≤ r ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : r ≤ r ^ 2 := by nlinarith
    omega
  obtain ⟨h1a, hdvd_a⟩ := dvd_add_mul_sub_one (r := r) (m := k - 2) (c := 1) (by omega)
  rw [one_mul] at h1a hdvd_a
  obtain ⟨h1b, hdvd_b⟩ := dvd_sub_mul_sub_one (r := r) (m := k - 1) (by omega) (by omega)
  obtain ⟨h1c, hdvd_c⟩ := dvd_add_mul_sub_one (r := r) (m := k - 2) (c := 2) (by omega)
  have hcnt := hperm.count_eq (r ^ (k - 1))
  rw [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.map_append,
    List.map_replicate, List.map_cons, List.map_cons, List.map_nil, hTreeShape_pow (by omega),
    leafCount_fullySymmetricTree, leafCount_hTreeShape_of_dvd (by omega) h1a hdvd_a,
    leafCount_hTreeShape_of_dvd (by omega) h1b hdvd_b,
    leafCount_hTreeShape_of_dvd (by omega) h1c hdvd_c] at hcnt
  simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
    ↓reduceIte, beq_iff_eq, hlt_b1.ne, hlt_b2.ne, hlt_sub.ne] at hcnt
  omega

private theorem hTreeShape_one_eq {r : ℕ} (hr : 2 ≤ r) :
    hTreeShape r 1 = UnlabeledTopology.leaf := by
  simpa using hTreeShape_pow (r := r) (m := 0) hr
private theorem height_fullySymmetricTree {r m : ℕ} (hr : 1 ≤ r) :
    (fullySymmetricTree r m).height = m := by
  induction m with | zero => simp | succ m ih =>
    rw [fullySymmetricTree_succ, UnlabeledTopology.height_node]
    have hsup : (Finset.univ.sup fun _ : Fin r ↦ (fullySymmetricTree r m).height) = m :=
      le_antisymm (Finset.sup_le fun _ _ ↦ ih.le)
        (ih.ge.trans (Finset.le_sup (f := fun _ : Fin r ↦ (fullySymmetricTree r m).height)
          (Finset.mem_univ (⟨0, hr⟩ : Fin r))))
    rw [hsup]; ring
private theorem symTree_lower_sum_zero {r m : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range m, ∏ _i : Fin r, (fullySymmetricTree r m).numMonotoneHistories j = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [UnlabeledTopology.numMonotoneHistories_eq_zero_of_lt_height
      (by rw [height_fullySymmetricTree hr]; exact Finset.mem_range.mp hj)]
    simp [Finset.prod_const, zero_pow (by omega : r ≠ 0)]
private theorem numMonotoneHistories_fullySymmetricTree_self {r m : ℕ} (hr : 1 ≤ r) :
    (fullySymmetricTree r m).numMonotoneHistories m = 1 := by
  induction m with | zero => simp | succ m ih =>
    rw [fullySymmetricTree_succ, UnlabeledTopology.numMonotoneHistories_node_succ_range,
      Finset.sum_range_succ, symTree_lower_sum_zero hr, zero_add, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ih, one_pow]
private theorem numMonotoneHistories_fullySymmetricTree_one {r m : ℕ} :
    (fullySymmetricTree r 1).numMonotoneHistories m = m := by
  cases m with | zero => simp | succ m =>
    rw [fullySymmetricTree_succ, fullySymmetricTree_zero,
      UnlabeledTopology.numMonotoneHistories_node_succ_range]; simp
private theorem numMonotoneHistories_fullySymmetricTree_succ_ge_two {r d : ℕ} (hr : 2 ≤ r)
    (hd : 1 ≤ d) : 2 ≤ (fullySymmetricTree r d).numMonotoneHistories (d + 1) := by
  induction d with | zero => omega | succ d ih =>
    rcases eq_or_ne d 0 with rfl | _; · rw [numMonotoneHistories_fullySymmetricTree_one]
    have ih' := ih (by omega)
    rw [fullySymmetricTree_succ, UnlabeledTopology.numMonotoneHistories_node_succ_range,
      Finset.sum_range_succ, Finset.sum_range_succ, symTree_lower_sum_zero (by omega), zero_add]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [numMonotoneHistories_fullySymmetricTree_self (by omega), one_pow]
    exact le_trans (by omega)
      (Nat.add_le_add_left (ih'.trans (Nat.le_self_pow (by omega) _)) 1)
private theorem foldr_max_le {d : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ d) → l.foldr max 0 ≤ d
  | [], _ => by simp
  | a :: l, hl => max_le (hl a List.mem_cons_self)
      (foldr_max_le fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
private theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], hx => by cases hx
  | a :: l, hx => by
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      [exact le_max_left _ _; exact (le_foldr_max hx').trans (le_max_right _ _)]
private theorem ofChildList_height_and_count {r d : ℕ} {cs : List (UnlabeledTopology r)}
    (h : cs.length = r) (hle : ∀ T ∈ cs, T.height ≤ d) (hmem : ∃ T ∈ cs, T.height = d) :
    (UnlabeledTopology.ofChildList cs h).height = d + 1 ∧
      (UnlabeledTopology.ofChildList cs h).numMonotoneHistories (d + 1) =
        (cs.map fun T ↦ T.numMonotoneHistories d).prod := by
  rcases hmem with ⟨T₁, hT₁, hTd⟩
  have ha : (cs.map UnlabeledTopology.height).foldr max 0 ≤ d :=
    foldr_max_le fun x hx ↦ by rcases List.mem_map.mp hx with ⟨U, hU, rfl⟩; exact hle U hU
  have hb : d ≤ (cs.map UnlabeledTopology.height).foldr max 0 :=
    le_foldr_max (List.mem_map.mpr ⟨T₁, hT₁, hTd⟩)
  refine ⟨by rw [UnlabeledTopology.height_ofChildList]; omega, ?_⟩
  rw [UnlabeledTopology.numMonotoneHistories_ofChildList_succ, Finset.sum_range_succ]
  have hzero : ∀ j ∈ Finset.range d, (cs.map fun T ↦ T.numMonotoneHistories j).prod = 0 :=
    fun j hj ↦ List.prod_eq_zero (List.mem_map.mpr ⟨T₁, hT₁,
      UnlabeledTopology.numMonotoneHistories_eq_zero_of_lt_height
        (by rw [hTd]; exact Finset.mem_range.mp hj)⟩)
  rw [Finset.sum_eq_zero hzero, zero_add]
private theorem height_and_count_base {r : ℕ} (hr : 1 ≤ r) {cs : List (UnlabeledTopology r)}
    (h : cs.length = r) (hmem : fullySymmetricTree r 1 ∈ cs)
    (hle : ∀ T ∈ cs, T = UnlabeledTopology.leaf ∨ T = fullySymmetricTree r 1) :
    (UnlabeledTopology.ofChildList cs h).height = 2 ∧
      (UnlabeledTopology.ofChildList cs h).numMonotoneHistories 2 = 1 := by
  have hres := ofChildList_height_and_count (d := 1) h
    (fun T hT ↦ by rcases hle T hT with rfl | rfl <;> [simp; rw [height_fullySymmetricTree hr]])
    ⟨fullySymmetricTree r 1, hmem, height_fullySymmetricTree hr⟩
  refine ⟨hres.1, hres.2.trans (List.prod_eq_one fun x hx ↦ ?_)⟩
  rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
  rcases hle T hT with rfl | rfl
  · exact UnlabeledTopology.numMonotoneHistories_leaf 1
  · exact numMonotoneHistories_fullySymmetricTree_one
private noncomputable def familyBD (r c d : ℕ) : UnlabeledTopology r :=
  hTreeShape r (r ^ d + c * (r - 1))
private noncomputable def familyC (r d : ℕ) : UnlabeledTopology r :=
  hTreeShape r (r ^ (d + 1) - (r - 1))
private theorem familyBD_one_eq {r c : ℕ} (hr : 3 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    familyBD r c 1 = UnlabeledTopology.ofChildList
        (List.replicate (r - c) UnlabeledTopology.leaf ++
          List.replicate c (fullySymmetricTree r 1))
        (by simp; omega) := by
  have hrs : r - (r - c) = c := by omega
  have hdecomp : (c + 1) * (r - 1) + 1 = (r - c) * r ^ 0 + (r - (r - c)) * r ^ 1 + 0 := by
    rw [hrs, pow_zero, mul_one, pow_one]; zify [show 1 ≤ r by omega, show c ≤ r by omega]; ring
  have hrec := hTreeShape_recurrence (r := r) (w := c + 1) (p := 1) (s := r - c) (b := 0)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by simp; omega) hdecomp
  rw [show (c + 1) * (r - 1) + 1 = r ^ 1 + c * (r - 1) by rw [pow_one, add_mul, one_mul]; omega]
    at hrec
  rw [familyBD, hrec]; refine UnlabeledTopology.ofChildList_perm ?_ _ _
  rw [show (1 : ℕ) - 1 = 0 by rfl, pow_zero, add_zero, hTreeShape_one_eq (r := r) (by omega),
    fullySymmetricTree_zero, hrs, show r - c = (r - c - 1) + 1 by omega, List.replicate_succ']
  simp only [List.append_assoc, List.singleton_append]; exact List.Perm.refl _
private theorem familyBD_succ_eq {r c d : ℕ} (hr : 3 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hd : 1 ≤ d) :
    familyBD r c (d + 1) = UnlabeledTopology.ofChildList
        (List.replicate (r - 1) (fullySymmetricTree r d) ++ [familyBD r c d])
        (by simp; omega) := by
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one r d
  have hp1 : 1 ≤ r ^ d := Nat.one_le_pow d r (by omega)
  have hq' : q * (r - 1) + 1 = r ^ d := by rw [Nat.mul_comm] at hq; omega
  set w := r * q + (c + 1)
  have hnw : w * (r - 1) + 1 = r ^ (d + 1) + c * (r - 1) := by
    have h1 : (r * q + (c + 1)) * (r - 1) + 1 = r * (q * (r - 1) + 1) + c * (r - 1) := by
      zify [show 1 ≤ r by omega]; ring
    dsimp only [w]; rw [h1, hq', pow_succ']
  have hpow_ge : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right (by omega) hd
  have hb_lt : c * (r - 1) < r ^ (d + 1) - r ^ d := by
    have h := pow_add_mul_sub_one_lt (r := r) (d := d) (c := c) (by omega) (by omega); omega
  have hdecomp : w * (r - 1) + 1 = r * r ^ d + (r - r) * r ^ (d + 1) + c * (r - 1) := by
    rw [hnw, Nat.sub_self, zero_mul, add_zero, pow_succ']
  have hrec := hTreeShape_recurrence (r := r) (w := w) (p := d + 1) (s := r) (b := c * (r - 1))
    (by omega) (by dsimp only [w]; omega) (by omega) (by omega) le_rfl
    (by simpa using hb_lt) (by simpa using hdecomp)
  rw [hnw] at hrec; rw [familyBD, hrec]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero, List.append_nil]; rfl
private theorem familyC_one_eq {r : ℕ} (hr : 3 ≤ r) :
    familyC r 1 = UnlabeledTopology.ofChildList
        (UnlabeledTopology.leaf :: List.replicate (r - 1) (fullySymmetricTree r 1))
        (by simp; omega) := by
  have hr2 : r ≤ r * r := Nat.le_mul_self r
  have hdecomp : r * (r - 1) + 1 = 1 * r ^ 0 + (r - 1) * r ^ 1 + 0 := by
    rw [pow_zero, one_mul, pow_one, add_zero]; zify [show 1 ≤ r by omega]; ring
  have hrec := hTreeShape_recurrence (r := r) (w := r) (p := 1) (s := 1) (b := 0)
    (by omega) (by omega) le_rfl le_rfl (by omega) (by simp; omega) hdecomp
  have hnw : r * (r - 1) + 1 = r ^ (1 + 1) - (r - 1) := by
    rw [pow_two]; zify [show 1 ≤ r by omega, show r - 1 ≤ r * r by omega]; ring
  rw [hnw] at hrec; rw [familyC, hrec]; refine UnlabeledTopology.ofChildList_perm ?_ _ _
  simp only [List.replicate_zero, List.nil_append, add_zero, show (1 : ℕ) - 1 = 0 by rfl,
    pow_zero, hTreeShape_one_eq (r := r) (by omega), List.singleton_append]
  exact List.Perm.refl _
private theorem familyC_succ_eq {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    familyC r (d + 1) = UnlabeledTopology.ofChildList
        (familyC r d :: List.replicate (r - 1) (fullySymmetricTree r (d + 1)))
        (by simp; omega) := by
  obtain ⟨_, w, hw⟩ := dvd_sub_mul_sub_one (r := r) (m := d + 2) (by omega) (by omega)
  have hpow2 : r ^ 2 ≤ r ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2_ge : r + 1 ≤ r ^ 2 := by nlinarith
  have hn_eq : w * (r - 1) + 1 = r ^ (d + 2) - (r - 1) := by rw [Nat.mul_comm, ← hw]; omega
  have hw_pos : 1 ≤ w := by rcases eq_or_ne w 0 with rfl | _ <;> omega
  have hpow_ge : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right (by omega) hd
  have hdiff_gt : r - 1 < r ^ (d + 1) - r ^ d := by
    have h := pow_add_mul_sub_one_lt (r := r) (d := d) (c := 1) (by omega) (by omega); omega
  set b := (r ^ (d + 1) - r ^ d) - (r - 1)
  have hb_lt : b < r ^ (d + 1) - r ^ d := Nat.sub_lt (by omega) (by omega)
  have hpow_le : r ^ d ≤ r ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_le2 : r ^ (d + 1) ≤ r ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul_sub : 1 * r ^ d + (r - 1) * r ^ (d + 1) = r ^ (d + 2) - (r ^ (d + 1) - r ^ d) := by
    have h1 : (r - 1) * r ^ (d + 1) = r ^ (d + 2) - r ^ (d + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [one_mul, h1]
    zify [hpow_le, hpow_le2, show r ^ (d + 1) - r ^ d ≤ r ^ (d + 2) by omega]; ring
  have hdecomp : w * (r - 1) + 1 = 1 * r ^ d + (r - 1) * r ^ (d + 1) + b := by
    rw [hn_eq, hmul_sub]; dsimp only [b]; omega
  have hadd_b : r ^ d + b = r ^ (d + 1) - (r - 1) := by dsimp only [b]; omega
  have hrec := hTreeShape_recurrence (r := r) (w := w) (p := d + 1) (s := 1) (b := b)
    (by omega) hw_pos (by omega) le_rfl (by omega)
    (by simpa using hb_lt) (by simpa using hdecomp)
  rw [hn_eq] at hrec; rw [familyC, hrec]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero, List.nil_append,
    List.singleton_append, hadd_b]; rfl
private theorem familyBD_one_height_count {r c : ℕ} (hr : 3 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (familyBD r c 1).height = 2 ∧ (familyBD r c 1).numMonotoneHistories 2 = 1 := by
  rw [familyBD_one_eq hr hc1 hc2]
  exact height_and_count_base (by omega) (by simp; omega)
    (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    (fun T hT ↦ by
      simp only [List.mem_append, List.mem_replicate] at hT
      rcases hT with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl)
private theorem familyBD_succ_height_count {r c d : ℕ} (hr : 3 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hd : 1 ≤ d) (hht : (familyBD r c d).height = d + 1) :
    (familyBD r c (d + 1)).height = d + 2 ∧
      (familyBD r c (d + 1)).numMonotoneHistories (d + 2) =
        ((fullySymmetricTree r d).numMonotoneHistories (d + 1)) ^ (r - 1) *
          (familyBD r c d).numMonotoneHistories (d + 1) := by
  rw [familyBD_succ_eq hr hc1 hc2 hd]
  have hres := ofChildList_height_and_count (d := d + 1)
    (cs := List.replicate (r - 1) (fullySymmetricTree r d) ++ [familyBD r c d]) (by simp; omega)
    (fun T hT ↦ by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hT
      rcases hT with ⟨_, rfl⟩ | rfl <;>
        [exact (height_fullySymmetricTree (by omega)).le.trans (Nat.le_succ d); exact hht.le])
    ⟨familyBD r c d, by simp, hht⟩
  simpa [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] using hres
private theorem height_and_count_BD {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    (familyBD r 1 d).height = d + 1 ∧ (familyBD r 2 d).height = d + 1 ∧
      (familyBD r 1 d).numMonotoneHistories (d + 1) =
        (familyBD r 2 d).numMonotoneHistories (d + 1) := by
  induction d with | zero => omega | succ d ih =>
    rcases eq_or_ne d 0 with rfl | _
    · have h1 := familyBD_one_height_count hr le_rfl (by omega)
      have h2 := familyBD_one_height_count hr (by omega) le_rfl
      exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
    · obtain ⟨ih1, ih2, ih_eq⟩ := ih (by omega)
      obtain ⟨hht1, hcnt1⟩ := familyBD_succ_height_count hr le_rfl (by omega) (by omega) ih1
      obtain ⟨hht2, hcnt2⟩ := familyBD_succ_height_count hr (by omega) le_rfl (by omega) ih2
      exact ⟨hht1, hht2, by rw [hcnt1, hcnt2, ih_eq]⟩
private theorem height_and_count_C {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    (familyC r d).height = d + 1 ∧ (familyC r d).numMonotoneHistories (d + 1) = 1 := by
  induction d with | zero => omega | succ d ih =>
    rcases eq_or_ne d 0 with rfl | _
    · rw [familyC_one_eq hr]
      exact height_and_count_base (by omega) (by simp; omega)
        (List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        (fun T hT ↦ by
          simp only [List.mem_cons, List.mem_replicate] at hT
          rcases hT with rfl | ⟨_, rfl⟩ <;> [left; right] <;> rfl)
    · obtain ⟨ihC_ht, ihC_cnt⟩ := ih (by omega)
      rw [familyC_succ_eq hr (by omega)]
      have hres := ofChildList_height_and_count (d := d + 1)
        (cs := familyC r d :: List.replicate (r - 1) (fullySymmetricTree r (d + 1)))
        (by simp; omega)
        (fun T hT ↦ by
          simp only [List.mem_cons, List.mem_replicate] at hT
          rcases hT with rfl | ⟨_, rfl⟩ <;>
            [exact ihC_ht.le; rw [height_fullySymmetricTree (by omega)]])
        ⟨familyC r d, List.mem_cons_self, ihC_ht⟩
      rw [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, ihC_cnt,
        one_mul, numMonotoneHistories_fullySymmetricTree_self (by omega : 1 ≤ r), one_pow]
        at hres
      exact hres

private theorem nonUnique_tie_eq_of_height_and_count {r k : ℕ} {U T₀ : UnlabeledTopology r}
    (hht : U.height = k) (hcnt : U.numMonotoneHistories k = T₀.numMonotoneHistories (k - 1)) :
    U.height = k ∧ U.numTieLabeledHistoriesZ k = T₀.numMonotoneHistories (k - 1) := by
  refine ⟨hht, ?_⟩; conv_lhs => rw [← hht]
  rw [UnlabeledTopology.numTieLabeledHistoriesZ_height, hht, hcnt]

private theorem nonUniqueTree1_height_and_count {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (nonUniqueTree1 r k).height = k ∧ (nonUniqueTree1 r k).numTieLabeledHistoriesZ k =
        (familyBD r 1 (k - 2)).numMonotoneHistories (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hB_ht, _, _⟩ := height_and_count_BD hr (d := d) (by omega)
  have hperm : nonUniqueTree1 r (d + 2) = UnlabeledTopology.ofChildList
      (List.replicate (r - 1) (fullySymmetricTree r (d + 1)) ++ [familyBD r 1 d])
      (by simp; omega) := by
    rw [nonUniqueTree1_of_two_le (by omega)]
    exact UnlabeledTopology.ofChildList_perm (by
      rw [show d + 2 - 1 = d + 1 by rfl, show d + 2 - 2 = d by rfl, hTreeShape_pow (by omega)]
      simp [familyBD]) _ _
  have hres := ofChildList_height_and_count (d := d + 1)
    (cs := List.replicate (r - 1) (fullySymmetricTree r (d + 1)) ++ [familyBD r 1 d])
    (by simp; omega)
    (fun T hT ↦ by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hT
      rcases hT with ⟨_, rfl⟩ | rfl
      · rw [height_fullySymmetricTree (by omega)]
      · exact hB_ht.le)
    ⟨familyBD r 1 d, by simp, hB_ht⟩
  rw [← hperm] at hres
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.prod_append,
    List.prod_replicate, List.prod_cons, List.prod_nil, mul_one,
    numMonotoneHistories_fullySymmetricTree_self (by omega : 1 ≤ r), one_pow, one_mul] at hres
  exact nonUnique_tie_eq_of_height_and_count hres.1 hres.2

private theorem nonUniqueTree2_height_and_count {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (nonUniqueTree2 r k).height = k ∧ (nonUniqueTree2 r k).numTieLabeledHistoriesZ k =
        (familyBD r 2 (k - 2)).numMonotoneHistories (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  obtain ⟨_, hD_ht, _⟩ := height_and_count_BD hr (d := d) (by omega)
  obtain ⟨hC_ht, hC_cnt⟩ := height_and_count_C hr (d := d) (by omega)
  have hperm : nonUniqueTree2 r (d + 2) = UnlabeledTopology.ofChildList
      (List.replicate (r - 2) (fullySymmetricTree r (d + 1)) ++ [familyC r d, familyBD r 2 d])
      (by simp; omega) := by
    rw [nonUniqueTree2_of_two_le (by omega)]
    exact UnlabeledTopology.ofChildList_perm (by
      rw [show d + 2 - 1 = d + 1 by rfl, show d + 2 - 2 = d by rfl, hTreeShape_pow (by omega)]
      simp [familyC, familyBD]) _ _
  have hres := ofChildList_height_and_count (d := d + 1)
    (cs := List.replicate (r - 2) (fullySymmetricTree r (d + 1)) ++ [familyC r d, familyBD r 2 d])
    (by simp; omega)
    (fun T hT ↦ by
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false]
        at hT
      rcases hT with ⟨_, rfl⟩ | rfl | rfl <;>
        [rw [height_fullySymmetricTree (by omega)]; exact hC_ht.le; exact hD_ht.le])
    ⟨familyC r d, by simp, hC_ht⟩
  rw [← hperm] at hres
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.prod_append,
    List.prod_replicate, List.prod_cons, List.prod_nil, mul_one, hC_cnt, one_mul,
    numMonotoneHistories_fullySymmetricTree_self (by omega : 1 ≤ r), one_pow] at hres
  exact nonUnique_tie_eq_of_height_and_count hres.1 hres.2

/-- For all `r ≥ 3` and `k ≥ 3`, `T₁(r, k)` and `T₂(r, k)` produce the exact same number of
tie-permitting labeled histories with `k` events. -/
theorem numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2 {r k : ℕ}
    (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (nonUniqueTree1 r k).numTieLabeledHistoriesZ k =
      (nonUniqueTree2 r k).numTieLabeledHistoriesZ k := by
  rw [(nonUniqueTree1_height_and_count hr hk).2, (nonUniqueTree2_height_and_count hr hk).2]
  have hB_eq := (height_and_count_BD hr (d := k - 2) (by omega)).2.2
  rwa [show k - 2 + 1 = k - 1 by omega] at hB_eq

private theorem familyB_one_count {r : ℕ} (hr : 3 ≤ r) :
    (familyBD r 1 1).numMonotoneHistories 2 = 1 :=
  (familyBD_one_height_count hr le_rfl (by omega)).2

/-- At `k = 3`, for all `r ≥ 3`, both `T₁(r, 3)` and `T₂(r, 3)` produce `1` tie-permitting
labeled history with `3` events. -/
theorem numTieLabeledHistoriesZ_nonUniqueTree_three {r : ℕ} (hr : 3 ≤ r) :
    (nonUniqueTree1 r 3).numTieLabeledHistoriesZ 3 = 1 ∧
      (nonUniqueTree2 r 3).numTieLabeledHistoriesZ 3 = 1 := by
  have h1 : (nonUniqueTree1 r 3).numTieLabeledHistoriesZ 3 = 1 := by
    rw [(nonUniqueTree1_height_and_count hr le_rfl).2]; exact familyB_one_count hr
  exact ⟨h1, (numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2 hr le_rfl).symm.trans h1⟩

/-- Figure 3 witness (`(n, z) = (23, 3)` for `r = 3`): `T₁(3, 3)` and `T₂(3, 3)` are distinct
trifurcating topologies on `23` leaves that both have `1` tie-permitting labeled history with `3`
events. -/
theorem fig3_nonUnique_23_3_witness :
    (nonUniqueTree1 3 3).leafCount = 23 ∧ (nonUniqueTree2 3 3).leafCount = 23 ∧
      nonUniqueTree1 3 3 ≠ nonUniqueTree2 3 3 ∧
      (nonUniqueTree1 3 3).numTieLabeledHistoriesZ 3 = 1 ∧
      (nonUniqueTree2 3 3).numTieLabeledHistoriesZ 3 = 1 :=
  ⟨by simpa using leafCount_nonUniqueTree1 (r := 3) (k := 3) le_rfl le_rfl,
   by simpa using leafCount_nonUniqueTree2 (r := 3) (k := 3) le_rfl le_rfl,
   nonUniqueTree1_ne_nonUniqueTree2 le_rfl le_rfl,
   numTieLabeledHistoriesZ_nonUniqueTree_three le_rfl⟩

private theorem familyB_two_count {r : ℕ} (hr : 3 ≤ r) :
    (familyBD r 1 2).numMonotoneHistories 3 = 2 ^ (r - 1) := by
  rw [(familyBD_succ_height_count hr le_rfl (by omega) le_rfl
    (height_and_count_BD hr (d := 1) le_rfl).1).2,
    numMonotoneHistories_fullySymmetricTree_one, familyB_one_count hr, mul_one]

private theorem familyB_ge_two {r d : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d) :
    2 ^ (r - 1) ≤ (familyBD r 1 d).numMonotoneHistories (d + 1) := by
  induction d with | zero => omega | succ d ih =>
    rcases eq_or_ne d 1 with rfl | _; · exact (familyB_two_count hr).ge
    rw [(familyBD_succ_height_count hr le_rfl (by omega) (by omega)
      (height_and_count_BD hr (d := d) (by omega)).1).2]
    have hs := numMonotoneHistories_fullySymmetricTree_succ_ge_two (r := r) (d := d)
      (by omega) (by omega)
    exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))

/-- Erratum counterexample for `r = 3, k = 4`: `T₁(3, 4)` and `T₂(3, 4)` (on `65` leaves) both
have `4` tie-permitting labeled histories with `4` events, not `1` as claimed in
`appendix_paper.tex` lines 492–494. -/
theorem erratum_nonUniqueTree_k4_r3 :
    (nonUniqueTree1 3 4).numTieLabeledHistoriesZ 4 = 4 ∧
      (nonUniqueTree2 3 4).numTieLabeledHistoriesZ 4 = 4 := by
  have h1 : (nonUniqueTree1 3 4).numTieLabeledHistoriesZ 4 = 4 := by
    rw [(nonUniqueTree1_height_and_count le_rfl (by omega)).2]
    simpa using familyB_two_count (r := 3) le_rfl
  exact ⟨h1,
    (numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2 le_rfl (by omega)).symm.trans h1⟩

/-- General erratum for all `r ≥ 3` and `k ≥ 4`: both `T₁(r, k)` and `T₂(r, k)` produce strictly
more than `1` tie-permitting labeled history with `k` events. -/
theorem erratum_nonUniqueTree_four_le_k {r k : ℕ} (hr : 3 ≤ r) (hk : 4 ≤ k) :
    1 < (nonUniqueTree1 r k).numTieLabeledHistoriesZ k ∧
      1 < (nonUniqueTree2 r k).numTieLabeledHistoriesZ k := by
  have hge := familyB_ge_two hr (d := k - 2) (by omega)
  have hpow : 4 ≤ 2 ^ (r - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ r - 1)
  have h1 : 1 < (nonUniqueTree1 r k).numTieLabeledHistoriesZ k := by
    rw [(nonUniqueTree1_height_and_count hr (by omega)).2, show k - 1 = k - 2 + 1 by omega]; omega
  refine ⟨h1, ?_⟩
  rw [← numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2 hr (by omega)]; exact h1

private def triU9Tree : PlanarTree 3 := .node (fun _ ↦ .node (fun _ ↦ .leaf ()))
private theorem triU9Tree_mk_eq :
    Quotient.mk (sameTopologySetoid 3 Unit) triU9Tree = fullySymmetricTree 3 2 := by
  rw [triU9Tree, ← UnlabeledTopology.node_mk, fullySymmetricTree_succ]
  exact congrArg UnlabeledTopology.node (funext fun _ ↦ by
    rw [← UnlabeledTopology.node_mk, fullySymmetricTree_succ, fullySymmetricTree_zero]; rfl)
private theorem mem_triU9_iff (u : List (Fin 3)) :
    u ∈ triU9Tree.internalAddrs ↔ u = [] ∨ ∃ i : Fin 3, u = [i] := by
  cases u with | nil => simp [triU9Tree] | cons i v =>
    rw [triU9Tree, PlanarLabeledTree.cons_mem_internalAddrs_node]; cases v <;> simp
private theorem triU9_root_eq (f : TieLabeledHistory triU9Tree 3) :
    f.toFun ⟨[], (mem_triU9_iff []).mpr (Or.inl rfl)⟩ = 2 := by
  by_contra hne
  have := (f.toFun ⟨[], (mem_triU9_iff []).mpr (Or.inl rfl)⟩).isLt
  obtain ⟨⟨u, hum⟩, hu⟩ := f.surj 2
  rcases (mem_triU9_iff u).mp hum with rfl | ⟨i, rfl⟩; · exact absurd hu hne
  have hlt := f.mono' (u := ⟨[i], hum⟩) (v := ⟨[], (mem_triU9_iff []).mpr (Or.inl rfl)⟩)
    (nil_isStrictPrefix_cons i [])
  rw [hu] at hlt; omega
private def triU9TieEquiv :
    TieLabeledHistory triU9Tree 3 ≃ { g : Fin 3 → Fin 2 // Function.Surjective g } where
  toFun f := ⟨fun i ↦ ⟨(f.toFun ⟨[i], (mem_triU9_iff [i]).mpr (Or.inr ⟨i, rfl⟩)⟩).1, by
      have hlt := f.mono' (u := ⟨[i], (mem_triU9_iff [i]).mpr (Or.inr ⟨i, rfl⟩)⟩)
        (v := ⟨[], (mem_triU9_iff []).mpr (Or.inl rfl)⟩) (nil_isStrictPrefix_cons i [])
      rw [triU9_root_eq f] at hlt; exact hlt⟩,
    fun y ↦ by
      obtain ⟨⟨u, hum⟩, hu⟩ := f.surj y.castSucc
      rcases (mem_triU9_iff u).mp hum with rfl | ⟨i, rfl⟩
      · have h2 : (f.toFun ⟨[], hum⟩).1 = y.1 := congrArg Fin.val hu
        rw [triU9_root_eq f] at h2; have := y.isLt; omega
      · exact ⟨i, Fin.ext (show (f.toFun ⟨[i], hum⟩).1 = y.1 from congrArg Fin.val hu)⟩⟩
  invFun g :=
    { toFun := fun | ⟨[], _⟩ => 2 | ⟨i :: _, _⟩ => (g.1 i).castSucc
      surj := fun y ↦ by
        fin_cases y
        · obtain ⟨i, hi⟩ := g.2 0
          exact ⟨⟨[i], (mem_triU9_iff [i]).mpr (Or.inr ⟨i, rfl⟩)⟩, congrArg Fin.castSucc hi⟩
        · obtain ⟨i, hi⟩ := g.2 1
          exact ⟨⟨[i], (mem_triU9_iff [i]).mpr (Or.inr ⟨i, rfl⟩)⟩, congrArg Fin.castSucc hi⟩
        · exact ⟨⟨[], (mem_triU9_iff []).mpr (Or.inl rfl)⟩, rfl⟩
      mono' := fun {u v} huv ↦ by
        rcases u with ⟨_ | ⟨i₁, u'⟩, hu⟩ <;> rcases v with ⟨_ | ⟨i₂, v'⟩, hv⟩ <;>
          try exact absurd huv (not_isStrictPrefix_nil _)
        · exact (g.1 i₁).isLt
        · simp only [mem_triU9_iff, List.cons_ne_nil, false_or, List.cons.injEq] at hu hv
          rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
          exact absurd huv (by simp [isStrictPrefix_iff]) }
  left_inv f := TieLabeledHistory.ext fun ⟨u, hu⟩ ↦ by
    rcases (mem_triU9_iff u).mp hu with rfl | ⟨i, rfl⟩ <;> [exact (triU9_root_eq f).symm; rfl]
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Table 1 base values for `r = 3` and `n = 3, 5, 7, 9`, verifying exact `E(U_n*, z)` and total
counts (`1, 1, 3, 13`), showing Table 1 (`appendix_paper.tex:505-520`) errs at `z = 1` for
`n = 5, 7, 9`, at `(5, 2)`, at `(9, 2)`, and in row `Total` for `n = 7, 9` (`4, 19` vs `3, 13`). -/
theorem table1_base_values_r3 :
    (hTreeShape 3 3).numTieLabeledHistoriesZ 1 = 1 ∧
      (hTreeShape 3 3).numTotalTieLabeledHistories = 1 ∧
      (hTreeShape 3 5).numTieLabeledHistoriesZ 1 = 0 ∧
      (hTreeShape 3 5).numTieLabeledHistoriesZ 2 = 1 ∧
      (hTreeShape 3 5).numTotalTieLabeledHistories = 1 ∧
      (hTreeShape 3 7).numTieLabeledHistoriesZ 1 = 0 ∧
      (hTreeShape 3 7).numTieLabeledHistoriesZ 2 = 1 ∧
      (hTreeShape 3 7).numTieLabeledHistoriesZ 3 = 2 ∧
      (hTreeShape 3 7).numTotalTieLabeledHistories = 3 ∧
      (hTreeShape 3 9).numTieLabeledHistoriesZ 1 = 0 ∧
      (hTreeShape 3 9).numTieLabeledHistoriesZ 2 = 1 ∧
      (hTreeShape 3 9).numTieLabeledHistoriesZ 3 = 6 ∧
      (hTreeShape 3 9).numTieLabeledHistoriesZ 4 = 6 ∧
      (hTreeShape 3 9).numTotalTieLabeledHistories = 13 := by
  have hw : ∀ w, (hTreeShape 3 (w * 2 + 1)).internalCount = w :=
    fun _ ↦ internalCount_hTreeShape (by omega)
  have h0 (w : ℕ) (h : 1 ≤ w) : (hTreeShape 3 (w * 2 + 1)).numTieLabeledHistoriesZ 0 = 0 :=
    UnlabeledTopology.numTieLabeledHistoriesZ_zero_of_internalCount_pos (by rw [hw]; exact h)
  have h1 (w : ℕ) (h : 2 ≤ w) : (hTreeShape 3 (w * 2 + 1)).numTieLabeledHistoriesZ 1 = 0 :=
    UnlabeledTopology.numTieLabeledHistoriesZ_one_of_two_le_internalCount (by rw [hw]; exact h)
  have h3_eq : hTreeShape 3 3 = fullySymmetricTree 3 1 := hTreeShape_pow (m := 1) (by omega)
  have h9_eq : hTreeShape 3 9 = fullySymmetricTree 3 2 := hTreeShape_pow (m := 2) (by omega)
  obtain ⟨hB1_ht, hD1_ht, hBD_eq⟩ := height_and_count_BD (r := 3) (d := 1) le_rfl le_rfl
  have hsym1_ic : (fullySymmetricTree 3 1).internalCount = 1 := by simp [fullySymmetricTree_succ]
  have hsym1_lh : (fullySymmetricTree 3 1).numLabeledHistories = 1 := by
    rw [fullySymmetricTree_succ, fullySymmetricTree_zero,
      UnlabeledTopology.numLabeledHistories_node, show (fun _ : Fin 3 ↦
        (UnlabeledTopology.leaf : UnlabeledTopology 3).internalCount) = ![0, 0, 0] from by
          ext i; fin_cases i <;> rfl, Nat.multinomial_univ_three]; simp
  have h3_1 : (hTreeShape 3 3).numTieLabeledHistoriesZ 1 = 1 := by
    conv_lhs => arg 2; rw [← hw 1]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_internalCount, h3_eq, hsym1_lh]
  have h5_2 : (hTreeShape 3 5).numTieLabeledHistoriesZ 2 = 1 := by
    change (familyBD 3 1 1).numTieLabeledHistoriesZ 2 = 1
    conv_lhs => arg 2; rw [← show (familyBD 3 1 1).height = 2 from hB1_ht]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_height, hB1_ht]; exact familyB_one_count le_rfl
  have h7_2 : (hTreeShape 3 7).numTieLabeledHistoriesZ 2 = 1 := by
    change (familyBD 3 2 1).numTieLabeledHistoriesZ 2 = 1
    conv_lhs => arg 2; rw [← show (familyBD 3 2 1).height = 2 from hD1_ht]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_height, hD1_ht, ← hBD_eq]
    exact familyB_one_count le_rfl
  have h7_3 : (hTreeShape 3 7).numTieLabeledHistoriesZ 3 = 2 := by
    conv_lhs => arg 2; rw [← hw 3]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_internalCount,
      show hTreeShape 3 7 = familyBD 3 2 1 from rfl, familyBD_one_eq le_rfl (by omega) le_rfl,
      UnlabeledTopology.numLabeledHistories_ofChildList]
    simp only [show 3 - 2 = 1 by rfl, List.replicate_succ]; decide
  have h9_2 : (hTreeShape 3 9).numTieLabeledHistoriesZ 2 = 1 := by
    have h9_ht : (fullySymmetricTree 3 2).height = 2 := height_fullySymmetricTree (by omega)
    rw [h9_eq]; conv_lhs => arg 2; rw [← h9_ht]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_height, h9_ht]
    exact numMonotoneHistories_fullySymmetricTree_self (r := 3) (by omega)
  have h9_3 : (hTreeShape 3 9).numTieLabeledHistoriesZ 3 = 6 := by
    rw [h9_eq, ← triU9Tree_mk_eq, UnlabeledTopology.numTieLabeledHistoriesZ_mk,
      PlanarLabeledTree.numTieLabeledHistoriesZ_def, Fintype.card_congr triU9TieEquiv]; decide
  have h9_4 : (hTreeShape 3 9).numTieLabeledHistoriesZ 4 = 6 := by
    conv_lhs => arg 2; rw [← hw 4]
    rw [UnlabeledTopology.numTieLabeledHistoriesZ_internalCount, h9_eq,
      fullySymmetricTree_succ, UnlabeledTopology.numLabeledHistories_node, show (fun _ : Fin 3 ↦
        (fullySymmetricTree 3 1).internalCount) = ![1, 1, 1] from by
          ext i; fin_cases i <;> exact hsym1_ic,
      Nat.multinomial_univ_three, Fin.prod_univ_three, hsym1_lh]; norm_num
  have htot : ∀ w, (hTreeShape 3 (w * 2 + 1)).numTotalTieLabeledHistories =
      ∑ z ∈ Finset.range (w + 1), (hTreeShape 3 (w * 2 + 1)).numTieLabeledHistoriesZ z :=
    fun w ↦ by rw [UnlabeledTopology.numTotalTieLabeledHistories_def, hw w]
  refine ⟨h3_1, ?_, h1 2 le_rfl, h5_2, ?_, h1 3 (by omega), h7_2, h7_3, ?_, h1 4 (by omega),
    h9_2, h9_3, h9_4, ?_⟩
  · simp [htot 1, Finset.sum_range_succ, h0 1 le_rfl, h3_1]
  · simp [htot 2, Finset.sum_range_succ, h0 2 (by omega), h1 2 le_rfl, h5_2]
  · simp [htot 3, Finset.sum_range_succ, h0 3 (by omega), h1 3 (by omega), h7_2, h7_3]
  · simp [htot 4, Finset.sum_range_succ, h0 4 (by omega), h1 4 (by omega), h9_2, h9_3, h9_4]

end Papers.arxiv_2602_07426
