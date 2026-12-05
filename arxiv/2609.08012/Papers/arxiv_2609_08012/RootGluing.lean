module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08012.RootedStates
public import Papers.arxiv_2609_08012.PrefixInequality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Root-Edge Gluing Inequality for Rooted Good States

This module formalizes the fiber partition of marked states over ordered host hyperedges and the
root-gluing inequality along a shared edge `e`: if `T` is the union of two `r`-uniform hypergraphs
`T₁` and `T₂` sharing `e` and meeting in vertex support exactly at `e`, then
`C(T₁, e) + C(T₂, e) ≤ M + C(T, e)`.

## Main declarations

- `KalaiTightTrees.orderedEdges`, `KalaiTightTrees.orderedEdges_def`,
  `KalaiTightTrees.mem_orderedEdges_iff`: finset of injective `r`-tuples spanning a hyperedge of
  `H`.
- `KalaiTightTrees.stateRootTuple`, `KalaiTightTrees.stateRootTuple_def`: ordered root tuple
  `(π(0), ..., π(r - 2), π(j))` of a state `(π, j)`.
- `KalaiTightTrees.rootedExtFamily`, `KalaiTightTrees.rootedExtFamily_def`,
  `KalaiTightTrees.mem_rootedExtFamily_iff`: extension subsets outside a prescribed ordered edge
  supporting a rooted embedding of `S`.
- `KalaiTightTrees.card_orderedEdges_mul_factorial_eq_card_markedStates`: fiber counting identity
  `#(orderedEdges H) * (n - r + 1)! = M`.
- `KalaiTightTrees.goodStateCount_add_le_of_union`: root-gluing inequality
  `C(T₁, e) + C(T₂, e) ≤ M + C(T, e)`.
- `KalaiTightTrees.fin4_root_gluing_witness`: concrete `Fin 4` witness attaining exact equality
  `48 + 48 = 72 + 24` in `goodStateCount_add_le_of_union`.

## Source correspondence

- `TightTreesArxiv.tex` (Section 4.3, lines 504–627):
  - Ordered host edges $\mathcal{I}_H$, root tuple fiber bijection, extension families, and
    fiber counting (, , lines 515–598):
    `KalaiTightTrees.orderedEdges`, `KalaiTightTrees.stateRootTuple`,
    `KalaiTightTrees.rootedExtFamily`,
    `KalaiTightTrees.card_orderedEdges_mul_factorial_eq_card_markedStates`.
  - Root-gluing inequality (, ,
    lines 504–627): `KalaiTightTrees.goodStateCount_add_le_of_union`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section RootGluing

/-- The finset of all injective `r`-tuples of vertices in `V` whose image is a hyperedge of `H`. -/
def orderedEdges {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) : Finset (Fin r → V) :=
  Finset.univ.filter fun a : Fin r → V ↦ Function.Injective a ∧ Finset.univ.image a ∈ H.edges

/-- Definitional unfolding of `orderedEdges H`. -/
lemma orderedEdges_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    orderedEdges H =
      Finset.univ.filter fun a : Fin r → V ↦ Function.Injective a ∧ Finset.univ.image a ∈ H.edges :=
  rfl

/-- Membership characterization of `orderedEdges H`. -/
@[simp, grind =]
lemma mem_orderedEdges_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {a : Fin r → V} :
    a ∈ orderedEdges H ↔ Function.Injective a ∧ Finset.univ.image a ∈ H.edges := by
  simp [orderedEdges_def]

/-- The root tuple `(π(0), ..., π(r - 2), π(j))` determined by a state `s = (π, j)`. -/
def stateRootTuple {r : ℕ} {V : Type*} [Fintype V] (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) : Fin r → V :=
  fun k ↦ if k.1 < r - 1 then s.1 ⟨k.1, by omega⟩ else s.1 s.2

/-- Definitional unfolding of `stateRootTuple hn s`. -/
lemma stateRootTuple_def {r : ℕ} {V : Type*} [Fintype V] (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    stateRootTuple hn s =
      fun k ↦ if k.1 < r - 1 then s.1 ⟨k.1, by omega⟩ else s.1 s.2 :=
  rfl

private lemma stateRootTuple_apply_rootPos {r : ℕ} {V : Type*} [Fintype V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) (k : Fin r) :
    stateRootTuple hn s k = s.1 (rootPos hn s.2 k) := by
  by_cases hk : k.1 < r - 1
  · rw [stateRootTuple_def]
    dsimp only
    split_ifs
    rw [rootPos_lt hn s.2 hk]
  · have hk_eq : k = ⟨r - 1, by omega⟩ := Fin.ext (by have := k.2; dsimp; omega)
    rw [hk_eq, stateRootTuple_def]
    dsimp only
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · rw [rootPos_last hr hn]

private lemma stateRootTuple_mem_orderedEdges {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r} {hn : r ≤ Fintype.card V}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)}
    (hs : s ∈ markedStates H hr hn) :
    stateRootTuple hn s ∈ orderedEdges H := by
  rw [mem_markedStates_iff] at hs; rw [mem_orderedEdges_iff]
  have hfun : stateRootTuple hn s = fun k ↦ s.1 (rootPos hn s.2 k) :=
    funext (stateRootTuple_apply_rootPos hr hn s)
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact s.1.injective.comp (rootPos_injective hr hn hs.1)
  · rw [hfun, image_apply_rootPos hr hn s.1 s.2]; exact hs.2

private def insertSlotToFun {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1)) :
    Fin r ⊕ Fin (n - r) → Fin n
  | Sum.inl i => if i.1 < r - 1 then ⟨i.1, by omega⟩ else ⟨r - 1 + t.1, by omega⟩
  | Sum.inr l => if l.1 < t.1 then ⟨(r - 1) + l.1, by omega⟩ else ⟨r + l.1, by omega⟩

private def insertSlotInvFun {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    (k : Fin n) : Fin r ⊕ Fin (n - r) :=
  if hk₁ : k.1 < r - 1 then Sum.inl ⟨k.1, by omega⟩
  else if hk₂ : k.1 < r - 1 + t.1 then Sum.inr ⟨k.1 - (r - 1), by omega⟩
  else if hk₃ : k.1 = r - 1 + t.1 then Sum.inl ⟨r - 1, by omega⟩
  else Sum.inr ⟨k.1 - r, by omega⟩

private lemma insertSlotToFun_inl_lt {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {i : Fin r} (hi : i.1 < r - 1) :
    insertSlotToFun hr hn t (Sum.inl i) = ⟨i.1, by omega⟩ := by
  simp [insertSlotToFun, hi]

private lemma insertSlotToFun_inl_last {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1)) :
    insertSlotToFun hr hn t (Sum.inl ⟨r - 1, by omega⟩) = ⟨r - 1 + t.1, by omega⟩ := by
  simp [insertSlotToFun]

private lemma insertSlotToFun_inr_lt {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {l : Fin (n - r)} (hl : l.1 < t.1) :
    insertSlotToFun hr hn t (Sum.inr l) = ⟨(r - 1) + l.1, by omega⟩ := by
  simp [insertSlotToFun, hl]

private lemma insertSlotToFun_inr_ge {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {l : Fin (n - r)} (hl : ¬ l.1 < t.1) :
    insertSlotToFun hr hn t (Sum.inr l) = ⟨r + l.1, by omega⟩ := by
  simp [insertSlotToFun, hl]

private lemma insertSlotInvFun_lt {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {k : Fin n} (hk : k.1 < r - 1) :
    insertSlotInvFun hr hn t k = Sum.inl ⟨k.1, by omega⟩ := by
  dsimp only [insertSlotInvFun]; split_ifs; rfl

private lemma insertSlotInvFun_mid {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {k : Fin n} (hk₁ : ¬ k.1 < r - 1) (hk₂ : k.1 < r - 1 + t.1) :
    insertSlotInvFun hr hn t k = Sum.inr ⟨k.1 - (r - 1), by omega⟩ := by
  dsimp only [insertSlotInvFun]; split_ifs; rfl

private lemma insertSlotInvFun_eq {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {k : Fin n} (hk₁ : ¬ k.1 < r - 1) (hk₂ : ¬ k.1 < r - 1 + t.1) (hk₃ : k.1 = r - 1 + t.1) :
    insertSlotInvFun hr hn t k = Sum.inl ⟨r - 1, by omega⟩ := by
  dsimp only [insertSlotInvFun]; split_ifs; rfl

private lemma insertSlotInvFun_gt {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    {k : Fin n} (hk₁ : ¬ k.1 < r - 1) (hk₂ : ¬ k.1 < r - 1 + t.1) (hk₃ : k.1 ≠ r - 1 + t.1) :
    insertSlotInvFun hr hn t k = Sum.inr ⟨k.1 - r, by omega⟩ := by
  dsimp only [insertSlotInvFun]; split_ifs; rfl

private def insertSlotEquiv {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1)) :
    Fin r ⊕ Fin (n - r) ≃ Fin n where
  toFun := insertSlotToFun hr hn t
  invFun := insertSlotInvFun hr hn t
  left_inv x := by
    cases x with
    | inl i =>
      by_cases hi : i.1 < r - 1
      · rw [insertSlotToFun_inl_lt hr hn t hi, insertSlotInvFun_lt hr hn t (by dsimp; omega)]
      · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
        rw [hi_eq, insertSlotToFun_inl_last hr hn t,
          insertSlotInvFun_eq hr hn t (by dsimp; omega) (by dsimp; omega) rfl]
    | inr l =>
      by_cases hl : l.1 < t.1
      · rw [insertSlotToFun_inr_lt hr hn t hl,
          insertSlotInvFun_mid hr hn t (by dsimp; omega) (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [insertSlotToFun_inr_ge hr hn t hl,
          insertSlotInvFun_gt hr hn t (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases hk₁ : k.1 < r - 1
    · rw [insertSlotInvFun_lt hr hn t hk₁, insertSlotToFun_inl_lt hr hn t (by dsimp; omega)]
    · by_cases hk₂ : k.1 < r - 1 + t.1
      · rw [insertSlotInvFun_mid hr hn t hk₁ hk₂,
          insertSlotToFun_inr_lt hr hn t (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · by_cases hk₃ : k.1 = r - 1 + t.1
        · rw [insertSlotInvFun_eq hr hn t hk₁ hk₂ hk₃, insertSlotToFun_inl_last hr hn t]
          exact Fin.ext hk₃.symm
        · rw [insertSlotInvFun_gt hr hn t hk₁ hk₂ hk₃,
            insertSlotToFun_inr_ge hr hn t (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega)

private lemma insertSlotEquiv_inl {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) (t : Fin (n - r + 1))
    (i : Fin r) :
    insertSlotEquiv hr hn t (Sum.inl i) = rootPos hn ⟨r - 1 + t.1, by omega⟩ i := by
  change insertSlotToFun hr hn t (Sum.inl i) = rootPos hn ⟨r - 1 + t.1, by omega⟩ i
  by_cases hi : i.1 < r - 1
  · rw [insertSlotToFun_inl_lt hr hn t hi, rootPos_lt hn _ hi]
  · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [hi_eq, insertSlotToFun_inl_last hr hn t, rootPos_last hr hn]

private lemma insertSlotEquiv_inr_le_iff {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (t : Fin (n - r + 1)) (l : Fin (n - r)) :
    insertSlotEquiv hr hn t (Sum.inr l) ≤ ⟨r - 1 + t.1, by omega⟩ ↔ l.1 < t.1 := by
  change insertSlotToFun hr hn t (Sum.inr l) ≤ ⟨r - 1 + t.1, by omega⟩ ↔ l.1 < t.1
  by_cases hl : l.1 < t.1
  · rw [insertSlotToFun_inr_lt hr hn t hl, Fin.le_def]
    exact ⟨fun _ ↦ hl, fun _ ↦ by dsimp; omega⟩
  · rw [insertSlotToFun_inr_ge hr hn t hl, Fin.le_def]
    exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ absurd h hl⟩

private def sumComplEquiv {V : Type*} [Fintype V] [DecidableEq V] (A₀ : Finset V) :
    ↥A₀ ⊕ ↥(A₀ᶜ) ≃ V where
  toFun
    | Sum.inl x => x.1
    | Sum.inr y => y.1
  invFun v := if hv : v ∈ A₀ then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩
  left_inv
    | Sum.inl x => by simp [x.2]
    | Sum.inr y => by simp [Finset.mem_compl.mp y.2]
  right_inv v := by by_cases hv : v ∈ A₀ <;> simp [hv]

private lemma card_compl_image_inj {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {a : Fin r → V} (ha : Function.Injective a) :
    Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) = Fintype.card V - r := by
  rw [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injective _ ha,
    Finset.card_univ, Fintype.card_fin]

private noncomputable def fiberPerm {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {a : Fin r → V} (ha : Function.Injective a)
    (hW_card : Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) = Fintype.card V - r)
    {w : List ↥((Finset.univ.image a : Finset V)ᶜ)}
    (hw : w ∈ permLists ↥((Finset.univ.image a : Finset V)ᶜ))
    (t : Fin (Fintype.card V - r + 1)) : Fin (Fintype.card V) ≃ V :=
  let A₀ : Finset V := Finset.univ.image a
  let eA₀ : Fin r ≃ ↥A₀ :=
    Equiv.ofBijective (fun i ↦ ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ ha (congrArg Subtype.val h),
        fun ⟨_, hv⟩ ↦ by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eCast : Fin (Fintype.card V - r) ≃ Fin (Fintype.card ↥(A₀ᶜ)) :=
    (Fin.castOrderIso hW_card.symm).toEquiv
  let σ : Fin (Fintype.card ↥(A₀ᶜ)) ≃ ↥(A₀ᶜ) := (permListEquiv ↥(A₀ᶜ)).symm ⟨w, hw⟩
  (insertSlotEquiv hr hn t).symm.trans ((Equiv.sumCongr eA₀ (eCast.trans σ)).trans
    (sumComplEquiv A₀))

private lemma fiberPerm_insertSlot_inl {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {a : Fin r → V} (ha : Function.Injective a)
    (hW_card : Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) = Fintype.card V - r)
    {w : List ↥((Finset.univ.image a : Finset V)ᶜ)}
    (hw : w ∈ permLists ↥((Finset.univ.image a : Finset V)ᶜ))
    (t : Fin (Fintype.card V - r + 1)) (i : Fin r) :
    fiberPerm hr hn ha hW_card hw t (insertSlotEquiv hr hn t (Sum.inl i)) = a i := by
  simp only [fiberPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, sumComplEquiv, Equiv.coe_fn_mk]
  rfl

private lemma fiberPerm_insertSlot_inr {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {a : Fin r → V} (ha : Function.Injective a)
    (hW_card : Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) = Fintype.card V - r)
    {w : List ↥((Finset.univ.image a : Finset V)ᶜ)}
    (hw : w ∈ permLists ↥((Finset.univ.image a : Finset V)ᶜ))
    (t : Fin (Fintype.card V - r + 1)) (l : Fin (Fintype.card V - r)) :
    fiberPerm hr hn ha hW_card hw t (insertSlotEquiv hr hn t (Sum.inr l)) =
      ((permListEquiv _).symm ⟨w, hw⟩ ⟨l.1, hW_card.symm ▸ l.2⟩).1 := by
  simp [fiberPerm, sumComplEquiv]

private lemma fiberPerm_stateRoot {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {a : Fin r → V} (ha : Function.Injective a)
    (hW_card : Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) = Fintype.card V - r)
    {w : List ↥((Finset.univ.image a : Finset V)ᶜ)}
    (hw : w ∈ permLists ↥((Finset.univ.image a : Finset V)ᶜ))
    (t : Fin (Fintype.card V - r + 1)) :
    stateRootTuple hn (fiberPerm hr hn ha hW_card hw t, ⟨r - 1 + t.1, by omega⟩) = a := by
  ext k
  rw [stateRootTuple_apply_rootPos hr hn, ← insertSlotEquiv_inl hr hn t k]
  exact fiberPerm_insertSlot_inl hr hn ha hW_card hw t k

private noncomputable def fiberToFun {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H)
    (p : ↥(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
      Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1))) :
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) //
      s ∈ markedStates H hr hn ∧ stateRootTuple hn s = a} := by
  have ha_inj : Function.Injective a := (mem_orderedEdges_iff.mp ha).1
  have ha_ed : Finset.univ.image a ∈ H.edges := (mem_orderedEdges_iff.mp ha).2
  have hW_card := card_compl_image_inj ha_inj
  have hp' := Finset.mem_product.mp p.2
  have ht : p.1.2 < Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1 :=
    Finset.mem_range.mp hp'.2
  let t' : Fin (Fintype.card V - r + 1) := ⟨p.1.2, by omega⟩
  let π := fiberPerm hr hn ha_inj hW_card hp'.1 t'
  let j : Fin (Fintype.card V) := ⟨r - 1 + p.1.2, by omega⟩
  have hroot := fiberPerm_stateRoot hr hn ha_inj hW_card hp'.1 t'
  have hmk : (π, j) ∈ markedStates H hr hn := by
    rw [mem_markedStates_iff]
    refine ⟨by dsimp [j]; omega, ?_⟩
    rw [← image_apply_rootPos hr hn π j]
    have hfn : (fun k ↦ π (rootPos hn j k)) = a := by
      ext k; rw [← stateRootTuple_apply_rootPos hr hn (π, j) k, hroot]
    rwa [hfn]
  exact ⟨(π, j), hmk, hroot⟩

private noncomputable def fiberInvEquiv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {a : Fin r → V}
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1)
    (hs_root : stateRootTuple hn (π, j) = a) :
    Fin (Fintype.card V - r) ≃ ↥((Finset.univ.image a : Finset V)ᶜ) := by
  classical
  let t' : Fin (Fintype.card V - r + 1) := ⟨j.1 - (r - 1), by omega⟩
  have hj_eq : (⟨r - 1 + t'.1, by omega⟩ : Fin (Fintype.card V)) = j :=
    Fin.ext (by dsimp [t']; omega)
  have hto_inr : ∀ l : Fin (Fintype.card V - r),
      π (insertSlotEquiv hr hn t' (Sum.inr l)) ∈ (Finset.univ.image a : Finset V)ᶜ := fun l ↦ by
    rw [Finset.mem_compl]; intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hroot_i : π (insertSlotEquiv hr hn t' (Sum.inl i)) = a i := by
      rw [insertSlotEquiv_inl, hj_eq, ← stateRootTuple_apply_rootPos hr hn (π, j) i, hs_root]
    exact Sum.inr_ne_inl ((insertSlotEquiv hr hn t').injective
      (π.injective (hi.symm.trans hroot_i.symm)))
  have hinv_inr : ∀ y : ↥((Finset.univ.image a : Finset V)ᶜ),
      ∃ l : Fin (Fintype.card V - r),
        (insertSlotEquiv hr hn t').symm (π.symm y.1) = Sum.inr l := fun y ↦ by
    cases hz : (insertSlotEquiv hr hn t').symm (π.symm y.1) with
    | inl i =>
      exfalso
      have h2 := π.symm_apply_eq.mp ((insertSlotEquiv hr hn t').symm_apply_eq.mp hz)
      rw [insertSlotEquiv_inl, hj_eq, ← stateRootTuple_apply_rootPos hr hn (π, j) i, hs_root] at h2
      exact Finset.mem_compl.mp y.2 (h2 ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
    | inr l => exact ⟨l, rfl⟩
  exact
    { toFun := fun l ↦ ⟨π (insertSlotEquiv hr hn t' (Sum.inr l)), hto_inr l⟩
      invFun := fun y ↦ (hinv_inr y).choose
      left_inv := fun l ↦ by
        have h1 : (insertSlotEquiv hr hn t').symm (π.symm
            (π (insertSlotEquiv hr hn t' (Sum.inr l)))) = Sum.inr l := by simp
        exact Sum.inr.inj ((hinv_inr ⟨_, hto_inr l⟩).choose_spec.symm.trans h1)
      right_inv := fun y ↦ Subtype.ext (by
        have h1 := (insertSlotEquiv hr hn t').symm_apply_eq.mp (hinv_inr y).choose_spec
        exact (π.symm_apply_eq.mp h1).symm) }

private noncomputable def fiberInvFun {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H)
    (s : {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) //
      s ∈ markedStates H hr hn ∧ stateRootTuple hn s = a}) :
    ↥(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
      Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1)) :=
  let ha_inj : Function.Injective a := (mem_orderedEdges_iff.mp ha).1
  let hW_card := card_compl_image_inj ha_inj
  let hj : r - 1 ≤ s.1.2.1 := (mem_markedStates_iff.mp s.2.1).1
  let eCast : Fin (Fintype.card V - r) ≃ Fin (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ)) :=
    (Fin.castOrderIso hW_card.symm).toEquiv
  let σ' := fiberInvEquiv hr hn s.1.1 hj s.2.2
  let w := permListEquiv ↥((Finset.univ.image a : Finset V)ᶜ) (eCast.symm.trans σ')
  ⟨(w.1, s.1.2.1 - (r - 1)), Finset.mem_product.mpr ⟨w.2, Finset.mem_range.mpr (by omega)⟩⟩

private lemma fiber_left_inv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H) :
    Function.LeftInverse (fiberInvFun H hr hn ha) (fiberToFun H hr hn ha) := by
  rintro ⟨⟨w, t⟩, hwt⟩
  have ha_inj : Function.Injective a := (mem_orderedEdges_iff.mp ha).1
  have hW_card := card_compl_image_inj ha_inj
  have hwt' := Finset.mem_product.mp hwt
  have ht : t < Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1 :=
    Finset.mem_range.mp hwt'.2
  let W_a := ↥((Finset.univ.image a : Finset V)ᶜ)
  let t' : Fin (Fintype.card V - r + 1) := ⟨t, by omega⟩
  apply Subtype.ext; apply Prod.ext
  · dsimp only [fiberInvFun, fiberToFun]
    rw [permListEquiv_apply]
    have hfun :
        ((Fin.castOrderIso hW_card.symm).toEquiv.symm.trans
          (fiberInvEquiv hr hn (fiberPerm hr hn ha_inj hW_card hwt'.1 t')
            (j := ⟨r - 1 + t'.1, by omega⟩) (by dsimp [t']; omega)
            (fiberPerm_stateRoot hr hn ha_inj hW_card hwt'.1 t'))) =
          (permListEquiv W_a).symm ⟨w, hwt'.1⟩ := by
      ext k
      have hfin : (⟨r - 1 + t - (r - 1), by omega⟩ : Fin (Fintype.card V - r + 1)) = t' :=
        Fin.ext (by dsimp [t']; omega)
      change (fiberPerm hr hn ha_inj hW_card hwt'.1 t'
        (insertSlotEquiv hr hn ⟨r - 1 + t - (r - 1), by omega⟩ (Sum.inr ⟨k.1, _⟩))) = _
      rw [hfin, fiberPerm_insertSlot_inr hr hn ha_inj hW_card hwt'.1 t']
    rw [hfun, ofFn_permListEquiv_symm]
  · dsimp [fiberInvFun, fiberToFun]; omega

private lemma fiber_right_inv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H) :
    Function.RightInverse (fiberInvFun H hr hn ha) (fiberToFun H hr hn ha) := by
  rintro ⟨⟨π, j⟩, hs_mk, hs_root⟩
  have ha_inj : Function.Injective a := (mem_orderedEdges_iff.mp ha).1
  have hW_card := card_compl_image_inj ha_inj
  have hj : r - 1 ≤ j.1 := (mem_markedStates_iff.mp hs_mk).1
  let t' : Fin (Fintype.card V - r + 1) := ⟨j.1 - (r - 1), by omega⟩
  have hj_eq : (⟨r - 1 + t'.1, by omega⟩ : Fin (Fintype.card V)) = j :=
    Fin.ext (by dsimp [t']; omega)
  apply Subtype.ext; ext1
  · ext k
    dsimp only [fiberToFun, fiberInvFun]
    have hk_eq : k = insertSlotEquiv hr hn t' ((insertSlotEquiv hr hn t').symm k) :=
      ((insertSlotEquiv hr hn t').apply_symm_apply k).symm
    conv_lhs => rw [hk_eq]
    cases hz : (insertSlotEquiv hr hn t').symm k with
    | inl i =>
      rw [fiberPerm_insertSlot_inl hr hn ha_inj hW_card _ t' i]
      rw [hk_eq, hz, insertSlotEquiv_inl, hj_eq, ← stateRootTuple_apply_rootPos hr hn (π, j) i,
        hs_root]
    | inr l =>
      rw [fiberPerm_insertSlot_inr hr hn ha_inj hW_card _ t' l, (permListEquiv _).symm_apply_apply]
      have hcast :
          ((Fin.castOrderIso hW_card.symm).toEquiv.symm ⟨l.1, hW_card.symm ▸ l.2⟩ :
            Fin (Fintype.card V - r)) = l := Fin.ext rfl
      change (fiberInvEquiv hr hn π hj hs_root _).1 = π k
      rw [hcast]
      change π (insertSlotEquiv hr hn t' (Sum.inr l)) = π k
      rw [← hz, ← hk_eq]
  · dsimp only [fiberToFun, fiberInvFun]; exact Fin.ext (by dsimp; omega)

private noncomputable def fiberEquiv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H) :
    ↥(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
        Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1)) ≃
      {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) //
        s ∈ markedStates H hr hn ∧ stateRootTuple hn s = a} where
  toFun := fiberToFun H hr hn ha
  invFun := fiberInvFun H hr hn ha
  left_inv := fiber_left_inv H hr hn ha
  right_inv := fiber_right_inv H hr hn ha

private lemma mem_prefixSupport_ofFn_iff {W : Type*} [Fintype W] [DecidableEq W]
    {w : List W} (hw : w ∈ permLists W) (t : ℕ) (y : W) :
    let σ := (permListEquiv W).symm ⟨w, hw⟩
    y ∈ prefixSupport w t ↔ (σ.symm y).1 < t := by
  intro σ
  have hw_ofFn : List.ofFn σ = w := ofFn_permListEquiv_symm ⟨w, hw⟩
  rw [← hw_ofFn, mem_prefixSupport_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm_len, hm_eq⟩
    have hm_min : m < min t (List.ofFn σ).length := by simpa [List.length_take] using hm_len
    have hm_lt : m < Fintype.card W := by
      have : m < (List.ofFn σ).length := lt_of_lt_of_le hm_min (Nat.min_le_right _ _); simpa
    have hσm : σ ⟨m, hm_lt⟩ = y := by simpa [List.getElem_take, List.getElem_ofFn] using hm_eq
    have hmk : (⟨m, hm_lt⟩ : Fin (Fintype.card W)) = σ.symm y :=
      σ.injective (hσm.trans (σ.apply_symm_apply y).symm)
    have hm_t : m < t := lt_of_lt_of_le hm_min (Nat.min_le_left _ _)
    rwa [← hmk]
  · intro hkt; refine ⟨(σ.symm y).1, ?_, ?_⟩
    · rw [List.length_take, List.length_ofFn]; exact lt_min hkt (σ.symm y).2
    · rw [List.getElem_take, List.getElem_ofFn]; exact σ.apply_symm_apply y

private lemma permPrefixVerts_fiberEquiv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H)
    (p : ↥(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
      Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1))) :
    permPrefixVerts (fiberEquiv H hr hn ha p).1.1 (fiberEquiv H hr hn ha p).1.2 =
      Finset.univ.image a ∪ (prefixSupport p.1.1 p.1.2).map (Function.Embedding.subtype _) := by
  rcases p with ⟨⟨w, t⟩, hwt⟩
  have hwt' := Finset.mem_product.mp hwt
  have ht : t < Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1 :=
    Finset.mem_range.mp hwt'.2
  have ha_inj : Function.Injective a := (mem_orderedEdges_iff.mp ha).1
  have hW_card := card_compl_image_inj ha_inj
  let W_a := ↥((Finset.univ.image a : Finset V)ᶜ)
  let σ : Fin (Fintype.card W_a) ≃ W_a := (permListEquiv W_a).symm ⟨w, hwt'.1⟩
  let t' : Fin (Fintype.card V - r + 1) := ⟨t, by omega⟩
  have hs_root := (fiberEquiv H hr hn ha ⟨(w, t), hwt⟩).2.2
  have hj : r - 1 ≤ (fiberEquiv H hr hn ha ⟨(w, t), hwt⟩).1.2.1 :=
    (mem_markedStates_iff.mp (fiberEquiv H hr hn ha ⟨(w, t), hwt⟩).2.1).1
  ext v
  simp only [mem_permPrefixVerts_iff, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coe_subtype, Subtype.exists]
  by_cases hv : v ∈ Finset.univ.image a
  · refine iff_of_true ?_ (Or.inl hv)
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    have hroot_i := congrFun hs_root i
    rw [stateRootTuple_apply_rootPos hr hn] at hroot_i
    rw [← hroot_i, Equiv.symm_apply_apply]; exact rootPos_le hr hn hj i
  · let y : W_a := ⟨v, Finset.mem_compl.mpr hv⟩
    have hky : (σ.symm y).1 < Fintype.card V - r := hW_card ▸ (σ.symm y).2
    let l : Fin (Fintype.card V - r) := ⟨(σ.symm y).1, hky⟩
    have hsymm_eq :
        (fiberEquiv H hr hn ha ⟨(w, t), hwt⟩).1.1.symm v =
          insertSlotEquiv hr hn t' (Sum.inr l) := by
      change (fiberPerm hr hn ha_inj hW_card hwt'.1 t').symm v = _
      simp only [fiberPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm]
      have hsum : (sumComplEquiv (Finset.univ.image a)).symm v = Sum.inr y := by
        dsimp only [sumComplEquiv]; exact dite_eq_right_of_eq_false (eq_false hv)
      rw [hsum]; congr 1
    have hj_eq :
        (fiberEquiv H hr hn ha ⟨(w, t), hwt⟩).1.2 = ⟨r - 1 + t'.1, by omega⟩ := rfl
    rw [hsymm_eq, hj_eq, insertSlotEquiv_inr_le_iff hr hn t' l]
    have hsupp := mem_prefixSupport_ofFn_iff hwt'.1 t y
    exact ⟨fun hlt ↦ Or.inr ⟨v, Finset.mem_compl.mpr hv, hsupp.mpr (by simpa [l] using hlt), rfl⟩,
      fun h ↦ h.elim (fun hvA ↦ absurd hvA hv) fun ⟨_, _, hsupp_v, heqv⟩ ↦
        hsupp.mp (by subst heqv; exact hsupp_v)⟩

/-- The family of subsets `X ⊆ V \ im(a)` for which `S` embeds into `im(a) ∪ X` with root `u`
sent to `a`. -/
noncomputable def rootedExtFamily {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (S : TauCeti.UniformHypergraph r U)
    (u : Fin r → U) (a : Fin r → V) :
    Finset (Finset ↥((Finset.univ.image a : Finset V)ᶜ)) := by
  classical
  exact Finset.univ.filter fun X ↦
    ∃ φ : U → V,
      Set.InjOn φ (S.edges.biUnion id) ∧
      (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
      (∀ x ∈ S.edges.biUnion id,
        φ x ∈ Finset.univ.image a ∪ X.map (Function.Embedding.subtype _)) ∧
      (∀ k : Fin r, φ (u k) = a k)

/-- Definitional unfolding of `rootedExtFamily H S u a`. -/
lemma rootedExtFamily_def {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]
    (H : TauCeti.UniformHypergraph r V) (S : TauCeti.UniformHypergraph r U)
    (u : Fin r → U) (a : Fin r → V) :
    rootedExtFamily H S u a =
      by classical exact Finset.univ.filter fun X ↦
        ∃ φ : U → V,
          Set.InjOn φ (S.edges.biUnion id) ∧
          (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
          (∀ x ∈ S.edges.biUnion id,
            φ x ∈ Finset.univ.image a ∪ X.map (Function.Embedding.subtype _)) ∧
          (∀ k : Fin r, φ (u k) = a k) :=
  rfl

/-- Membership characterization of `rootedExtFamily H S u a`. -/
@[simp, grind =]
lemma mem_rootedExtFamily_iff {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]
    {H : TauCeti.UniformHypergraph r V} {S : TauCeti.UniformHypergraph r U}
    {u : Fin r → U} {a : Fin r → V}
    {X : Finset ↥((Finset.univ.image a : Finset V)ᶜ)} :
    X ∈ rootedExtFamily H S u a ↔
      ∃ φ : U → V,
        Set.InjOn φ (S.edges.biUnion id) ∧
        (∀ f ∈ S.edges, f.image φ ∈ H.edges) ∧
        (∀ x ∈ S.edges.biUnion id,
          φ x ∈ Finset.univ.image a ∪ X.map (Function.Embedding.subtype _)) ∧
        (∀ k : Fin r, φ (u k) = a k) := by
  classical rw [rootedExtFamily_def]; simp

private lemma card_fiber_goodOrderedStates_eq_prefixCount {r : ℕ} {V U : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (S : TauCeti.UniformHypergraph r U) (u : Fin r → U)
    {a : Fin r → V} (ha : a ∈ orderedEdges H) :
    #((goodOrderedStates H hr hn S u).filter fun s ↦ stateRootTuple hn s = a) =
      prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H S u a) := by
  classical
  rw [prefixCount_def]; symm
  refine Finset.card_bij
    (fun p hp ↦ (fiberEquiv H hr hn ha ⟨p, by
      rw [mem_prefixPairs_iff] at hp
      exact Finset.mem_product.mpr ⟨hp.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2.1)⟩⟩).1)
    ?_ ?_ ?_
  · intro p hp; have hp' := mem_prefixPairs_iff.mp hp
    let q : ↥(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
        Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1)) :=
      ⟨p, Finset.mem_product.mpr ⟨hp'.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hp'.2.1)⟩⟩
    have hq_root := (fiberEquiv H hr hn ha q).2.2
    have hpref_eq := permPrefixVerts_fiberEquiv H hr hn ha q
    rcases mem_rootedExtFamily_iff.mp hp'.2.2 with ⟨φ, hφ_inj, hφ_hom, hφ_pref, hφ_root⟩
    refine Finset.mem_filter.mpr ⟨mem_goodOrderedStates_iff.mpr ?_, hq_root⟩
    rw [isGoodOrderedState_iff]
    refine ⟨(fiberEquiv H hr hn ha q).2.1, φ, hφ_inj, hφ_hom,
      fun x hx ↦ hpref_eq ▸ hφ_pref x hx, ?_⟩
    rw [root_align_iff_rootPos hr hn]; intro k
    have hk := congrFun hq_root k; rw [stateRootTuple_apply_rootPos hr hn] at hk
    exact (hφ_root k).trans hk.symm
  · intro _ _ _ _ hEq
    exact congrArg Subtype.val ((fiberEquiv H hr hn ha).injective (Subtype.ext hEq))
  · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hs_good, hs_root⟩
    let ssub : {s // s ∈ markedStates H hr hn ∧ stateRootTuple hn s = a} :=
      ⟨s, goodOrderedStates_subset_markedStates H hr hn S u hs_good, hs_root⟩
    let q := (fiberEquiv H hr hn ha).symm ssub
    have hq_pair := Finset.mem_product.mp q.2
    have hpref_eq := permPrefixVerts_fiberEquiv H hr hn ha q
    have hs_s : (fiberEquiv H hr hn ha q).1 = s :=
      congrArg Subtype.val ((fiberEquiv H hr hn ha).apply_symm_apply ssub)
    rw [hs_s] at hpref_eq
    rcases isGoodOrderedState_iff.mp (mem_goodOrderedStates_iff.mp hs_good) with
      ⟨-, φ, hφ_inj, hφ_hom, hφ_pref, hφ_head, hφ_last⟩
    refine ⟨q.1, mem_prefixPairs_iff.mpr ⟨hq_pair.1,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_pair.2), mem_rootedExtFamily_iff.mpr ?_⟩, hs_s⟩
    refine ⟨φ, hφ_inj, hφ_hom, fun x hx ↦ hpref_eq ▸ hφ_pref x hx, fun k ↦ ?_⟩
    have hroot_k := congrFun hs_root k; rw [stateRootTuple_apply_rootPos hr hn] at hroot_k
    exact ((root_align_iff_rootPos hr hn).mp ⟨hφ_head, hφ_last⟩ k).trans hroot_k

private lemma card_fiber_markedStates_eq_factorial {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {a : Fin r → V} (ha : a ∈ orderedEdges H) :
    #((markedStates H hr hn).filter fun s ↦ stateRootTuple hn s = a) =
      (Fintype.card V - r + 1)! := by
  classical
  have hW_card := card_compl_image_inj (mem_orderedEdges_iff.mp ha).1
  have hbij :
      #((markedStates H hr hn).filter fun s ↦ stateRootTuple hn s = a) =
        #(permLists ↥((Finset.univ.image a : Finset V)ᶜ) ×ˢ
          Finset.range (Fintype.card ↥((Finset.univ.image a : Finset V)ᶜ) + 1)) := by
    symm
    refine Finset.card_bij (fun p hp ↦ (fiberEquiv H hr hn ha ⟨p, hp⟩).1) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr
        ⟨(fiberEquiv H hr hn ha ⟨p, hp⟩).2.1, (fiberEquiv H hr hn ha ⟨p, hp⟩).2.2⟩
    · intro _ _ _ _ hEq
      exact congrArg Subtype.val ((fiberEquiv H hr hn ha).injective (Subtype.ext hEq))
    · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hs_mk, hs_root⟩
      let ssub : {s // s ∈ markedStates H hr hn ∧ stateRootTuple hn s = a} :=
        ⟨s, hs_mk, hs_root⟩
      exact ⟨((fiberEquiv H hr hn ha).symm ssub).1, ((fiberEquiv H hr hn ha).symm ssub).2,
        congrArg Subtype.val ((fiberEquiv H hr hn ha).apply_symm_apply ssub)⟩
  rw [hbij, card_permLists_product_range, hW_card]

/-- Counting identity relating `orderedEdges H` to `markedStates H hr hn`:
`#(orderedEdges H) * (Fintype.card V - r + 1)! = #(markedStates H hr hn)`. -/
theorem card_orderedEdges_mul_factorial_eq_card_markedStates {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    #(orderedEdges H) * (Fintype.card V - r + 1)! = #(markedStates H hr hn) := by
  have hmaps : ((markedStates H hr hn : Set _)).MapsTo (stateRootTuple hn) (orderedEdges H) :=
    fun _ hs ↦ stateRootTuple_mem_orderedEdges hs
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ a ∈ orderedEdges H,
      #((markedStates H hr hn).filter fun s ↦ stateRootTuple hn s = a) =
        (Fintype.card V - r + 1)! := fun a ha ↦
    card_fiber_markedStates_eq_factorial H hr hn ha
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma gluing_cross_disjoint_absurd {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] {S₁ S₂ : TauCeti.UniformHypergraph r U} {e : Finset U} {u : Fin r → U}
    {a : Fin r → V} (he₁ : e ∈ S₁.edges) (he₂ : e ∈ S₂.edges) (hu_im : Finset.univ.image u = e)
    {R X : Finset ↥((Finset.univ.image a : Finset V)ᶜ)} (hdisj : Disjoint R X)
    {φ₁ φ₂ : U → V} (hφ₁_inj : Set.InjOn φ₁ (S₁.edges.biUnion id))
    (hφ₂_inj : Set.InjOn φ₂ (S₂.edges.biUnion id))
    (hφ₁_pref : ∀ x ∈ S₁.edges.biUnion id,
      φ₁ x ∈ Finset.univ.image a ∪ R.map (Function.Embedding.subtype _))
    (hφ₂_pref : ∀ x ∈ S₂.edges.biUnion id,
      φ₂ x ∈ Finset.univ.image a ∪ X.map (Function.Embedding.subtype _))
    (hφ₁_root : ∀ k : Fin r, φ₁ (u k) = a k) (hφ₂_root : ∀ k : Fin r, φ₂ (u k) = a k)
    {x₁ x₂ : U} (hx₁ : x₁ ∈ S₁.edges.biUnion id) (hx₁e : x₁ ∉ e)
    (hx₂ : x₂ ∈ S₂.edges.biUnion id) (hx₂e : x₂ ∉ e) (hEq : φ₁ x₁ = φ₂ x₂) : False := by
  have hnot_A₀ : ∀ {S : TauCeti.UniformHypergraph r U} (he : e ∈ S.edges) {φ : U → V},
      Set.InjOn φ (S.edges.biUnion id) → (∀ k : Fin r, φ (u k) = a k) →
      ∀ x ∈ S.edges.biUnion id, x ∉ e → φ x ∉ Finset.univ.image a :=
    fun {S} he {φ} hφ_inj hφ_root x hx hxe hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      have huk_e : u k ∈ e := hu_im ▸ Finset.mem_image_of_mem u (Finset.mem_univ k)
      exact hxe ((hφ_inj hx (Finset.mem_biUnion.mpr ⟨e, he, huk_e⟩)
        (hk.symm.trans (hφ_root k).symm)) ▸ huk_e)
  have h₁A := hnot_A₀ he₁ hφ₁_inj hφ₁_root x₁ hx₁ hx₁e
  have h₂A := hnot_A₀ he₂ hφ₂_inj hφ₂_root x₂ hx₂ hx₂e
  have h₁R : ⟨φ₁ x₁, Finset.mem_compl.mpr h₁A⟩ ∈ R := by
    rcases Finset.mem_union.mp (hφ₁_pref x₁ hx₁) with hA | hRmap
    · exact absurd hA h₁A
    · rcases Finset.mem_map.mp hRmap with ⟨y, hyR, hy_eq⟩
      have hsub : y = ⟨φ₁ x₁, Finset.mem_compl.mpr h₁A⟩ := Subtype.ext hy_eq
      exact hsub ▸ hyR
  have h₂X : ⟨φ₂ x₂, Finset.mem_compl.mpr h₂A⟩ ∈ X := by
    rcases Finset.mem_union.mp (hφ₂_pref x₂ hx₂) with hA | hXmap
    · exact absurd hA h₂A
    · rcases Finset.mem_map.mp hXmap with ⟨y, hyX, hy_eq⟩
      have hsub : y = ⟨φ₂ x₂, Finset.mem_compl.mpr h₂A⟩ := Subtype.ext hy_eq
      exact hsub ▸ hyX
  have hsub : (⟨φ₁ x₁, Finset.mem_compl.mpr h₁A⟩ :
      ↥((Finset.univ.image a : Finset V)ᶜ)) = ⟨φ₂ x₂, Finset.mem_compl.mpr h₂A⟩ :=
    Subtype.ext hEq
  exact Finset.disjoint_left.mp hdisj h₁R (hsub ▸ h₂X)

private lemma rootedExtFamily_gluing {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V)
    {T T₁ T₂ : TauCeti.UniformHypergraph r U} {e : Finset U} {u : Fin r → U}
    (hT_edges : T.edges = T₁.edges ∪ T₂.edges) (he₁ : e ∈ T₁.edges) (he₂ : e ∈ T₂.edges)
    (hV_inter : T₁.edges.biUnion id ∩ T₂.edges.biUnion id = e) (hu_im : Finset.univ.image u = e)
    (a : Fin r → V) :
    ∀ R ∈ rootedExtFamily H T₁ u a, ∀ X ∈ rootedExtFamily H T₂ u a,
      Disjoint R X → R ∪ X ∈ rootedExtFamily H T u a := by
  classical
  intro R hR X hX hdisj
  rcases mem_rootedExtFamily_iff.mp hR with ⟨φ₁, hφ₁_inj, hφ₁_hom, hφ₁_pref, hφ₁_root⟩
  rcases mem_rootedExtFamily_iff.mp hX with ⟨φ₂, hφ₂_inj, hφ₂_hom, hφ₂_pref, hφ₂_root⟩
  let φ : U → V := fun x ↦ if x ∈ T₁.edges.biUnion id then φ₁ x else φ₂ x
  have hφ_on_one : ∀ x ∈ T₁.edges.biUnion id, φ x = φ₁ x := fun x hx ↦ by
    dsimp only [φ]; split_ifs; rfl
  have hφ_on_two : ∀ x ∈ T₂.edges.biUnion id, φ x = φ₂ x := fun x hx ↦ by
    by_cases hx₁ : x ∈ T₁.edges.biUnion id
    · have hxe : x ∈ e := hV_inter ▸ Finset.mem_inter.mpr ⟨hx₁, hx⟩
      rw [← hu_im] at hxe; rcases Finset.mem_image.mp hxe with ⟨k, _, rfl⟩
      rw [hφ_on_one (u k) hx₁, hφ₁_root k, hφ₂_root k]
    · dsimp only [φ]; split_ifs; rfl
  have he_sub_one : e ⊆ T₁.edges.biUnion id := fun x hx ↦ Finset.mem_biUnion.mpr ⟨e, he₁, hx⟩
  have he_sub_two : e ⊆ T₂.edges.biUnion id := fun x hx ↦ Finset.mem_biUnion.mpr ⟨e, he₂, hx⟩
  have hT_bi : T.edges.biUnion id = T₁.edges.biUnion id ∪ T₂.edges.biUnion id := by
    ext x; simp only [Finset.mem_biUnion, id_eq, hT_edges, Finset.mem_union]
    exact ⟨fun ⟨f, hf, hxf⟩ ↦ hf.elim (fun h ↦ Or.inl ⟨f, h, hxf⟩) (fun h ↦ Or.inr ⟨f, h, hxf⟩),
      fun h ↦ h.elim (fun ⟨f, hf, hxf⟩ ↦ ⟨f, Or.inl hf, hxf⟩)
        (fun ⟨f, hf, hxf⟩ ↦ ⟨f, Or.inr hf, hxf⟩)⟩
  refine mem_rootedExtFamily_iff.mpr ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [hT_bi]; intro x₁ hx₁ x₂ hx₂ hEq
    rcases Finset.mem_union.mp hx₁ with hx₁_1 | hx₁_2 <;>
      rcases Finset.mem_union.mp hx₂ with hx₂_1 | hx₂_2
    · rw [hφ_on_one x₁ hx₁_1, hφ_on_one x₂ hx₂_1] at hEq; exact hφ₁_inj hx₁_1 hx₂_1 hEq
    · by_cases hx₁e : x₁ ∈ e
      · rw [hφ_on_two x₁ (he_sub_two hx₁e), hφ_on_two x₂ hx₂_2] at hEq
        exact hφ₂_inj (he_sub_two hx₁e) hx₂_2 hEq
      · by_cases hx₂e : x₂ ∈ e
        · rw [hφ_on_one x₁ hx₁_1, hφ_on_one x₂ (he_sub_one hx₂e)] at hEq
          exact hφ₁_inj hx₁_1 (he_sub_one hx₂e) hEq
        · rw [hφ_on_one x₁ hx₁_1, hφ_on_two x₂ hx₂_2] at hEq
          exact absurd (gluing_cross_disjoint_absurd he₁ he₂ hu_im hdisj hφ₁_inj hφ₂_inj
            hφ₁_pref hφ₂_pref hφ₁_root hφ₂_root hx₁_1 hx₁e hx₂_2 hx₂e hEq) False.elim
    · by_cases hx₂e : x₂ ∈ e
      · rw [hφ_on_two x₁ hx₁_2, hφ_on_two x₂ (he_sub_two hx₂e)] at hEq
        exact hφ₂_inj hx₁_2 (he_sub_two hx₂e) hEq
      · by_cases hx₁e : x₁ ∈ e
        · rw [hφ_on_one x₁ (he_sub_one hx₁e), hφ_on_one x₂ hx₂_1] at hEq
          exact hφ₁_inj (he_sub_one hx₁e) hx₂_1 hEq
        · rw [hφ_on_two x₁ hx₁_2, hφ_on_one x₂ hx₂_1] at hEq
          exact absurd (gluing_cross_disjoint_absurd he₁ he₂ hu_im hdisj hφ₁_inj hφ₂_inj
            hφ₁_pref hφ₂_pref hφ₁_root hφ₂_root hx₂_1 hx₂e hx₁_2 hx₁e hEq.symm) False.elim
    · rw [hφ_on_two x₁ hx₁_2, hφ_on_two x₂ hx₂_2] at hEq; exact hφ₂_inj hx₁_2 hx₂_2 hEq
  · intro f hf; rw [hT_edges, Finset.mem_union] at hf
    rcases hf with hf₁ | hf₂
    · have him : f.image φ = f.image φ₁ :=
        Finset.image_congr fun x hx ↦ hφ_on_one x (Finset.mem_biUnion.mpr ⟨f, hf₁, hx⟩)
      rw [him]; exact hφ₁_hom f hf₁
    · have him : f.image φ = f.image φ₂ :=
        Finset.image_congr fun x hx ↦ hφ_on_two x (Finset.mem_biUnion.mpr ⟨f, hf₂, hx⟩)
      rw [him]; exact hφ₂_hom f hf₂
  · rw [hT_bi]; intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rw [hφ_on_one x hx₁]; exact Finset.union_subset_union_right
        (Finset.map_subset_map.mpr Finset.subset_union_left) (hφ₁_pref x hx₁)
    · rw [hφ_on_two x hx₂]; exact Finset.union_subset_union_right
        (Finset.map_subset_map.mpr Finset.subset_union_right) (hφ₂_pref x hx₂)
  · intro k
    have huk_one : u k ∈ T₁.edges.biUnion id :=
      he_sub_one (hu_im ▸ Finset.mem_image_of_mem u (Finset.mem_univ k))
    rw [hφ_on_one (u k) huk_one]; exact hφ₁_root k

/-- **Root-gluing inequality**: if `T` is the union of `T₁` and `T₂` sharing the root edge `e`
and meeting in vertex support exactly at `e`, then
`C(T₁, e) + C(T₂, e) ≤ M + C(T, e)`. -/
theorem goodStateCount_add_le_of_union {r : ℕ} {V U : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq U] (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {T T₁ T₂ : TauCeti.UniformHypergraph r U} {e : Finset U}
    (hT_edges : T.edges = T₁.edges ∪ T₂.edges)
    (he₁ : e ∈ T₁.edges) (he₂ : e ∈ T₂.edges)
    (hV_inter : T₁.edges.biUnion id ∩ T₂.edges.biUnion id = e) :
    goodStateCount H hr hn T₁ e + goodStateCount H hr hn T₂ e ≤
      #(markedStates H hr hn) + goodStateCount H hr hn T e := by
  classical
  let eF := e.equivFinOfCardEq (T₁.edge_card e he₁)
  let u : Fin r → U := fun i ↦ (eF.symm i).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp eF.symm.injective
  have hu_im : Finset.univ.image u = e := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eF.symm i).2, fun hx ↦ ⟨eF ⟨x, hx⟩, by simp⟩⟩
  have heT : e ∈ T.edges := by rw [hT_edges]; exact Finset.mem_union_left _ he₁
  rw [goodStateCount_eq_card_goodOrderedStates H hr hn he₁ hu_inj hu_im,
    goodStateCount_eq_card_goodOrderedStates H hr hn he₂ hu_inj hu_im,
    goodStateCount_eq_card_goodOrderedStates H hr hn heT hu_inj hu_im]
  have hmaps₁ : ((goodOrderedStates H hr hn T₁ u : Set _)).MapsTo
      (stateRootTuple hn) (orderedEdges H) := fun _ hs ↦
    stateRootTuple_mem_orderedEdges (goodOrderedStates_subset_markedStates H hr hn T₁ u hs)
  have hmaps₂ : ((goodOrderedStates H hr hn T₂ u : Set _)).MapsTo
      (stateRootTuple hn) (orderedEdges H) := fun _ hs ↦
    stateRootTuple_mem_orderedEdges (goodOrderedStates_subset_markedStates H hr hn T₂ u hs)
  have hmapsT : ((goodOrderedStates H hr hn T u : Set _)).MapsTo
      (stateRootTuple hn) (orderedEdges H) := fun _ hs ↦
    stateRootTuple_mem_orderedEdges (goodOrderedStates_subset_markedStates H hr hn T u hs)
  rw [Finset.card_eq_sum_card_fiberwise hmaps₁, Finset.card_eq_sum_card_fiberwise hmaps₂,
    Finset.card_eq_sum_card_fiberwise hmapsT]
  rw [Finset.sum_congr rfl fun a ha ↦ card_fiber_goodOrderedStates_eq_prefixCount H hr hn T₁ u ha,
    Finset.sum_congr rfl fun a ha ↦ card_fiber_goodOrderedStates_eq_prefixCount H hr hn T₂ u ha,
    Finset.sum_congr rfl fun a ha ↦ card_fiber_goodOrderedStates_eq_prefixCount H hr hn T u ha]
  have hT₁_sub : T₁.edges ⊆ T.edges := by rw [hT_edges]; exact Finset.subset_union_left
  have hV₁_sub : T₁.edges.biUnion id ⊆ T.edges.biUnion id :=
    Finset.biUnion_subset_biUnion_of_subset_left id hT₁_sub
  have hfiber_le : ∀ a ∈ orderedEdges H,
      prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T₁ u a) +
          prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T₂ u a) ≤
        (Fintype.card V - r + 1)! +
          prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T u a) := by
    intro a ha
    have hW_card := card_compl_image_inj (mem_orderedEdges_iff.mp ha).1
    have hCA : rootedExtFamily H T u a ⊆ rootedExtFamily H T₁ u a := fun X hX ↦ by
      rcases mem_rootedExtFamily_iff.mp hX with ⟨φ, hφ_inj, hφ_hom, hφ_pref, hφ_root⟩
      exact mem_rootedExtFamily_iff.mpr ⟨φ, hφ_inj.mono (Finset.coe_subset.mpr hV₁_sub),
        fun f hf ↦ hφ_hom f (hT₁_sub hf), fun x hx ↦ hφ_pref x (hV₁_sub hx), hφ_root⟩
    have hineq := prefixCount_add_le
      (U := ↥((Finset.univ.image a : Finset V)ᶜ)) hCA
      (rootedExtFamily_gluing H hT_edges he₁ he₂ hV_inter hu_im a)
    rwa [hW_card] at hineq
  calc
    ∑ a ∈ orderedEdges H, prefixCount ↥((Finset.univ.image a : Finset V)ᶜ)
        (rootedExtFamily H T₁ u a) +
      ∑ a ∈ orderedEdges H, prefixCount ↥((Finset.univ.image a : Finset V)ᶜ)
        (rootedExtFamily H T₂ u a)
      = ∑ a ∈ orderedEdges H,
          (prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T₁ u a) +
            prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T₂ u a)) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ∑ a ∈ orderedEdges H,
          ((Fintype.card V - r + 1)! +
            prefixCount ↥((Finset.univ.image a : Finset V)ᶜ) (rootedExtFamily H T u a)) :=
          Finset.sum_le_sum hfiber_le
    _ = #(orderedEdges H) * (Fintype.card V - r + 1)! +
          ∑ a ∈ orderedEdges H, prefixCount ↥((Finset.univ.image a : Finset V)ᶜ)
            (rootedExtFamily H T u a) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ = #(markedStates H hr hn) +
          ∑ a ∈ orderedEdges H, prefixCount ↥((Finset.univ.image a : Finset V)ᶜ)
            (rootedExtFamily H T u a) := by
          rw [card_orderedEdges_mul_factorial_eq_card_markedStates H hr hn]

end RootGluing

section Witnesses

private lemma goodOrderedStates_fin4_three_verts {S : TauCeti.UniformHypergraph 2 (Fin 4)}
    {v : Fin 4} (hv : v = 2 ∨ v = 3)
    (hS_bi : S.edges.biUnion id = ({0, 1, v} : Finset (Fin 4))) :
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 4)
    let u : Fin 2 → Fin 4 := fun i ↦ if i.1 = 0 then 0 else 1
    goodOrderedStates H (by decide) (by decide) S u =
      (markedStates H (by decide) (by decide)).filter fun s ↦ 2 ≤ s.2.1 := by
  intro H u; ext ⟨π, j⟩
  rw [mem_goodOrderedStates_iff, isGoodOrderedState_iff, Finset.mem_filter]
  constructor
  · rintro ⟨hs_mk, φ, hφ_inj, -, hφ_pref, -⟩; refine ⟨hs_mk, ?_⟩
    have hcard_le : #(S.edges.biUnion id) ≤ #(permPrefixVerts π j) := by
      rw [← Finset.card_image_of_injOn hφ_inj]
      exact Finset.card_le_card fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩; exact hφ_pref x hx
    have h3 : #({0, 1, v} : Finset (Fin 4)) = 3 := by rcases hv with rfl | rfl <;> decide
    rw [hS_bi, h3, card_permPrefixVerts] at hcard_le; dsimp only; omega
  · rintro ⟨hs_mk, hj2⟩; refine ⟨hs_mk, ?_⟩
    dsimp only at hj2
    have hj_lt : j.1 < 4 := by simpa [Fintype.card_fin] using j.2
    have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    let i1 : Fin (Fintype.card (Fin 4)) := ⟨1, by rw [h4]; decide⟩
    let i2 : Fin (Fintype.card (Fin 4)) := ⟨2, by rw [h4]; decide⟩
    have hi1 : i1.1 = 1 := rfl
    have hi2 : i2.1 = 2 := rfl
    let third : Fin (Fintype.card (Fin 4)) := if j.1 = 2 then i1 else i2
    have h0 : (0 : Fin (Fintype.card (Fin 4))).1 = 0 := by decide
    have hthird_ne0 : third ≠ 0 := fun hEq ↦ by
      have hval := congrArg Fin.val hEq; rw [h0] at hval; dsimp [third] at hval
      split_ifs at hval
    have hthird_ne_j : third ≠ j := fun hEq ↦ by
      have hval := congrArg Fin.val hEq; dsimp [third] at hval
      split_ifs at hval <;> simp only [hi1, hi2] at hval <;> omega
    have hthird_le : third ≤ j := Fin.le_def.mpr (by
      dsimp [third]; split_ifs <;> simp only [hi1, hi2] <;> omega)
    let φ : Fin 4 → Fin 4 := fun x ↦ if x = 0 then π 0 else if x = 1 then π j else π third
    have hφ_inj : Set.InjOn φ (S.edges.biUnion id) := by
      rw [hS_bi]; intro x₁ hx₁ x₂ hx₂ hEq
      have h0j : (0 : Fin (Fintype.card (Fin 4))) ≠ j := fun h0Eq ↦ by
        have hval := congrArg Fin.val h0Eq; rw [h0] at hval; omega
      have hv0 : v ≠ 0 := by rcases hv with rfl | rfl <;> decide
      have hv1 : v ≠ 1 := by rcases hv with rfl | rfl <;> decide
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
      · rfl
      · rcases Finset.mem_insert.mp hx₂' with rfl | hx₂''
        · simp only [φ, ↓reduceIte, Fin.isValue] at hEq; exact absurd (π.injective hEq) h0j
        · rw [Finset.mem_singleton.mp hx₂''] at hEq
          simp only [φ, ↓reduceIte, hv0, hv1] at hEq; exact absurd (π.injective hEq) hthird_ne0.symm
      · rcases Finset.mem_insert.mp hx₁' with rfl | hx₁''
        · simp only [φ, ↓reduceIte, Fin.isValue] at hEq; exact absurd (π.injective hEq).symm h0j
        · rw [Finset.mem_singleton.mp hx₁''] at hEq
          simp only [φ, ↓reduceIte, hv0, hv1] at hEq; exact absurd (π.injective hEq) hthird_ne0
      · rcases Finset.mem_insert.mp hx₁' with rfl | hx₁'' <;>
          rcases Finset.mem_insert.mp hx₂' with rfl | hx₂''
        · rfl
        · rw [Finset.mem_singleton.mp hx₂''] at hEq
          simp only [φ, ↓reduceIte, hv0, hv1] at hEq
          exact absurd (π.injective hEq) hthird_ne_j.symm
        · rw [Finset.mem_singleton.mp hx₁''] at hEq
          simp only [φ, ↓reduceIte, hv0, hv1] at hEq; exact absurd (π.injective hEq) hthird_ne_j
        · rw [Finset.mem_singleton.mp hx₁'', Finset.mem_singleton.mp hx₂'']
    refine ⟨φ, hφ_inj, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have hf_sub : f ⊆ S.edges.biUnion id := fun x hx ↦ Finset.mem_biUnion.mpr ⟨f, hf, hx⟩
      rw [TauCeti.UniformHypergraph.mem_edges_complete,
        Finset.card_image_of_injOn (hφ_inj.mono hf_sub)]
      exact S.edge_card f hf
    · intro x hx; rw [hS_bi] at hx; rw [mem_permPrefixVerts_iff]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [φ]
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · simp [φ]
        · rw [Finset.mem_singleton.mp hx'']
          have hv0 : v ≠ 0 := by rcases hv with rfl | rfl <;> decide
          have hv1 : v ≠ 1 := by rcases hv with rfl | rfl <;> decide
          simpa [φ, hv0, hv1] using hthird_le
    · intro i; fin_cases i; simp [u, φ]
    · simp [u, φ]

/-- Concrete `Fin 4` witness exercising exact equality in `goodStateCount_add_le_of_union`:
gluing `T₁ = {{0, 1}, {0, 2}}` and `T₂ = {{0, 1}, {1, 3}}` along `{0, 1}` in `complete 2 (Fin 4)`
attains `48 + 48 = 72 + 24`. -/
theorem fin4_root_gluing_witness :
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 4)
    let T₁ := ((TauCeti.UniformHypergraph.empty 2 (Fin 4)).insertEdge {0, 1}
      (by decide)).insertEdge {0, 2} (by decide)
    let T₂ := ((TauCeti.UniformHypergraph.empty 2 (Fin 4)).insertEdge {0, 1}
      (by decide)).insertEdge {1, 3} (by decide)
    let T := T₁.union T₂
    goodStateCount H (by decide) (by decide) T₁ {0, 1} = 48 ∧
      goodStateCount H (by decide) (by decide) T₂ {0, 1} = 48 ∧
      #(markedStates H (by decide) (by decide)) = 72 ∧
      goodStateCount H (by decide) (by decide) T {0, 1} = 24 ∧
      goodStateCount H (by decide) (by decide) T₁ {0, 1} +
        goodStateCount H (by decide) (by decide) T₂ {0, 1} =
        #(markedStates H (by decide) (by decide)) +
          goodStateCount H (by decide) (by decide) T {0, 1} := by
  intro H T₁ T₂ T
  have hT₁_edges : T₁.edges = ({{0, 2}, {0, 1}} : Finset (Finset (Fin 4))) := by
    rw [TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_insertEdge,
      TauCeti.UniformHypergraph.edges_empty]; rfl
  have hT₂_edges : T₂.edges = ({{1, 3}, {0, 1}} : Finset (Finset (Fin 4))) := by
    rw [TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_insertEdge,
      TauCeti.UniformHypergraph.edges_empty]; rfl
  have hT_edges : T.edges = ({{0, 2}, {0, 1}, {1, 3}} : Finset (Finset (Fin 4))) := by
    rw [TauCeti.UniformHypergraph.edges_union, hT₁_edges, hT₂_edges]; decide
  have hT₁_bi : T₁.edges.biUnion id = ({0, 1, 2} : Finset (Fin 4)) := by rw [hT₁_edges]; decide
  have hT₂_bi : T₂.edges.biUnion id = ({0, 1, 3} : Finset (Fin 4)) := by rw [hT₂_edges]; decide
  have hT_bi : T.edges.biUnion id = Finset.univ := by rw [hT_edges]; decide
  have he₁ : ({0, 1} : Finset (Fin 4)) ∈ T₁.edges := by rw [hT₁_edges]; decide
  have he₂ : ({0, 1} : Finset (Fin 4)) ∈ T₂.edges := by rw [hT₂_edges]; decide
  have heT : ({0, 1} : Finset (Fin 4)) ∈ T.edges := by rw [hT_edges]; decide
  let u : Fin 2 → Fin 4 := fun i ↦ if i.1 = 0 then 0 else 1
  have hu_inj : Function.Injective u := by decide
  have hu_im : Finset.univ.image u = {0, 1} := by decide
  have hmk_card : #(markedStates H (by decide) (by decide)) = 72 := by
    rw [card_markedStates, TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide
  have hge2_card :
      #((markedStates H (by decide) (by decide)).filter fun s ↦ 2 ≤ s.2.1) = 48 := by
    have hbij :
        #((markedStates H (by decide) (by decide)).filter fun s ↦ 2 ≤ s.2.1) =
          #((Finset.univ : Finset (Fin (Fintype.card (Fin 4)) ≃ Fin 4)) ×ˢ
            ({2, 3} : Finset (Fin (Fintype.card (Fin 4))))) := by
      symm; refine Finset.card_bij (fun p _ ↦ p) ?_ ?_ ?_
      · rintro ⟨π, j⟩ hp
        have hj : j = 2 ∨ j = 3 := by simpa [Finset.mem_product] using hp
        have hj1 : 1 ≤ j.1 := by rcases hj with rfl | rfl <;> decide
        have hj2 : 2 ≤ j.1 := by rcases hj with rfl | rfl <;> decide
        refine Finset.mem_filter.mpr ⟨mem_markedStates_iff.mpr ⟨hj1, ?_⟩, hj2⟩
        rw [TauCeti.UniformHypergraph.mem_edges_complete]
        exact insert_permShadowSet_card (by decide) (by decide) π hj1
      · intro _ _ _ _ hEq; exact hEq
      · rintro ⟨π, j⟩ hs; rcases Finset.mem_filter.mp hs with ⟨_, hj2⟩; dsimp only at hj2
        have hj_lt : j.1 < 4 := by simpa [Fintype.card_fin] using j.2
        have hj23 : j = 2 ∨ j = 3 := by
          rcases show j.1 = 2 ∨ j.1 = 3 by omega with h | h
          · left; exact Fin.ext (by simpa using h)
          · right; exact Fin.ext (by simpa using h)
        refine ⟨(π, j), Finset.mem_product.mpr ⟨Finset.mem_univ π, ?_⟩, rfl⟩
        rcases hj23 with rfl | rfl <;> simp
    rw [hbij, Finset.card_product, Finset.card_univ,
      Fintype.card_equiv (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv, Fintype.card_fin]
    decide
  have heq3_card :
      #((markedStates H (by decide) (by decide)).filter fun s ↦ s.2 = 3) = 24 := by
    have hbij :
        #((markedStates H (by decide) (by decide)).filter fun s ↦ s.2 = 3) =
          #(Finset.univ : Finset (Fin (Fintype.card (Fin 4)) ≃ Fin 4)) := by
      symm; refine Finset.card_bij (fun π _ ↦ (π, 3)) ?_ ?_ ?_
      · intro π _
        have h13 : (2 - 1 : ℕ) ≤ (3 : Fin (Fintype.card (Fin 4))).1 := by decide
        refine Finset.mem_filter.mpr ⟨mem_markedStates_iff.mpr ⟨h13, ?_⟩, rfl⟩
        rw [TauCeti.UniformHypergraph.mem_edges_complete]
        exact insert_permShadowSet_card (by decide) (by decide) π h13
      · intro π₁ _ π₂ _ hEq; exact (Prod.ext_iff.mp hEq).1
      · rintro ⟨π, j⟩ hs; rcases Finset.mem_filter.mp hs with ⟨_, rfl⟩
        exact ⟨π, Finset.mem_univ π, rfl⟩
    rw [hbij, Finset.card_univ,
      Fintype.card_equiv (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv, Fintype.card_fin]
    decide
  have hT_set :
      goodOrderedStates H (by decide) (by decide) T u =
        (markedStates H (by decide) (by decide)).filter fun s ↦ s.2 = 3 := by
    ext ⟨π, j⟩; rw [mem_goodOrderedStates_iff, isGoodOrderedState_iff, Finset.mem_filter]
    constructor
    · rintro ⟨hs_mk, φ, hφ_inj, -, hφ_pref, -⟩; refine ⟨hs_mk, ?_⟩
      have hcard_le : #(T.edges.biUnion id) ≤ #(permPrefixVerts π j) := by
        rw [← Finset.card_image_of_injOn hφ_inj]
        exact Finset.card_le_card fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hφ_pref x hx
      rw [hT_bi, Finset.card_univ, Fintype.card_fin, card_permPrefixVerts] at hcard_le
      have hj_lt : j.1 < 4 := by simpa [Fintype.card_fin] using j.2
      have h3 : (3 : Fin (Fintype.card (Fin 4))).1 = 3 := by decide
      exact Fin.ext (by dsimp only; omega)
    · rintro ⟨hs_mk, rfl⟩; refine ⟨hs_mk, ?_⟩
      let φ : Fin 4 → Fin 4 := fun x ↦
        if x = 0 then π 0 else if x = 1 then π 3 else if x = 2 then π 1 else π 2
      have hφ_inj : Function.Injective φ := by
        intro x₁ x₂ hEq; fin_cases x₁ <;> fin_cases x₂ <;> simp only [φ] at hEq
        all_goals first | rfl | exact absurd (Fin.ext_iff.mp (π.injective hEq)) (by decide)
      refine ⟨φ, hφ_inj.injOn, ?_, ?_, ?_, ?_⟩
      · intro f hf
        rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_image_of_injective f hφ_inj]
        exact T.edge_card f hf
      · intro x _; dsimp only; rw [mem_permPrefixVerts_iff]
        have hlt : (π.symm (φ x)).1 < 4 := by simpa [Fintype.card_fin] using (π.symm (φ x)).2
        have h3 : (3 : Fin (Fintype.card (Fin 4))).1 = 3 := by decide
        exact Fin.le_def.mpr (by rw [h3]; omega)
      · intro i; fin_cases i; simp [u, φ]
      · simp [u, φ]
  have hT₁_cnt : goodStateCount H (by decide) (by decide) T₁ {0, 1} = 48 := by
    rw [goodStateCount_eq_card_goodOrderedStates H (by decide) (by decide) he₁ hu_inj hu_im,
      goodOrderedStates_fin4_three_verts (Or.inl rfl) hT₁_bi]
    exact hge2_card
  have hT₂_cnt : goodStateCount H (by decide) (by decide) T₂ {0, 1} = 48 := by
    rw [goodStateCount_eq_card_goodOrderedStates H (by decide) (by decide) he₂ hu_inj hu_im,
      goodOrderedStates_fin4_three_verts (Or.inr rfl) hT₂_bi]
    exact hge2_card
  have hT_cnt : goodStateCount H (by decide) (by decide) T {0, 1} = 24 := by
    rw [goodStateCount_eq_card_goodOrderedStates H (by decide) (by decide) heT hu_inj hu_im,
      hT_set]
    exact heq3_card
  refine ⟨hT₁_cnt, hT₂_cnt, hmk_card, hT_cnt, ?_⟩
  rw [hT₁_cnt, hT₂_cnt, hmk_card, hT_cnt]

end Witnesses

end KalaiTightTrees
