module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
import Papers.arxiv_2609_07949.StarContractionPaths
import Papers.arxiv_2609_07949.LeafBinPacking
import Papers.arxiv_2609_07949.BinCompletion
import Papers.arxiv_2609_07949.BinMove
import Papers.arxiv_2609_07949.BinMoveStep
import Papers.arxiv_2609_07949.TenColors

/-!
# Quantitative `m(p + 1)` Recursive Step Bound for Ten-Coloring

This module formalizes the explicit reduction step relation (`IsTenColorReductionStep`), recursive
termination predicate (`TenColorReductionTerminatesIn`), strict decrease of the tree-edge plus
path-length measure (`tenColorMeasure_lt_of_isTenColorReductionStep`), and the `m * (p + 1)`
recursive step bound (`tenColorReduction_steps_le`, `exists_tenColor_step_bound`) for `thm:ten`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.IsTenColorReductionStep`: single reduction step (attached-star
  contraction in Cases 1a/1b or one-bin move in Case 2).
- `Papers.arxiv_2609_07949.tenColorMeasure_lt_of_isTenColorReductionStep`: strict decrease of
  the edge-plus-path-length measure on every reduction step.
- `Papers.arxiv_2609_07949.TenColorReductionTerminatesIn`,
  `Papers.arxiv_2609_07949.tenColorReduction_steps_le`,
  `Papers.arxiv_2609_07949.exists_tenColor_step_bound`: termination in at most
  `T.edgeFinset.card * (P.card + 1)` reduction steps with a valid 10-coloring.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:ten-colors` (`thm:ten`, `m(p+1)` step bound, lines 369--377).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Graph Isomorphism Transport -/

section IsoTransfer

universe u v

private theorem iso_card_edgeFinset_eq {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) :
    T₁.edgeFinset.card = T₂.edgeFinset.card := by
  classical
  have h1 := hT₁.card_edgeFinset
  have h2 := hT₂.card_edgeFinset
  have hcard := Fintype.card_congr e.toEquiv
  omega

private theorem iso_uniquePath_eq_map {V₁ V₂ : Type u} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) (x y : V₁) :
    hT₂.uniquePath (e x) (e y) = (hT₁.uniquePath x y).map e.toHom := by
  refine (hT₂.uniquePath_eq_of_isPath ?_).symm
  rw [Walk.isPath_def, Walk.support_map]
  exact (hT₁.uniquePath_isPath x y).support_nodup.map e.injective

private theorem iso_uniquePath_length {V₁ V₂ : Type u} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) (x y : V₁) :
    (hT₁.uniquePath x y).length = (hT₂.uniquePath (e x) (e y)).length := by
  rw [iso_uniquePath_eq_map hT₁ hT₂ e x y, Walk.length_map]

private theorem iso_usesEdge_iff {V₁ V₂ : Type u} {ι : Type v} {T₁ : SimpleGraph V₁}
    {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂)
    {s₁ t₁ : ι → V₁} {s₂ t₂ : ι → V₂} (hs : ∀ p, e (s₁ p) = s₂ p) (ht : ∀ p, e (t₁ p) = t₂ p)
    (p : ι) (x y : V₁) :
    usesEdge hT₁ s₁ t₁ p s(x, y) ↔ usesEdge hT₂ s₂ t₂ p s(e x, e y) := by
  rw [usesEdge_iff, usesEdge_iff, ← hs p, ← ht p, iso_uniquePath_eq_map hT₁ hT₂ e, Walk.edges_map]
  have hinj : Function.Injective (Sym2.map (e.toHom : V₁ → V₂)) := Sym2.map.injective e.injective
  have hmk : s(e x, e y) = Sym2.map (e.toHom : V₁ → V₂) s(x, y) := rfl
  rw [hmk]
  exact (List.mem_map_of_injective hinj).symm

private theorem iso_transfer_coloring {V₂ V' : Type u} {ι : Type v} [Fintype V₂] [DecidableEq V₂]
    [Fintype V'] [DecidableEq V'] {T₂ : SimpleGraph V₂} {T' : SimpleGraph V'}
    [DecidableRel T₂.Adj] [DecidableRel T'.Adj] (hT₂ : T₂.IsTree) (hT' : T'.IsTree)
    (e : T₂ ≃g T') {u₂ : Sym2 V₂ → ℕ} (u' : Sym2 V' → ℕ)
    (hu : ∀ z₁ z₂ : V₂, u₂ s(z₁, z₂) = u' s(e z₁, e z₂))
    {P₂ : Finset ι} [DecidableEq ι] {s₂ t₂ : ι → V₂} {s' t' : ι → V'}
    (hs : ∀ p, e (s₂ p) = s' p) (ht : ∀ p, e (t₂ p) = t' p)
    {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
    {bins' : ∀ a : V', Finpartition (pathsEndingAt P₂ s' t' a)}
    (hparts : ∀ z : V', (bins' z).parts = (bins₂ (e.symm z)).parts)
    {α : Type*} {col : ι → α} (hresp₂ : RespectsLeafBins T₂ bins₂ col)
    (hvalid₂ : IsValidPathColoring T₂ hT₂ u₂ P₂ s₂ t₂ col) :
    RespectsLeafBins T' bins' col ∧ IsValidPathColoring T' hT' u' P₂ s' t' col := by
  rw [respectsLeafBins_iff] at hresp₂ ⊢
  rw [isValidPathColoring_iff] at hvalid₂ ⊢
  refine ⟨fun z hz C hC ↦ ?_, fun c ed hed ↦ ?_⟩
  · rw [hparts] at hC
    have hz₂ : e.symm z ∈ T₂.leaves :=
      e.mem_leaves_iff.mp (by convert hz; exact e.apply_symm_apply z)
    exact hresp₂ (e.symm z) hz₂ C hC
  · induction ed using Sym2.ind with
    | _ z₁ z₂ =>
      have hadj₂ : T₂.Adj (e.symm z₁) (e.symm z₂) := by
        rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact T'.mem_edgeSet.mp hed
      have hed₂ : s(e.symm z₁, e.symm z₂) ∈ T₂.edgeSet := T₂.mem_edgeSet.mpr hadj₂
      have hu_e : u₂ s(e.symm z₁, e.symm z₂) = u' s(z₁, z₂) := by
        rw [hu, e.apply_symm_apply, e.apply_symm_apply]
      have hset : {p : ι | p ∈ P₂ ∧ col p = c ∧ usesEdge hT' s' t' p s(z₁, z₂)} =
          {p : ι | p ∈ P₂ ∧ col p = c ∧ usesEdge hT₂ s₂ t₂ p s(e.symm z₁, e.symm z₂)} := by
        ext p
        simp only [Set.mem_ofPred_eq]
        have huse := iso_usesEdge_iff hT₂ hT' e hs ht p (e.symm z₁) (e.symm z₂)
        rw [e.apply_symm_apply, e.apply_symm_apply] at huse
        tauto
      rw [hset, ← hu_e]
      exact hvalid₂ c _ hed₂

end IsoTransfer

/-! ### 2. Reduction Step Relation and `m * (p + 1)` Step Bound -/

section StepBound

universe u v

/-- Single reduction step in the 10-coloring recursion from `(V₁, T₁, u₁, P₁, s₁, t₁, bins₁)` to
`(V₂, T₂, u₂, P₂, s₂, t₂, bins₂)`: either an attached-star contraction (`starContraction`, Case 1a
or Case 1b) or a one-bin move (`oneBinMove`, Case 2). -/
inductive IsTenColorReductionStep {ι : Type v} [DecidableEq ι] :
    ∀ {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
      (T₁ : SimpleGraph V₁) [DecidableRel T₁.Adj], T₁.IsTree → (Sym2 V₁ → ℕ) →
      (P₁ : Finset ι) → (s₁ t₁ : ι → V₁) →
      (∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)) →
      ∀ {V₂ : Type u} [Fintype V₂] [DecidableEq V₂]
      (T₂ : SimpleGraph V₂) [DecidableRel T₂.Adj], T₂.IsTree → (Sym2 V₂ → ℕ) →
      (P₂ : Finset ι) → (s₂ t₂ : ι → V₂) →
      (∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)) → Prop where
  | starContraction {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
      {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj] {hT₁ : T₁.IsTree}
      {u₁ : Sym2 V₁ → ℕ} (hu₁ : ∀ e ∈ T₁.edgeSet, 1 ≤ u₁ e)
      {P₁ : Finset ι} {s₁ t₁ : ι → V₁} (hP₁ : IsLeafPathSystem T₁ P₁ s₁ t₁)
      {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
      (hbins₁ : IsValidLeafBinning T₁ hT₁ u₁ P₁ s₁ t₁ bins₁)
      {V₂ : Type u} [Fintype V₂] [DecidableEq V₂]
      {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] {hT₂ : T₂.IsTree}
      {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
      {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
      (v w : V₁) (hv : v ∈ T₁.internalNodes) (hw : w ∈ T₁.internalNodes)
      (hadj : T₁.Adj v w) (hleaves : ∀ x ∈ T₁.starLeaves v w, x ∈ T₁.leaves)
      (hcase :
        (∀ a ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ a).parts,
          (B ∩ P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
            (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).card ≤ 4) ∨ u₁ s(v, w) = 1)
      (φ : V₂ ≃ T₁.contractStarVerts v w)
      (hT_adj : ∀ x y : V₂, T₂.Adj x y ↔ (T₁.contractStar v w).Adj (φ x) (φ y))
      (hu_eq : ∀ e : Sym2 V₂, u₂ e = u₁ ((e.map φ).map Subtype.val))
      (hP_eq : P₂ = P₁.filter fun p ↦ ¬(s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w))
      (hs_eq : ∀ p : ι, φ (s₂ p) = if hx : s₁ p ∈ T₁.contractStarVerts v w then ⟨s₁ p, hx⟩
        else ⟨v, T₁.self_mem_contractStarVerts v w⟩)
      (ht_eq : ∀ p : ι, φ (t₂ p) = if hx : t₁ p ∈ T₁.contractStarVerts v w then ⟨t₁ p, hx⟩
        else ⟨v, T₁.self_mem_contractStarVerts v w⟩)
      (hbins_six : ∀ C ∈ (bins₂ (φ.symm ⟨v, T₁.self_mem_contractStarVerts v w⟩)).parts,
        C.card ≤ 6)
      (hbins_card :
        (bins₂ (φ.symm ⟨v, T₁.self_mem_contractStarVerts v w⟩)).parts.card ≤ u₁ s(v, w))
      (hbins_ne : ∀ z : V₂, (φ z).1 ≠ v → (bins₂ z).parts = (bins₁ (φ z).1).parts)
      (hbins_coarsen : ∀ x ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ x).parts,
        (B ∩ P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
          (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).Nonempty →
        ∃ C ∈ (bins₂ (φ.symm ⟨v, T₁.self_mem_contractStarVerts v w⟩)).parts,
          B ∩ (P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
            (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)) ⊆ C) :
      IsTenColorReductionStep T₁ hT₁ u₁ P₁ s₁ t₁ bins₁ T₂ hT₂ u₂ P₂ s₂ t₂ bins₂
  | oneBinMove {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
      {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj] {hT₁ : T₁.IsTree}
      {u₁ : Sym2 V₁ → ℕ} (hu₁ : ∀ e ∈ T₁.edgeSet, 1 ≤ u₁ e)
      {P₁ : Finset ι} {s₁ t₁ : ι → V₁} (hP₁ : IsLeafPathSystem T₁ P₁ s₁ t₁)
      {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
      (hbins₁ : IsValidLeafBinning T₁ hT₁ u₁ P₁ s₁ t₁ bins₁)
      {V₂ : Type u} [Fintype V₂] [DecidableEq V₂]
      {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] {hT₂ : T₂.IsTree}
      {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
      {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
      (v w a : V₁) (hv : v ∈ T₁.internalNodes) (hw : w ∈ T₁.internalNodes)
      (hadj : T₁.Adj v w) (hleaves : ∀ x ∈ T₁.starLeaves v w, x ∈ T₁.leaves)
      (hu_vw : 2 ≤ u₁ s(v, w)) (ha : a ∈ T₁.starLeaves v w)
      (B : Finset ι) (hB : B ∈ (bins₁ a).parts)
      (hB5 : 5 ≤ (B ∩ P₁.filter fun p ↦
        (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
        (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).card)
      (φ : V₂ ≃ {x : Option V₁ // x = some a → decide (u₁ s(a, v) = 1) = false})
      (hT_adj : ∀ x y : V₂, T₂.Adj x y ↔ match (φ x).1, (φ y).1 with
        | none, none => False | none, some y₀ => y₀ = w | some x₀, none => x₀ = w
        | some x₀, some y₀ => T₁.Adj x₀ y₀)
      (hu_eq : ∀ z₁ z₂ : V₂, u₂ s(z₁, z₂) = match (φ z₁).1, (φ z₂).1 with
        | none, _ => 1 | _, none => 1
        | some x, some y => if s(x, y) = s(v, w) then u₁ s(v, w) - 1
          else if decide (u₁ s(a, v) = 1) = false ∧ s(x, y) = s(a, v) then u₁ s(a, v) - 1
          else u₁ s(x, y))
      (hP_eq : P₂ = P₁)
      (hs_eq : ∀ p : ι, (φ (s₂ p)).1 =
        if s₁ p = a ∧ (p ∈ B ∨ decide (u₁ s(a, v) = 1) = true) then none else some (s₁ p))
      (ht_eq : ∀ p : ι, (φ (t₂ p)).1 =
        if t₁ p = a ∧ (p ∈ B ∨ decide (u₁ s(a, v) = 1) = true) then none else some (t₁ p))
      (hbins_none : (bins₂ (φ.symm ⟨none, by simp⟩)).parts = {B})
      (hbins_a : ∀ hdel : decide (u₁ s(a, v) = 1) = false,
        (bins₂ (φ.symm ⟨some a, fun _ ↦ hdel⟩)).parts = (bins₁ a).parts.erase B)
      (hbins_ne : ∀ (x : V₁) (hx : x ≠ a),
        (bins₂ (φ.symm ⟨some x, fun h ↦ absurd (Option.some.inj h) hx⟩)).parts = (bins₁ x).parts) :
      IsTenColorReductionStep T₁ hT₁ u₁ P₁ s₁ t₁ bins₁ T₂ hT₂ u₂ P₂ s₂ t₂ bins₂

private theorem starStep_measure_and_props {V₁ V₂ : Type u} {ι : Type v} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj]
    {hT₁ : T₁.IsTree} {u₁ : Sym2 V₁ → ℕ} {P₁ : Finset ι} [DecidableEq ι] {s₁ t₁ : ι → V₁}
    (hP₁ : IsLeafPathSystem T₁ P₁ s₁ t₁)
    {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
    (hbins₁ : IsValidLeafBinning T₁ hT₁ u₁ P₁ s₁ t₁ bins₁)
    {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree)
    {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
    {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
    {v w : V₁} (hv : v ∈ T₁.internalNodes) (hw : w ∈ T₁.internalNodes) (hadj : T₁.Adj v w)
    (hleaves : ∀ x ∈ T₁.starLeaves v w, x ∈ T₁.leaves)
    (hcase :
      (∀ a ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ a).parts,
        (B ∩ P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
          (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).card ≤ 4) ∨ u₁ s(v, w) = 1)
    (φ : V₂ ≃ T₁.contractStarVerts v w)
    (hT_adj : ∀ x y : V₂, T₂.Adj x y ↔ (T₁.contractStar v w).Adj (φ x) (φ y))
    (hu_eq : ∀ e : Sym2 V₂, u₂ e = u₁ ((e.map φ).map Subtype.val))
    (hP_eq : P₂ = P₁.filter fun p ↦ ¬(s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w))
    (hs_eq : ∀ p : ι, φ (s₂ p) = if hx : s₁ p ∈ T₁.contractStarVerts v w then ⟨s₁ p, hx⟩
      else ⟨v, T₁.self_mem_contractStarVerts v w⟩)
    (ht_eq : ∀ p : ι, φ (t₂ p) = if hx : t₁ p ∈ T₁.contractStarVerts v w then ⟨t₁ p, hx⟩
      else ⟨v, T₁.self_mem_contractStarVerts v w⟩)
    (hbins_card : (bins₂ (φ.symm ⟨v, T₁.self_mem_contractStarVerts v w⟩)).parts.card ≤ u₁ s(v, w))
    (hbins_ne : ∀ z : V₂, (φ z).1 ≠ v → (bins₂ z).parts = (bins₁ (φ z).1).parts)
    (hbins_coarsen : ∀ x ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ x).parts,
      (B ∩ P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
        (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).Nonempty →
      ∃ C ∈ (bins₂ (φ.symm ⟨v, T₁.self_mem_contractStarVerts v w⟩)).parts,
        B ∩ (P₁.filter fun p ↦ (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
          (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)) ⊆ C) :
    tenColorMeasure hT₂ P₂ s₂ t₂ < tenColorMeasure hT₁ P₁ s₁ t₁ ∧
      ∀ col₀ : ι → Fin 10, RespectsLeafBins T₂ bins₂ col₀ →
        IsValidPathColoring T₂ hT₂ u₂ P₂ s₂ t₂ col₀ →
        ∃ col : ι → Fin 10,
          RespectsLeafBins T₁ bins₁ col ∧ IsValidPathColoring T₁ hT₁ u₁ P₁ s₁ t₁ col := by
  let hT' := hT₁.isTree_contractStar hadj hleaves
  let e : T₂ ≃g T₁.contractStar v w := ⟨φ, fun {x y} ↦ (hT_adj x y).symm⟩
  have hP_eq' : P₂ = survivingPaths T₁ v w P₁ s₁ t₁ :=
    hP_eq.trans (survivingPaths_def T₁ v w P₁ s₁ t₁).symm
  have hs_eq' : ∀ p : ι, e (s₂ p) = contractEnd T₁ v w (s₁ p) :=
    fun p ↦ (hs_eq p).trans (contractEnd_def T₁ v w (s₁ p)).symm
  have ht_eq' : ∀ p : ι, e (t₂ p) = contractEnd T₁ v w (t₁ p) :=
    fun p ↦ (ht_eq p).trans (contractEnd_def T₁ v w (t₁ p)).symm
  have he_card := iso_card_edgeFinset_eq hT₂ hT' e
  have hlen_eq : ∀ p : ι, (hT₂.uniquePath (s₂ p) (t₂ p)).length =
      (hT'.uniquePath (contractEnd T₁ v w (s₁ p)) (contractEnd T₁ v w (t₁ p))).length := fun p ↦ by
    rw [iso_uniquePath_length hT₂ hT' e (s₂ p) (t₂ p), hs_eq' p, ht_eq' p]
  have hmeas : tenColorMeasure hT₂ P₂ s₂ t₂ < tenColorMeasure hT₁ P₁ s₁ t₁ := by
    have hlt := tenColorMeasure_contractStar_lt hT₁ hv hadj hleaves hP₁
    rw [tenColorMeasure_def, tenColorMeasure_def, hP_eq', he_card]
    simp_rw [hlen_eq]
    simpa [tenColorMeasure_def] using hlt
  refine ⟨hmeas, fun col₀ hresp₂ hvalid₂ ↦ ?_⟩
  obtain ⟨hbins_six₁, hbins_cap₁, hbins_int₁⟩ := isValidLeafBinning_iff.mp hbins₁
  let bins' : ∀ z : T₁.contractStarVerts v w,
      Finpartition (pathsEndingAt P₂ (contractEnd T₁ v w ∘ s₁) (contractEnd T₁ v w ∘ t₁) z) :=
    fun z ↦ (bins₂ (φ.symm z)).copy (by
      ext p; simp only [mem_pathsEndingAt_iff, Function.comp_apply, ← hs_eq' p, ← ht_eq' p]
      exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, h.elim (fun h1 ↦ Or.inl (by rw [h1]; exact φ.apply_symm_apply z))
        (fun h2 ↦ Or.inr (by rw [h2]; exact φ.apply_symm_apply z))⟩,
        fun ⟨hp, h⟩ ↦ ⟨hp, h.elim (fun h1 ↦ Or.inl (φ.eq_symm_apply.mpr h1))
          (fun h2 ↦ Or.inr (φ.eq_symm_apply.mpr h2))⟩⟩)
  have hparts' : ∀ z : T₁.contractStarVerts v w, (bins' z).parts = (bins₂ (φ.symm z)).parts :=
    fun z ↦ Finpartition.copy_parts _ _
  obtain ⟨hresp'', hvalid''⟩ := iso_transfer_coloring hT₂ hT' e (contractCap T₁ v w u₁)
    (fun z₁ z₂ ↦ by rw [hu_eq, contractCap_apply, Sym2.map_map, Sym2.map_mk, Sym2.map_mk]; rfl)
    hs_eq' ht_eq' hparts' hresp₂ hvalid₂
  subst hP_eq'
  have hparts_ne' : ∀ z : T₁.contractStarVerts v w, z.1 ≠ v →
      (bins' z).parts = (bins₁ z.1).parts := fun z hzv ↦ by
    have h1 := hbins_ne (φ.symm z) (by rw [φ.apply_symm_apply]; exact hzv)
    rw [φ.apply_symm_apply] at h1
    exact (hparts' z).trans h1
  have hcoarsen' : ∀ x ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ x).parts,
      (B ∩ crossingPaths T₁ v w P₁ s₁ t₁).Nonempty →
      ∃ C ∈ (bins' ⟨v, T₁.self_mem_contractStarVerts v w⟩).parts,
        B ∩ crossingPaths T₁ v w P₁ s₁ t₁ ⊆ C := fun x hx B hB hne ↦ by
    rw [crossingPaths_def] at hne ⊢
    obtain ⟨C, hC, hsub⟩ := hbins_coarsen x hx B hB hne
    exact ⟨C, (hparts' _).symm ▸ hC, hsub⟩
  rcases hcase with hfour | hu1
  · have hfour' : ∀ a ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ a).parts,
        (B ∩ crossingPaths T₁ v w P₁ s₁ t₁).card ≤ 4 := by
      simpa only [crossingPaths_def] using hfour
    have hcol₀ : ∀ a ∈ T₁.starLeaves v w, ∀ B ∈ (bins₁ a).parts,
        Set.InjOn col₀ ((B ∩ crossingPaths T₁ v w P₁ s₁ t₁ : Finset ι) : Set ι) :=
      fun a ha B hB ↦ injOn_crossingPaths_of_respectsLeafBins_contractStar hT₁ hadj hleaves
        hcoarsen' hresp'' ha hB
    obtain ⟨col, hagree, hstar_inj⟩ := lem_bin_completion_a hP₁
      (fun a ha ↦ hbins_six₁ a (hleaves a ha)) col₀ hcol₀ hfour'
    have hresp := respectsLeafBins_of_contractStar_agree hT₁ hv hadj hleaves hparts_ne'
      hresp'' hagree hstar_inj
    exact ⟨col, hresp,
      isValidPathColoring_of_contractStar hT₁ hv hadj hleaves hP₁ hbins_cap₁ hvalid'' hagree hresp⟩
  · have hsix : (crossingPaths T₁ v w P₁ s₁ t₁).card ≤ 6 := by
      rw [card_crossingPaths_eq_edgeLoad hT₁ hv hadj hleaves hP₁]
      have := hbins_int₁ v w ((hT₁.isInternalEdge_iff_mem_internalNodes).mpr ⟨hadj, hv, hw⟩); omega
    have hcard1 : (bins' ⟨v, T₁.self_mem_contractStarVerts v w⟩).parts.card ≤ 1 := by
      rw [hparts']; omega
    have hinj_cross := injOn_crossingPaths_of_parts_card_le_one hT₁ hv hadj hleaves hP₁
      hcard1 hresp''
    obtain ⟨col, hagree, hstar_inj⟩ := lem_bin_completion_b hP₁
      (fun a ha ↦ hbins_six₁ a (hleaves a ha)) col₀ hsix hinj_cross
    have hresp := respectsLeafBins_of_contractStar_agree hT₁ hv hadj hleaves hparts_ne'
      hresp'' hagree hstar_inj
    exact ⟨col, hresp,
      isValidPathColoring_of_contractStar hT₁ hv hadj hleaves hP₁ hbins_cap₁ hvalid'' hagree hresp⟩

private theorem moveStep_measure_and_restore {V₁ V₂ : Type u} {ι : Type v} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj]
    {hT₁ : T₁.IsTree} {u₁ : Sym2 V₁ → ℕ} (hu₁ : ∀ e ∈ T₁.edgeSet, 1 ≤ u₁ e)
    {P₁ : Finset ι} [DecidableEq ι] {s₁ t₁ : ι → V₁} (hP₁ : IsLeafPathSystem T₁ P₁ s₁ t₁)
    {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
    (hbins₁ : IsValidLeafBinning T₁ hT₁ u₁ P₁ s₁ t₁ bins₁)
    {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree)
    {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
    {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
    {v w a : V₁} (hv : v ∈ T₁.internalNodes) (hw : w ∈ T₁.internalNodes) (hadj : T₁.Adj v w)
    (hleaves : ∀ x ∈ T₁.starLeaves v w, x ∈ T₁.leaves)
    (hu_vw : 2 ≤ u₁ s(v, w)) (ha : a ∈ T₁.starLeaves v w)
    {B : Finset ι} (hB : B ∈ (bins₁ a).parts)
    (hB5 : 5 ≤ (B ∩ P₁.filter fun p ↦
      (s₁ p ∈ T₁.starLeaves v w ∧ t₁ p ∉ T₁.starLeaves v w) ∨
      (s₁ p ∉ T₁.starLeaves v w ∧ t₁ p ∈ T₁.starLeaves v w)).card)
    (φ : V₂ ≃ {x : Option V₁ // x = some a → decide (u₁ s(a, v) = 1) = false})
    (hT_adj : ∀ x y : V₂, T₂.Adj x y ↔ match (φ x).1, (φ y).1 with
      | none, none => False | none, some y₀ => y₀ = w | some x₀, none => x₀ = w
      | some x₀, some y₀ => T₁.Adj x₀ y₀)
    (hu_eq : ∀ z₁ z₂ : V₂, u₂ s(z₁, z₂) = match (φ z₁).1, (φ z₂).1 with
      | none, _ => 1 | _, none => 1
      | some x, some y => if s(x, y) = s(v, w) then u₁ s(v, w) - 1
        else if decide (u₁ s(a, v) = 1) = false ∧ s(x, y) = s(a, v) then u₁ s(a, v) - 1
        else u₁ s(x, y))
    (hP_eq : P₂ = P₁)
    (hs_eq : ∀ p : ι, (φ (s₂ p)).1 =
      if s₁ p = a ∧ (p ∈ B ∨ decide (u₁ s(a, v) = 1) = true) then none else some (s₁ p))
    (ht_eq : ∀ p : ι, (φ (t₂ p)).1 =
      if t₁ p = a ∧ (p ∈ B ∨ decide (u₁ s(a, v) = 1) = true) then none else some (t₁ p))
    (hbins_none : (bins₂ (φ.symm ⟨none, by simp⟩)).parts = {B})
    (hbins_a : ∀ hdel : decide (u₁ s(a, v) = 1) = false,
      (bins₂ (φ.symm ⟨some a, fun _ ↦ hdel⟩)).parts = (bins₁ a).parts.erase B)
    (hbins_ne : ∀ (x : V₁) (hx : x ≠ a),
      (bins₂ (φ.symm ⟨some x, fun h ↦ absurd (Option.some.inj h) hx⟩)).parts = (bins₁ x).parts) :
    tenColorMeasure hT₂ P₂ s₂ t₂ < tenColorMeasure hT₁ P₁ s₁ t₁ ∧
      ∀ {α : Type*} (col : ι → α), RespectsLeafBins T₂ bins₂ col →
        IsValidPathColoring T₂ hT₂ u₂ P₂ s₂ t₂ col →
        RespectsLeafBins T₁ bins₁ col ∧ IsValidPathColoring T₁ hT₁ u₁ P₁ s₁ t₁ col := by
  let delA : Bool := decide (u₁ s(a, v) = 1)
  have hdel_tree : delA = true → a ∈ T₁.leaves ∧ w ≠ a :=
    fun _ ↦ ⟨hleaves a ha, (T₁.mem_starLeaves_iff.mp ha).1.symm⟩
  have hdel_eq : delA = true → pathsEndingAt P₁ s₁ t₁ a = B :=
    delA_true_imp_pathsEndingAt_eq (hleaves a ha) ((T₁.mem_starLeaves_iff.mp ha).2.symm)
      (isValidLeafBinning_iff.mp hbins₁).2.1 hB
  let T' := moveTree T₁ a w delA
  let hT' := isTree_moveTree hT₁ hdel_tree
  let e : T₂ ≃g T' :=
    ⟨φ, fun {x y} ↦ (moveTree_adj_def T₁ a w delA (φ x) (φ y)).trans (hT_adj x y).symm⟩
  have hs' : ∀ p : ι, e (s₂ p) = moveSrc a delA B s₁ p := fun p ↦ Subtype.ext (by
    change (φ (s₂ p)).1 = (moveSrc a delA B s₁ p).1; rw [hs_eq p, moveSrc_apply, moveEnd_val_ite])
  have ht' : ∀ p : ι, e (t₂ p) = moveDst a delA B t₁ p := fun p ↦ Subtype.ext (by
    change (φ (t₂ p)).1 = (moveDst a delA B t₁ p).1; rw [ht_eq p, moveDst_apply, moveEnd_val_ite])
  have hB5' : 5 ≤ (B ∩ crossingPaths T₁ v w P₁ s₁ t₁).card := by
    simpa only [crossingPaths_def] using hB5
  have hspec := oneBinMove_concrete_spec hT₁ hv hw hadj hleaves hu₁ hu_vw hP₁ hbins₁ ha hB hB5'
  have he_card := iso_card_edgeFinset_eq hT₂ hT' e
  have hlen_eq : ∀ p : ι, (hT₂.uniquePath (s₂ p) (t₂ p)).length =
      (hT'.uniquePath (moveSrc a delA B s₁ p) (moveDst a delA B t₁ p)).length := fun p ↦ by
    rw [iso_uniquePath_length hT₂ hT' e (s₂ p) (t₂ p), hs' p, ht' p]
  have hmeas : tenColorMeasure hT₂ P₂ s₂ t₂ < tenColorMeasure hT₁ P₁ s₁ t₁ := by
    have hlt := hspec.2.2.2.1
    change tenColorMeasure (isTree_moveTree hT₁ hdel_tree) P₁ (moveSrc a delA B s₁)
        (moveDst a delA B t₁) + 3 ≤
      tenColorMeasure hT₁ P₁ s₁ t₁ at hlt
    rw [tenColorMeasure_def, tenColorMeasure_def] at hlt ⊢
    rw [hP_eq, he_card]; simp_rw [hlen_eq]; omega
  refine ⟨hmeas, fun {α} col hresp₂ hvalid₂ ↦ ?_⟩
  subst hP_eq
  have hparts_eq : ∀ z : MoveVertex V₁ a delA,
      (moveBins bins₁ hB hdel_eq z).parts = (bins₂ (e.symm z)).parts := fun z ↦ by
    rcases moveVertex_eq_or_eq z with rfl | ⟨x, hx, rfl⟩
    · have hz' : e.symm (moveNewLeaf V₁ a delA) = φ.symm ⟨none, by simp⟩ :=
        congrArg φ.symm (Subtype.ext (moveNewLeaf_val V₁ a delA))
      rw [moveBins_parts_moveNewLeaf, hz', hbins_none]
    · by_cases hxa : x = a
      · have hdel_f : delA = false := hx.resolve_left (not_not.mpr hxa)
        have hzeq : moveLift a delA hx = moveLift a delA (x := a) (Or.inr hdel_f) :=
          Subtype.ext (by simp [hxa])
        have hz' : e.symm (moveLift a delA (x := a) (Or.inr hdel_f)) =
            φ.symm ⟨some a, fun _ ↦ hdel_f⟩ :=
          congrArg φ.symm (Subtype.ext (moveLift_val a delA _))
        rw [hzeq, moveBins_parts_moveA hdel_f, hz', hbins_a hdel_f]
      · have hzeq : moveLift a delA hx = moveLift a delA (Or.inl hxa) := Subtype.ext (by simp)
        have hz' : e.symm (moveLift a delA (Or.inl hxa)) =
            φ.symm ⟨some x, fun h ↦ absurd (Option.some.inj h) hxa⟩ :=
          congrArg φ.symm (Subtype.ext (moveLift_val a delA _))
        rw [hzeq, moveBins_parts_moveLift_of_ne bins₁ hB hdel_eq hxa, hz', hbins_ne x hxa]
  have haw : a ≠ w := (T₁.mem_starLeaves_iff.mp ha).1
  have hav : T₁.Adj a v := ((T₁.mem_starLeaves_iff.mp ha).2).symm
  have hu_e : ∀ z₁ z₂ : V₂, u₂ s(z₁, z₂) = moveCap a v w delA u₁ s(e z₁, e z₂) := fun z₁ z₂ ↦ by
    rw [hu_eq]; exact match_eq_moveCap delA haw hav.ne.symm u₁ (e z₁) (e z₂)
  obtain ⟨hresp', hvalid'⟩ :=
    iso_transfer_coloring hT₂ hT' e (moveCap a v w delA u₁) hu_e hs' ht' hparts_eq hresp₂ hvalid₂
  exact hspec.2.2.2.2 col hresp' hvalid'

/-- Every reduction step (`starContraction` or `oneBinMove`) strictly decreases the termination
measure `T.edgeFinset.card + ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length`. -/
theorem tenColorMeasure_lt_of_isTenColorReductionStep {ι : Type v} [DecidableEq ι]
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj] {hT₁ : T₁.IsTree}
    {u₁ : Sym2 V₁ → ℕ} {P₁ : Finset ι} {s₁ t₁ : ι → V₁}
    {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
    {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] {hT₂ : T₂.IsTree}
    {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
    {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
    (hstep : IsTenColorReductionStep T₁ hT₁ u₁ P₁ s₁ t₁ bins₁ T₂ hT₂ u₂ P₂ s₂ t₂ bins₂) :
    T₂.edgeFinset.card + ∑ p ∈ P₂, (hT₂.uniquePath (s₂ p) (t₂ p)).length <
      T₁.edgeFinset.card + ∑ p ∈ P₁, (hT₁.uniquePath (s₁ p) (t₁ p)).length := by
  cases hstep with
  | starContraction _ hP₁ hbins₁ v w hv hw hadj hleaves hcase φ hT_adj hu_eq hP_eq hs_eq ht_eq
      _ hbins_card hbins_ne hbins_coarsen =>
    have hspec := starStep_measure_and_props hP₁ hbins₁ hT₂ hv hw hadj hleaves hcase φ hT_adj
      hu_eq hP_eq hs_eq ht_eq hbins_card hbins_ne hbins_coarsen
    simpa [tenColorMeasure_def] using hspec.1
  | oneBinMove hu₁ hP₁ hbins₁ v w a hv hw hadj hleaves hu_vw ha B hB hB5 φ hT_adj hu_eq hP_eq
      hs_eq ht_eq hbins_none hbins_a hbins_ne =>
    have hspec := moveStep_measure_and_restore.{_, _, 0} hu₁ hP₁ hbins₁ hT₂ hv hw hadj hleaves
      hu_vw ha hB hB5 φ hT_adj hu_eq hP_eq hs_eq ht_eq hbins_none hbins_a hbins_ne
    simpa [tenColorMeasure_def] using hspec.1

/-- Termination chain predicate: `TenColorReductionTerminatesIn k T hT u_cap P s t bins` holds
when `k` consecutive `IsTenColorReductionStep` reductions lead from `(T, u_cap, P, s, t, bins)`
to a star or single-edge tree (`internalNodes.card ≤ 1`). -/
inductive TenColorReductionTerminatesIn {ι : Type v} [DecidableEq ι] :
    ℕ → ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree → (Sym2 V → ℕ) →
      (P : Finset ι) → (s t : ι → V) →
      (∀ a : V, Finpartition (pathsEndingAt P s t a)) → Prop where
  | base {V : Type u} [Fintype V] [DecidableEq V]
      {T : SimpleGraph V} [DecidableRel T.Adj] {hT : T.IsTree}
      {u_cap : Sym2 V → ℕ} {P : Finset ι} {s t : ι → V}
      {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
      (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
      (hP : IsLeafPathSystem T P s t)
      (hbins : IsValidLeafBinning T hT u_cap P s t bins)
      (hint : T.internalNodes.card ≤ 1) :
      TenColorReductionTerminatesIn 0 T hT u_cap P s t bins
  | step {k : ℕ} {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      {T₁ : SimpleGraph V₁} [DecidableRel T₁.Adj] {hT₁ : T₁.IsTree}
      {u₁ : Sym2 V₁ → ℕ} {P₁ : Finset ι} {s₁ t₁ : ι → V₁}
      {bins₁ : ∀ a : V₁, Finpartition (pathsEndingAt P₁ s₁ t₁ a)}
      {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] {hT₂ : T₂.IsTree}
      {u₂ : Sym2 V₂ → ℕ} {P₂ : Finset ι} {s₂ t₂ : ι → V₂}
      {bins₂ : ∀ a : V₂, Finpartition (pathsEndingAt P₂ s₂ t₂ a)}
      (hstep : IsTenColorReductionStep T₁ hT₁ u₁ P₁ s₁ t₁ bins₁ T₂ hT₂ u₂ P₂ s₂ t₂ bins₂)
      (hrest : TenColorReductionTerminatesIn k T₂ hT₂ u₂ P₂ s₂ t₂ bins₂) :
      TenColorReductionTerminatesIn (k + 1) T₁ hT₁ u₁ P₁ s₁ t₁ bins₁

private theorem tenColorReduction_steps_le_aux {ι : Type v} [DecidableEq ι] (k : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
      {hT : T.IsTree} {u_cap : Sym2 V → ℕ} {P : Finset ι} {s t : ι → V}
      {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)},
      TenColorReductionTerminatesIn k T hT u_cap P s t bins →
      k ≤ T.edgeFinset.card + ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length ∧
        k ≤ T.edgeFinset.card * (P.card + 1) ∧
        ∃ col : ι → Fin 10,
          RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col := by
  induction k with
  | zero =>
    intro V _ _ T _ hT u_cap P s t bins hchain
    cases hchain with
    | base _ hP hbins hint =>
      obtain ⟨hbins_six, hbins_cap, -⟩ := isValidLeafBinning_iff.mp hbins
      exact ⟨Nat.zero_le _, Nat.zero_le _,
        exists_tenColor_respectsLeafBins_of_card_internalNodes_le_one hT hint hP hbins_six
          hbins_cap⟩
  | succ k ih =>
    intro V₁ _ _ T₁ _ hT₁ u₁ P₁ s₁ t₁ bins₁ hchain
    cases hchain with
    | step hstep hrest =>
      obtain ⟨hk_meas, -, col₀, hresp₂, hvalid₂⟩ := ih hrest
      have hlt := tenColorMeasure_lt_of_isTenColorReductionStep hstep
      have hk_le : k + 1 ≤ T₁.edgeFinset.card + ∑ p ∈ P₁, (hT₁.uniquePath (s₁ p) (t₁ p)).length :=
        by omega
      have hmeas_le := tenColorMeasure_le hT₁ P₁ s₁ t₁
      rw [tenColorMeasure_def] at hmeas_le
      refine ⟨hk_le, hk_le.trans hmeas_le, ?_⟩
      cases hstep with
      | starContraction _ hP₁ hbins₁ v w hv hw hadj hleaves hcase φ hT_adj hu_eq hP_eq hs_eq
          ht_eq _ hbins_card hbins_ne hbins_coarsen =>
        exact (starStep_measure_and_props hP₁ hbins₁ _ hv hw hadj hleaves hcase φ hT_adj hu_eq
          hP_eq hs_eq ht_eq hbins_card hbins_ne hbins_coarsen).2 col₀ hresp₂ hvalid₂
      | oneBinMove hu₁ hP₁ hbins₁ v w a hv hw hadj hleaves hu_vw ha B hB hB5 φ hT_adj hu_eq
          hP_eq hs_eq ht_eq hbins_none hbins_a hbins_ne =>
        exact ⟨col₀, (moveStep_measure_and_restore hu₁ hP₁ hbins₁ _ hv hw hadj hleaves hu_vw ha hB
          hB5 φ hT_adj hu_eq hP_eq hs_eq ht_eq hbins_none hbins_a hbins_ne).2 col₀ hresp₂ hvalid₂⟩

/-- Any `k`-step `TenColorReductionTerminatesIn` chain implies `k ≤ tenColorMeasure ≤ m * (p + 1)`
and produces a valid 10-coloring `col : ι → Fin 10`. -/
theorem tenColorReduction_steps_le {ι : Type v} [DecidableEq ι] {k : ℕ}
    {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {hT : T.IsTree} {u_cap : Sym2 V → ℕ} {P : Finset ι} {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hchain : TenColorReductionTerminatesIn k T hT u_cap P s t bins) :
    k ≤ T.edgeFinset.card + ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length ∧
      k ≤ T.edgeFinset.card * (P.card + 1) ∧
      ∃ col : ι → Fin 10, RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col :=
  tenColorReduction_steps_le_aux k hchain

private theorem exists_tenColorReduction_aux {ι : Type v} [DecidableEq ι] (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
      (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (_hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
      (P : Finset ι) (s t : ι → V) (_hP : IsLeafPathSystem T P s t)
      (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
      (_hbins : IsValidLeafBinning T hT u_cap P s t bins),
      tenColorMeasure hT P s t = n →
      ∃ k : ℕ, TenColorReductionTerminatesIn k T hT u_cap P s t bins := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ T _ hT u_cap hu P s t hP bins hbins hn
    obtain ⟨hbins_six, hbins_cap, hbins_int⟩ := isValidLeafBinning_iff.mp hbins
    by_cases hle1 : T.internalNodes.card ≤ 1
    · exact ⟨0, TenColorReductionTerminatesIn.base hu hP hbins hle1⟩
    · obtain ⟨v, w, hv, hw, hadj, hleaves⟩ := exists_attachedStar_starLeaves hT (by omega)
      have hu_vw : 1 ≤ u_cap s(v, w) := hu s(v, w) (T.mem_edgeSet.mpr hadj)
      by_cases hcond :
          (∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
            (B ∩ crossingPaths T v w P s t).card ≤ 4) ∨ u_cap s(v, w) = 1
      · obtain ⟨bins', hbins', hparts_card, hparts_ne, hcoarsen⟩ :=
          exists_contractStar_validLeafBinning hT hv hw hadj hleaves hu_vw hP bins hbins
        let hT' := hT.isTree_contractStar hadj hleaves
        have hP' := isLeafPathSystem_survivingPaths hT hv hadj hleaves hP
        have hlt : tenColorMeasure hT' (survivingPaths T v w P s t)
            (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) < n :=
          hn ▸ tenColorMeasure_contractStar_lt hT hv hadj hleaves hP
        obtain ⟨k, hk⟩ := ih _ hlt hT' (one_le_contractCap hu)
          (survivingPaths T v w P s t) (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) hP' bins'
          hbins' rfl
        have hbins'_six := (isValidLeafBinning_iff.mp hbins').1
        have hv₀_leaf : (⟨v, T.self_mem_contractStarVerts v w⟩ : T.contractStarVerts v w) ∈
            (T.contractStar v w).leaves :=
          (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inl rfl)
        have hcond' : (∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
            (B ∩ P.filter fun p ↦ (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
              (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)).card ≤ 4) ∨ u_cap s(v, w) = 1 :=
          by simpa only [crossingPaths_def] using hcond
        have hcoarsen' : ∀ x ∈ T.starLeaves v w, ∀ B ∈ (bins x).parts,
            (B ∩ P.filter fun p ↦ (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
              (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)).Nonempty →
            ∃ C ∈ (bins' ((Equiv.refl _).symm ⟨v, T.self_mem_contractStarVerts v w⟩)).parts,
              B ∩ (P.filter fun p ↦ (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
                (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)) ⊆ C := by
          simpa only [Equiv.refl_symm, Equiv.refl_apply, crossingPaths_def] using hcoarsen
        have hstep := IsTenColorReductionStep.starContraction
          (hT₂ := hT') (u₂ := contractCap T v w u_cap) hu hP hbins v w hv hw hadj hleaves
          hcond' (Equiv.refl _) (fun _ _ ↦ Iff.rfl)
          (fun e ↦ by rw [contractCap_apply, Sym2.map_map]; simp)
          (survivingPaths_def T v w P s t)
          (fun p ↦ by rw [Function.comp_apply, contractEnd_def]; rfl)
          (fun p ↦ by rw [Function.comp_apply, contractEnd_def]; rfl)
          (fun C hC ↦ hbins'_six _ hv₀_leaf C hC) hparts_card
          (fun z hz ↦ hparts_ne z hz) hcoarsen'
        exact ⟨k + 1, TenColorReductionTerminatesIn.step hstep hk⟩
      · push Not at hcond
        obtain ⟨hfour, hu1⟩ := hcond
        obtain ⟨a, ha, B, hB, hB5⟩ := hfour
        have hu2 : 2 ≤ u_cap s(v, w) := by omega
        obtain ⟨hu', hP', hbins', hmeas, -⟩ :=
          oneBinMove_concrete_spec.{_, _, 0} hT hv hw hadj hleaves hu hu2 hP hbins ha hB hB5
        have haw : a ≠ w := (T.mem_starLeaves_iff.mp ha).1
        have hav : T.Adj a v := ((T.mem_starLeaves_iff.mp ha).2).symm
        set delA := decide (u_cap s(a, v) = 1)
        let hT' := isTree_moveTree (delA := delA) hT (fun _ ↦ ⟨hleaves a ha, haw.symm⟩)
        have hlt : tenColorMeasure hT' P (moveSrc a delA B s) (moveDst a delA B t) < n := by omega
        obtain ⟨k, hk⟩ := ih _ hlt hT' hu' P _ _ hP' _ hbins' rfl
        have hdel_eq : delA = true → pathsEndingAt P s t a = B :=
          delA_true_imp_pathsEndingAt_eq (hleaves a ha) hav hbins_cap hB
        have hB5' : 5 ≤ (B ∩ P.filter fun p ↦
            (s p ∈ T.starLeaves v w ∧ t p ∉ T.starLeaves v w) ∨
            (s p ∉ T.starLeaves v w ∧ t p ∈ T.starLeaves v w)).card := by
          rw [← crossingPaths_def]
          omega
        let φ₁ : MoveVertex V a delA ≃
            {x : Option V // x = some a → decide (u_cap s(a, v) = 1) = false} :=
          ⟨fun z ↦ ⟨z.1, z.2⟩, fun z ↦ ⟨z.1, z.2⟩,
            fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
        have hstep := IsTenColorReductionStep.oneBinMove
          (hT₂ := hT') (u₂ := moveCap a v w delA u_cap) (s₂ := moveSrc a delA B s)
          (t₂ := moveDst a delA B t) (bins₂ := moveBins bins hB hdel_eq)
          hu hP hbins v w a hv hw hadj hleaves hu2 ha B hB hB5' φ₁
          (fun x y ↦ moveTree_adj_def T a w delA x y)
          (fun z₁ z₂ ↦ (match_eq_moveCap delA haw hav.ne.symm u_cap z₁ z₂).symm) rfl
          (fun p ↦ by change (moveSrc a delA B s p).1 = _; rw [moveSrc_apply, moveEnd_val_ite])
          (fun p ↦ by change (moveDst a delA B t p).1 = _; rw [moveDst_apply, moveEnd_val_ite])
          (by
            have hzeq : φ₁.symm ⟨none, by simp⟩ = moveNewLeaf V a delA :=
              Subtype.ext (moveNewLeaf_val V a delA).symm
            rw [hzeq, moveBins_parts_moveNewLeaf])
          (fun hdel ↦ by
            have hzeq : φ₁.symm ⟨some a, fun _ ↦ hdel⟩ =
                moveLift a delA (x := a) (Or.inr hdel) :=
              Subtype.ext (moveLift_val a delA _).symm
            rw [hzeq, moveBins_parts_moveA hdel])
          (fun x hx ↦ by
            have hzeq : φ₁.symm ⟨some x, fun h ↦ absurd (Option.some.inj h) hx⟩ =
                moveLift a delA (Or.inl hx) :=
              Subtype.ext (moveLift_val a delA _).symm
            rw [hzeq, moveBins_parts_moveLift_of_ne bins hB hdel_eq hx])
        exact ⟨k + 1, TenColorReductionTerminatesIn.step hstep hk⟩

/-- Explicit polynomial step bound for the 10-coloring recursion (`sec:ten-colors`): starting from
any valid leaf-binning instance `(T, u_cap, P, s, t, bins)` with `m = T.edgeFinset.card` edges and
`p = P.card` paths, the star-contraction / one-bin-move recursion terminates at a star or
single-edge tree in `k ≤ m * (p + 1)` steps, yielding a 10-coloring `col : ι → Fin 10` satisfying
`RespectsLeafBins` and `IsValidPathColoring`. -/
theorem exists_tenColor_step_bound {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u_cap : Sym2 V → ℕ}
    (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e) (P : Finset ι) [DecidableEq ι] (s t : ι → V)
    (hP : IsLeafPathSystem T P s t)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (hbins : IsValidLeafBinning T hT u_cap P s t bins) :
    ∃ (k : ℕ) (col : ι → Fin 10),
      k ≤ T.edgeFinset.card * (P.card + 1) ∧
      TenColorReductionTerminatesIn k T hT u_cap P s t bins ∧
      RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col := by
  obtain ⟨k, hchain⟩ := exists_tenColorReduction_aux (tenColorMeasure hT P s t) hT hu P s t hP bins
    hbins rfl
  obtain ⟨-, hk_le, col, hresp, hvalid⟩ := tenColorReduction_steps_le hchain
  exact ⟨k, col, hk_le, hchain, hresp, hvalid⟩

end StepBound

end Papers.arxiv_2609_07949
