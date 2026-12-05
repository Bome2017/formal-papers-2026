/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import PaperLib.Combinatorics.Digraph.DegreeSequence
public import PaperLib.Combinatorics.GaleRyser.DropIndices

/-!
# Bipartite and Directed Degree Sequence Foundations

Foundational definitions and graphicality characterizations for bipartite graphs on disjoint vertex
classes `(U, W)`, `{0, 1}`-valued biadjacency matrices, bidegree sequences, Gale--Ryser and
Zverovich--Zverovich criteria, and directed degree sequences via Berger's theorem.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- **Bipartite graphs on `(U, W)` and biadjacency matrices**: `IsBipartiteOn`, `leftDeg`,
  `rightDeg`, `bidegree`, `toBiadjMatrix`, `ofBiadjMatrix`, `bipartiteEquivZeroOneMatrix`,
  `relabelBipartite`.
- **Bidegree sequences, realizations, Gale--Ryser, and Zverovich--Zverovich**: `IsBisequence`,
  `IsBidegreeSeq`, `bipartiteRealizations`, `IsBipartiteGraphic`,
  `isBipartiteGraphic_iff_galeRyser`, `isBipartiteGraphic_iff_zverovich`.
- **Directed degree sequences and Berger's characterization**: `IsNoIsolatedDigraph`,
  `IsDirectedDegreeSeq`, `isDigraphic_iff_berger_drop`,
  `bergerSum_eq_sum_min_sub_card`, `isDigraphic_of_antitone_rearrangement`,
  `berger_antitone_rearrangement_not_necessary_fin3`.

## Source correspondence

- `paper2-arXiv.tex`, `\label{sec:def}`:
  - `\label{sec:bipart}`: `IsBipartiteOn`, `leftDeg`, `rightDeg`, `bidegree`, `IsBisequence`,
    `IsBidegreeSeq`, `bipartiteRealizations`, `IsBipartiteGraphic`.
  - `\label{th:ZZ1}`, `\label{eq:ZZ}`: `isBipartiteGraphic_iff_galeRyser`,
    `isBipartiteGraphic_iff_galeRyser_of_sum_eq`.
  - `\label{th:ZZ2}`: `isBipartiteGraphic_iff_zverovich`,
    `isBipartiteGraphic_iff_zverovich_of_sum_eq`.
  - `\label{sec:direct}`, `\label{th:berger}`, `\label{eq:Berger}`, `\label{rem:berger_order}`:
    `IsNoIsolatedDigraph`, `IsDirectedDegreeSeq`, `isDigraphic_iff_berger_drop`,
    `bergerSum_eq_sum_min_sub_card`, `isDigraphic_of_antitone_rearrangement`,
    `berger_antitone_rearrangement_not_necessary_fin3`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph
/-! ### 1. Bipartite Graphs on Disjoint Classes `(U, W)` and Biadjacency Matrices -/

section BipartiteCarrier
variable {U W U' W' : Type*}

/-- A simple graph `G` on `U ⊕ W` is *bipartite on `(U, W)`* if every edge connects `U` to `W`,
i.e., `G ≤ completeBipartiteGraph U W`. -/
def IsBipartiteOn (G : SimpleGraph (U ⊕ W)) : Prop := G ≤ completeBipartiteGraph U W
lemma isBipartiteOn_def (G : SimpleGraph (U ⊕ W)) :
    IsBipartiteOn G ↔ G ≤ completeBipartiteGraph U W := Iff.rfl

/-- Characterization of `IsBipartiteOn` by absence of edges within `U` and within `W`. -/
@[grind =] theorem isBipartiteOn_iff (G : SimpleGraph (U ⊕ W)) :
    IsBipartiteOn G ↔
      (∀ u u' : U, ¬ G.Adj (.inl u) (.inl u')) ∧ ∀ w w' : W, ¬ G.Adj (.inr w) (.inr w') := by
  refine ⟨fun hG ↦ ⟨fun u u' h ↦ by have hc := hG h; simp at hc,
    fun w w' h ↦ by have hc := hG h; simp at hc⟩, fun ⟨hU, hW⟩ x y hadj ↦ ?_⟩
  cases x with
  | inl u => cases y with | inl u' => exact (hU u u' hadj).elim | inr _ => simp
  | inr w => cases y with | inl _ => simp | inr w' => exact (hW w w' hadj).elim

theorem IsBipartiteOn.not_adj_inl {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G) (u u' : U) :
    ¬ G.Adj (.inl u) (.inl u') := (isBipartiteOn_iff G).mp hG |>.1 u u'
theorem IsBipartiteOn.not_adj_inr {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G) (w w' : W) :
    ¬ G.Adj (.inr w) (.inr w') := (isBipartiteOn_iff G).mp hG |>.2 w w'
theorem IsBipartiteOn.mono {G₁ G₂ : SimpleGraph (U ⊕ W)} (hle : G₁ ≤ G₂) (hG₂ : IsBipartiteOn G₂) :
    IsBipartiteOn G₁ := hle.trans hG₂
@[simp] theorem isBipartiteOn_bot : IsBipartiteOn (⊥ : SimpleGraph (U ⊕ W)) := bot_le
@[simp] theorem isBipartiteOn_completeBipartiteGraph :
    IsBipartiteOn (completeBipartiteGraph U W) := le_rfl

/-- Degree of a left-class vertex `u : U` across `W`, defined without decidability assumptions as
`{w : W | G.Adj (.inl u) (.inr w)}.ncard`. -/
noncomputable def leftDeg (G : SimpleGraph (U ⊕ W)) (u : U) : ℕ :=
  {w : W | G.Adj (.inl u) (.inr w)}.ncard

/-- Degree of a right-class vertex `w : W` across `U`, defined without decidability assumptions as
`{u : U | G.Adj (.inl u) (.inr w)}.ncard`. -/
noncomputable def rightDeg (G : SimpleGraph (U ⊕ W)) (w : W) : ℕ :=
  {u : U | G.Adj (.inl u) (.inr w)}.ncard

/-- The ordered pair `(leftDeg G, rightDeg G)` of degree functions on `(U, W)`. -/
noncomputable def bidegree (G : SimpleGraph (U ⊕ W)) : (U → ℕ) × (W → ℕ) :=
  (leftDeg G, rightDeg G)

lemma leftDeg_def (G : SimpleGraph (U ⊕ W)) (u : U) :
    leftDeg G u = {w : W | G.Adj (.inl u) (.inr w)}.ncard := rfl
lemma rightDeg_def (G : SimpleGraph (U ⊕ W)) (w : W) :
    rightDeg G w = {u : U | G.Adj (.inl u) (.inr w)}.ncard := rfl
lemma bidegree_def (G : SimpleGraph (U ⊕ W)) : bidegree G = (leftDeg G, rightDeg G) := rfl
@[simp, grind =] theorem bidegree_fst (G : SimpleGraph (U ⊕ W)) : (bidegree G).1 = leftDeg G := rfl
@[simp, grind =] theorem bidegree_snd (G : SimpleGraph (U ⊕ W)) : (bidegree G).2 = rightDeg G := rfl
@[simp] theorem leftDeg_bot (u : U) : leftDeg (⊥ : SimpleGraph (U ⊕ W)) u = 0 := by simp [leftDeg]
@[simp] theorem rightDeg_bot (w : W) : rightDeg (⊥ : SimpleGraph (U ⊕ W)) w = 0 := by
  simp [rightDeg]

/-- Filter-cardinality formula for `leftDeg` on a finite right class `W`. -/
theorem leftDeg_eq_card_filter [Fintype W] (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj] (u : U) :
    leftDeg G u = #(univ.filter fun w : W ↦ G.Adj (.inl u) (.inr w)) := by
  rw [leftDeg_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp
/-- Filter-cardinality formula for `rightDeg` on a finite left class `U`. -/
theorem rightDeg_eq_card_filter [Fintype U] (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj]
    (w : W) : rightDeg G w = #(univ.filter fun u : U ↦ G.Adj (.inl u) (.inr w)) := by
  rw [rightDeg_def, ← Set.ncard_coe_finset]; congr 1; ext u; simp
/-- Every left-class degree in `G` is bounded by `Fintype.card W`. -/
theorem leftDeg_le_card [Fintype W] (G : SimpleGraph (U ⊕ W)) (u : U) :
    leftDeg G u ≤ Fintype.card W := by
  classical rw [leftDeg_eq_card_filter]; exact Finset.card_filter_le _ _
/-- Every right-class degree in `G` is bounded by `Fintype.card U`. -/
theorem rightDeg_le_card [Fintype U] (G : SimpleGraph (U ⊕ W)) (w : W) :
    rightDeg G w ≤ Fintype.card U := by
  classical rw [rightDeg_eq_card_filter]; exact Finset.card_filter_le _ _

/-- Handshaking across `(U, W)`: `∑ u, leftDeg G u = ∑ w, rightDeg G w`. -/
theorem sum_leftDeg_eq_sum_rightDeg [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W)) :
    ∑ u : U, leftDeg G u = ∑ w : W, rightDeg G w := by
  classical
  calc
    ∑ u : U, leftDeg G u
      = ∑ u : U, ∑ w : W, (if G.Adj (.inl u) (.inr w) then 1 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [leftDeg_eq_card_filter, Finset.card_filter]
    _ = ∑ w : W, ∑ u : U, (if G.Adj (.inl u) (.inr w) then 1 else 0) := Finset.sum_comm
    _ = ∑ w : W, rightDeg G w :=
        Finset.sum_congr rfl fun w _ ↦ by rw [rightDeg_eq_card_filter, Finset.card_filter]

/-- For `IsBipartiteOn G`, `G.neighborSet (.inl u)` is `Sum.inr '' {w | G.Adj (.inl u) (.inr w)}`.
-/
theorem IsBipartiteOn.neighborSet_inl_eq {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G) (u : U) :
    G.neighborSet (.inl u) = Sum.inr '' {w : W | G.Adj (.inl u) (.inr w)} := by
  ext x; cases x with
  | inl u' => simp [hG.not_adj_inl u u']
  | inr w => simp [SimpleGraph.mem_neighborSet]
/-- For `IsBipartiteOn G`, `G.neighborSet (.inr w)` is `Sum.inl '' {u | G.Adj (.inl u) (.inr w)}`.
-/
theorem IsBipartiteOn.neighborSet_inr_eq {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G) (w : W) :
    G.neighborSet (.inr w) = Sum.inl '' {u : U | G.Adj (.inl u) (.inr w)} := by
  ext x; cases x with
  | inl u => simp [SimpleGraph.mem_neighborSet, G.adj_comm]
  | inr w' => simp [hG.not_adj_inr w w']
/-- For `IsBipartiteOn G`, `(G.neighborSet (.inl u)).ncard` agrees with `leftDeg G u`. -/
theorem IsBipartiteOn.ncard_neighborSet_inl {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G)
    (u : U) : (G.neighborSet (.inl u)).ncard = leftDeg G u := by
  rw [hG.neighborSet_inl_eq, Set.ncard_image_of_injective _ Sum.inr_injective, leftDeg_def]
/-- For `IsBipartiteOn G`, `(G.neighborSet (.inr w)).ncard` agrees with `rightDeg G w`. -/
theorem IsBipartiteOn.ncard_neighborSet_inr {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G)
    (w : W) : (G.neighborSet (.inr w)).ncard = rightDeg G w := by
  rw [hG.neighborSet_inr_eq, Set.ncard_image_of_injective _ Sum.inl_injective, rightDeg_def]
/-- On finite vertex classes, `G.degree (.inl u) = leftDeg G u` for `IsBipartiteOn G`. -/
theorem IsBipartiteOn.degree_inl [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    [DecidableRel G.Adj] (hG : IsBipartiteOn G) (u : U) : G.degree (.inl u) = leftDeg G u := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  exact hG.ncard_neighborSet_inl u
/-- On finite vertex classes, `G.degree (.inr w) = rightDeg G w` for `IsBipartiteOn G`. -/
theorem IsBipartiteOn.degree_inr [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    [DecidableRel G.Adj] (hG : IsBipartiteOn G) (w : W) : G.degree (.inr w) = rightDeg G w := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  exact hG.ncard_neighborSet_inr w

/-- The `{0, 1}`-valued biadjacency matrix of `G : SimpleGraph (U ⊕ W)` on `U × W`. -/
noncomputable def toBiadjMatrix (G : SimpleGraph (U ⊕ W)) : Matrix U W ℕ := by
  classical exact Matrix.of fun u w ↦ if G.Adj (.inl u) (.inr w) then 1 else 0

/-- The bipartite simple graph on `U ⊕ W` associated to `A : Matrix U W ℕ`, placing an edge between
`.inl u` and `.inr w` precisely when `A u w = 1`. -/
def ofBiadjMatrix (A : Matrix U W ℕ) : SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w => A u w = 1
    | .inr w, .inl u => A u w = 1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp] theorem toBiadjMatrix_eq_one_iff (G : SimpleGraph (U ⊕ W)) (u : U) (w : W) :
    toBiadjMatrix G u w = 1 ↔ G.Adj (.inl u) (.inr w) := by classical simp [toBiadjMatrix]
@[simp] theorem toBiadjMatrix_eq_zero_iff (G : SimpleGraph (U ⊕ W)) (u : U) (w : W) :
    toBiadjMatrix G u w = 0 ↔ ¬ G.Adj (.inl u) (.inr w) := by classical simp [toBiadjMatrix]

/-- The biadjacency matrix of any `G : SimpleGraph (U ⊕ W)` is `{0, 1}`-valued. -/
theorem isZeroOneValued_toBiadjMatrix (G : SimpleGraph (U ⊕ W)) :
    (toBiadjMatrix G).IsZeroOneValued := by
  classical intro u w; dsimp [toBiadjMatrix]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

@[simp] theorem rowSum_toBiadjMatrix [Fintype W] (G : SimpleGraph (U ⊕ W)) :
    (toBiadjMatrix G).rowSum = leftDeg G := by
  classical ext u; rw [Matrix.rowSum_apply, leftDeg_eq_card_filter, Finset.card_filter]; rfl
@[simp] theorem colSum_toBiadjMatrix [Fintype U] (G : SimpleGraph (U ⊕ W)) :
    (toBiadjMatrix G).colSum = rightDeg G := by
  classical ext w; rw [Matrix.colSum_apply, rightDeg_eq_card_filter, Finset.card_filter]; rfl
@[simp] theorem ofBiadjMatrix_adj_inl_inr (A : Matrix U W ℕ) (u : U) (w : W) :
    (ofBiadjMatrix A).Adj (.inl u) (.inr w) ↔ A u w = 1 := Iff.rfl
@[simp] theorem ofBiadjMatrix_adj_inr_inl (A : Matrix U W ℕ) (w : W) (u : U) :
    (ofBiadjMatrix A).Adj (.inr w) (.inl u) ↔ A u w = 1 := Iff.rfl
@[simp] theorem not_ofBiadjMatrix_adj_inl_inl (A : Matrix U W ℕ) (u u' : U) :
    ¬ (ofBiadjMatrix A).Adj (.inl u) (.inl u') := id
@[simp] theorem not_ofBiadjMatrix_adj_inr_inr (A : Matrix U W ℕ) (w w' : W) :
    ¬ (ofBiadjMatrix A).Adj (.inr w) (.inr w') := id
@[simp] theorem isBipartiteOn_ofBiadjMatrix (A : Matrix U W ℕ) : IsBipartiteOn (ofBiadjMatrix A) :=
  (isBipartiteOn_iff _).mpr ⟨not_ofBiadjMatrix_adj_inl_inl A, not_ofBiadjMatrix_adj_inr_inr A⟩

/-- Reconstructing a bipartite graph from its biadjacency matrix is the identity. -/
theorem ofBiadjMatrix_toBiadjMatrix {G : SimpleGraph (U ⊕ W)} (hG : IsBipartiteOn G) :
    ofBiadjMatrix (toBiadjMatrix G) = G := by
  ext x y; cases x with
  | inl u => cases y with | inl u' => simp [hG.not_adj_inl u u'] | inr _ => simp
  | inr w => cases y with | inl _ => simp [G.adj_comm] | inr w' => simp [hG.not_adj_inr w w']

/-- Taking the biadjacency matrix of `ofBiadjMatrix A` recovers any `{0, 1}`-valued matrix `A`. -/
theorem toBiadjMatrix_ofBiadjMatrix {A : Matrix U W ℕ} (hA : A.IsZeroOneValued) :
    toBiadjMatrix (ofBiadjMatrix A) = A := by
  classical ext u w; rcases hA u w with h0 | h1 <;> simp [toBiadjMatrix, *]

theorem leftDeg_ofBiadjMatrix [Fintype W] {A : Matrix U W ℕ} (hA : A.IsZeroOneValued) :
    leftDeg (ofBiadjMatrix A) = A.rowSum := by
  rw [← rowSum_toBiadjMatrix, toBiadjMatrix_ofBiadjMatrix hA]
theorem rightDeg_ofBiadjMatrix [Fintype U] {A : Matrix U W ℕ} (hA : A.IsZeroOneValued) :
    rightDeg (ofBiadjMatrix A) = A.colSum := by
  rw [← colSum_toBiadjMatrix, toBiadjMatrix_ofBiadjMatrix hA]

/-- Explicit bijection between simple bipartite graphs on `(U, W)` and `{0, 1}`-valued `U × W`
matrices over `ℕ`. -/
noncomputable def bipartiteEquivZeroOneMatrix (U W : Type*) :
    {G : SimpleGraph (U ⊕ W) // IsBipartiteOn G} ≃ {A : Matrix U W ℕ // A.IsZeroOneValued} where
  toFun G := ⟨toBiadjMatrix G.1, isZeroOneValued_toBiadjMatrix G.1⟩
  invFun A := ⟨ofBiadjMatrix A.1, isBipartiteOn_ofBiadjMatrix A.1⟩
  left_inv G := Subtype.ext (ofBiadjMatrix_toBiadjMatrix G.2)
  right_inv A := Subtype.ext (toBiadjMatrix_ofBiadjMatrix A.2)

@[simp] theorem bipartiteEquivZeroOneMatrix_apply
    (G : {G : SimpleGraph (U ⊕ W) // IsBipartiteOn G}) :
    (bipartiteEquivZeroOneMatrix U W G).1 = toBiadjMatrix G.1 := rfl
@[simp] theorem bipartiteEquivZeroOneMatrix_symm_apply
    (A : {A : Matrix U W ℕ // A.IsZeroOneValued}) :
    ((bipartiteEquivZeroOneMatrix U W).symm A).1 = ofBiadjMatrix A.1 := rfl

/-- Relabeling of a simple graph on `U ⊕ W` along equivalences `eU : U' ≃ U` and `eW : W' ≃ W`. -/
def relabelBipartite (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W)) :
    SimpleGraph (U' ⊕ W') := G.comap (Equiv.sumCongr eU eW)

@[simp] theorem relabelBipartite_adj_inl_inr (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W))
    (u' : U') (w' : W') :
    (relabelBipartite eU eW G).Adj (.inl u') (.inr w') ↔ G.Adj (.inl (eU u')) (.inr (eW w')) :=
  Iff.rfl
@[simp] theorem relabelBipartite_symm_apply (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W)) :
    relabelBipartite eU.symm eW.symm (relabelBipartite eU eW G) = G := by
  ext x y; cases x <;> cases y <;> simp [relabelBipartite]
@[simp] theorem relabelBipartite_apply_symm (eU : U' ≃ U) (eW : W' ≃ W)
    (G' : SimpleGraph (U' ⊕ W')) :
    relabelBipartite eU eW (relabelBipartite eU.symm eW.symm G') = G' := by
  ext x y; cases x <;> cases y <;> simp [relabelBipartite]
@[simp] theorem isBipartiteOn_relabelBipartite_iff (eU : U' ≃ U) (eW : W' ≃ W)
    (G : SimpleGraph (U ⊕ W)) : IsBipartiteOn (relabelBipartite eU eW G) ↔ IsBipartiteOn G := by
  simp only [isBipartiteOn_iff, relabelBipartite, SimpleGraph.comap_adj, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr]
  exact ⟨fun ⟨hU, hW⟩ ↦ ⟨fun u u' h ↦ hU (eU.symm u) (eU.symm u') (by simpa using h),
      fun w w' h ↦ hW (eW.symm w) (eW.symm w') (by simpa using h)⟩,
    fun ⟨hU, hW⟩ ↦ ⟨fun u' u'' ↦ hU (eU u') (eU u''), fun w' w'' ↦ hW (eW w') (eW w'')⟩⟩
@[simp] theorem leftDeg_relabelBipartite (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W)) :
    leftDeg (relabelBipartite eU eW G) = leftDeg G ∘ eU := by
  ext u'; simp only [Function.comp_apply, leftDeg_def, relabelBipartite_adj_inl_inr]
  have heq : {w' : W' | G.Adj (.inl (eU u')) (.inr (eW w'))} =
      eW.symm '' {w : W | G.Adj (.inl (eU u')) (.inr w)} := by
    ext w'; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨eW w', h, eW.symm_apply_apply w'⟩, fun ⟨w, hw, hw'⟩ ↦ hw' ▸ by simpa using hw⟩
  rw [heq, Set.ncard_image_of_injective _ eW.symm.injective]
@[simp] theorem rightDeg_relabelBipartite (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W)) :
    rightDeg (relabelBipartite eU eW G) = rightDeg G ∘ eW := by
  ext w'; simp only [Function.comp_apply, rightDeg_def, relabelBipartite_adj_inl_inr]
  have heq : {u' : U' | G.Adj (.inl (eU u')) (.inr (eW w'))} =
      eU.symm '' {u : U | G.Adj (.inl u) (.inr (eW w'))} := by
    ext u'; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨eU u', h, eU.symm_apply_apply u'⟩, fun ⟨u, hu, hu'⟩ ↦ hu' ▸ by simpa using hu⟩
  rw [heq, Set.ncard_image_of_injective _ eU.symm.injective]

end BipartiteCarrier

/-! ### 2. Bisequences, Bidegree Sequences, Realizations, and Gale--Ryser / Zverovich--Zverovich -/

section BipartiteDegreeSequences

/-- An `(n, m)`-*bisequence* is an ordered pair `(C, D)` of positive integer sequences of lengths
`n` and `m`. -/
def IsBisequence {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) : Prop :=
  (∀ i, 1 ≤ C i) ∧ ∀ j, 1 ≤ D j
lemma isBisequence_def {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) :
    IsBisequence C D ↔ (∀ i, 1 ≤ C i) ∧ ∀ j, 1 ≤ D j := Iff.rfl
@[grind =] theorem isBisequence_iff {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) :
    IsBisequence C D ↔ (∀ i, 1 ≤ C i) ∧ ∀ j, 1 ≤ D j := Iff.rfl
/-- An `(n, m)`-*bidegree sequence* is a pair `(C, D)` satisfying `1 ≤ C i ≤ m`, `1 ≤ D j ≤ n`,
and `∑ i, C i = ∑ j, D j`. -/
def IsBidegreeSeq {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) : Prop :=
  (∀ i, 1 ≤ C i ∧ C i ≤ m) ∧ (∀ j, 1 ≤ D j ∧ D j ≤ n) ∧ ∑ i, C i = ∑ j, D j
lemma isBidegreeSeq_def {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) :
    IsBidegreeSeq C D ↔
      (∀ i, 1 ≤ C i ∧ C i ≤ m) ∧ (∀ j, 1 ≤ D j ∧ D j ≤ n) ∧ ∑ i, C i = ∑ j, D j := Iff.rfl
@[grind =] theorem isBidegreeSeq_iff {n m : ℕ} (C : Fin n → ℕ) (D : Fin m → ℕ) :
    IsBidegreeSeq C D ↔
      (∀ i, 1 ≤ C i ∧ C i ≤ m) ∧ (∀ j, 1 ≤ D j ∧ D j ≤ n) ∧ ∑ i, C i = ∑ j, D j := Iff.rfl
theorem IsBidegreeSeq.isBisequence {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (h : IsBidegreeSeq C D) : IsBisequence C D := ⟨fun i ↦ (h.1 i).1, fun j ↦ (h.2.1 j).1⟩
theorem IsBidegreeSeq.sum_eq {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ} (h : IsBidegreeSeq C D) :
    ∑ i, C i = ∑ j, D j := h.2.2
/-- The set `𝒢(C, D)` of all labeled simple bipartite realizations of `(C, D)` on `(U, W)`. -/
def bipartiteRealizations {U W : Type*} (C : U → ℕ) (D : W → ℕ) : Set (SimpleGraph (U ⊕ W)) :=
  {G | IsBipartiteOn G ∧ leftDeg G = C ∧ rightDeg G = D}
/-- A degree pair `(C, D)` on `(U, W)` is *bipartite graphic* if `bipartiteRealizations C D` is
nonempty. -/
def IsBipartiteGraphic {U W : Type*} (C : U → ℕ) (D : W → ℕ) : Prop :=
  (bipartiteRealizations C D).Nonempty
lemma bipartiteRealizations_def {U W : Type*} (C : U → ℕ) (D : W → ℕ) :
    bipartiteRealizations C D = {G | IsBipartiteOn G ∧ leftDeg G = C ∧ rightDeg G = D} := rfl
@[simp, grind =] theorem mem_bipartiteRealizations_iff {U W : Type*} {C : U → ℕ} {D : W → ℕ}
    {G : SimpleGraph (U ⊕ W)} :
    G ∈ bipartiteRealizations C D ↔ IsBipartiteOn G ∧ leftDeg G = C ∧ rightDeg G = D := Iff.rfl
lemma isBipartiteGraphic_def {U W : Type*} (C : U → ℕ) (D : W → ℕ) :
    IsBipartiteGraphic C D ↔ (bipartiteRealizations C D).Nonempty := Iff.rfl
theorem isBipartiteGraphic_iff {U W : Type*} (C : U → ℕ) (D : W → ℕ) :
    IsBipartiteGraphic C D ↔ ∃ G : SimpleGraph (U ⊕ W),
      IsBipartiteOn G ∧ leftDeg G = C ∧ rightDeg G = D := Iff.rfl
/-- On finite vertex classes, the set of labeled bipartite realizations is finite. -/
theorem bipartiteRealizations_finite {U W : Type*} [Finite U] [Finite W]
    (C : U → ℕ) (D : W → ℕ) : (bipartiteRealizations C D).Finite := Set.toFinite _
/-- On finite vertex classes, `(bipartiteRealizations C D).ncard` is positive iff `(C, D)` is
bipartite graphic. -/
theorem ncard_bipartiteRealizations_pos_iff {U W : Type*} [Finite U] [Finite W]
    (C : U → ℕ) (D : W → ℕ) :
    0 < (bipartiteRealizations C D).ncard ↔ IsBipartiteGraphic C D :=
  Set.ncard_pos (bipartiteRealizations_finite C D)
theorem IsBipartiteGraphic.sum_eq {U W : Type*} [Fintype U] [Fintype W] {C : U → ℕ} {D : W → ℕ}
    (h : IsBipartiteGraphic C D) : ∑ u, C u = ∑ w, D w := by
  rcases h with ⟨G, _, rfl, rfl⟩; exact sum_leftDeg_eq_sum_rightDeg G
theorem IsBipartiteGraphic.le_card_right {U W : Type*} [Fintype W] {C : U → ℕ} {D : W → ℕ}
    (h : IsBipartiteGraphic C D) (u : U) : C u ≤ Fintype.card W := by
  rcases h with ⟨G, _, rfl, _⟩; exact leftDeg_le_card G u
theorem IsBipartiteGraphic.le_card_left {U W : Type*} [Fintype U] {C : U → ℕ} {D : W → ℕ}
    (h : IsBipartiteGraphic C D) (w : W) : D w ≤ Fintype.card U := by
  rcases h with ⟨G, _, _, rfl⟩; exact rightDeg_le_card G w

/-- Relabeling the two vertex classes preserves the number of labeled bipartite realizations. -/
theorem ncard_bipartiteRealizations_comp_equiv {U W U' W' : Type*} (eU : U' ≃ U) (eW : W' ≃ W)
    (C : U → ℕ) (D : W → ℕ) :
    (bipartiteRealizations (C ∘ eU) (D ∘ eW)).ncard = (bipartiteRealizations C D).ncard := by
  have himg : bipartiteRealizations (C ∘ eU) (D ∘ eW) =
      relabelBipartite eU eW '' bipartiteRealizations C D := by
    ext G'; simp only [mem_bipartiteRealizations_iff, Set.mem_image]
    refine ⟨fun ⟨hG', hC, hD⟩ ↦ ⟨relabelBipartite eU.symm eW.symm G',
      ⟨(isBipartiteOn_relabelBipartite_iff _ _ _).mpr hG',
        by ext u; simpa [leftDeg_relabelBipartite] using congrFun hC (eU.symm u),
        by ext w; simpa [rightDeg_relabelBipartite] using congrFun hD (eW.symm w)⟩,
      relabelBipartite_apply_symm eU eW G'⟩, ?_⟩
    rintro ⟨G, ⟨hG, rfl, rfl⟩, rfl⟩
    exact ⟨(isBipartiteOn_relabelBipartite_iff eU eW G).mpr hG,
      leftDeg_relabelBipartite eU eW G, rightDeg_relabelBipartite eU eW G⟩
  rw [himg, Set.ncard_image_of_injective]
  intro G₁ G₂ h; simpa using congrArg (relabelBipartite eU.symm eW.symm) h

/-- Being bipartite graphic is invariant under relabeling `U` and `W`. -/
@[simp, grind =] theorem isBipartiteGraphic_comp_equiv {U W U' W' : Type*}
    (eU : U' ≃ U) (eW : W' ≃ W) (C : U → ℕ) (D : W → ℕ) :
    IsBipartiteGraphic (C ∘ eU) (D ∘ eW) ↔ IsBipartiteGraphic C D := by
  refine ⟨fun ⟨G', hG', hC, hD⟩ ↦ ⟨relabelBipartite eU.symm eW.symm G',
    (isBipartiteOn_relabelBipartite_iff _ _ _).mpr hG',
    by ext u; simpa [leftDeg_relabelBipartite] using congrFun hC (eU.symm u),
    by ext w; simpa [rightDeg_relabelBipartite] using congrFun hD (eW.symm w)⟩, ?_⟩
  rintro ⟨G, hG, rfl, rfl⟩
  exact ⟨relabelBipartite eU eW G, (isBipartiteOn_relabelBipartite_iff eU eW G).mpr hG,
    leftDeg_relabelBipartite eU eW G, rightDeg_relabelBipartite eU eW G⟩

/-- Exchanging the two vertex classes swaps the left and right degree functions. -/
theorem IsBipartiteGraphic.symm {U W : Type*} {C : U → ℕ} {D : W → ℕ}
    (h : IsBipartiteGraphic C D) : IsBipartiteGraphic D C := by
  rcases h with ⟨G, hG, rfl, rfl⟩
  refine ⟨G.comap (Equiv.sumComm W U), (isBipartiteOn_iff _).mpr
    ⟨fun w w' hadj ↦ hG.not_adj_inr w w' hadj, fun u u' hadj ↦ hG.not_adj_inl u u' hadj⟩,
    by ext w; simp [leftDeg_def, rightDeg_def, G.adj_comm],
    by ext u; simp [leftDeg_def, rightDeg_def, G.adj_comm]⟩

theorem isBipartiteGraphic_comm {U W : Type*} (C : U → ℕ) (D : W → ℕ) :
    IsBipartiteGraphic D C ↔ IsBipartiteGraphic C D :=
  ⟨IsBipartiteGraphic.symm, IsBipartiteGraphic.symm⟩

/-- On finite vertex classes, `(C, D)` is bipartite graphic iff there exists a `{0, 1}`-valued
biadjacency matrix with row sums `C` and column sums `D`. -/
theorem isBipartiteGraphic_iff_exists_zeroOneMatrix {U W : Type*} [Fintype U] [Fintype W]
    (C : U → ℕ) (D : W → ℕ) :
    IsBipartiteGraphic C D ↔
      ∃ A : Matrix U W ℕ, A.IsZeroOneValued ∧ A.rowSum = C ∧ A.colSum = D :=
  ⟨by rintro ⟨G, _, rfl, rfl⟩; exact ⟨toBiadjMatrix G, isZeroOneValued_toBiadjMatrix G,
      rowSum_toBiadjMatrix G, colSum_toBiadjMatrix G⟩,
   by rintro ⟨A, hA, rfl, rfl⟩; exact ⟨ofBiadjMatrix A, isBipartiteOn_ofBiadjMatrix A,
      leftDeg_ofBiadjMatrix hA, rightDeg_ofBiadjMatrix hA⟩⟩

/-- **Gale--Ryser characterization (general equal-sum form)**: for non-increasing `C : Fin n → ℕ`
and `D : Fin m → ℕ` with equal total sums, `(C, D)` is bipartite graphic iff
`∑ i with i.1 < k, C i ≤ ∑ j, min (D j) k` holds for every `1 ≤ k ≤ n`. -/
theorem isBipartiteGraphic_iff_galeRyser_of_sum_eq {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hC : Antitone C) (hsum : ∑ i, C i = ∑ j, D j) :
    IsBipartiteGraphic C D ↔
      ∀ k, 1 ≤ k → k ≤ n → (∑ i : Fin n with i.1 < k, C i) ≤ ∑ j : Fin m, min (D j) k := by
  rw [isBipartiteGraphic_iff_exists_zeroOneMatrix,
    Matrix.exists_isZeroOneValued_antitone_iff_sum_min hC D]
  simp only [TauCeti.prefixSum_def, hsum, and_true]
/-- **Gale--Ryser characterization**: an `(n, m)`-bidegree sequence `(C, D)` with non-increasing
`C` is bipartite graphic iff `∑ i with i.1 < k, C i ≤ ∑ j, min (D j) k` for every `1 ≤ k ≤ n`. -/
theorem isBipartiteGraphic_iff_galeRyser {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hCD : IsBidegreeSeq C D) (hC : Antitone C) :
    IsBipartiteGraphic C D ↔
      ∀ k, 1 ≤ k → k ≤ n → (∑ i : Fin n with i.1 < k, C i) ≤ ∑ j : Fin m, min (D j) k :=
  isBipartiteGraphic_iff_galeRyser_of_sum_eq hC hCD.sum_eq
/-- **Zverovich--Zverovich drop-index characterization (general equal-sum form)**: for
non-increasing `C : Fin n → ℕ` and `D : Fin m → ℕ` with equal total sums, `(C, D)` is bipartite
graphic iff the Gale--Ryser inequality holds at every drop index `k` of `C`. -/
theorem isBipartiteGraphic_iff_zverovich_of_sum_eq {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hC : Antitone C) (hsum : ∑ i, C i = ∑ j, D j) :
    IsBipartiteGraphic C D ↔
      ∀ k, Matrix.IsDropIndex C k →
        (∑ i : Fin n with i.1 < k, C i) ≤ ∑ j : Fin m, min (D j) k := by
  rw [isBipartiteGraphic_iff_exists_zeroOneMatrix,
    Matrix.exists_isZeroOneValued_antitone_iff_drop_indices hC D]
  simp only [TauCeti.prefixSum_def, hsum, and_true]
/-- **Zverovich--Zverovich drop-index characterization**: an `(n, m)`-bidegree sequence `(C, D)`
with non-increasing `C` is bipartite graphic iff `∑ i with i.1 < k, C i ≤ ∑ j, min (D j) k` holds
at `k = n` (when `1 ≤ n`) and at every index `1 ≤ k < n` where `C ⟨k, _⟩ < C ⟨k - 1, _⟩`. -/
theorem isBipartiteGraphic_iff_zverovich {n m : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hCD : IsBidegreeSeq C D) (hC : Antitone C) :
    IsBipartiteGraphic C D ↔
      ∀ k, Matrix.IsDropIndex C k →
        (∑ i : Fin n with i.1 < k, C i) ≤ ∑ j : Fin m, min (D j) k :=
  isBipartiteGraphic_iff_zverovich_of_sum_eq hC hCD.sum_eq

end BipartiteDegreeSequences

/-! ### 3. Directed Degree Sequences, Berger's Characterization, and Monotone Rearrangement -/

section DirectedDegreeSequences

/-- A simple digraph `D` on `X` has *no loops and no isolated vertices* if it is loopless and
every vertex has at least one outgoing or incoming arc. -/
def IsNoIsolatedDigraph {X : Type*} (D : Digraph X) : Prop :=
  D.IsLoopless ∧ ∀ x : X, (∃ y, D.Adj x y) ∨ ∃ y, D.Adj y x
lemma isNoIsolatedDigraph_def {X : Type*} (D : Digraph X) :
    IsNoIsolatedDigraph D ↔ D.IsLoopless ∧ ∀ x : X, (∃ y, D.Adj x y) ∨ ∃ y, D.Adj y x := Iff.rfl
@[grind =] theorem isNoIsolatedDigraph_iff {X : Type*} (D : Digraph X) :
    IsNoIsolatedDigraph D ↔ D.IsLoopless ∧ ∀ x : X, (∃ y, D.Adj x y) ∨ ∃ y, D.Adj y x := Iff.rfl
/-- On a finite vertex set `X`, `IsNoIsolatedDigraph D` holds iff `D` is loopless and every vertex
has `1 ≤ D.outDegree x + D.inDegree x`. -/
theorem isNoIsolatedDigraph_iff_degree_pos {X : Type*} [Fintype X] (D : Digraph X) :
    IsNoIsolatedDigraph D ↔ D.IsLoopless ∧ ∀ x : X, 1 ≤ D.outDegree x + D.inDegree x := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [← D.outDegree_pos_iff, ← D.inDegree_pos_iff]; omega
/-- A pair `(C, D)` on `Fin n` is a *directed degree sequence* (for a loopless digraph without
isolated vertices) if `C i + 1 ≤ n`, `D i + 1 ≤ n`, `1 ≤ C i + D i`, and `∑ i, C i = ∑ i, D i`. -/
def IsDirectedDegreeSeq {n : ℕ} (C D : Fin n → ℕ) : Prop :=
  (∀ i, C i + 1 ≤ n ∧ D i + 1 ≤ n ∧ 1 ≤ C i + D i) ∧ ∑ i, C i = ∑ i, D i
lemma isDirectedDegreeSeq_def {n : ℕ} (C D : Fin n → ℕ) :
    IsDirectedDegreeSeq C D ↔
      (∀ i, C i + 1 ≤ n ∧ D i + 1 ≤ n ∧ 1 ≤ C i + D i) ∧ ∑ i, C i = ∑ i, D i := Iff.rfl
/-- When `1 ≤ C x + D x` holds at every vertex `x`, digraphic realizability coincides with
realizability by a loopless digraph without isolated vertices. -/
theorem isDigraphic_iff_exists_isNoIsolatedDigraph {X : Type*} [Fintype X] {C D : X → ℕ}
    (hpos : ∀ x, 1 ≤ C x + D x) :
    Digraph.IsDigraphic C D ↔
      ∃ G : Digraph X, IsNoIsolatedDigraph G ∧
        (∀ x, G.outDegree x = C x) ∧ ∀ x, G.inDegree x = D x := by
  rw [Digraph.isDigraphic_def]; refine exists_congr fun G ↦ ?_
  rw [isNoIsolatedDigraph_iff_degree_pos]
  exact ⟨fun ⟨hl, hout, hin⟩ ↦ ⟨⟨hl, fun x ↦ by rw [hout x, hin x]; exact hpos x⟩, hout, hin⟩,
    fun ⟨⟨hl, _⟩, hout, hin⟩ ↦ ⟨hl, hout, hin⟩⟩
private lemma isBergerIndex_iff_isDropIndex {n : ℕ} (C : Fin n → ℕ) (k : ℕ) :
    Digraph.IsBergerIndex C k ↔ Matrix.IsDropIndex C k := Iff.rfl
/-- **Berger's directed graphicality theorem**: when `C : Fin n → ℕ` is non-increasing, `(C, D)`
is digraphic iff `∑ i, C i = ∑ i, D i` and
`∑_{i < k} C i ≤ ∑_{i < k} min (D i) (k - 1) + ∑_{i ≥ k} min (D i) k` holds at every drop index
`k` of `C`. -/
theorem isDigraphic_iff_berger_drop {n : ℕ} {C : Fin n → ℕ} (hC : Antitone C) (D : Fin n → ℕ) :
    Digraph.IsDigraphic C D ↔
      (∑ i, C i = ∑ i, D i) ∧
      ∀ k, Matrix.IsDropIndex C k →
        (∑ i : Fin n with i.1 < k, C i) ≤
          (∑ i : Fin n with i.1 < k, min (D i) (k - 1)) +
            ∑ i : Fin n with k ≤ i.1, min (D i) k := by
  rw [Digraph.isDigraphic_iff_berger hC D]
  simp only [isBergerIndex_iff_isDropIndex, Digraph.bergerLHS_def]
/-- Subtraction identity for Berger's inequality LHS: for `1 ≤ k`,
`∑_{i < k} min (D i) (k - 1) + ∑_{i ≥ k} min (D i) k = ∑_i min (D i) k - #{i < k | D i ≥ k}`. -/
theorem bergerSum_eq_sum_min_sub_card {n : ℕ} (D : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i : Fin n with i.1 < k, min (D i) (k - 1)) + (∑ i : Fin n with k ≤ i.1, min (D i) k) =
      (∑ i : Fin n, min (D i) k) - #(univ.filter fun i : Fin n ↦ i.1 < k ∧ k ≤ D i) := by
  rw [← Digraph.bergerLHS_def]; exact Digraph.bergerLHS_eq_sum_min_sub_card D hk
/-- Rearranging `D` into non-increasing order `D ∘ σ` tightens Berger's inequality at every `k`
simultaneously, making Berger's criterion for `(C, D ∘ σ)` sufficient for `(C, D)` to be
digraphic. -/
theorem isDigraphic_of_antitone_rearrangement {n : ℕ} {C D : Fin n → ℕ} (hC : Antitone C)
    (hsum : ∑ i, C i = ∑ i, D i) (σ : Equiv.Perm (Fin n)) (hDσ : Antitone (D ∘ σ))
    (hberg : ∀ k, Matrix.IsDropIndex C k →
      (∑ i : Fin n with i.1 < k, C i) ≤ Digraph.bergerLHS (D ∘ σ) k) :
    Digraph.IsDigraphic C D :=
  (Digraph.isDigraphic_iff_berger hC D).mpr ⟨hsum, fun k hk ↦
    (hberg k hk).trans (Digraph.bergerLHS_antitone_le D k σ hDσ)⟩

/-- Sharpness witness for monotone rearrangement in Berger's inequality on `Fin 3`:
`C = ![2, 2, 1]` and `D = ![1, 2, 2]` form a digraphic directed degree sequence, yet sorting `D`
into non-increasing order `D ∘ Equiv.swap 0 2 = ![2, 2, 1]` is not digraphic, showing that
non-increasing rearrangement of `D` is sufficient but not necessary. -/
theorem berger_antitone_rearrangement_not_necessary_fin3 :
    let C : Fin 3 → ℕ := ![2, 2, 1]
    let D : Fin 3 → ℕ := ![1, 2, 2]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    IsDirectedDegreeSeq C D ∧ Digraph.IsDigraphic C D ∧ Antitone (D ∘ σ) ∧
      ¬ Digraph.IsDigraphic C (D ∘ σ) := by
  intro C D σ
  have hC : Antitone C := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [C]
  have hdir : IsDirectedDegreeSeq C D := ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hdig : Digraph.IsDigraphic C D := by
    rw [isDigraphic_iff_berger_drop hC D]
    refine ⟨by decide, fun k hk ↦ ?_⟩
    have := hk.1; have := hk.2.1
    interval_cases k <;> simp [Matrix.isDropIndex_iff, C, D, sum_filter, Fin.sum_univ_three] at hk ⊢
  have hDσ_eq : D ∘ σ = ![2, 2, 1] := by ext i; fin_cases i <;> decide
  refine ⟨hdir, hdig, hDσ_eq ▸ hC, ?_⟩
  rw [hDσ_eq]
  exact Digraph.not_isDigraphic_fin3_witness

end DirectedDegreeSequences

end Papers.arxiv_2610_35777
