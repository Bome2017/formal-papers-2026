module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Smith, "The Sandpile Group of a Cone
   Over a Bi-Coconut Tree", arXiv:2602.18621, https://arxiv.org/abs/2602.18621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18621.GraphsAndPreliminaries
public import Papers.arxiv_2602_18621.SequencesAndGeneratingFunction

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Rooted Cone Sandpile Relations and Trunk Elimination for Bi-Coconut Trees

This module formalizes, under standard Lean axioms, the rooted cone sandpile coset relations,
Fibonacci trunk path elimination, extended relation matrix $M$, $(s_1 + s_2) \times (s_1 + s_2)$
leaf relation matrix $M'$, block lower-triangular determinant evaluation $|\det(M')| = t(p, s_1,
s_2)$, and the unimodular cokernel reduction toolkit (`arXiv:2602.18621v1`, Section 4).

## Main declarations

* `Papers.arxiv_2602_18621.two_smul_basisCoset_biCoconutLeftLeaf`,
  `Papers.arxiv_2602_18621.two_smul_basisCoset_biCoconutRightLeaf`,
  `Papers.arxiv_2602_18621.deg_smul_basisCoset_biCoconutPath_zero`,
  `Papers.arxiv_2602_18621.deg_smul_basisCoset_biCoconutPath_last`, and
  `Papers.arxiv_2602_18621.three_smul_basisCoset_biCoconutPath`: defining coset relations in
  `coneSandpileGroup (biCoconutTree p s₁ s₂)`.
* `Papers.arxiv_2602_18621.basisCoset_biCoconutPath_zero_eq` and
  `Papers.arxiv_2602_18621.basisCoset_biCoconutPath_one_eq`: Fibonacci elimination of the trunk
  path cosets.
* `Papers.arxiv_2602_18621.dCoeff`, `Papers.arxiv_2602_18621.eCoeff`,
  `Papers.arxiv_2602_18621.fCoeff`, `Papers.arxiv_2602_18621.gCoeff`,
  `Papers.arxiv_2602_18621.hCoeff`, and `Papers.arxiv_2602_18621.extendedRelMatrix`: the
  $(2 + s_1 + s_2) \times (2 + s_1 + s_2)$ extended relation matrix $M$.
* `Papers.arxiv_2602_18621.LeafRelIdx`, `Papers.arxiv_2602_18621.leafRelMatrix`,
  `Papers.arxiv_2602_18621.leafCokernelSurj`, and
  `Papers.arxiv_2602_18621.leafCokernelSurj_surjective`: the $(s_1 + s_2) \times (s_1 + s_2)$
  leaf relation matrix $M'$ and its surjective cokernel homomorphism onto
  `coneSandpileGroup (biCoconutTree p s₁ s₂)`.
* `Papers.arxiv_2602_18621.lowerTriRelMatrix`, `Papers.arxiv_2602_18621.det_leafRelMatrix`,
  `Papers.arxiv_2602_18621.natAbs_det_leafRelMatrix`,
  `Papers.arxiv_2602_18621.det_leafRelMatrix_ne_zero`, and
  `Papers.arxiv_2602_18621.natCard_intCokernel_leafRelMatrix`: lower-triangular reduction $M''$
  and exact determinant/cardinality evaluation $|\det(M')| = t(p, s_1, s_2)$.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2602.18621v1`, lines 930–1450):
* `\label{sigma1_pi_1}`,
  `\label{path_relation}`: `two_smul_basisCoset_biCoconutLeftLeaf`,
  `two_smul_basisCoset_biCoconutRightLeaf`, `deg_smul_basisCoset_biCoconutPath_zero`,
  `deg_smul_basisCoset_biCoconutPath_last`, `three_smul_basisCoset_biCoconutPath`.
* `\label{CT-trunk-lemma}`, `\label{e_{1,p}}`, `\label{e_{2,p}}`, `\label{e_{s_1+2,p}}`,
  `\label{M-abbreviated}`:
  `basisCoset_biCoconutPath_zero_eq`, `basisCoset_biCoconutPath_one_eq`,
  `basisCoset_biCoconutPath_zero_eq_last`, `basisCoset_biCoconutPath_one_eq_last`,
  `endPath_rel_leftLeaves`, `two_smul_basisCoset_biCoconutLeftLeaf_eq_last`, `dCoeff`, `eCoeff`,
  `fCoeff`, `gCoeff`, `hCoeff`, `extendedRelMatrix`, `sum_extendedRelMatrix_smul_eq_zero`.
* `\label{leaf-images}`, `\label{starting_matrix}`: `LeafRelIdx`, `leafRelIdxEquivFin`,
  `leafRelMatrix`, `leafBasisMap`, `leafCokernelSurj`, `leafCokernelSurj_surjective`.
* `\label{block-upper-triangular-matrix}`, `\label{a-is-2x}`:
  `lowerTriRelMatrix`, `det_leafRelMatrix`, `natAbs_det_leafRelMatrix`,
  `natCard_intCokernel_leafRelMatrix`.

## Formalization Notes

* In `\label{column1_final}` (`main.tex` lines 1229–1232 of `arXiv:2602.18621v1`), rearranging the
  displayed substitution from lines 1222–1225 wrote $-\sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1,j)}}$ on
  the right-hand side instead of $+\sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1,j)}}$; the immediately
  following matrix $M$ in `\label{M-matrix}` (`main.tex` lines 1254–1259) uses the true sign
  $d \bar{e}_{\pi_{p-1}} + e \bar{e}_{\pi_p} - \sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1,j)}} = 0$. We
  prove the true relation in `endPath_rel_leftLeaves` and certify that the negated right-hand side
  fails on `biCoconutTree 2 1 1` in `endPath_rel_leftLeaves_ne_neg_two_one_one`.
-/

public section

namespace Papers.arxiv_2602_18621

open scoped BigOperators Matrix

/-! ### 1. Rooted Cone Sandpile Relations and Trunk Path Elimination -/

private lemma biCoconutPath_eq_iff {p s₁ s₂ : ℕ} {a b : Fin p} :
    (biCoconutPath a : BiCoconutVert p s₁ s₂) = biCoconutPath b ↔ a = b :=
  Sum.inl.inj_iff

private lemma neighborFinset_biCoconutLeftLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (j : Fin s₁) :
    (biCoconutTree p s₁ s₂).neighborFinset (biCoconutLeftLeaf j) = {biCoconutPath ⟨0, hp⟩} := by
  ext w; rw [SimpleGraph.mem_neighborFinset]
  rcases w with ⟨i, hi⟩ | (j' | k')
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutLeftLeaf j) (biCoconutPath ⟨i, hi⟩) ↔
      biCoconutPath ⟨i, hi⟩ ∈ ({biCoconutPath ⟨0, hp⟩} : Finset _)
    rw [biCoconutTree_adj_leftLeaf_path, Finset.mem_singleton, biCoconutPath_eq_iff, Fin.ext_iff]
  · rw [Finset.mem_singleton]
    exact ⟨fun h ↦ (biCoconutTree_adj_inr_inr (Sum.inl j) (Sum.inl j') h).elim,
      fun h ↦ by nomatch h⟩
  · rw [Finset.mem_singleton]
    exact ⟨fun h ↦ (biCoconutTree_adj_inr_inr (Sum.inl j) (Sum.inr k') h).elim,
      fun h ↦ by nomatch h⟩

private lemma neighborFinset_biCoconutRightLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (k : Fin s₂) :
    (biCoconutTree p s₁ s₂).neighborFinset (biCoconutRightLeaf k) =
      {biCoconutPath ⟨p - 1, by omega⟩} := by
  ext w; rw [SimpleGraph.mem_neighborFinset]
  rcases w with ⟨i, hi⟩ | (j' | k')
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutRightLeaf k) (biCoconutPath ⟨i, hi⟩) ↔
      biCoconutPath ⟨i, hi⟩ ∈ ({biCoconutPath ⟨p - 1, by omega⟩} : Finset _)
    rw [biCoconutTree_adj_rightLeaf_path, Finset.mem_singleton, biCoconutPath_eq_iff, Fin.ext_iff]
    change i + 1 = p ↔ i = p - 1
    omega
  · rw [Finset.mem_singleton]
    exact ⟨fun h ↦ (biCoconutTree_adj_inr_inr (Sum.inr k) (Sum.inl j') h).elim,
      fun h ↦ by nomatch h⟩
  · rw [Finset.mem_singleton]
    exact ⟨fun h ↦ (biCoconutTree_adj_inr_inr (Sum.inr k) (Sum.inr k') h).elim,
      fun h ↦ by nomatch h⟩

private lemma neighborFinset_biCoconutPath_zero {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    (biCoconutTree p s₁ s₂).neighborFinset (biCoconutPath ⟨0, by omega⟩) =
      insert (biCoconutPath ⟨1, hp⟩)
        (Finset.univ.map ⟨biCoconutLeftLeaf, fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩) := by
  let emb : Fin s₁ ↪ BiCoconutVert p s₁ s₂ :=
    ⟨biCoconutLeftLeaf, fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  ext w; rw [SimpleGraph.mem_neighborFinset]
  rcases w with ⟨i, hi⟩ | (j | k)
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨0, by omega⟩) (biCoconutPath ⟨i, hi⟩) ↔
      biCoconutPath ⟨i, hi⟩ ∈ insert (biCoconutPath ⟨1, hp⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_path, Finset.mem_insert, Finset.mem_map, biCoconutPath_eq_iff,
      Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exfalso; change i + 1 = 0 at h; omega
    · rintro (h | ⟨_, _, ha⟩)
      · exact Or.inl h.symm
      · nomatch ha
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨0, by omega⟩) (biCoconutLeftLeaf j) ↔
      biCoconutLeftLeaf j ∈ insert (biCoconutPath ⟨1, hp⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_leftLeaf, Finset.mem_insert, Finset.mem_map]
    exact ⟨fun _ ↦ Or.inr ⟨j, Finset.mem_univ j, rfl⟩, fun _ ↦ rfl⟩
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨0, by omega⟩) (biCoconutRightLeaf k) ↔
      biCoconutRightLeaf k ∈ insert (biCoconutPath ⟨1, hp⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_rightLeaf, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro h; change (0 : ℕ) + 1 = p at h; omega
    · rintro (h | ⟨_, _, ha⟩)
      · nomatch h
      · nomatch ha

private lemma neighborFinset_biCoconutPath_last {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    (biCoconutTree p s₁ s₂).neighborFinset (biCoconutPath ⟨p - 1, by omega⟩) =
      insert (biCoconutPath ⟨p - 2, by omega⟩)
        (Finset.univ.map ⟨biCoconutRightLeaf, fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩) := by
  let emb : Fin s₂ ↪ BiCoconutVert p s₁ s₂ :=
    ⟨biCoconutRightLeaf, fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  ext w; rw [SimpleGraph.mem_neighborFinset]
  rcases w with ⟨i, hi⟩ | (j | k)
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨p - 1, by omega⟩) (biCoconutPath ⟨i, hi⟩) ↔
      biCoconutPath ⟨i, hi⟩ ∈ insert (biCoconutPath ⟨p - 2, by omega⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_path, Finset.mem_insert, Finset.mem_map, biCoconutPath_eq_iff,
      Fin.ext_iff]
    constructor
    · rintro (h | h)
      · change (p - 1) + 1 = i at h; omega
      · change i + 1 = p - 1 at h; left; change i = p - 2; omega
    · rintro (h | ⟨_, _, ha⟩)
      · right; change i = p - 2 at h; change i + 1 = p - 1; omega
      · nomatch ha
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨p - 1, by omega⟩) (biCoconutLeftLeaf j) ↔
      biCoconutLeftLeaf j ∈ insert (biCoconutPath ⟨p - 2, by omega⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_leftLeaf, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro h; change p - 1 = 0 at h; omega
    · rintro (h | ⟨_, _, ha⟩)
      · nomatch h
      · nomatch ha
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨p - 1, by omega⟩) (biCoconutRightLeaf k) ↔
      biCoconutRightLeaf k ∈ insert (biCoconutPath ⟨p - 2, by omega⟩) (Finset.univ.map emb)
    rw [biCoconutTree_adj_path_rightLeaf, Finset.mem_insert, Finset.mem_map]
    exact ⟨fun _ ↦ Or.inr ⟨k, Finset.mem_univ k, rfl⟩, fun _ ↦ by change p - 1 + 1 = p; omega⟩

private lemma neighborFinset_biCoconutPath_interior {p s₁ s₂ idx : ℕ} (h1 : 1 ≤ idx)
    (h2 : idx + 1 < p) :
    (biCoconutTree p s₁ s₂).neighborFinset (biCoconutPath ⟨idx, by omega⟩) =
      {biCoconutPath ⟨idx - 1, by omega⟩, biCoconutPath ⟨idx + 1, h2⟩} := by
  ext w; rw [SimpleGraph.mem_neighborFinset]
  rcases w with ⟨i, hi⟩ | (j | k)
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨idx, by omega⟩) (biCoconutPath ⟨i, hi⟩) ↔
      biCoconutPath ⟨i, hi⟩ ∈ ({biCoconutPath ⟨idx - 1, by omega⟩,
        biCoconutPath ⟨idx + 1, h2⟩} : Finset _)
    rw [biCoconutTree_adj_path_path, Finset.mem_insert, Finset.mem_singleton,
      biCoconutPath_eq_iff, biCoconutPath_eq_iff, Fin.ext_iff, Fin.ext_iff]
    change idx + 1 = i ∨ i + 1 = idx ↔ i = idx - 1 ∨ i = idx + 1
    omega
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨idx, by omega⟩) (biCoconutLeftLeaf j) ↔
      biCoconutLeftLeaf j ∈ ({biCoconutPath ⟨idx - 1, by omega⟩,
        biCoconutPath ⟨idx + 1, h2⟩} : Finset _)
    rw [biCoconutTree_adj_path_leftLeaf, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change idx = 0 at h; omega
    · rcases h with h | h <;> nomatch h
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨idx, by omega⟩) (biCoconutRightLeaf k) ↔
      biCoconutRightLeaf k ∈ ({biCoconutPath ⟨idx - 1, by omega⟩,
        biCoconutPath ⟨idx + 1, h2⟩} : Finset _)
    rw [biCoconutTree_adj_path_rightLeaf, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change idx + 1 = p at h; omega
    · rcases h with h | h <;> nomatch h

/-- Left-leaf coset relation $2 \bar{e}_{\sigma_{(1, j)}} = \bar{e}_{\pi_1}$ in
`coneSandpileGroup (biCoconutTree p s₁ s₂)` for $1 \le p$. -/
theorem two_smul_basisCoset_biCoconutLeftLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (j : Fin s₁) :
    2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j) =
      basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, hp⟩) := by
  have hrel := deg_add_one_smul_basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutLeftLeaf hp j] at hrel
  simpa [ofNat_zsmul] using hrel

/-- Right-leaf coset relation $2 \bar{e}_{\sigma_{(2, k)}} = \bar{e}_{\pi_p}$ in
`coneSandpileGroup (biCoconutTree p s₁ s₂)` for $1 \le p$. -/
theorem two_smul_basisCoset_biCoconutRightLeaf {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (k : Fin s₂) :
    2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k) =
      basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) := by
  have hrel := deg_add_one_smul_basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutRightLeaf hp k] at hrel
  simpa [ofNat_zsmul] using hrel

/-- Initial path-endpoint coset relation
$(s_1 + 2)\bar{e}_{\pi_1} = \sum_j \bar{e}_{\sigma_{(1, j)}} + \bar{e}_{\pi_2}$ for $2 \le p$. -/
theorem deg_smul_basisCoset_biCoconutPath_zero {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    ((s₁ : ℤ) + 2) • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, by omega⟩) =
      (∑ j : Fin s₁, basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j)) +
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨1, hp⟩) := by
  let emb : Fin s₁ ↪ BiCoconutVert p s₁ s₂ :=
    ⟨biCoconutLeftLeaf, fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  have hrel := deg_add_one_smul_basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, by omega⟩)
  have hnotMem : biCoconutPath (s₁ := s₁) (s₂ := s₂) ⟨1, hp⟩ ∉ Finset.univ.map emb := by
    intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, hx⟩; nomatch hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutPath_zero hp] at hrel
  change (↑(insert (biCoconutPath ⟨1, hp⟩) (Finset.univ.map emb)).card + (1 : ℤ)) • _ =
    ∑ w ∈ insert (biCoconutPath ⟨1, hp⟩) (Finset.univ.map emb), _ at hrel
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.sum_insert hnotMem, Finset.sum_map,
    (by push_cast; ring : ((s₁ + 1 : ℕ) : ℤ) + 1 = (s₁ : ℤ) + 2)] at hrel
  rw [hrel, add_comm]; rfl

/-- Terminal path-endpoint coset relation
$(s_2 + 2)\bar{e}_{\pi_p} = \sum_k \bar{e}_{\sigma_{(2, k)}} + \bar{e}_{\pi_{p - 1}}$ for
$2 \le p$. -/
theorem deg_smul_basisCoset_biCoconutPath_last {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    ((s₂ : ℤ) + 2) • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) =
      (∑ k : Fin s₂, basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k)) +
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩) := by
  let emb : Fin s₂ ↪ BiCoconutVert p s₁ s₂ :=
    ⟨biCoconutRightLeaf, fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hrel := deg_add_one_smul_basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩)
  have hnotMem : biCoconutPath (s₁ := s₁) (s₂ := s₂) ⟨p - 2, by omega⟩ ∉ Finset.univ.map emb := by
    intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, hx⟩; nomatch hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutPath_last hp] at hrel
  change (↑(insert (biCoconutPath ⟨p - 2, by omega⟩) (Finset.univ.map emb)).card + (1 : ℤ)) • _ =
    ∑ w ∈ insert (biCoconutPath ⟨p - 2, by omega⟩) (Finset.univ.map emb), _ at hrel
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.sum_insert hnotMem, Finset.sum_map,
    (by push_cast; ring : ((s₂ + 1 : ℕ) : ℤ) + 1 = (s₂ : ℤ) + 2)] at hrel
  rw [hrel, add_comm]; rfl

/-- Interior path coset relation
$3 \bar{e}_{\pi_{i+1}} = \bar{e}_{\pi_i} + \bar{e}_{\pi_{i+2}}$ for $1 \le i$ and $i + 1 < p$. -/
theorem three_smul_basisCoset_biCoconutPath {p s₁ s₂ idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx + 1 < p) :
    3 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨idx, by omega⟩) =
      basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨idx - 1, by omega⟩) +
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨idx + 1, h2⟩) := by
  have hrel := deg_add_one_smul_basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨idx, by omega⟩)
  have hne : (biCoconutPath ⟨idx - 1, by omega⟩ : BiCoconutVert p s₁ s₂) ≠
      biCoconutPath ⟨idx + 1, h2⟩ := by
    rw [ne_eq, biCoconutPath_eq_iff, Fin.ext_iff]
    change ¬ idx - 1 = idx + 1
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutPath_interior h1 h2,
    Finset.card_pair hne, Finset.sum_pair hne] at hrel
  simpa [ofNat_zsmul] using hrel

private lemma intFib_three_mul_sub (n : ℤ) :
    3 * Int.fib (n + 2) - Int.fib n = Int.fib (n + 4) := by
  have h1 := Int.fib_add_two n
  have h2 : Int.fib (n + 3) = Int.fib (n + 1) + Int.fib (n + 2) := by
    simpa [add_assoc] using Int.fib_add_two (n + 1)
  have h3 : Int.fib (n + 4) = Int.fib (n + 2) + Int.fib (n + 3) := by
    simpa [add_assoc] using Int.fib_add_two (n + 2)
  linarith

private lemma trunk_elim_aux {p s₁ s₂ : ℕ} (k : ℤ) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m < p) :
    Int.fib (2 * (m : ℤ) + k) •
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m - 1, by omega⟩) -
      Int.fib (2 * (m : ℤ) + k - 2) •
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m, hmp⟩) =
      Int.fib (2 + k) • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, by omega⟩) -
        Int.fib k • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨1, by omega⟩) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := three_smul_basisCoset_biCoconutPath (p := p) (s₁ := s₁) (s₂ := s₂)
      (idx := t + 1) (by omega) hmp
    have hprev : basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨t, by omega⟩) =
        3 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨t + 1, by omega⟩) -
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨t + 1 + 1, hmp⟩) := by
      simpa using eq_sub_of_add_eq hstep.symm
    rw [← ih (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [hprev]
    have hfib := intFib_three_mul_sub (2 * ((t + 1 : ℕ) : ℤ) + k - 2)
    rw [(by ring : 2 * ((t + 1 : ℕ) : ℤ) + k - 2 + 2 = 2 * ((t + 1 : ℕ) : ℤ) + k),
      (by push_cast; ring : 2 * ((t + 1 : ℕ) : ℤ) + k - 2 + 4 =
        2 * ((t + 1 + 1 : ℕ) : ℤ) + k)] at hfib
    rw [show 2 * ((t + 1 + 1 : ℕ) : ℤ) + k - 2 = 2 * ((t + 1 : ℕ) : ℤ) + k by push_cast; ring,
      ← hfib]
    module

/-- Trunk elimination formula expressing $\bar{e}_{\pi_1}$ as a Fibonacci combination
$F_{2m}\bar{e}_{\pi_m} - F_{2m - 2}\bar{e}_{\pi_{m+1}}$ for $2 \le p$ and $1 \le m < p$. -/
theorem basisCoset_biCoconutPath_zero_eq {p s₁ s₂ m : ℕ} (hp : 2 ≤ p) (hm1 : 1 ≤ m) (hmp : m < p) :
    basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, by omega⟩) =
      Int.fib (2 * (m : ℤ)) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m - 1, by omega⟩) -
        Int.fib (2 * (m : ℤ) - 2) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m, hmp⟩) := by
  simpa using (trunk_elim_aux (p := p) (s₁ := s₁) (s₂ := s₂) 0 hm1 hmp).symm

/-- Trunk elimination formula expressing $\bar{e}_{\pi_2}$ as a Fibonacci combination
$F_{2m - 2}\bar{e}_{\pi_m} - F_{2m - 4}\bar{e}_{\pi_{m+1}}$ for $2 \le p$ and $1 \le m < p$. -/
theorem basisCoset_biCoconutPath_one_eq {p s₁ s₂ m : ℕ} (hp : 2 ≤ p) (hm1 : 1 ≤ m)
    (hmp : m < p) :
    basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨1, hp⟩) =
      Int.fib (2 * (m : ℤ) - 2) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m - 1, by omega⟩) -
        Int.fib (2 * (m : ℤ) - 4) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨m, hmp⟩) := by
  have h := trunk_elim_aux (p := p) (s₁ := s₁) (s₂ := s₂) (-2) hm1 hmp
  rw [(by ring : 2 * (m : ℤ) + -2 - 2 = 2 * (m : ℤ) - 4),
    (by ring : 2 * (m : ℤ) + -2 = 2 * (m : ℤ) - 2)] at h
  simpa using h.symm

/-- Terminal specialization
$\bar{e}_{\pi_1} = F_{2p-2}\bar{e}_{\pi_{p-1}} - F_{2p-4}\bar{e}_{\pi_p}$ for $2 \le p$. -/
theorem basisCoset_biCoconutPath_zero_eq_last {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨0, by omega⟩) =
      Int.fib (2 * (p : ℤ) - 2) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩) -
        Int.fib (2 * (p : ℤ) - 4) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) := by
  have h := basisCoset_biCoconutPath_zero_eq (p := p) (s₁ := s₁) (s₂ := s₂) hp (m := p - 1)
    (by omega) (by omega)
  have hi : (⟨p - 1 - 1, by omega⟩ : Fin p) = ⟨p - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [(by omega : 2 * ((p - 1 : ℕ) : ℤ) - 2 = 2 * (p : ℤ) - 4),
    (by omega : 2 * ((p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 2), hi] at h

/-- Terminal specialization
$\bar{e}_{\pi_2} = F_{2p-4}\bar{e}_{\pi_{p-1}} - F_{2p-6}\bar{e}_{\pi_p}$ for $2 \le p$. -/
theorem basisCoset_biCoconutPath_one_eq_last {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨1, hp⟩) =
      Int.fib (2 * (p : ℤ) - 4) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩) -
        Int.fib (2 * (p : ℤ) - 6) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) := by
  have h := basisCoset_biCoconutPath_one_eq (p := p) (s₁ := s₁) (s₂ := s₂) hp (m := p - 1)
    (by omega) (by omega)
  have hi : (⟨p - 1 - 1, by omega⟩ : Fin p) = ⟨p - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [(by omega : 2 * ((p - 1 : ℕ) : ℤ) - 4 = 2 * (p : ℤ) - 6),
    (by omega : 2 * ((p - 1 : ℕ) : ℤ) - 2 = 2 * (p : ℤ) - 4), hi] at h

/-- Eliminated initial-endpoint coset relation expressing $\sum_j \bar{e}_{\sigma_{(1, j)}}$ in
terms of $\bar{e}_{\pi_{p-1}}$ and $\bar{e}_{\pi_p}$ for $2 \le p$. -/
theorem endPath_rel_leftLeaves {p s₁ s₂ : ℕ} (hp : 2 ≤ p) :
    (((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 2) - Int.fib (2 * (p : ℤ) - 4)) •
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩) +
      (Int.fib (2 * (p : ℤ) - 6) - ((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 4)) •
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) =
      ∑ j : Fin s₁, basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j) := by
  have hcol := deg_smul_basisCoset_biCoconutPath_zero (p := p) (s₁ := s₁) (s₂ := s₂) hp
  rw [basisCoset_biCoconutPath_zero_eq_last hp, basisCoset_biCoconutPath_one_eq_last hp] at hcol
  rw [eq_sub_of_add_eq hcol.symm]
  module

/-- Eliminated left-leaf coset relation
$2 \bar{e}_{\sigma_{(1, j)}} = F_{2p-2}\bar{e}_{\pi_{p-1}} - F_{2p-4}\bar{e}_{\pi_p}$ for
$2 \le p$. -/
theorem two_smul_basisCoset_biCoconutLeftLeaf_eq_last {p s₁ s₂ : ℕ} (hp : 2 ≤ p) (j : Fin s₁) :
    2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j) =
      Int.fib (2 * (p : ℤ) - 2) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩) -
        Int.fib (2 * (p : ℤ) - 4) •
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩) :=
  (two_smul_basisCoset_biCoconutLeftLeaf (p := p) (by omega) j).trans
    (basisCoset_biCoconutPath_zero_eq_last hp)

/-- Concrete witness at $(p, s_1, s_2) = (2, 1, 1)$ certifying that negating the right-hand side of
`endPath_rel_leftLeaves` produces a false identity in `coneSandpileGroup (biCoconutTree 2 1 1)`. -/
theorem endPath_rel_leftLeaves_ne_neg_two_one_one :
    (((1 : ℤ) + 2) * Int.fib (2 * (2 : ℤ) - 2) - Int.fib (2 * (2 : ℤ) - 4)) •
        basisCoset (biCoconutTree 2 1 1) (biCoconutPath ⟨0, by decide⟩) +
      (Int.fib (2 * (2 : ℤ) - 6) - ((1 : ℤ) + 2) * Int.fib (2 * (2 : ℤ) - 4)) •
        basisCoset (biCoconutTree 2 1 1) (biCoconutPath ⟨1, by decide⟩) ≠
      -∑ j : Fin 1, basisCoset (biCoconutTree 2 1 1) (biCoconutLeftLeaf j) := by
  intro hfalse
  have htrue :
      (((1 : ℤ) + 2) * Int.fib (2 * (2 : ℤ) - 2) - Int.fib (2 * (2 : ℤ) - 4)) •
          basisCoset (biCoconutTree 2 1 1) (biCoconutPath ⟨0, by decide⟩) +
        (Int.fib (2 * (2 : ℤ) - 6) - ((1 : ℤ) + 2) * Int.fib (2 * (2 : ℤ) - 4)) •
          basisCoset (biCoconutTree 2 1 1) (biCoconutPath ⟨1, by decide⟩) =
        ∑ j : Fin 1, basisCoset (biCoconutTree 2 1 1) (biCoconutLeftLeaf j) :=
    endPath_rel_leftLeaves (p := 2) (s₁ := 1) (s₂ := 1) (by decide)
  rw [htrue, Fin.sum_univ_one] at hfalse
  have htwo : (2 : ℤ) • basisCoset (biCoconutTree 2 1 1) (biCoconutLeftLeaf 0) = 0 := by
    rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr hfalse
  let u₀ : BiCoconutVert 2 1 1 := biCoconutLeftLeaf 0
  have h2l : (2 : ℤ) • (Pi.single u₀ 1 : BiCoconutVert 2 1 1 → ℤ) = Pi.single u₀ 2 := by
    ext x; simp [Pi.single_apply]
  rw [basisCoset_def, ← Submodule.Quotient.mk_smul, h2l, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range] at htwo
  obtain ⟨v, hv⟩ := htwo
  have hrow (u : BiCoconutVert 2 1 1) :
      (coneReducedLaplacian (biCoconutTree 2 1 1) u (biCoconutPath 0) * v (biCoconutPath 0) +
        coneReducedLaplacian (biCoconutTree 2 1 1) u (biCoconutPath 1) * v (biCoconutPath 1)) +
        (coneReducedLaplacian (biCoconutTree 2 1 1) u (biCoconutLeftLeaf 0) *
          v (biCoconutLeftLeaf 0) +
        coneReducedLaplacian (biCoconutTree 2 1 1) u (biCoconutRightLeaf 0) *
          v (biCoconutRightLeaf 0)) = (Pi.single u₀ (2 : ℤ) : BiCoconutVert 2 1 1 → ℤ) u := by
    have h := congrFun hv u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one] at h
    exact h
  have hr_l := hrow (biCoconutLeftLeaf 0)
  have hr_0 := hrow (biCoconutPath 0)
  have hr_1 := hrow (biCoconutPath 1)
  have hr_r := hrow (biCoconutRightLeaf 0)
  have hdeg0 : (biCoconutTree 2 1 1).degree (biCoconutPath 0) = 2 := by
    change (biCoconutTree 2 1 1).degree (biCoconutPath ⟨0, by decide⟩) = 2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutPath_zero (by decide)]
    decide
  have hdeg1 : (biCoconutTree 2 1 1).degree (biCoconutPath 1) = 2 := by
    change (biCoconutTree 2 1 1).degree (biCoconutPath ⟨1, by decide⟩) = 2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biCoconutPath_last (by decide)]
    decide
  have hdegl : (biCoconutTree 2 1 1).degree (biCoconutLeftLeaf 0) = 1 :=
    (isSimpleLeaf_iff_degree_eq_one _ _).mp (isSimpleLeaf_biCoconutLeftLeaf (by decide) 0)
  have hdegr : (biCoconutTree 2 1 1).degree (biCoconutRightLeaf 0) = 1 :=
    (isSimpleLeaf_iff_degree_eq_one _ _).mp (isSimpleLeaf_biCoconutRightLeaf (by decide) 0)
  rw [coneReducedLaplacian_apply_of_adj _ (by decide),
    coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide),
    coneReducedLaplacian_apply_diag, hdegl,
    coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide)] at hr_l
  rw [coneReducedLaplacian_apply_diag, hdeg0, coneReducedLaplacian_apply_of_adj _ (by decide),
    coneReducedLaplacian_apply_of_adj _ (by decide),
    coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide)] at hr_0
  rw [coneReducedLaplacian_apply_of_adj _ (by decide), coneReducedLaplacian_apply_diag, hdeg1,
    coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide),
    coneReducedLaplacian_apply_of_adj _ (by decide)] at hr_1
  rw [coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide),
    coneReducedLaplacian_apply_of_adj _ (by decide),
    coneReducedLaplacian_apply_of_ne_of_not_adj _ (by decide) (by decide),
    coneReducedLaplacian_apply_diag, hdegr] at hr_r
  have hne0 : (biCoconutPath 0 : BiCoconutVert 2 1 1) ≠ u₀ := by decide
  have hne1 : (biCoconutPath 1 : BiCoconutVert 2 1 1) ≠ u₀ := by decide
  have hner : (biCoconutRightLeaf 0 : BiCoconutVert 2 1 1) ≠ u₀ := by decide
  have heql : (biCoconutLeftLeaf 0 : BiCoconutVert 2 1 1) = u₀ := rfl
  simp only [Pi.single_apply, heql, hne0, hne1, hner, ↓reduceIte] at hr_l hr_0 hr_1 hr_r
  omega

/-- Scalar relation-matrix entry $d(p, s_1) = (s_1 + 2) F_{2p-2} - F_{2p-4}$. -/
def dCoeff (p s₁ : ℕ) : ℤ :=
  ((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 2) - Int.fib (2 * (p : ℤ) - 4)

/-- Definitional formula for `dCoeff`. -/
theorem dCoeff_def (p s₁ : ℕ) :
    dCoeff p s₁ = ((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 2) - Int.fib (2 * (p : ℤ) - 4) := by
  rfl

/-- Scalar relation-matrix entry $e(p, s_1) = F_{2p-6} - (s_1 + 2) F_{2p-4}$. -/
def eCoeff (p s₁ : ℕ) : ℤ :=
  Int.fib (2 * (p : ℤ) - 6) - ((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 4)

/-- Definitional formula for `eCoeff`. -/
theorem eCoeff_def (p s₁ : ℕ) :
    eCoeff p s₁ = Int.fib (2 * (p : ℤ) - 6) - ((s₁ : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 4) := by
  rfl

/-- Scalar relation-matrix entry $f(s_2) = s_2 + 2$. -/
def fCoeff (s₂ : ℕ) : ℤ := (s₂ : ℤ) + 2

/-- Definitional formula for `fCoeff`. -/
theorem fCoeff_def (s₂ : ℕ) : fCoeff s₂ = (s₂ : ℤ) + 2 := by rfl

/-- Scalar relation-matrix entry $g(p) = F_{2p-2}$. -/
def gCoeff (p : ℕ) : ℤ := Int.fib (2 * (p : ℤ) - 2)

/-- Definitional formula for `gCoeff`. -/
theorem gCoeff_def (p : ℕ) : gCoeff p = Int.fib (2 * (p : ℤ) - 2) := by rfl

/-- Scalar relation-matrix entry $h(p) = -F_{2p-4}$. -/
def hCoeff (p : ℕ) : ℤ := -Int.fib (2 * (p : ℤ) - 4)

/-- Definitional formula for `hCoeff`. -/
theorem hCoeff_def (p : ℕ) : hCoeff p = -Int.fib (2 * (p : ℤ) - 4) := by rfl

/-- Row and column index type `Fin 2 ⊕ Fin s₁ ⊕ Fin s₂` of the extended $(2 + s_1 + s_2)$ relation
matrix $M$, indexing $(\pi_{p-1}, \pi_p)$, the $s_1$ left leaves, and the $s_2$ right leaves. -/
abbrev ExtendedRelIdx (s₁ s₂ : ℕ) : Type := Fin 2 ⊕ Fin s₁ ⊕ Fin s₂

/-- The $(2 + s_1 + s_2) \times (2 + s_1 + s_2)$ integer relation matrix $M$ whose columns encode
relations among $\bar{e}_{\pi_{p-1}}, \bar{e}_{\pi_p}$ and the $s_1 + s_2$ leaf cosets. -/
def extendedRelMatrix (p s₁ s₂ : ℕ) : Matrix (ExtendedRelIdx s₁ s₂) (ExtendedRelIdx s₁ s₂) ℤ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl c₀ =>
      if c₀ = 0 then (if i = 0 then dCoeff p s₁ else eCoeff p s₁)
      else (if i = 0 then -1 else fCoeff s₂)
    | Sum.inl i, Sum.inr (Sum.inl _) => if i = 0 then gCoeff p else hCoeff p
    | Sum.inl i, Sum.inr (Sum.inr _) => if i = 0 then 0 else 1
    | Sum.inr (Sum.inl _), Sum.inl c₀ => if c₀ = 0 then -1 else 0
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl c₀ => if c₀ = 0 then 0 else -1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0

/-- Definitional formula for `extendedRelMatrix`. -/
theorem extendedRelMatrix_def (p s₁ s₂ : ℕ) (r c : ExtendedRelIdx s₁ s₂) :
    extendedRelMatrix p s₁ s₂ r c = match r, c with
      | Sum.inl i, Sum.inl c₀ =>
        if c₀ = 0 then (if i = 0 then dCoeff p s₁ else eCoeff p s₁)
        else (if i = 0 then -1 else fCoeff s₂)
      | Sum.inl i, Sum.inr (Sum.inl _) => if i = 0 then gCoeff p else hCoeff p
      | Sum.inl i, Sum.inr (Sum.inr _) => if i = 0 then 0 else 1
      | Sum.inr (Sum.inl _), Sum.inl c₀ => if c₀ = 0 then -1 else 0
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr _), Sum.inl c₀ => if c₀ = 0 then 0 else -1
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0 := by rfl

/-- Generator family $(\bar{e}_{\pi_{p-1}}, \bar{e}_{\pi_p}, \bar{e}_{\sigma_{(1, \cdot)}},
\bar{e}_{\sigma_{(2, \cdot)}})$ indexed by `ExtendedRelIdx s₁ s₂` for $2 \le p$. -/
noncomputable def extendedBasisMap {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    ExtendedRelIdx s₁ s₂ → coneSandpileGroup (biCoconutTree p s₁ s₂)
  | Sum.inl i =>
    if i = 0 then basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩)
    else basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩)
  | Sum.inr (Sum.inl j) => basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j)
  | Sum.inr (Sum.inr k) => basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k)

/-- Every column of `extendedRelMatrix p s₁ s₂` is a valid coset relation among `extendedBasisMap`
in `coneSandpileGroup (biCoconutTree p s₁ s₂)` for $2 \le p$. -/
theorem sum_extendedRelMatrix_smul_eq_zero {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p)
    (c : ExtendedRelIdx s₁ s₂) :
    ∑ r : ExtendedRelIdx s₁ s₂,
      extendedRelMatrix p s₁ s₂ r c • extendedBasisMap s₁ s₂ hp r = 0 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_sum_type]
  rcases c with c₀ | (j' | k')
  · fin_cases c₀
    · change dCoeff p s₁ • basisCoset _ _ + eCoeff p s₁ • basisCoset _ _ +
          ((∑ j : Fin s₁, (-1 : ℤ) • basisCoset _ (biCoconutLeftLeaf j)) +
            ∑ k : Fin s₂, (0 : ℤ) • basisCoset _ (biCoconutRightLeaf k)) = 0
      simp only [neg_one_smul, Finset.sum_neg_distrib, zero_smul, Finset.sum_const_zero, add_zero]
      rw [dCoeff_def, eCoeff_def, endPath_rel_leftLeaves hp, add_neg_cancel]
    · change (-1 : ℤ) • basisCoset _ _ + fCoeff s₂ • basisCoset _ _ +
          ((∑ j : Fin s₁, (0 : ℤ) • basisCoset _ (biCoconutLeftLeaf j)) +
            ∑ k : Fin s₂, (-1 : ℤ) • basisCoset _ (biCoconutRightLeaf k)) = 0
      simp only [neg_one_smul, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib]
      rw [fCoeff_def, deg_smul_basisCoset_biCoconutPath_last hp]
      abel
  · change gCoeff p • basisCoset _ _ + hCoeff p • basisCoset _ _ +
        ((∑ j : Fin s₁, (if j = j' then (-2 : ℤ) else 0) • basisCoset _ (biCoconutLeftLeaf j)) +
          ∑ k : Fin s₂, (0 : ℤ) • basisCoset _ (biCoconutRightLeaf k)) = 0
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    have h := two_smul_basisCoset_biCoconutLeftLeaf_eq_last (p := p) (s₁ := s₁) (s₂ := s₂) hp j'
    have hneg2 : (-2 : ℤ) • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j') =
        -(2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j')) := by
      rw [neg_zsmul, ofNat_zsmul]
    rw [gCoeff_def, hCoeff_def, hneg2, h]
    module
  · change (0 : ℤ) • basisCoset _ _ + (1 : ℤ) • basisCoset _ _ +
        ((∑ j : Fin s₁, (0 : ℤ) • basisCoset _ (biCoconutLeftLeaf j)) +
          ∑ k : Fin s₂, (if k = k' then (-2 : ℤ) else 0) • basisCoset _ (biCoconutRightLeaf k)) = 0
    simp only [zero_smul, one_smul, zero_add, Finset.sum_const_zero, ite_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h := two_smul_basisCoset_biCoconutRightLeaf (p := p) (s₁ := s₁) (s₂ := s₂) (by omega) k'
    rw [neg_zsmul, ofNat_zsmul, h, add_neg_cancel]

/-! ### 2. Leaf Relation Matrix `leafRelMatrix` and Surjection to `coneSandpileGroup` -/

/-- Block index type `Unit ⊕ Fin s₁ ⊕ Fin (s₂ - 1)` for the leaf relation matrix `leafRelMatrix`,
corresponding to $(\sigma_{(2, 1)}, \sigma_{(1, 1 \dots s_1)}, \sigma_{(2, 2 \dots s_2)})$. -/
abbrev LeafRelIdx (s₁ s₂ : ℕ) : Type := Unit ⊕ Fin s₁ ⊕ Fin (s₂ - 1)

/-- Canonical equivalence `LeafRelIdx s₁ s₂ ≃ Fin (s₁ + s₂)` when $1 \le s_2$. -/
def leafRelIdxEquivFin (s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) : LeafRelIdx s₁ s₂ ≃ Fin (s₁ + s₂) :=
  let eUnitFin1 : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩
  (Equiv.sumCongr eUnitFin1 finSumFinEquiv).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (show 1 + (s₁ + (s₂ - 1)) = s₁ + s₂ by omega)).toEquiv)

/-- The $(s_1 + s_2) \times (s_1 + s_2)$ integer leaf relation matrix $M'$ obtained by eliminating
the two path-endpoint rows from `extendedRelMatrix`. -/
@[expose] def leafRelMatrix (p s₁ s₂ : ℕ) : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => 2 * (dCoeff p s₁ * fCoeff s₂ + eCoeff p s₁) - dCoeff p s₁
    | Sum.inl (), Sum.inr (Sum.inl _) => 2 * (gCoeff p * fCoeff s₂ + hCoeff p) - gCoeff p
    | Sum.inl (), Sum.inr (Sum.inr _) => 2
    | Sum.inr (Sum.inl _), Sum.inl () => -1
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl () => -dCoeff p s₁
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -gCoeff p
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0

/-- Definitional formula for `leafRelMatrix`. -/
theorem leafRelMatrix_def (p s₁ s₂ : ℕ) (r c : LeafRelIdx s₁ s₂) :
    leafRelMatrix p s₁ s₂ r c = match r, c with
      | Sum.inl (), Sum.inl () => 2 * (dCoeff p s₁ * fCoeff s₂ + eCoeff p s₁) - dCoeff p s₁
      | Sum.inl (), Sum.inr (Sum.inl _) => 2 * (gCoeff p * fCoeff s₂ + hCoeff p) - gCoeff p
      | Sum.inl (), Sum.inr (Sum.inr _) => 2
      | Sum.inr (Sum.inl _), Sum.inl () => -1
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr _), Sum.inl () => -dCoeff p s₁
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -gCoeff p
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0 := by rfl

/-- Upper-left entry of `leafRelMatrix p s₁ s₂`. -/
@[simp, grind =] theorem leafRelMatrix_inl_inl (p s₁ s₂ : ℕ) :
    leafRelMatrix p s₁ s₂ (Sum.inl ()) (Sum.inl ()) =
      2 * (dCoeff p s₁ * fCoeff s₂ + eCoeff p s₁) - dCoeff p s₁ := by rfl

/-- Entry `(Sum.inr (Sum.inl j), Sum.inl ())` of `leafRelMatrix p s₁ s₂`. -/
@[simp, grind =] theorem leafRelMatrix_inr_inl_inl (p s₁ s₂ : ℕ) (j : Fin s₁) :
    leafRelMatrix p s₁ s₂ (Sum.inr (Sum.inl j)) (Sum.inl ()) = -1 := by rfl

/-- Leaf basis-coset map sending `LeafRelIdx s₁ s₂` to the $s_1 + s_2$ leaf generators in
`coneSandpileGroup (biCoconutTree p s₁ s₂)` when $1 \le s_2$. -/
noncomputable def leafBasisMap (p s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) :
    LeafRelIdx s₁ s₂ → coneSandpileGroup (biCoconutTree p s₁ s₂)
  | Sum.inl () => basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨0, hs₂⟩)
  | Sum.inr (Sum.inl j) => basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j)
  | Sum.inr (Sum.inr k) =>
      basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨k.1 + 1, by omega⟩)

/-- Definitional formula for `leafBasisMap`. -/
theorem leafBasisMap_def (p s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) (i : LeafRelIdx s₁ s₂) :
    leafBasisMap p s₁ hs₂ i = match i with
      | Sum.inl () => basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨0, hs₂⟩)
      | Sum.inr (Sum.inl j) => basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j)
      | Sum.inr (Sum.inr k) =>
          basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨k.1 + 1, by omega⟩) := by rfl

/-- Splitting `Unit ⊕ Fin (n - 1) ≃ Fin n` at index `0` when $1 \le n$. -/
@[expose] def finSplitHead {n : ℕ} (hn : 1 ≤ n) : Unit ⊕ Fin (n - 1) ≃ Fin n where
  toFun
    | Sum.inl () => ⟨0, hn⟩
    | Sum.inr k => ⟨k.1 + 1, by omega⟩
  invFun i := if hi : i.1 = 0 then Sum.inl () else Sum.inr ⟨i.1 - 1, by omega⟩
  left_inv
    | Sum.inl () => rfl
    | Sum.inr k => by simp
  right_inv i := by
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
    · simp only [hi, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

/-- Evaluation of `finSplitHead` on `Sum.inl ()`. -/
@[simp, grind =] theorem finSplitHead_inl {n : ℕ} (hn : 1 ≤ n) :
    finSplitHead hn (Sum.inl ()) = ⟨0, hn⟩ := by rfl

/-- Evaluation of `finSplitHead` on `Sum.inr k`. -/
@[simp, grind =] theorem finSplitHead_inr {n : ℕ} (hn : 1 ≤ n) (k : Fin (n - 1)) :
    finSplitHead hn (Sum.inr k) = ⟨k.1 + 1, by omega⟩ := by rfl

private lemma sum_fin_split_head {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → M) :
    ∑ i : Fin n, g i = g ⟨0, hn⟩ + ∑ k : Fin (n - 1), g ⟨k.1 + 1, by omega⟩ := by
  rw [← (finSplitHead hn).sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]; rfl

/-- Every column of `leafRelMatrix p s₁ s₂` maps to `0` under `leafBasisMap` in
`coneSandpileGroup (biCoconutTree p s₁ s₂)` for $2 \le p$ and $1 \le s_2$. -/
theorem sum_leafRelMatrix_smul_leafBasisMap_eq_zero {p s₂ : ℕ} (s₁ : ℕ) (hp : 2 ≤ p)
    (hs₂ : 1 ≤ s₂) (c : LeafRelIdx s₁ s₂) :
    ∑ r : LeafRelIdx s₁ s₂, leafRelMatrix p s₁ s₂ r c • leafBasisMap p s₁ hs₂ r = 0 := by
  let r₀ := basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨0, hs₂⟩)
  let π₁ := basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 2, by omega⟩)
  let π₂ := basisCoset (biCoconutTree p s₁ s₂) (biCoconutPath ⟨p - 1, by omega⟩)
  have hπ₂ : π₂ = 2 • r₀ :=
    (two_smul_basisCoset_biCoconutRightLeaf (p := p) (s₁ := s₁) (s₂ := s₂) (by omega) ⟨0, hs₂⟩).symm
  have hπ₁ : π₁ = (2 * fCoeff s₂ - 1) • r₀ -
      ∑ k : Fin (s₂ - 1),
        basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf ⟨k.1 + 1, by omega⟩) := by
    have hlast := deg_smul_basisCoset_biCoconutPath_last (p := p) (s₁ := s₁) (s₂ := s₂) hp
    rw [sum_fin_split_head hs₂] at hlast
    change ((s₂ : ℤ) + 2) • π₂ = (r₀ + _) + π₁ at hlast
    rw [hπ₂, ← fCoeff_def] at hlast
    rw [eq_sub_of_add_eq' hlast.symm]; module
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
  rcases c with ⟨⟩ | (j' | k')
  · simp only [leafRelMatrix_def, leafBasisMap, Finset.sum_neg_distrib, neg_smul, ← Finset.smul_sum]
    have hrel := endPath_rel_leftLeaves (p := p) (s₁ := s₁) (s₂ := s₂) hp
    rw [← dCoeff_def, ← eCoeff_def] at hrel
    change dCoeff p s₁ • π₁ + eCoeff p s₁ • π₂ = _ at hrel
    rw [← hrel, hπ₁, hπ₂]; module
  · simp only [leafRelMatrix_def, leafBasisMap, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    have hrel := two_smul_basisCoset_biCoconutLeftLeaf_eq_last (p := p) (s₁ := s₁) (s₂ := s₂) hp j'
    rw [← gCoeff_def] at hrel
    change 2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j') =
      gCoeff p • π₁ - Int.fib (2 * (p : ℤ) - 4) • π₂ at hrel
    have hrel' : 2 • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j') =
        gCoeff p • π₁ + hCoeff p • π₂ := by rw [hrel, hCoeff_def]; module
    rw [hπ₁, hπ₂] at hrel'
    change (2 * (gCoeff p * fCoeff s₂ + hCoeff p) - gCoeff p) • r₀ +
      (-((2 : ℤ) • basisCoset (biCoconutTree p s₁ s₂) (biCoconutLeftLeaf j')) + _) = 0
    rw [ofNat_zsmul, hrel']; module
  · simp only [leafRelMatrix_def, leafBasisMap, zero_smul, Finset.sum_const_zero, zero_add,
      ite_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hk := two_smul_basisCoset_biCoconutRightLeaf (p := p) (s₁ := s₁) (s₂ := s₂) (by omega)
      ⟨k'.1 + 1, by omega⟩
    change 2 • basisCoset _ _ = π₂ at hk
    change (2 : ℤ) • r₀ + (-2 : ℤ) • basisCoset _ _ = 0
    rw [ofNat_zsmul, neg_zsmul, ofNat_zsmul, hk, hπ₂, add_neg_cancel]

private noncomputable def leafLinearMap (p s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) :
    (LeafRelIdx s₁ s₂ → ℤ) →ₗ[ℤ] coneSandpileGroup (biCoconutTree p s₁ s₂) where
  toFun v := ∑ i : LeafRelIdx s₁ s₂, v i • leafBasisMap p s₁ hs₂ i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Canonical `AddMonoidHom` from `Matrix.intCokernel (leafRelMatrix p s₁ s₂)` to
`coneSandpileGroup (biCoconutTree p s₁ s₂)` induced by `leafBasisMap` for $2 \le p$ and
$1 \le s_2$. -/
noncomputable def leafCokernelSurj {p s₂ : ℕ} (s₁ : ℕ) (hp : 2 ≤ p) (hs₂ : 1 ≤ s₂) :
    Matrix.intCokernel (leafRelMatrix p s₁ s₂) →+ coneSandpileGroup (biCoconutTree p s₁ s₂) :=
  (Submodule.liftQ (LinearMap.range (leafRelMatrix p s₁ s₂).mulVecLin)
    (leafLinearMap p s₁ hs₂) (by
      rintro _ ⟨w, rfl⟩; rw [LinearMap.mem_ker]
      have hw : w = ∑ c : LeafRelIdx s₁ s₂, w c • Pi.single c (1 : ℤ) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [map_smul, map_smul]
      have hcol : leafLinearMap p s₁ hs₂ ((leafRelMatrix p s₁ s₂).mulVecLin (Pi.single c 1)) =
          ∑ r : LeafRelIdx s₁ s₂, leafRelMatrix p s₁ s₂ r c • leafBasisMap p s₁ hs₂ r := by
        change ∑ r : LeafRelIdx s₁ s₂, _ = ∑ r : LeafRelIdx s₁ s₂, _
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, sum_leafRelMatrix_smul_leafBasisMap_eq_zero s₁ hp hs₂ c, smul_zero])).toAddMonoidHom

/-- Evaluation of `leafCokernelSurj` on a quotient coset `Submodule.Quotient.mk v`. -/
@[simp, grind =] theorem leafCokernelSurj_mk {p s₂ : ℕ} (s₁ : ℕ) (hp : 2 ≤ p) (hs₂ : 1 ≤ s₂)
    (v : LeafRelIdx s₁ s₂ → ℤ) :
    leafCokernelSurj s₁ hp hs₂ (Submodule.Quotient.mk v) =
      ∑ i : LeafRelIdx s₁ s₂, v i • leafBasisMap p s₁ hs₂ i := by rfl

/-- `leafCokernelSurj` is surjective onto `coneSandpileGroup (biCoconutTree p s₁ s₂)` for $2 \le p$,
$1 \le s_1$, and $1 \le s_2$. -/
theorem leafCokernelSurj_surjective {p s₁ s₂ : ℕ} (hp : 2 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Function.Surjective (leafCokernelSurj s₁ hp hs₂) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  have hgen := closure_leaf_basisCosets_eq_top
    (isTree_biCoconutTree (p := p) s₁ s₂ (by omega))
    (isSimpleLeaf_biCoconutRightLeaf (p := p) (s₁ := s₁) (by omega) ⟨0, hs₂⟩)
  rw [← hgen, AddSubgroup.closure_le]
  rintro _ ⟨v, ⟨hv, hvne⟩, rfl⟩
  have hsingle : ∀ i : LeafRelIdx s₁ s₂,
      leafBasisMap p s₁ hs₂ i ∈ (leafCokernelSurj s₁ hp hs₂).range := fun i ↦
    ⟨Submodule.Quotient.mk (Pi.single i 1), by simp [Pi.single_apply]⟩
  rcases v with i | (j | k)
  · exact (not_isSimpleLeaf_biCoconutPath (by omega) hs₁ hs₂ i hv).elim
  · exact hsingle (Sum.inr (Sum.inl j))
  · by_cases hk0 : k.1 = 0
    · exact absurd (congrArg biCoconutRightLeaf (Fin.ext hk0)) hvne
    · have hk_eq : k = ⟨k.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      change basisCoset (biCoconutTree p s₁ s₂) (biCoconutRightLeaf k) ∈ _
      rw [hk_eq]
      exact hsingle (Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩))

/-! ### 3. Block Lower-Triangular Reduction $M''$ and Determinant of `leafRelMatrix` -/

private lemma leafRelMatrix_map_eq_fromBlocks {R : Type*} [CommRing R] (p s₁ s₂ : ℕ) :
    (leafRelMatrix p s₁ s₂).map (Int.castRingHom R) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦
          2 * ((dCoeff p s₁ : R) * (fCoeff s₂ : R) + (eCoeff p s₁ : R)) - (dCoeff p s₁ : R))
        (Matrix.replicateRow Unit
          (Sum.elim
            (fun _ : Fin s₁ ↦ 2 * ((gCoeff p : R) * (fCoeff s₂ : R) + (hCoeff p : R)) -
              (gCoeff p : R))
            (fun _ : Fin (s₂ - 1) ↦ (2 : R))))
        (Matrix.replicateCol Unit
          (Sum.elim (fun _ : Fin s₁ ↦ (-1 : R)) (fun _ : Fin (s₂ - 1) ↦ -(dCoeff p s₁ : R))))
        (Matrix.fromBlocks
          ((-2 : R) • (1 : Matrix (Fin s₁) (Fin s₁) R)) 0
          (Matrix.of fun _ _ ↦ -(gCoeff p : R))
          ((-2 : R) • (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) R))) := by
  ext (_ | (j | k)) (_ | (j' | k'))
  · simp [leafRelMatrix_def]
  · simp [leafRelMatrix_def]
  · simp [leafRelMatrix_def]
  · simp [leafRelMatrix_def]
  · by_cases h : j = j' <;> simp [leafRelMatrix_def, h]
  · simp [leafRelMatrix_def]
  · simp [leafRelMatrix_def]
  · simp [leafRelMatrix_def]
  · by_cases h : k = k' <;> simp [leafRelMatrix_def, h]

/-- Left elimination factor $L$ for reducing `leafRelMatrix` to block lower-triangular form. -/
def step3Left {R : Type*} [CommRing R] (p s₁ s₂ : ℕ) (q : R) :
    Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R)
    (Matrix.replicateRow Unit
      (Sum.elim (fun _ : Fin s₁ ↦ (gCoeff p : R) * (fCoeff s₂ : R) + (hCoeff p : R) - (s₂ : R) * q)
        (fun _ : Fin (s₂ - 1) ↦ (1 : R))))
    0 1

/-- Right elimination factor $R$ for reducing `leafRelMatrix` to block lower-triangular form. -/
def step3Right {R : Type*} [CommRing R] (s₁ s₂ : ℕ) (q : R) :
    Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 0
    (Matrix.fromBlocks (1 : Matrix (Fin s₁) (Fin s₁) R) 0
      (Matrix.of fun _ _ ↦ -q) (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) R))

/-- Unimodularity `det = 1` for `step3Left`. -/
lemma det_step3Left {R : Type*} [CommRing R] (p s₁ s₂ : ℕ) (q : R) :
    (step3Left p s₁ s₂ q).det = 1 := by simp [step3Left]

/-- Unimodularity `det = 1` for `step3Right`. -/
lemma det_step3Right {R : Type*} [CommRing R] (s₁ s₂ : ℕ) (q : R) :
    (step3Right s₁ s₂ q).det = 1 := by simp [step3Right]

/-- Block lower-triangular multiplication identity `step3Left * leafRelMatrix * step3Right`. -/
lemma step3_mul_leafRelMatrix {R : Type*} [CommRing R] (p s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂)
    (q : R) (hq : 2 * q = (gCoeff p : R)) :
    step3Left p s₁ s₂ q * (leafRelMatrix p s₁ s₂).map (Int.castRingHom R) * step3Right s₁ s₂ q =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦
          2 * ((dCoeff p s₁ : R) * (fCoeff s₂ : R) + (eCoeff p s₁ : R)) -
            (s₂ : R) * (dCoeff p s₁ : R) -
            (s₁ : R) * ((gCoeff p : R) * (fCoeff s₂ : R) + (hCoeff p : R) - (s₂ : R) * q))
        0
        (Matrix.replicateCol Unit
          (Sum.elim (fun _ : Fin s₁ ↦ (-1 : R)) (fun _ : Fin (s₂ - 1) ↦ -(dCoeff p s₁ : R))))
        ((-2 : R) • (1 : Matrix (Fin s₁ ⊕ Fin (s₂ - 1)) (Fin s₁ ⊕ Fin (s₂ - 1)) R)) := by
  have hs₂_cast : ((s₂ - 1 : ℕ) : R) = (s₂ : R) - 1 := by rw [Nat.cast_sub hs₂, Nat.cast_one]
  rw [leafRelMatrix_map_eq_fromBlocks, step3Left, step3Right, Matrix.mul_assoc,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  have hUR :
      Matrix.replicateRow Unit
          (Sum.elim
            (fun _ : Fin s₁ ↦ 2 * ((gCoeff p : R) * (fCoeff s₂ : R) + (hCoeff p : R)) -
              (gCoeff p : R))
            (fun _ : Fin (s₂ - 1) ↦ (2 : R))) *
        Matrix.fromBlocks (1 : Matrix (Fin s₁) (Fin s₁) R) 0
          (Matrix.of fun _ _ ↦ -q) (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) R) =
        Matrix.replicateRow Unit
          (Sum.elim
            (fun _ : Fin s₁ ↦ 2 * ((gCoeff p : R) * (fCoeff s₂ : R) + (hCoeff p : R)) -
              (s₂ : R) * (gCoeff p : R))
            (fun _ : Fin (s₂ - 1) ↦ (2 : R))) := by
    ext ⟨⟩ (j | k)
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.replicateRow_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs₂_cast, show 2 * (-q) = -(2 * q) by ring, hq]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hDR :
      Matrix.fromBlocks ((-2 : R) • (1 : Matrix (Fin s₁) (Fin s₁) R)) 0
          (Matrix.of fun (_ : Fin (s₂ - 1)) (_ : Fin s₁) ↦ -(gCoeff p : R))
          ((-2 : R) • (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) R)) *
        Matrix.fromBlocks (1 : Matrix (Fin s₁) (Fin s₁) R) 0
          (Matrix.of fun (_ : Fin (s₂ - 1)) (_ : Fin s₁) ↦ -q)
          (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) R) =
        (-2 : R) • (1 : Matrix (Fin s₁ ⊕ Fin (s₂ - 1)) (Fin s₁ ⊕ Fin (s₂ - 1)) R) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.smul_mul,
      Matrix.one_mul]
    have h21 : Matrix.of (fun (_ : Fin (s₂ - 1)) (_ : Fin s₁) ↦ -(gCoeff p : R)) +
        (-2 : R) • Matrix.of (fun (_ : Fin (s₂ - 1)) (_ : Fin s₁) ↦ -q) = 0 := by
      ext k j; simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, ← hq]; ring
    rw [h21]
    ext (j₁ | k₁) (j₂ | k₂)
    · by_cases h : j₁ = j₂ <;> simp [h]
    · simp
    · simp
    · by_cases h : k₁ = k₂ <;> simp [h]
  rw [hUR, hDR, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
  congr 1
  · ext ⟨⟩ ⟨⟩
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs₂_cast]; ring
  · ext ⟨⟩ (j | k)
    · simp only [Matrix.add_apply, Matrix.replicateRow_apply, Sum.elim_inl, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply, ← hq]; ring
    · simp only [Matrix.add_apply, Matrix.replicateRow_apply, Sum.elim_inr, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]; ring

/-- Block lower-triangular rational matrix $M''$ obtained from `leafRelMatrix` by row and column
elimination, with upper-left entry `xVal p s₁ s₂` and remaining diagonal entries `-2`. -/
def lowerTriRelMatrix (p s₁ s₂ : ℕ) : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xVal p s₁ s₂) 0
    (Matrix.replicateCol Unit
      (Sum.elim (fun _ : Fin s₁ ↦ (-1 : ℚ)) (fun _ : Fin (s₂ - 1) ↦ -(dCoeff p s₁ : ℚ))))
    ((-2 : ℚ) • (1 : Matrix (Fin s₁ ⊕ Fin (s₂ - 1)) (Fin s₁ ⊕ Fin (s₂ - 1)) ℚ))

/-- Definitional formula for `lowerTriRelMatrix`. -/
theorem lowerTriRelMatrix_def (p s₁ s₂ : ℕ) :
    lowerTriRelMatrix p s₁ s₂ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xVal p s₁ s₂) 0
        (Matrix.replicateCol Unit
          (Sum.elim (fun _ : Fin s₁ ↦ (-1 : ℚ)) (fun _ : Fin (s₂ - 1) ↦ -(dCoeff p s₁ : ℚ))))
        ((-2 : ℚ) • (1 : Matrix (Fin s₁ ⊕ Fin (s₂ - 1)) (Fin s₁ ⊕ Fin (s₂ - 1)) ℚ)) := by rfl

/-- Determinant of `lowerTriRelMatrix p s₁ s₂` for $1 \le s_2$. -/
theorem det_lowerTriRelMatrix (p s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) :
    (lowerTriRelMatrix p s₁ s₂).det = (-2 : ℚ) ^ (s₁ + s₂ - 1) * xVal p s₁ s₂ := by
  rw [lowerTriRelMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.of_apply,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    show s₁ + (s₂ - 1) = s₁ + s₂ - 1 by omega, mul_comm]

/-- Exact determinant formula $\det(M') = (-1)^{s_1 + s_2 - 1} t(p, s_1, s_2)$ for $1 \le p$,
$1 \le s_1$, and $1 \le s_2$. -/
theorem det_leafRelMatrix {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (leafRelMatrix p s₁ s₂).det = (-1 : ℤ) ^ (s₁ + s₂ - 1) * (tCount p s₁ s₂ : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hred := step3_mul_leafRelMatrix (R := ℚ) p s₁ hs₂ ((gCoeff p : ℚ) / 2) (by ring)
  have hx : 2 * ((dCoeff p s₁ : ℚ) * (fCoeff s₂ : ℚ) + (eCoeff p s₁ : ℚ)) -
      (s₂ : ℚ) * (dCoeff p s₁ : ℚ) -
      (s₁ : ℚ) * ((gCoeff p : ℚ) * (fCoeff s₂ : ℚ) + (hCoeff p : ℚ) -
        (s₂ : ℚ) * ((gCoeff p : ℚ) / 2)) = xVal p s₁ s₂ := by
    rw [xVal_eq_block_expr p s₁ s₂, dCoeff_def, eCoeff_def, fCoeff_def, gCoeff_def, hCoeff_def]
    push_cast; ring
  rw [hx, ← lowerTriRelMatrix_def] at hred
  have hmap : ((leafRelMatrix p s₁ s₂).map (Int.castRingHom ℚ)).det =
      ((leafRelMatrix p s₁ s₂).det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det (leafRelMatrix p s₁ s₂)).symm
  have hdetQ := congrArg Matrix.det hred
  rw [Matrix.det_mul, Matrix.det_mul, det_step3Left, det_step3Right, one_mul, mul_one, hmap,
    det_lowerTriRelMatrix p s₁ hs₂, xVal_eq_aParam_div_two hp hs₁ hs₂] at hdetQ
  rw [hdetQ]
  have hpow : (-2 : ℚ) ^ (s₁ + s₂ - 1) =
      (-1 : ℚ) ^ (s₁ + s₂ - 1) * 2 * (2 : ℚ) ^ (s₁ + s₂ - 2) := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by ring, mul_pow,
      show s₁ + s₂ - 1 = (s₁ + s₂ - 2) + 1 by omega, pow_succ (2 : ℚ) (s₁ + s₂ - 2)]; ring
  have ha : (2 : ℚ) ^ (s₁ + s₂ - 2) * (aParam p s₁ s₂ : ℚ) = (tCount p s₁ s₂ : ℚ) := by
    exact_mod_cast two_pow_mul_aParam hp hs₁ hs₂
  push_cast; rw [hpow]
  linear_combination ((-1 : ℚ) ^ (s₁ + s₂ - 1)) * ha

/-- Absolute determinant $|\det(M')| = t(p, s_1, s_2)$ for $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem natAbs_det_leafRelMatrix {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (leafRelMatrix p s₁ s₂).det.natAbs = tCount p s₁ s₂ := by
  rw [det_leafRelMatrix hp hs₁ hs₂, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]

/-- Nonsingularity $\det(M') \ne 0$ for $1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem det_leafRelMatrix_ne_zero {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    (leafRelMatrix p s₁ s₂).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_det_leafRelMatrix hp hs₁ hs₂]
  exact (tCount_pos hp s₁ s₂).ne'

/-- Integer cokernel cardinality $|\mathbb{Z}^{s_1 + s_2} / \mathrm{im}(M')| = t(p, s_1, s_2)$ for
$1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem natCard_intCokernel_leafRelMatrix {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    Nat.card (Matrix.intCokernel (leafRelMatrix p s₁ s₂)) = tCount p s₁ s₂ :=
  (Matrix.natCard_intCokernel_of_det_ne_zero (det_leafRelMatrix_ne_zero hp hs₁ hs₂)).trans
    (natAbs_det_leafRelMatrix hp hs₁ hs₂)

/-! ### 4. Unimodular Cokernel Reduction Toolkit -/

/-- Congruence equivalence on `Matrix.intCokernel` from matrix equality. -/
def intCokernelCongr {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} (h : A = B) :
    Matrix.intCokernel A ≃+ Matrix.intCokernel B := h ▸ AddEquiv.refl _

/-- Congruence equivalence on `ZMod` from modulus equality. -/
def zmodCongr {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := h ▸ AddEquiv.refl _

/-- Projection equivalence `ZMod 1 × G ≃+ G`. -/
def zmodOneProdEquiv (G : Type*) [AddCommMonoid G] : ZMod 1 × G ≃+ G where
  toFun q := q.2
  invFun g := (0, g)
  left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Splitting equivalence `(∀ i : Fin 2, F i) ≃+ F 0 × F 1`. -/
def piFinTwoAddEquiv (F : Fin 2 → Type*) [∀ i, AddCommMonoid (F i)] :
    (∀ i : Fin 2, F i) ≃+ F 0 × F 1 where
  toFun f := (f 0, f 1)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Domain-reindexing equivalence on function groups `(α → G) ≃+ (β → G)`. -/
def piCongrLeftAddEquiv {α β G : Type*} [AddCommMonoid G] (e : α ≃ β) :
    (α → G) ≃+ (β → G) where
  toFun f := f ∘ e.symm
  invFun g := g ∘ e
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_add' _ _ := rfl

/-- Prepends a `ZMod 2` factor to `Fin n → ZMod 2`. -/
def zmodTwoProdPiEquiv (n : ℕ) :
    ZMod 2 × (Fin n → ZMod 2) ≃+ (Fin (n + 1) → ZMod 2) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv _ := by simp
  right_inv f := by ext i; cases i using Fin.cases <;> simp
  map_add' _ _ := by ext i; cases i using Fin.cases <;> simp

/-- Independent row and column permutation invariance for `Matrix.intCokernel`. -/
def intCokernelEquivSubmatrix₂ {α ι : Type*} [Fintype α] [Fintype ι]
    (eRow eCol : α ≃ ι) (M : Matrix ι ι ℤ) :
    Matrix.intCokernel (M.submatrix eRow eCol) ≃+ Matrix.intCokernel M := by
  let ψ : (α → ℤ) ≃+ (ι → ℤ) :=
    ⟨⟨(· ∘ eRow.symm), (· ∘ eRow), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, fun _ _ ↦ rfl⟩
  refine QuotientAddGroup.congr _ _ ψ ?_
  ext w
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  refine ⟨fun ⟨_, ⟨v, hv⟩, h⟩ ↦ ⟨v ∘ eCol.symm, funext fun i ↦ ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨(M.submatrix eRow eCol) *ᵥ (u ∘ eCol), ⟨u ∘ eCol, rfl⟩, funext fun i ↦ ?_⟩⟩
  · rw [← h, ← hv]; simp [ψ, Matrix.mulVec, dotProduct, ← eCol.sum_comp]
  · rw [← hu]; simp [ψ, Matrix.mulVec, dotProduct, ← eCol.sum_comp]

/-- Block-diagonal splitting of `Matrix.intCokernel`. -/
noncomputable def intCokernelFromBlocksZero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₁ ℤ) (C : Matrix ι₂ ι₂ ℤ) :
    Matrix.intCokernel (Matrix.fromBlocks B 0 0 C) ≃+
      Matrix.intCokernel B × Matrix.intCokernel C := by
  let φ : (ι₁ ⊕ ι₂ → ℤ) →+ Matrix.intCokernel B × Matrix.intCokernel C :=
    { toFun := fun x ↦ (Submodule.Quotient.mk (x ∘ Sum.inl), Submodule.Quotient.mk (x ∘ Sum.inr))
      map_zero' := by change (Submodule.Quotient.mk 0, Submodule.Quotient.mk 0) = 0; simp
      map_add' := fun x y ↦ by
        change (Submodule.Quotient.mk ((x ∘ Sum.inl) + (y ∘ Sum.inl)),
          Submodule.Quotient.mk ((x ∘ Sum.inr) + (y ∘ Sum.inr))) = _; simp }
  have hsurj : Function.Surjective φ := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    exact ⟨Sum.elim x₁ x₂, rfl⟩
  have hker : φ.ker = (LinearMap.range (Matrix.fromBlocks B 0 0 C).mulVecLin).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply,
      Submodule.mem_toAddSubgroup]
    refine ⟨fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ ⟨Sum.elim v₁ v₂, ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    · ext (i₁ | i₂)
      · simpa [Matrix.fromBlocks_mulVec] using congrFun hv₁ i₁
      · simpa [Matrix.fromBlocks_mulVec] using congrFun hv₂ i₂
    · exact ⟨⟨v ∘ Sum.inl, funext fun i₁ ↦ by
          simpa [Matrix.fromBlocks_mulVec] using congrFun hv (Sum.inl i₁)⟩,
        ⟨v ∘ Sum.inr, funext fun i₂ ↦ by
          simpa [Matrix.fromBlocks_mulVec] using congrFun hv (Sum.inr i₂)⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Cokernel equivalence for diagonal integer matrices. -/
noncomputable def intCokernelDiagonalEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℤ) :
    Matrix.intCokernel (Matrix.diagonal d) ≃+ ∀ i : ι, ZMod (d i).natAbs := by
  let φ : (ι → ℤ) →+ ∀ i : ι, ZMod (d i).natAbs :=
    { toFun := fun x i ↦ (x i : ZMod (d i).natAbs)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hsurj : Function.Surjective φ := fun y ↦ by
    choose z hz using fun i ↦ ZMod.intCast_surjective (y i)
    exact ⟨z, funext hz⟩
  have hker : φ.ker = (LinearMap.range (Matrix.diagonal d).mulVecLin).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
      Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    exact ⟨fun h ↦ by choose v hv using h; exact ⟨v, fun i ↦ (hv i).symm⟩,
      fun ⟨v, hv⟩ i ↦ ⟨v i, (hv i).symm⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Cokernel equivalence for `(±2) • 1`. -/
noncomputable def intCokernelTwoSmulOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℤ} (hs : s.natAbs = 2) :
    Matrix.intCokernel (s • (1 : Matrix ι ι ℤ)) ≃+ (ι → ZMod 2) :=
  (intCokernelCongr (by ext i j; by_cases h : i = j <;> simp [h] :
    (s • (1 : Matrix ι ι ℤ)) = Matrix.diagonal (fun _ : ι ↦ s))).trans <|
    (intCokernelDiagonalEquiv (fun _ : ι ↦ s)).trans (hs ▸ AddEquiv.refl _)

private noncomputable def intCokernelUnitPivotBlock {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : ℤ} (hu : u * u = 1) (r c : κ → ℤ) (D : Matrix κ κ ℤ) :
    Matrix.intCokernel
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ u) (Matrix.replicateRow Unit r)
        (Matrix.replicateCol Unit c) D) ≃+
      Matrix.intCokernel (Matrix.of fun i j : κ ↦ D i j - c i * u * r j) := by
  let L : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℤ :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol Unit (fun i ↦ -(c i * u))) 1
  let R : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℤ :=
    Matrix.fromBlocks 1 (Matrix.replicateRow Unit (fun j ↦ -(u * r j))) 0 1
  have hL : IsUnit L.det := by simp [L]
  have hR : IsUnit R.det := by simp [R]
  have hmul : L * Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ u) (Matrix.replicateRow Unit r)
      (Matrix.replicateCol Unit c) D * R =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ u) 0 0
        (Matrix.of fun i j : κ ↦ D i j - c i * u * r j) := by
    dsimp only [L, R]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    have h21 : Matrix.replicateCol Unit (fun i ↦ -(c i * u)) * Matrix.of (fun _ _ : Unit ↦ u) +
        Matrix.replicateCol Unit c = 0 := by
      ext i ⟨⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
        Matrix.of_apply, Matrix.zero_apply]
      linear_combination -c i * hu
    rw [h21, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · ext ⟨⟩ j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
        Matrix.replicateRow_apply, Matrix.zero_apply]
      linear_combination -r j * hu
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Matrix.of_apply]; ring
  have hu_abs : u.natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_right (Int.natAbs_mul u u ▸ congrArg Int.natAbs hu)
  let eUnit : Matrix.intCokernel (Matrix.of fun _ _ : Unit ↦ u) ≃+ ZMod 1 :=
    (intCokernelCongr (by ext ⟨⟩ ⟨⟩; simp :
      (Matrix.of fun _ _ : Unit ↦ u) = Matrix.diagonal (fun _ : Unit ↦ u))).trans <|
      (intCokernelDiagonalEquiv (fun _ : Unit ↦ u)).trans
        ((AddEquiv.piUnique _).trans (zmodCongr hu_abs))
  exact (Matrix.intCokernelEquivOfUnitMul hL hR).symm.trans <|
    (intCokernelCongr hmul).trans <|
      (intCokernelFromBlocksZero _ _).trans <|
        (eUnit.prodCongr (AddEquiv.refl _)).trans (zmodOneProdEquiv _)

/-- Eliminates a `-1` pivot entry from `Matrix.intCokernel M`. -/
noncomputable def intCokernelPivotElim {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (eRow eCol : Unit ⊕ κ ≃ ι) (M : Matrix ι ι ℤ)
    (hpiv : M (eRow (Sum.inl ())) (eCol (Sum.inl ())) = -1) :
    Matrix.intCokernel M ≃+
      Matrix.intCokernel (Matrix.of fun i j : κ ↦
        M (eRow (Sum.inr i)) (eCol (Sum.inr j)) +
          M (eRow (Sum.inr i)) (eCol (Sum.inl ())) *
            M (eRow (Sum.inl ())) (eCol (Sum.inr j))) := by
  have hblk : M.submatrix eRow eCol =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ))
        (Matrix.replicateRow Unit (fun j ↦ M (eRow (Sum.inl ())) (eCol (Sum.inr j))))
        (Matrix.replicateCol Unit (fun i ↦ M (eRow (Sum.inr i)) (eCol (Sum.inl ()))))
        (Matrix.of fun i j : κ ↦ M (eRow (Sum.inr i)) (eCol (Sum.inr j))) := by
    ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [hpiv]
  exact (intCokernelEquivSubmatrix₂ eRow eCol M).symm.trans <|
    (intCokernelCongr hblk).trans <|
      (intCokernelUnitPivotBlock (by norm_num) _ _ _).trans
        (intCokernelCongr (by ext i j; simp only [Matrix.of_apply]; ring))

/-- Cokernel decomposition `Matrix.intCokernel A ≃+ ZMod g × ZMod m` for a `2 × 2` integer matrix
of determinant `±(g * m)` and entry content `g ∣ m`. -/
lemma intCokernel_fin2_of_content {A : Matrix (Fin 2) (Fin 2) ℤ} {g m : ℕ}
    (hg : 0 < g) (hm : 0 < m) (hgm : g ∣ m) (hdet : A.det.natAbs = g * m)
    (hdvd : ∀ e : ℤ, (∀ i j, e ∣ A i j) ↔ e ∣ (g : ℤ)) :
    Nonempty (Matrix.intCokernel A ≃+ ZMod g × ZMod m) := by
  have hA_ne : A.det ≠ 0 := by rw [← Int.natAbs_ne_zero, hdet]; positivity
  let s : ℤ := if A.det = ((g * m : ℕ) : ℤ) then 1 else -1
  have hs_sq : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  have hs_det : s * (g : ℤ) * (m : ℤ) = A.det := by
    simp only [s]; split_ifs with h
    · push_cast at h; linarith
    · rcases Int.natAbs_eq A.det with hpos | hneg
      · rw [hdet] at hpos; exact absurd hpos h
      · rw [hdet] at hneg; push_cast at hneg; linarith
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![s * (g : ℤ), (m : ℤ)]
  have hBdet : B.det = A.det := by simp [B, hs_det]
  have hBdvd : ∀ e : ℤ, (∀ i j, e ∣ A i j) ↔ ∀ i j, e ∣ B i j := fun e ↦ by
    rw [hdvd e]
    refine ⟨fun heg i j ↦ ?_, fun hB0 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [B, Fin.zero_eta, Fin.mk_one,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), dvd_zero]
      · exact dvd_mul_of_dvd_right heg s
      · exact heg.trans (Int.ofNat_dvd.mpr hgm)
    · obtain ⟨k, hk⟩ := (by simpa [B] using hB0 0 0 : e ∣ s * (g : ℤ))
      exact ⟨s * k, by linear_combination s * hk - (g : ℤ) * hs_sq⟩
  obtain ⟨P, Q, hPQ⟩ := Matrix.exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff hA_ne hBdet hBdvd
  have hP : IsUnit (P : Matrix (Fin 2) (Fin 2) ℤ).det := by simp [P.prop]
  have hQ : IsUnit (Q : Matrix (Fin 2) (Fin 2) ℤ).det := by simp [Q.prop]
  have hs_abs : (![s * (g : ℤ), (m : ℤ)] 0).natAbs = g := by
    have h1 : s.natAbs = 1 :=
      Nat.eq_one_of_mul_eq_one_right (Int.natAbs_mul s s ▸ congrArg Int.natAbs hs_sq)
    simp [Int.natAbs_mul, h1]
  have hm_abs : (![s * (g : ℤ), (m : ℤ)] 1).natAbs = m := by simp
  exact ⟨(Matrix.intCokernelEquivOfUnitMul hP hQ).symm.trans <|
    (intCokernelCongr hPQ).trans <|
      (intCokernelDiagonalEquiv _).trans <|
        (piFinTwoAddEquiv _).trans ((zmodCongr hs_abs).prodCongr (zmodCongr hm_abs))⟩

end Papers.arxiv_2602_18621
