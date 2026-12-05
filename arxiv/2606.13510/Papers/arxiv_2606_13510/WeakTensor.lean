module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Hong-Jun Ge, "Wang-Qiu-Hu
   switching and isomorphism", arXiv:2606.13510, https://arxiv.org/abs/2606.13510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic
public import Papers.arxiv_2606_13510.Preliminaries
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Weak Tensor Products and Wang-Qiu-Hu Switching

Formalization of weak tensor products $\mathcal{H} \times G$ of a looped graph $\mathcal{H}$
and a simple graph $G$, length-two walk counts $\lambda_{\mathcal{H}}^+(u, v)$, the row-switched
matrix $A^{\mathrm{r}} = Q A$, the fibre switching matrix $\widehat{Q}_i$, the fibre WQH
partition, and the cospectrality and non-isomorphism theorem for $\mathcal{H} \times G$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13510.weakTensorProd`,
  `Papers.arxiv_2606_13510.adjMatrix_weakTensorProd`,
  `Papers.arxiv_2606_13510.twoWalkCount`,
  `Papers.arxiv_2606_13510.twoWalkCount_toLoopedGraph_eq_commonNeighborsCount`.
* `Papers.arxiv_2606_13510.rowSwitchedMatrix`,
  `Papers.arxiv_2606_13510.rowSwitchedMatrix_zero_or_one`,
  `Papers.arxiv_2606_13510.rowSwitchedMatrix_mul_adjMatrix_nonneg_int`.
* `Papers.arxiv_2606_13510.fibreSwitchMatrix`,
  `Papers.arxiv_2606_13510.fibreSwitchedMatrix`,
  `Papers.arxiv_2606_13510.fibreSwitchedMatrix_apply`,
  `Papers.arxiv_2606_13510.loopedNeighborFinset`,
  `Papers.arxiv_2606_13510.fibreWQHPartition`.
* `Papers.arxiv_2606_13510.isWQHType_weakTensorProd`,
  `Papers.arxiv_2606_13510.fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch`,
  `Papers.arxiv_2606_13510.areCospectral_weakTensorProd_wqhSwitch`,
  `Papers.arxiv_2606_13510.extCommonNeighborMultiset_weakTensorProd_ne`,
  `Papers.arxiv_2606_13510.isEmpty_iso_weakTensorProd_wqhSwitch`,
  `Papers.arxiv_2606_13510.weakTensorProd_wqhSwitch_main`.

## Source correspondence

Section 4 of `arXiv:2606.13510`:
* Weak tensor product $\mathcal{H} \times G$ and $\lambda_{\mathcal{H}}^+(u, v)$ (lines 790–810).
* Row-switched matrix $A^{\mathrm{r}} = Q A$ and `\label{eq:Qhat}` $\widehat{Q}_i$
  (lines 817–833).
* `\label{thm:WQH-weak-tensor}` and `\label{eq:Bi-prime}` (lines 835–1025).

## Formalization Notes

None.
-/

public section
open scoped Matrix Kronecker
open PaperLib.SimpleGraph

namespace SimpleGraph
export PaperLib.SimpleGraph (toLoopedGraph withLoops)
end SimpleGraph

namespace Papers.arxiv_2606_13510

/-! ### 1. Weak Tensor Product and Length-Two Walk Counts -/

section WeakTensorProd

variable {W V : Type*}

/-- The weak tensor product $\mathcal{H} \times G$ of a looped graph `H : LoopedGraph W` and a
simple graph `G : SimpleGraph V` on `W × V`, where `(u, x)` and `(v, y)` are adjacent iff
`H.Adj u v ∧ G.Adj x y`. -/
def weakTensorProd (H : LoopedGraph W) (G : SimpleGraph V) : SimpleGraph (W × V) where
  Adj p q := H.Adj p.1 q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨H.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.2 h.2⟩

/-- Definitional expansion of adjacency in `weakTensorProd H G`. -/
lemma weakTensorProd_def (H : LoopedGraph W) (G : SimpleGraph V) (p q : W × V) :
    (weakTensorProd H G).Adj p q = (H.Adj p.1 q.1 ∧ G.Adj p.2 q.2) := by rfl

/-- Adjacency characterization for `weakTensorProd H G`. -/
@[simp, grind =]
lemma weakTensorProd_adj {H : LoopedGraph W} {G : SimpleGraph V} {p q : W × V} :
    (weakTensorProd H G).Adj p q ↔ H.Adj p.1 q.1 ∧ G.Adj p.2 q.2 := by rfl

/-- Decidable adjacency on `weakTensorProd H G`. -/
instance instDecidableRelWeakTensorProdAdj (H : LoopedGraph W) (G : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel G.Adj] : DecidableRel (weakTensorProd H G).Adj :=
  fun p q ↦ inferInstanceAs <| Decidable (H.Adj p.1 q.1 ∧ G.Adj p.2 q.2)

/-- The adjacency matrix of `weakTensorProd H G` over `R` equals the Kronecker product
`H.adjMatrix R ⊗ₖ G.adjMatrix R`. -/
lemma adjMatrix_weakTensorProd (H : LoopedGraph W) (G : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (R : Type*) [MulZeroOneClass R] :
    (weakTensorProd H G).adjMatrix R = H.adjMatrix R ⊗ₖ G.adjMatrix R := by
  ext ⟨u, x⟩ ⟨v, y⟩
  simp only [SimpleGraph.adjMatrix_apply, weakTensorProd_adj, Matrix.kronecker_apply,
    LoopedGraph.adjMatrix_apply]
  by_cases hH : H.Adj u v <;> by_cases hG : G.Adj x y <;> simp [hH, hG]

/-- The number of length-two walks $\lambda_{\mathcal{H}}^+(u, v) = (A_{\mathcal{H}}^2)_{u v}$
from `u` to `v` in a finite looped graph `H`. -/
noncomputable def twoWalkCount [Fintype W] [DecidableEq W] (H : LoopedGraph W) (u v : W) : ℕ :=
  ((H.adjMatrix ℕ) ^ 2) u v

/-- Definitional expansion of `twoWalkCount H u v`. -/
lemma twoWalkCount_def [Fintype W] [DecidableEq W] (H : LoopedGraph W) (u v : W) :
    twoWalkCount H u v = ((H.adjMatrix ℕ) ^ 2) u v := by rfl

/-- Explicit middle-vertex cardinality expression for `twoWalkCount H u v`. -/
lemma twoWalkCount_eq_card_filter [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (u v : W) :
    twoWalkCount H u v = (Finset.univ.filter fun w ↦ H.Adj u w ∧ H.Adj w v).card := by
  rw [twoWalkCount_def, sq, Matrix.mul_apply]
  have hterm : ∀ w : W, H.adjMatrix ℕ u w * H.adjMatrix ℕ w v =
      if H.Adj u w ∧ H.Adj w v then 1 else 0 := fun w ↦ by
    rw [LoopedGraph.adjMatrix_apply, LoopedGraph.adjMatrix_apply]
    by_cases h₁ : H.Adj u w <;> by_cases h₂ : H.Adj w v <;> simp [h₁, h₂]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-- The `(u, v)`-entry of `(H.adjMatrix R) ^ 2` over any semiring `R` equals
`(twoWalkCount H u v : R)`. -/
lemma twoWalkCount_cast_eq_adjMatrix_sq_apply [Fintype W] [DecidableEq W]
    {R : Type*} [Semiring R] (H : LoopedGraph W) (u v : W) :
    (H.adjMatrix R ^ 2) u v = (twoWalkCount H u v : R) := by
  rw [twoWalkCount_def, sq, sq, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h₁ : H.adjMatrix R u w = ((H.adjMatrix ℕ u w : ℕ) : R) := by
    rw [← H.map_adjMatrix_ringHom (Nat.castRingHom R), Matrix.map_apply]; rfl
  have h₂ : H.adjMatrix R w v = ((H.adjMatrix ℕ w v : ℕ) : R) := by
    rw [← H.map_adjMatrix_ringHom (Nat.castRingHom R), Matrix.map_apply]; rfl
  rw [h₁, h₂, Nat.cast_mul]

/-- When `H = K.toLoopedGraph` is simple, `twoWalkCount K.toLoopedGraph u v` equals the usual
common-neighbour count `commonNeighborsCount K u v`. -/
lemma twoWalkCount_toLoopedGraph_eq_commonNeighborsCount [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (u v : W) :
    twoWalkCount K.toLoopedGraph u v = commonNeighborsCount K u v := by
  rw [twoWalkCount_def, adjMatrix_toLoopedGraph,
    commonNeighborsCount_eq_adjMatrix_sq_apply (R := ℕ) K u v, Nat.cast_id]

/-- Common-neighbour counts in `weakTensorProd H G` factor multiplicatively as
`twoWalkCount H u v * commonNeighborsCount G x y`. -/
lemma commonNeighborsCount_weakTensorProd [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (H : LoopedGraph W) (G : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel G.Adj] (u v : W) (x y : V) :
    commonNeighborsCount (weakTensorProd H G) (u, x) (v, y) =
      twoWalkCount H u v * commonNeighborsCount G x y := by
  have h1 := commonNeighborsCount_eq_adjMatrix_sq_apply (R := ℕ) (weakTensorProd H G) (u, x) (v, y)
  have h2 := commonNeighborsCount_eq_adjMatrix_sq_apply (R := ℕ) G x y
  rw [Nat.cast_id] at h1 h2
  have hmul := (Matrix.mul_kronecker_mul (H.adjMatrix ℕ) (H.adjMatrix ℕ)
    (G.adjMatrix ℕ) (G.adjMatrix ℕ)).symm
  rw [← h1, adjMatrix_weakTensorProd, sq, hmul, Matrix.kronecker_apply,
    ← sq, ← sq, twoWalkCount_def, h2]

end WeakTensorProd

/-! ### 2. Row-Switched Matrix, Fibre Switching Matrix, and Fibre WQH Partition -/

section FibreSwitching

variable {W V : Type*} [Fintype V] [DecidableEq V]

/-- The row-switched matrix $A^{\mathrm{r}} = Q A$ associated with a graph `G` and partition `P`. -/
noncomputable def rowSwitchedMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) : Matrix V V ℝ :=
  wqhMatrix P * G.adjMatrix ℝ

/-- Definitional expansion of `rowSwitchedMatrix`. -/
lemma rowSwitchedMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) :
    rowSwitchedMatrix G P = wqhMatrix P * G.adjMatrix ℝ := by rfl

/-- The transpose of $A^{\mathrm{r}} = Q A$ is $A Q$. -/
lemma rowSwitchedMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) :
    (rowSwitchedMatrix G P)ᵀ = G.adjMatrix ℝ * wqhMatrix P := by
  rw [rowSwitchedMatrix_def, Matrix.transpose_mul, transpose_wqhMatrix,
    SimpleGraph.transpose_adjMatrix]

/-- On rows `x ∈ P.Y`, `rowSwitchedMatrix G P` coincides entrywise with `G.adjMatrix ℝ`. -/
lemma rowSwitchedMatrix_apply_of_mem_Y (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : WQHPartition V} {x : V} (hx : x ∈ P.Y) (y : V) :
    rowSwitchedMatrix G P x y = G.adjMatrix ℝ x y := by
  rw [rowSwitchedMatrix_def, Matrix.mul_apply]
  have hterm : ∀ z : V, wqhMatrix P x z * G.adjMatrix ℝ z y =
      if x = z then G.adjMatrix ℝ z y else 0 := fun z ↦ by
    rw [wqhMatrix_apply_of_mem_Y_left P hx z]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private lemma sum_subset_adjMatrix_eq_setDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (y : V) :
    ∑ z ∈ U, G.adjMatrix ℝ z y = (setDegree G U y : ℝ) := by
  rw [setDegree_eq_card_filter]
  have hterm : ∀ z : V, G.adjMatrix ℝ z y = if G.Adj y z then (1 : ℝ) else 0 := fun z ↦ by
    simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]
  simp_rw [hterm, Finset.sum_boole]

private lemma rowSwitchedMatrix_apply_of_mem_C₁_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : WQHPartition V} {x : V} (hx : x ∈ P.C₁) (y : V) :
    rowSwitchedMatrix G P x y = G.adjMatrix ℝ x y -
      (1 / (P.C₁.card : ℝ)) * ((setDegree G P.C₁ y : ℝ) - (setDegree G P.C₂ y : ℝ)) := by
  rw [rowSwitchedMatrix_def, Matrix.mul_apply, ← P.S_union_Y,
    Finset.sum_union P.disj_S_Y, WQHPartition.S_def, Finset.sum_union P.disj_C₁_C₂]
  have hY : ∑ z ∈ P.Y, wqhMatrix P x z * G.adjMatrix ℝ z y = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hne : x ≠ z := fun h ↦ Finset.disjoint_left.mp P.disj_S_Y (P.mem_S.mpr (Or.inl hx))
        (h ▸ hz)
      rw [wqhMatrix_apply_of_mem_Y_right P x hz, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        zero_mul]
  have hC₁ : ∑ z ∈ P.C₁, wqhMatrix P x z * G.adjMatrix ℝ z y =
      G.adjMatrix ℝ x y - (1 / (P.C₁.card : ℝ)) * ∑ z ∈ P.C₁, G.adjMatrix ℝ z y := by
    have ht : ∀ z ∈ P.C₁, wqhMatrix P x z * G.adjMatrix ℝ z y =
        (if x = z then G.adjMatrix ℝ z y else 0) -
          (1 / (P.C₁.card : ℝ)) * G.adjMatrix ℝ z y := fun z hz ↦ by
      rw [wqhMatrix_apply_of_mem_C₁_mem_C₁ P hx hz]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [hx]
  have hC₂ : ∑ z ∈ P.C₂, wqhMatrix P x z * G.adjMatrix ℝ z y =
      (1 / (P.C₁.card : ℝ)) * ∑ z ∈ P.C₂, G.adjMatrix ℝ z y := by
    have ht : ∀ z ∈ P.C₂, wqhMatrix P x z * G.adjMatrix ℝ z y =
        (1 / (P.C₁.card : ℝ)) * G.adjMatrix ℝ z y := fun z hz ↦ by
      rw [wqhMatrix_apply_of_mem_C₁_mem_C₂ P hx hz]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  rw [hY, add_zero, hC₁, hC₂, sum_subset_adjMatrix_eq_setDegree,
    sum_subset_adjMatrix_eq_setDegree]
  ring

private lemma rowSwitchedMatrix_apply_of_mem_C₂_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : WQHPartition V} {x : V} (hx : x ∈ P.C₂) (y : V) :
    rowSwitchedMatrix G P x y = G.adjMatrix ℝ x y +
      (1 / (P.C₁.card : ℝ)) * ((setDegree G P.C₁ y : ℝ) - (setDegree G P.C₂ y : ℝ)) := by
  rw [rowSwitchedMatrix_def, Matrix.mul_apply, ← P.S_union_Y,
    Finset.sum_union P.disj_S_Y, WQHPartition.S_def, Finset.sum_union P.disj_C₁_C₂]
  have hY : ∑ z ∈ P.Y, wqhMatrix P x z * G.adjMatrix ℝ z y = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hne : x ≠ z := fun h ↦ Finset.disjoint_left.mp P.disj_S_Y (P.mem_S.mpr (Or.inr hx))
        (h ▸ hz)
      rw [wqhMatrix_apply_of_mem_Y_right P x hz, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        zero_mul]
  have hC₁ : ∑ z ∈ P.C₁, wqhMatrix P x z * G.adjMatrix ℝ z y =
      (1 / (P.C₁.card : ℝ)) * ∑ z ∈ P.C₁, G.adjMatrix ℝ z y := by
    have ht : ∀ z ∈ P.C₁, wqhMatrix P x z * G.adjMatrix ℝ z y =
        (1 / (P.C₁.card : ℝ)) * G.adjMatrix ℝ z y := fun z hz ↦ by
      rw [wqhMatrix_apply_of_mem_C₂_mem_C₁ P hx hz]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  have hC₂ : ∑ z ∈ P.C₂, wqhMatrix P x z * G.adjMatrix ℝ z y =
      G.adjMatrix ℝ x y - (1 / (P.C₁.card : ℝ)) * ∑ z ∈ P.C₂, G.adjMatrix ℝ z y := by
    have ht : ∀ z ∈ P.C₂, wqhMatrix P x z * G.adjMatrix ℝ z y =
        (if x = z then G.adjMatrix ℝ z y else 0) -
          (1 / (P.C₁.card : ℝ)) * G.adjMatrix ℝ z y := fun z hz ↦ by
      rw [wqhMatrix_apply_of_mem_C₂_mem_C₂ P hx hz]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [hx]
  rw [hY, add_zero, hC₁, hC₂, sum_subset_adjMatrix_eq_setDegree,
    sum_subset_adjMatrix_eq_setDegree]
  ring

/-- Explicit entrywise description of $A^{\mathrm{r}} = Q A$ under `IsWQHType G P` and `(W1)`:
on rows indexed by `P.S`, incidences with `P.D₁` and `P.D₂` are swapped and all other entries
remain equal to `G.adjMatrix ℝ`; outside `P.S`, every entry equals `G.adjMatrix ℝ`. -/
lemma rowSwitchedMatrix_apply {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (x y : V) :
    rowSwitchedMatrix G P x y =
      if x ∈ P.S ∧ y ∈ P.D₁ ∪ P.D₂ then (wqhSwitch G P).adjMatrix ℝ x y
      else G.adjMatrix ℝ x y := by
  by_cases hq : P.C₁.card = 0
  · have hC₁ : P.C₁ = ∅ := Finset.card_eq_zero.mp hq
    have hC₂ : P.C₂ = ∅ := Finset.card_eq_zero.mp (hG.card_C₁_eq_card_C₂.symm.trans hq)
    have hxS : x ∉ P.S := by simp [WQHPartition.S_def, hC₁, hC₂]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hxS h.1).elim),
      rowSwitchedMatrix_apply_of_mem_Y G (P.notMem_S_iff_mem_Y.mp hxS)]
  · have hqR : (P.C₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rcases P.mem_S_or_mem_Y x with hxS | hxY
    · have hdiff : (setDegree G P.C₁ y : ℝ) - (setDegree G P.C₂ y : ℝ) =
          if y ∈ P.D₁ then (P.C₁.card : ℝ) else if y ∈ P.D₂ then -(P.C₁.card : ℝ) else 0 := by
        rcases P.mem_parts y with hy | hy | hy | hy | hy
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₁_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₁_D₂ hy
          rw [hW1 y (P.mem_S.mpr (Or.inl hy))]; simp [hny₁, hny₂]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₂_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₂_D₂ hy
          rw [hW1 y (P.mem_S.mpr (Or.inr hy))]; simp [hny₁, hny₂]
        · rw [(setDegree_eq_card_iff G P.C₁ y).mpr
              (fun _ hz ↦ (hG.adj_of_mem_C₁_mem_D₁ hz hy).symm),
            (setDegree_eq_zero_iff G P.C₂ y).mpr
              (fun _ hz h ↦ hG.not_adj_of_mem_C₂_mem_D₁ hz hy h.symm)]
          simp [hy]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₂ hy
          rw [(setDegree_eq_zero_iff G P.C₁ y).mpr
              (fun _ hz h ↦ hG.not_adj_of_mem_C₁_mem_D₂ hz hy h.symm),
            (setDegree_eq_card_iff G P.C₂ y).mpr (fun _ hz ↦ (hG.adj_of_mem_C₂_mem_D₂ hz hy).symm),
            ← hG.card_C₁_eq_card_C₂]
          simp [hy, hny₁]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₃ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_right.mp P.disj_D₂_D₃ hy
          rw [hG.setDegree_D₃_eq hy]; simp [hny₁, hny₂]
      rcases P.mem_S.mp hxS with hx₁ | hx₂
      · rw [rowSwitchedMatrix_apply_of_mem_C₁_aux G hx₁ y, hdiff]
        rcases P.mem_parts y with hy | hy | hy | hy | hy
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₁_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₁_D₂ hy
          simp [hny₁, hny₂]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₂_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₂_D₂ hy
          simp [hny₁, hny₂]
        · simp [hxS, hy, SimpleGraph.adjMatrix_apply, hG.adj_of_mem_C₁_mem_D₁ hx₁ hy,
            wqhSwitch_adj_of_mem_C₁_mem_D₁ hx₁ hy, inv_mul_cancel₀ hqR]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₂ hy
          simp [hxS, hy, hny₁, SimpleGraph.adjMatrix_apply, hG.not_adj_of_mem_C₁_mem_D₂ hx₁ hy,
            wqhSwitch_adj_of_mem_C₁_mem_D₂ hx₁ hy, inv_mul_cancel₀ hqR]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₃ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_right.mp P.disj_D₂_D₃ hy
          simp [hny₁, hny₂]
      · rw [rowSwitchedMatrix_apply_of_mem_C₂_aux G hx₂ y, hdiff]
        rcases P.mem_parts y with hy | hy | hy | hy | hy
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₁_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₁_D₂ hy
          simp [hny₁, hny₂]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_left.mp P.disj_C₂_D₁ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_left.mp P.disj_C₂_D₂ hy
          simp [hny₁, hny₂]
        · simp [hxS, hy, SimpleGraph.adjMatrix_apply, hG.not_adj_of_mem_C₂_mem_D₁ hx₂ hy,
            wqhSwitch_adj_of_mem_C₂_mem_D₁ hx₂ hy, inv_mul_cancel₀ hqR]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₂ hy
          simp [hxS, hy, hny₁, SimpleGraph.adjMatrix_apply, hG.adj_of_mem_C₂_mem_D₂ hx₂ hy,
            wqhSwitch_adj_of_mem_C₂_mem_D₂ hx₂ hy, inv_mul_cancel₀ hqR]
        · have hny₁ : y ∉ P.D₁ := Finset.disjoint_right.mp P.disj_D₁_D₃ hy
          have hny₂ : y ∉ P.D₂ := Finset.disjoint_right.mp P.disj_D₂_D₃ hy
          simp [hny₁, hny₂]
    · have hxS : x ∉ P.S := Finset.disjoint_right.mp P.disj_S_Y hxY
      rw [ite_eq_right_iff.mpr (fun h ↦ (hxS h.1).elim),
        rowSwitchedMatrix_apply_of_mem_Y G hxY y]

/-- Under `IsWQHType G P` and `(W1)`, every entry of $A^{\mathrm{r}} = Q A$ is `0` or `1`. -/
lemma rowSwitchedMatrix_zero_or_one {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (x y : V) :
    rowSwitchedMatrix G P x y = 0 ∨ rowSwitchedMatrix G P x y = 1 := by
  rw [rowSwitchedMatrix_apply hG hW1]
  split_ifs
  · by_cases hadj : (wqhSwitch G P).Adj x y <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  · by_cases hadj : G.Adj x y <;> simp [SimpleGraph.adjMatrix_apply, hadj]

/-- Under `IsWQHType G P` and `(W1)`, every entry of $A^{\mathrm{r}} A$ is a nonnegative integer. -/
lemma rowSwitchedMatrix_mul_adjMatrix_nonneg_int {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (x y : V) :
    ∃ n : ℕ, (rowSwitchedMatrix G P * G.adjMatrix ℝ) x y = (n : ℝ) := by
  rw [Matrix.mul_apply]
  refine ⟨(Finset.univ.filter fun z ↦
      (if x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂ then (wqhSwitch G P).Adj x z else G.Adj x z) ∧
        G.Adj z y).card, ?_⟩
  have hterm : ∀ z : V, rowSwitchedMatrix G P x z * G.adjMatrix ℝ z y =
      if (if x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂ then (wqhSwitch G P).Adj x z else G.Adj x z) ∧
        G.Adj z y then 1 else 0 := fun z ↦ by
    rw [rowSwitchedMatrix_apply hG hW1 x z]
    by_cases hcut : x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂
    · simp only [hcut, ↓reduceIte, true_and, SimpleGraph.adjMatrix_apply]
      by_cases hw : (wqhSwitch G P).Adj x z <;> by_cases hGz : G.Adj z y <;> simp [hw, hGz]
    · simp only [hcut, ↓reduceIte, SimpleGraph.adjMatrix_apply]
      by_cases hg : G.Adj x z <;> by_cases hGz : G.Adj z y <;> simp [hg, hGz]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-- For any vertex `y ∈ P.Y`, the `(x, y)`-entry of $A^{\mathrm{r}} A$ equals the common-neighbour
count $\lambda_{G'}(x, y)$ in the WQH-switched graph. -/
lemma rowSwitchedMatrix_mul_adjMatrix_apply_of_mem_Y {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (x : V) {y : V} (hy : y ∈ P.Y) :
    (rowSwitchedMatrix G P * G.adjMatrix ℝ) x y =
      (commonNeighborsCount (wqhSwitch G P) x y : ℝ) := by
  rw [← commonNeighborsCount_eq_adjMatrix_sq_apply, sq, hG.adjMatrix_wqhSwitch]
  have hsq : wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P *
      (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) =
      rowSwitchedMatrix G P * G.adjMatrix ℝ * wqhMatrix P := by
    calc wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P *
          (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P)
        = wqhMatrix P * G.adjMatrix ℝ * (wqhMatrix P * wqhMatrix P) *
            G.adjMatrix ℝ * wqhMatrix P := by simp [Matrix.mul_assoc]
      _ = rowSwitchedMatrix G P * G.adjMatrix ℝ * wqhMatrix P := by
            rw [wqhMatrix_mul_self hG.card_C₁_eq_card_C₂, Matrix.mul_one, rowSwitchedMatrix_def]
  symm
  rw [hsq, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [wqhMatrix_apply_of_mem_Y_right P y hy, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      mul_one]
  · intro z _ hzy
    rw [wqhMatrix_apply_of_mem_Y_right P z hy, ite_eq_right_iff.mpr (fun h ↦ (hzy h).elim),
      mul_zero]
  · intro hyu
    exact (hyu (Finset.mem_univ y)).elim

/-- The fibre switching matrix $\widehat{Q}_i = I \otimes I + E_{ii} \otimes (Q - I)$ acting as
`wqhMatrix P` on the fibre `{i} × V` and as the identity on all other fibres. -/
noncomputable def fibreSwitchMatrix (W : Type*) [DecidableEq W] (P : WQHPartition V) (i : W) :
    Matrix (W × V) (W × V) ℝ :=
  (1 : Matrix W W ℝ) ⊗ₖ (1 : Matrix V V ℝ) + Matrix.single i i (1 : ℝ) ⊗ₖ (wqhMatrix P - 1)

/-- Definitional expansion of `fibreSwitchMatrix`. -/
lemma fibreSwitchMatrix_def (W : Type*) [DecidableEq W] (P : WQHPartition V) (i : W) :
    fibreSwitchMatrix W P i =
      (1 : Matrix W W ℝ) ⊗ₖ (1 : Matrix V V ℝ) + Matrix.single i i (1 : ℝ) ⊗ₖ (wqhMatrix P - 1) :=
  by rfl

/-- Entrywise characterization of `fibreSwitchMatrix`. -/
lemma fibreSwitchMatrix_apply (W : Type*) [DecidableEq W] (P : WQHPartition V) (i u v : W)
    (x y : V) :
    fibreSwitchMatrix W P i (u, x) (v, y) =
      if u = i ∧ v = i then wqhMatrix P x y else if (u, x) = (v, y) then 1 else 0 := by
  rw [fibreSwitchMatrix_def, Matrix.add_apply, Matrix.one_kronecker_one, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.single_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases hu : u = i <;> by_cases hv : v = i <;> by_cases hxy : x = y <;>
    simp [hu, hv, hxy, Ne.symm]

/-- The fibre switching matrix `fibreSwitchMatrix W P i` is symmetric ($\widehat{Q}_i^\top =
\widehat{Q}_i$). -/
@[simp]
lemma transpose_fibreSwitchMatrix (W : Type*) [DecidableEq W] (P : WQHPartition V) (i : W) :
    (fibreSwitchMatrix W P i)ᵀ = fibreSwitchMatrix W P i := by
  rw [fibreSwitchMatrix_def, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_one,
    Matrix.transpose_single, Matrix.transpose_sub, Matrix.transpose_one, transpose_wqhMatrix]

/-- When `|C₁| = |C₂|`, `fibreSwitchMatrix W P i` is an involution ($\widehat{Q}_i^2 = I$). -/
@[simp]
lemma fibreSwitchMatrix_mul_self (W : Type*) [Fintype W] [DecidableEq W] {P : WQHPartition V}
    (hC : P.C₁.card = P.C₂.card) (i : W) :
    fibreSwitchMatrix W P i * fibreSwitchMatrix W P i = 1 := by
  rw [fibreSwitchMatrix_def, Matrix.one_kronecker_one]
  set E : Matrix W W ℝ := Matrix.single i i (1 : ℝ)
  set M : Matrix V V ℝ := wqhMatrix P - 1
  have hE : E * E = E := by simp [E]
  have hM : M * M = -((2 : ℝ) • M) := by
    have hQ : wqhMatrix P * wqhMatrix P = 1 := wqhMatrix_mul_self hC
    calc (wqhMatrix P - 1) * (wqhMatrix P - 1)
        = wqhMatrix P * wqhMatrix P - wqhMatrix P - wqhMatrix P + 1 := by noncomm_ring
      _ = 1 - wqhMatrix P - wqhMatrix P + 1 := by rw [hQ]
      _ = -((2 : ℝ) • (wqhMatrix P - 1)) := by
            ext a b
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply,
              Matrix.smul_apply, smul_eq_mul]
            ring
  calc (1 + E ⊗ₖ M) * (1 + E ⊗ₖ M)
      = 1 + (E ⊗ₖ M + E ⊗ₖ M + (E ⊗ₖ M) * (E ⊗ₖ M)) := by noncomm_ring
    _ = 1 + (E ⊗ₖ M + E ⊗ₖ M + (E * E) ⊗ₖ (M * M)) := by rw [Matrix.mul_kronecker_mul]
    _ = 1 + E ⊗ₖ (M + M + -((2 : ℝ) • M)) := by
          rw [hE, hM, ← Matrix.kronecker_add, ← Matrix.kronecker_add]
    _ = 1 := by
          have hz : M + M + -((2 : ℝ) • M) = 0 := by
            ext a b
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.zero_apply]
            ring
          rw [hz, Matrix.kronecker_zero, add_zero]

/-- The conjugated matrix $\widehat{Q}_i (A_{\mathcal{H}} \otimes A) \widehat{Q}_i$ defining
$(\mathcal{H} \times G)'_i$. -/
noncomputable def fibreSwitchedMatrix (H : LoopedGraph W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : WQHPartition V) [DecidableEq W] [Fintype W] (i : W) :
    Matrix (W × V) (W × V) ℝ :=
  fibreSwitchMatrix W P i * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * fibreSwitchMatrix W P i

/-- Definitional expansion of `fibreSwitchedMatrix`. -/
lemma fibreSwitchedMatrix_def (H : LoopedGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) [DecidableEq W] [Fintype W] (i : W) :
    fibreSwitchedMatrix H G P i =
      fibreSwitchMatrix W P i * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * fibreSwitchMatrix W P i :=
  by rfl

private lemma fibreSwitchMatrix_conj_kronecker_apply [Fintype W] [DecidableEq W]
    (X : Matrix W W ℝ) (Y : Matrix V V ℝ) (P : WQHPartition V) (i u v : W) (x y : V) :
    (fibreSwitchMatrix W P i * (X ⊗ₖ Y) * fibreSwitchMatrix W P i) (u, x) (v, y) =
      if u = i then
        if v = i then X i i * (wqhMatrix P * Y * wqhMatrix P) x y
        else X i v * (wqhMatrix P * Y) x y
      else
        if v = i then X u i * (Y * wqhMatrix P) x y
        else X u v * Y x y := by
  rw [fibreSwitchMatrix_def, Matrix.one_kronecker_one]
  set E : Matrix W W ℝ := Matrix.single i i (1 : ℝ)
  set M : Matrix V V ℝ := wqhMatrix P - 1
  have h1M : (1 : Matrix V V ℝ) + M = wqhMatrix P := by ext a b; simp [M]
  have hEX : ∀ a b, (E * X) a b = if a = i then X i b else 0 := fun a b ↦ by
    by_cases ha : a = i
    · subst ha; simp [E]
    · simp [E, ha]
  have hXE : ∀ a b, (X * E) a b = if b = i then X a i else 0 := fun a b ↦ by
    by_cases hb : b = i
    · subst hb; simp [E]
    · simp [E, hb]
  have hEXE : ∀ a b, (E * X * E) a b = if a = i ∧ b = i then X i i else 0 := fun a b ↦ by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp [E]
    · simp [E, ha, hb]
    · simp [E, ha, hb]
    · simp [E, ha, hb]
  have hexp : (1 + E ⊗ₖ M) * (X ⊗ₖ Y) * (1 + E ⊗ₖ M) =
      X ⊗ₖ Y + (E * X) ⊗ₖ (M * Y) + (X * E) ⊗ₖ (Y * M) + (E * X * E) ⊗ₖ (M * Y * M) := by
    calc (1 + E ⊗ₖ M) * (X ⊗ₖ Y) * (1 + E ⊗ₖ M)
        = X ⊗ₖ Y + (E ⊗ₖ M) * (X ⊗ₖ Y) + (X ⊗ₖ Y) * (E ⊗ₖ M) +
            (E ⊗ₖ M) * (X ⊗ₖ Y) * (E ⊗ₖ M) := by noncomm_ring
      _ = X ⊗ₖ Y + (E * X) ⊗ₖ (M * Y) + (X * E) ⊗ₖ (Y * M) +
            (E * X * E) ⊗ₖ (M * Y * M) := by
            simp only [Matrix.mul_kronecker_mul]
  rw [hexp]
  simp only [Matrix.add_apply, Matrix.kronecker_apply, hEX, hXE, hEXE]
  by_cases hu : u = i <;> by_cases hv : v = i
  · subst hu hv
    have hblock : Y + M * Y + Y * M + M * Y * M = wqhMatrix P * Y * wqhMatrix P := by
      calc Y + M * Y + Y * M + M * Y * M
          = (1 + M) * Y * (1 + M) := by noncomm_ring
        _ = wqhMatrix P * Y * wqhMatrix P := by rw [h1M]
    rw [← hblock]
    simp [mul_add]
  · subst hu
    have hblock : Y + M * Y = wqhMatrix P * Y := by
      calc Y + M * Y = (1 + M) * Y := by noncomm_ring
        _ = wqhMatrix P * Y := by rw [h1M]
    rw [← hblock]
    simp [hv, mul_add]
  · subst hv
    have hblock : Y + Y * M = Y * wqhMatrix P := by
      calc Y + Y * M = Y * (1 + M) := by noncomm_ring
        _ = Y * wqhMatrix P := by rw [h1M]
    rw [← hblock]
    simp [hu, mul_add]
  · simp [hu, hv]

/-- Block formula for `fibreSwitchedMatrix H G P i`: the `(u, v)`-block of size `V × V` is
`(A_H)_{ii} Q A Q` for `u = v = i`, `(A_H)_{iv} A^{\mathrm{r}}` for `u = i, v ≠ i`,
`(A_H)_{ui} (A^{\mathrm{r}})^\top` for `u ≠ i, v = i`, and `(A_H)_{uv} A` for `u ≠ i, v ≠ i`. -/
lemma fibreSwitchedMatrix_apply (H : LoopedGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) [DecidableEq W] [Fintype W] (i u v : W) (x y : V) :
    fibreSwitchedMatrix H G P i (u, x) (v, y) =
      if u = i then
        if v = i then H.adjMatrix ℝ i i * (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) x y
        else H.adjMatrix ℝ i v * rowSwitchedMatrix G P x y
      else
        if v = i then H.adjMatrix ℝ u i * (rowSwitchedMatrix G P)ᵀ x y
        else H.adjMatrix ℝ u v * G.adjMatrix ℝ x y := by
  rw [fibreSwitchedMatrix_def, fibreSwitchMatrix_conj_kronecker_apply, rowSwitchedMatrix_def,
    ← rowSwitchedMatrix_def, rowSwitchedMatrix_transpose]

/-- The looped neighbourhood $N_{\mathcal{H}}(i) = \{h \in V(\mathcal{H}) : (A_{\mathcal{H}})_{ih}
= 1\}$, allowing `i ∈ N_H(i)` when `i` carries a loop. -/
def loopedNeighborFinset [Fintype W] (H : LoopedGraph W) [DecidableRel H.Adj] (i : W) :
    Finset W :=
  Finset.univ.filter (H.Adj i)

/-- Definitional expansion of `loopedNeighborFinset`. -/
lemma loopedNeighborFinset_def [Fintype W] (H : LoopedGraph W) [DecidableRel H.Adj] (i : W) :
    loopedNeighborFinset H i = Finset.univ.filter (H.Adj i) := by rfl

/-- Membership in `loopedNeighborFinset H i` characterizes vertices adjacent to `i` in `H`. -/
@[simp, grind =]
lemma mem_loopedNeighborFinset [Fintype W] {H : LoopedGraph W} [DecidableRel H.Adj] {i j : W} :
    j ∈ loopedNeighborFinset H i ↔ H.Adj i j := by
  rw [loopedNeighborFinset_def, Finset.mem_filter]; simp

private lemma disjoint_product_of_disjoint_right {α β : Type*} (S₁ S₂ : Finset α)
    {T₁ T₂ : Finset β} (h : Disjoint T₁ T₂) : Disjoint (S₁ ×ˢ T₁) (S₂ ×ˢ T₂) := by
  rw [Finset.disjoint_left]
  intro ⟨_, _⟩ h₁ h₂
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2

/-- The WQH partition of `W × V` centred on fibre `{i}` induced by `H` and `P`. -/
def fibreWQHPartition [Fintype W] [DecidableEq W] (H : LoopedGraph W) [DecidableRel H.Adj]
    (P : WQHPartition V) (i : W) : WQHPartition (W × V) where
  C₁ := {i} ×ˢ P.C₁
  C₂ := {i} ×ˢ P.C₂
  D₁ := loopedNeighborFinset H i ×ˢ P.D₁
  D₂ := loopedNeighborFinset H i ×ˢ P.D₂
  D₃ := Finset.univ \ (({i} ×ˢ P.C₁) ∪ ({i} ×ˢ P.C₂) ∪
    (loopedNeighborFinset H i ×ˢ P.D₁) ∪ (loopedNeighborFinset H i ×ˢ P.D₂))
  disj_C₁_C₂ := disjoint_product_of_disjoint_right {i} {i} P.disj_C₁_C₂
  disj_C₁_D₁ := disjoint_product_of_disjoint_right {i} (loopedNeighborFinset H i) P.disj_C₁_D₁
  disj_C₁_D₂ := disjoint_product_of_disjoint_right {i} (loopedNeighborFinset H i) P.disj_C₁_D₂
  disj_C₁_D₃ := Finset.disjoint_left.mpr fun ⟨_, _⟩ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (by simp_all)
  disj_C₂_D₁ := disjoint_product_of_disjoint_right {i} (loopedNeighborFinset H i) P.disj_C₂_D₁
  disj_C₂_D₂ := disjoint_product_of_disjoint_right {i} (loopedNeighborFinset H i) P.disj_C₂_D₂
  disj_C₂_D₃ := Finset.disjoint_left.mpr fun ⟨_, _⟩ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (by simp_all)
  disj_D₁_D₂ := disjoint_product_of_disjoint_right (loopedNeighborFinset H i)
    (loopedNeighborFinset H i) P.disj_D₁_D₂
  disj_D₁_D₃ := Finset.disjoint_left.mpr fun ⟨_, _⟩ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (by simp_all)
  disj_D₂_D₃ := Finset.disjoint_left.mpr fun ⟨_, _⟩ hx hD ↦
    (Finset.mem_sdiff.mp hD).2 (by simp_all)
  union_eq_univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- First switching part `({i} ×ˢ P.C₁)` of `fibreWQHPartition H P i`. -/
@[simp] lemma fibreWQHPartition_C₁ [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).C₁ = {i} ×ˢ P.C₁ := by rfl

/-- Second switching part `({i} ×ˢ P.C₂)` of `fibreWQHPartition H P i`. -/
@[simp] lemma fibreWQHPartition_C₂ [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).C₂ = {i} ×ˢ P.C₂ := by rfl

/-- First switched external part `loopedNeighborFinset H i ×ˢ P.D₁` of `fibreWQHPartition H P i`.
-/
@[simp] lemma fibreWQHPartition_D₁ [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).D₁ = loopedNeighborFinset H i ×ˢ P.D₁ := by rfl

/-- Second switched external part `loopedNeighborFinset H i ×ˢ P.D₂` of `fibreWQHPartition H P i`.
-/
@[simp] lemma fibreWQHPartition_D₂ [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).D₂ = loopedNeighborFinset H i ×ˢ P.D₂ := by rfl

/-- Unswitched external part `D₃` of `fibreWQHPartition H P i`. -/
@[simp] lemma fibreWQHPartition_D₃ [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).D₃ =
      Finset.univ \ (({i} ×ˢ P.C₁) ∪ ({i} ×ˢ P.C₂) ∪
        (loopedNeighborFinset H i ×ˢ P.D₁) ∪ (loopedNeighborFinset H i ×ˢ P.D₂)) := by rfl

/-- Switching set $X_i = \{i\} \times S$ of `fibreWQHPartition H P i`. -/
@[simp] lemma fibreWQHPartition_S [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) :
    (fibreWQHPartition H P i).S = {i} ×ˢ P.S := by
  rw [WQHPartition.S_def, fibreWQHPartition_C₁, fibreWQHPartition_C₂, WQHPartition.S_def,
    Finset.product_union]

/-- Membership characterization for the external complement `(fibreWQHPartition H P i).Y`. -/
lemma mem_fibreWQHPartition_Y [Fintype W] [DecidableEq W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (P : WQHPartition V) (i : W) (p : W × V) :
    p ∈ (fibreWQHPartition H P i).Y ↔ p.1 ≠ i ∨ p.2 ∈ P.Y := by
  rw [← (fibreWQHPartition H P i).notMem_S_iff_mem_Y, fibreWQHPartition_S, Finset.mem_product,
    Finset.mem_singleton, not_and_or, ← P.notMem_S_iff_mem_Y]

end FibreSwitching

/-! ### 3. Cospectrality and Non-Isomorphism for Weak Tensor Products -/

section WeakTensorTheorem

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Equivalence between the `(W3)` supremum condition
`∃ x₀ ∈ P.S, sSup ((fun p ↦ (A^r A)_{p.1, p.2}) '' (S × S)) < d_G(x₀)` and the universal
entrywise inequality `∃ x₀ ∈ P.S, ∀ x ∈ P.S, ∀ y ∈ P.S, (A^r A)_{x, y} < d_G(x₀)`. -/
lemma exists_sSup_rowSwitchedMatrix_lt_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) :
    (∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ)) ↔
    (∃ x₀ ∈ P.S, ∀ x ∈ P.S, ∀ y ∈ P.S,
      (rowSwitchedMatrix G P * G.adjMatrix ℝ) x y < (G.degree x₀ : ℝ)) := by
  let f : V × V → ℝ := fun p ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2
  let T : Set ℝ := f '' ((P.S : Set V) ×ˢ (P.S : Set V))
  have hfin : T.Finite := (P.S.finite_toSet.prod P.S.finite_toSet).image f
  constructor
  · rintro ⟨x₀, hx₀, hlt⟩
    refine ⟨x₀, hx₀, fun x hx y hy ↦ lt_of_le_of_lt ?_ hlt⟩
    exact le_csSup hfin.bddAbove ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x₀, hx₀, hfor⟩
    refine ⟨x₀, hx₀, ?_⟩
    have hne : (P.S ×ˢ P.S).Nonempty := ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩⟩
    obtain ⟨pmax, hpmax, hmax⟩ := Finset.exists_max_image (P.S ×ˢ P.S) f hne
    have hTne : T.Nonempty := ⟨f (x₀, x₀), (x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩
    have hle : sSup T ≤ f pmax := by
      refine csSup_le hTne fun r hr ↦ ?_
      rcases hr with ⟨q, hq, rfl⟩
      exact hmax q (Finset.mem_product.mpr hq)
    rcases Finset.mem_product.mp hpmax with ⟨hx, hy⟩
    exact lt_of_le_of_lt hle (hfor pmax.1 hx pmax.2 hy)

private lemma setDegree_weakTensorProd_singleton_left (H : LoopedGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i u : W) (U : Finset V) (z : V) :
    setDegree (weakTensorProd H G) ({i} ×ˢ U) (u, z) =
      if H.Adj u i then setDegree G U z else 0 := by
  rw [setDegree_eq_card_filter]
  by_cases hH : H.Adj u i
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hH).elim), setDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun b hb ↦ ⟨(i, b), ?_, rfl⟩)
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
      rw [weakTensorProd_adj] at hp
      rw [Finset.mem_filter]
      exact ⟨hp.1.2, hp.2.2⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
    · rw [Finset.mem_filter] at hb
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, weakTensorProd_adj]
      exact ⟨⟨rfl, hb.1⟩, hH, hb.2⟩
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (hH hp).elim), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p hp hadj
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    rw [weakTensorProd_adj] at hadj
    exact hH (hp.1 ▸ hadj.1)

/-- Part (a) of the weak-tensor WQH theorem: under `IsWQHType G P` and `(W1)`, `weakTensorProd H G`
is of WQH-type with respect to `fibreWQHPartition H P i`. -/
theorem isWQHType_weakTensorProd {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) :
    IsWQHType (weakTensorProd H G) (fibreWQHPartition H P i) := by
  rw [isWQHType_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hG.card_C₁_eq_card_C₂]
  · intro u hu v hv
    rw [fibreWQHPartition_C₁, Finset.mem_product, Finset.mem_singleton] at hu
    rw [fibreWQHPartition_C₂, Finset.mem_product, Finset.mem_singleton] at hv
    rcases u with ⟨u₁, x⟩; rcases v with ⟨v₁, y⟩
    dsimp only at hu hv
    rcases hu with ⟨hu₁, hx⟩; rcases hv with ⟨hv₁, hy⟩
    rw [hu₁, hv₁, fibreWQHPartition_C₁, fibreWQHPartition_C₂,
      setDegree_weakTensorProd_singleton_left, setDegree_weakTensorProd_singleton_left,
      setDegree_weakTensorProd_singleton_left, setDegree_weakTensorProd_singleton_left]
    simp [hW1 x (P.mem_S.mpr (Or.inl hx)), hW1 y (P.mem_S.mpr (Or.inr hy))]
  · rintro ⟨u, x⟩ hx
    rw [fibreWQHPartition_C₁, Finset.mem_product, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, hx⟩
    ext ⟨h, z⟩
    simp only [fibreWQHPartition_D₁, fibreWQHPartition_D₂, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, weakTensorProd_adj, Finset.mem_union,
      Finset.mem_product, mem_loopedNeighborFinset]
    have hN := Finset.ext_iff.mp (hG.neighborFinset_inter_of_mem_C₁ hx) z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hN
    tauto
  · rintro ⟨u, y⟩ hy
    rw [fibreWQHPartition_C₂, Finset.mem_product, Finset.mem_singleton] at hy
    rcases hy with ⟨rfl, hy⟩
    ext ⟨h, z⟩
    simp only [fibreWQHPartition_D₁, fibreWQHPartition_D₂, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, weakTensorProd_adj, Finset.mem_union,
      Finset.mem_product, mem_loopedNeighborFinset]
    have hN := Finset.ext_iff.mp (hG.neighborFinset_inter_of_mem_C₂ hy) z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hN
    tauto
  · rintro ⟨h, z⟩ hw
    rw [fibreWQHPartition_D₃, Finset.mem_sdiff] at hw
    rw [fibreWQHPartition_C₁, fibreWQHPartition_C₂,
      setDegree_weakTensorProd_singleton_left, setDegree_weakTensorProd_singleton_left]
    by_cases hH : H.Adj i h
    · have hH' : H.Adj h i := H.adj_symm hH
      simp only [hH', ↓reduceIte]
      have hz₁ : z ∉ P.D₁ := fun hz ↦ hw.2 (by
        simp [mem_loopedNeighborFinset.mpr hH, hz])
      have hz₂ : z ∉ P.D₂ := fun hz ↦ hw.2 (by
        simp [mem_loopedNeighborFinset.mpr hH, hz])
      rcases P.mem_parts z with hz | hz | hz | hz | hz
      · exact hW1 z (P.mem_S.mpr (Or.inl hz))
      · exact hW1 z (P.mem_S.mpr (Or.inr hz))
      · exact (hz₁ hz).elim
      · exact (hz₂ hz).elim
      · exact hG.setDegree_D₃_eq hz
    · have hH' : ¬ H.Adj h i := fun h' ↦ hH (H.adj_symm h')
      simp [hH']

private lemma wqhSwitch_weakTensorProd_adjMatrix_eq {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (i u v : W) (x y : V) :
    (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ (u, x) (v, y) =
      if u = i then
        if v = i then H.adjMatrix ℝ i i * (wqhSwitch G P).adjMatrix ℝ x y
        else H.adjMatrix ℝ i v * rowSwitchedMatrix G P x y
      else
        if v = i then H.adjMatrix ℝ u i * (rowSwitchedMatrix G P)ᵀ x y
        else H.adjMatrix ℝ u v * G.adjMatrix ℝ x y := by
  have hS : ∀ w : W, ∀ z : V, (w, z) ∈ (fibreWQHPartition H P i).S ↔ w = i ∧ z ∈ P.S :=
    fun w z ↦ by simp [WQHPartition.mem_S]; tauto
  have hD : ∀ w : W, ∀ z : V,
      (w, z) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂ ↔
        H.Adj i w ∧ z ∈ P.D₁ ∪ P.D₂ := fun w z ↦ by
    simp [Finset.mem_union, Finset.mem_product, mem_loopedNeighborFinset]; tauto
  have hrow : ∀ w : W, w ≠ i → ∀ a b : V,
      (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ (i, a) (w, b) =
        H.adjMatrix ℝ i w * rowSwitchedMatrix G P a b := by
    intro w hwi a b
    rw [rowSwitchedMatrix_apply hG hW1 a b]
    by_cases hH : H.Adj i w
    · simp only [LoopedGraph.adjMatrix_apply_of_adj hH, one_mul]
      by_cases hcut : a ∈ P.S ∧ b ∈ P.D₁ ∪ P.D₂
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcut).elim)]
        have hcut' : ((i, a) ∈ (fibreWQHPartition H P i).S ∧
              (w, b) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
            ((w, b) ∈ (fibreWQHPartition H P i).S ∧
              (i, a) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) :=
          Or.inl ⟨(hS i a).mpr ⟨rfl, hcut.1⟩, (hD w b).mpr ⟨hH, hcut.2⟩⟩
        have hcutG : (a ∈ P.S ∧ b ∈ P.D₁ ∪ P.D₂) ∨ (b ∈ P.S ∧ a ∈ P.D₁ ∪ P.D₂) := Or.inl hcut
        have hiff : ((i, a) ∈ (fibreWQHPartition H P i).C₁ ∧
              (w, b) ∈ (fibreWQHPartition H P i).D₂) ∨
            ((w, b) ∈ (fibreWQHPartition H P i).C₁ ∧
              (i, a) ∈ (fibreWQHPartition H P i).D₂) ∨
            ((i, a) ∈ (fibreWQHPartition H P i).C₂ ∧
              (w, b) ∈ (fibreWQHPartition H P i).D₁) ∨
            ((w, b) ∈ (fibreWQHPartition H P i).C₂ ∧
              (i, a) ∈ (fibreWQHPartition H P i).D₁) ↔
            (a ∈ P.C₁ ∧ b ∈ P.D₂) ∨ (b ∈ P.C₁ ∧ a ∈ P.D₂) ∨
              (a ∈ P.C₂ ∧ b ∈ P.D₁) ∨ (b ∈ P.C₂ ∧ a ∈ P.D₁) := by
          have hbS : b ∉ P.S := Finset.disjoint_right.mp P.disj_S_D₁_union_D₂ hcut.2
          have hbC₁ : b ∉ P.C₁ := fun h ↦ hbS (P.mem_S.mpr (Or.inl h))
          have hbC₂ : b ∉ P.C₂ := fun h ↦ hbS (P.mem_S.mpr (Or.inr h))
          have haD : a ∉ P.D₁ ∪ P.D₂ := Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hcut.1
          have haD₁ : a ∉ P.D₁ := fun h ↦ haD (Finset.mem_union_left _ h)
          have haD₂ : a ∉ P.D₂ := fun h ↦ haD (Finset.mem_union_right _ h)
          simp only [fibreWQHPartition_C₁, fibreWQHPartition_C₂, fibreWQHPartition_D₁,
            fibreWQHPartition_D₂, Finset.mem_product, Finset.mem_singleton,
            mem_loopedNeighborFinset, hH, hwi, hbC₁, hbC₂, haD₁, haD₂, and_false,
            or_false, true_and]
        have hadj : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, a) (w, b) ↔
            (wqhSwitch G P).Adj a b := by
          rw [wqhSwitch_def, wqhSwitch_def,
            ite_eq_left_iff.mpr (fun hn ↦ (hn hcut').elim),
            ite_eq_left_iff.mpr (fun hn ↦ (hn hcutG).elim)]
          exact hiff
        simp only [SimpleGraph.adjMatrix_apply]
        by_cases hL : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, a) (w, b)
        · simp [hL, hadj.mp hL]
        · simp [hL, mt hadj.mpr hL]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hcut hp).elim)]
        have hncut' : ¬ (((i, a) ∈ (fibreWQHPartition H P i).S ∧
              (w, b) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
            ((w, b) ∈ (fibreWQHPartition H P i).S ∧
              (i, a) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂)) := by
          rintro (⟨haS, hbD⟩ | ⟨hbS, _⟩)
          · exact hcut ⟨((hS i a).mp haS).2, ((hD w b).mp hbD).2⟩
          · exact hwi ((hS w b).mp hbS).1
        have hadj : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, a) (w, b) ↔
            G.Adj a b := by
          rw [wqhSwitch_def, ite_eq_right_iff.mpr (fun hp ↦ (hncut' hp).elim)]
          simp [weakTensorProd_adj, hH]
        simp only [SimpleGraph.adjMatrix_apply]
        by_cases hL : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, a) (w, b)
        · simp [hL, hadj.mp hL]
        · simp [hL, mt hadj.mpr hL]
    · simp only [LoopedGraph.adjMatrix_apply_of_not_adj hH, zero_mul]
      have hncut' : ¬ (((i, a) ∈ (fibreWQHPartition H P i).S ∧
            (w, b) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
          ((w, b) ∈ (fibreWQHPartition H P i).S ∧
            (i, a) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂)) := by
        rintro (⟨_, hbD⟩ | ⟨hbS, _⟩)
        · exact hH ((hD w b).mp hbD).1
        · exact hwi ((hS w b).mp hbS).1
      have hnadj : ¬ (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj
          (i, a) (w, b) := by
        rw [wqhSwitch_def, ite_eq_right_iff.mpr (fun hp ↦ (hncut' hp).elim)]
        simp [weakTensorProd_adj, hH]
      simp [SimpleGraph.adjMatrix_apply, hnadj]
  by_cases hu : u = i <;> by_cases hv : v = i
  · simp only [hu, hv, ↓reduceIte]
    by_cases hH : H.Adj i i
    · simp only [LoopedGraph.adjMatrix_apply_of_adj hH, one_mul]
      have hcut_iff : (((i, x) ∈ (fibreWQHPartition H P i).S ∧
            (i, y) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
          ((i, y) ∈ (fibreWQHPartition H P i).S ∧
            (i, x) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂)) ↔
          ((x ∈ P.S ∧ y ∈ P.D₁ ∪ P.D₂) ∨ (y ∈ P.S ∧ x ∈ P.D₁ ∪ P.D₂)) := by
        simp [hH]
      have hsw_iff : (((i, x) ∈ (fibreWQHPartition H P i).C₁ ∧
            (i, y) ∈ (fibreWQHPartition H P i).D₂) ∨
          ((i, y) ∈ (fibreWQHPartition H P i).C₁ ∧
            (i, x) ∈ (fibreWQHPartition H P i).D₂) ∨
          ((i, x) ∈ (fibreWQHPartition H P i).C₂ ∧
            (i, y) ∈ (fibreWQHPartition H P i).D₁) ∨
          ((i, y) ∈ (fibreWQHPartition H P i).C₂ ∧
            (i, x) ∈ (fibreWQHPartition H P i).D₁)) ↔
          ((x ∈ P.C₁ ∧ y ∈ P.D₂) ∨ (y ∈ P.C₁ ∧ x ∈ P.D₂) ∨
            (x ∈ P.C₂ ∧ y ∈ P.D₁) ∨ (y ∈ P.C₂ ∧ x ∈ P.D₁)) := by
        simp [hH]
      have hadj : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, x) (i, y) ↔
          (wqhSwitch G P).Adj x y := by
        rw [wqhSwitch_def, wqhSwitch_def]
        by_cases hc : (x ∈ P.S ∧ y ∈ P.D₁ ∪ P.D₂) ∨ (y ∈ P.S ∧ x ∈ P.D₁ ∪ P.D₂)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hcut_iff.mpr hc)).elim),
            ite_eq_left_iff.mpr (fun hn ↦ (hn hc).elim)]
          exact hsw_iff
        · rw [ite_eq_right_iff.mpr (fun hp ↦ (hc (hcut_iff.mp hp)).elim),
            ite_eq_right_iff.mpr (fun hp ↦ (hc hp).elim)]
          simp [weakTensorProd_adj, hH]
      simp only [SimpleGraph.adjMatrix_apply]
      by_cases hL : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (i, x) (i, y)
      · simp [hL, hadj.mp hL]
      · simp [hL, mt hadj.mpr hL]
    · simp only [LoopedGraph.adjMatrix_apply_of_not_adj hH, zero_mul]
      have hncut' : ¬ (((i, x) ∈ (fibreWQHPartition H P i).S ∧
            (i, y) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
          ((i, y) ∈ (fibreWQHPartition H P i).S ∧
            (i, x) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂)) := by
        rintro (⟨_, hyD⟩ | ⟨_, hxD⟩)
        · exact hH ((hD i y).mp hyD).1
        · exact hH ((hD i x).mp hxD).1
      have hnadj : ¬ (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj
          (i, x) (i, y) := by
        rw [wqhSwitch_def, ite_eq_right_iff.mpr (fun hp ↦ (hncut' hp).elim)]
        simp [weakTensorProd_adj, hH]
      simp [SimpleGraph.adjMatrix_apply, hnadj]
  · simp only [hu, hv, ↓reduceIte]
    exact hrow v hv x y
  · simp only [hu, hv, ↓reduceIte]
    have hsym : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ
          (u, x) (i, y) =
        (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ (i, y) (u, x) := by
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    rw [hsym, hrow u hu y x, Matrix.transpose_apply]
    by_cases hH : H.Adj i u
    · simp [LoopedGraph.adjMatrix_apply_of_adj hH,
        LoopedGraph.adjMatrix_apply_of_adj (H.adj_symm hH)]
    · have hH' : ¬ H.Adj u i := fun h ↦ hH (H.adj_symm h)
      simp [LoopedGraph.adjMatrix_apply_of_not_adj hH,
        LoopedGraph.adjMatrix_apply_of_not_adj hH']
  · simp only [hu, hv, ↓reduceIte]
    have hncut' : ¬ (((u, x) ∈ (fibreWQHPartition H P i).S ∧
          (v, y) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂) ∨
        ((v, y) ∈ (fibreWQHPartition H P i).S ∧
          (u, x) ∈ (fibreWQHPartition H P i).D₁ ∪ (fibreWQHPartition H P i).D₂)) := by
      rintro (⟨huS, _⟩ | ⟨hvS, _⟩)
      · exact hu ((hS u x).mp huS).1
      · exact hv ((hS v y).mp hvS).1
    have hadj : (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).Adj (u, x) (v, y) ↔
        H.Adj u v ∧ G.Adj x y := by
      rw [wqhSwitch_def, ite_eq_right_iff.mpr (fun hp ↦ (hncut' hp).elim)]
      simp [weakTensorProd_adj]
    simp only [SimpleGraph.adjMatrix_apply, LoopedGraph.adjMatrix_apply]
    by_cases hH : H.Adj u v <;> by_cases hGx : G.Adj x y
    · simp [hadj.mpr ⟨hH, hGx⟩, hH, hGx]
    · simp [mt hadj.mp (fun h ↦ hGx h.2), hH, hGx]
    · simp [mt hadj.mp (fun h ↦ hH h.1), hH, hGx]
    · simp [mt hadj.mp (fun h ↦ hH h.1), hH, hGx]

/-- Part (a) of the weak-tensor WQH theorem: `fibreSwitchedMatrix H G P i` equals the adjacency
matrix of `wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)`. -/
theorem fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) :
    fibreSwitchedMatrix H G P i =
      (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ := by
  ext ⟨u, x⟩ ⟨v, y⟩
  rw [fibreSwitchedMatrix_apply, wqhSwitch_weakTensorProd_adjMatrix_eq hG hW1 i u v x y,
    hG.adjMatrix_wqhSwitch]

/-- Part (a) of the weak-tensor WQH theorem: `fibreSwitchedMatrix H G P i` is a valid simple-graph
adjacency matrix. -/
theorem isAdjMatrix_fibreSwitchedMatrix {H : LoopedGraph W}
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) :
    (fibreSwitchedMatrix H G P i).IsAdjMatrix := by
  classical
  rw [fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch hG hW1 i]
  exact SimpleGraph.isAdjMatrix_adjMatrix _ _

/-- Characteristic polynomial invariance under `fibreSwitchMatrix W P i` when `|C₁| = |C₂|`. -/
theorem charpoly_fibreSwitchedMatrix (H : LoopedGraph W) (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : WQHPartition V} (hC : P.C₁.card = P.C₂.card) (i : W) :
    (fibreSwitchedMatrix H G P i).charpoly =
      (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ).charpoly := by
  rw [fibreSwitchedMatrix_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    fibreSwitchMatrix_mul_self W hC i, one_mul]

/-- Part (b) of the weak-tensor WQH theorem: `weakTensorProd H G` and
`wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)` are cospectral. -/
theorem areCospectral_weakTensorProd_wqhSwitch {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) :
    (weakTensorProd H G).AreCospectral
      (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)) := by
  rw [SimpleGraph.areCospectral_def, ← fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch hG hW1 i,
    charpoly_fibreSwitchedMatrix H G hG.card_C₁_eq_card_C₂ i, adjMatrix_weakTensorProd]

private lemma wqhSwitch_weakTensorProd_adjMatrix_sq {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) :
    (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ ^ 2 =
      fibreSwitchMatrix W P i * ((H.adjMatrix ℝ ^ 2) ⊗ₖ (G.adjMatrix ℝ ^ 2)) *
        fibreSwitchMatrix W P i := by
  rw [← fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch hG hW1 i, fibreSwitchedMatrix_def, sq]
  calc (fibreSwitchMatrix W P i * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * fibreSwitchMatrix W P i) *
        (fibreSwitchMatrix W P i * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * fibreSwitchMatrix W P i)
      = fibreSwitchMatrix W P i * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) *
          (fibreSwitchMatrix W P i * fibreSwitchMatrix W P i) *
          (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * fibreSwitchMatrix W P i := by
          simp only [Matrix.mul_assoc]
    _ = fibreSwitchMatrix W P i *
          ((H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ) * (H.adjMatrix ℝ ⊗ₖ G.adjMatrix ℝ)) *
          fibreSwitchMatrix W P i := by
          rw [fibreSwitchMatrix_mul_self W hG.card_C₁_eq_card_C₂ i, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = fibreSwitchMatrix W P i * ((H.adjMatrix ℝ ^ 2) ⊗ₖ (G.adjMatrix ℝ ^ 2)) *
          fibreSwitchMatrix W P i := by
          rw [← Matrix.mul_kronecker_mul, ← sq, ← sq]

private lemma commonNeighborsCount_wqhSwitch_weakTensorProd_same {H : LoopedGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u) (i : W) (x y : V) :
    commonNeighborsCount (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        (i, x) (i, y) =
      twoWalkCount H i i * commonNeighborsCount (wqhSwitch G P) x y := by
  apply Nat.cast_injective (R := ℝ)
  rw [← commonNeighborsCount_eq_adjMatrix_sq_apply,
    wqhSwitch_weakTensorProd_adjMatrix_sq hG hW1 i,
    fibreSwitchMatrix_conj_kronecker_apply]
  simp only [↓reduceIte, twoWalkCount_cast_eq_adjMatrix_sq_apply, Nat.cast_mul]
  congr 1
  have hsq : wqhMatrix P * G.adjMatrix ℝ ^ 2 * wqhMatrix P =
      (wqhSwitch G P).adjMatrix ℝ ^ 2 := by
    rw [hG.adjMatrix_wqhSwitch, sq, sq]
    calc wqhMatrix P * (G.adjMatrix ℝ * G.adjMatrix ℝ) * wqhMatrix P
        = wqhMatrix P * G.adjMatrix ℝ * 1 * G.adjMatrix ℝ * wqhMatrix P := by
            simp [Matrix.mul_assoc]
      _ = wqhMatrix P * G.adjMatrix ℝ * (wqhMatrix P * wqhMatrix P) *
            G.adjMatrix ℝ * wqhMatrix P := by
            rw [wqhMatrix_mul_self hG.card_C₁_eq_card_C₂]
      _ = wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P *
            (wqhMatrix P * G.adjMatrix ℝ * wqhMatrix P) := by
            simp [Matrix.mul_assoc]
  rw [hsq, commonNeighborsCount_eq_adjMatrix_sq_apply]

private lemma commonNeighborsCount_wqhSwitch_weakTensorProd_off_real {H : LoopedGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    {i h : W} (hhi : h ≠ i) (x y : V) :
    (commonNeighborsCount (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        (i, x) (h, y) : ℝ) =
      (twoWalkCount H i h : ℝ) * (rowSwitchedMatrix G P * G.adjMatrix ℝ) x y := by
  rw [← commonNeighborsCount_eq_adjMatrix_sq_apply,
    wqhSwitch_weakTensorProd_adjMatrix_sq hG hW1 i,
    fibreSwitchMatrix_conj_kronecker_apply]
  simp only [hhi, ↓reduceIte, twoWalkCount_cast_eq_adjMatrix_sq_apply, sq, ← Matrix.mul_assoc,
    ← rowSwitchedMatrix_def]

private lemma commonNeighborsCount_wqhSwitch_weakTensorProd_off_Y {H : LoopedGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    {i h : W} (hhi : h ≠ i) (x : V) {y : V} (hy : y ∈ P.Y) :
    commonNeighborsCount (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        (i, x) (h, y) =
      twoWalkCount H i h * commonNeighborsCount (wqhSwitch G P) x y := by
  apply Nat.cast_injective (R := ℝ)
  rw [commonNeighborsCount_wqhSwitch_weakTensorProd_off_real hG hW1 hhi x y,
    rowSwitchedMatrix_mul_adjMatrix_apply_of_mem_Y hG x hy, Nat.cast_mul]

private lemma commonNeighborMultiset_prod_singleton {Z : SimpleGraph (W × V)} [DecidableRel Z.Adj]
    {K : SimpleGraph V} [DecidableRel K.Adj] {u v : W} {A B : Finset V} {c : ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ B, commonNeighborsCount Z (u, x) (v, y) = c * commonNeighborsCount K x y) :
    commonNeighborMultiset Z ({u} ×ˢ A) ({v} ×ˢ B) =
      (commonNeighborMultiset K A B).map (c * ·) := by
  let f : V × V ↪ (W × V) × (W × V) :=
    ⟨fun p ↦ ((u, p.1), (v, p.2)), fun p q hpq ↦ by
      have h1 := Prod.mk.inj (Prod.mk.inj hpq).1
      have h2 := Prod.mk.inj (Prod.mk.inj hpq).2
      exact Prod.ext h1.2 h2.2⟩
  have hprod : ({u} ×ˢ A) ×ˢ ({v} ×ˢ B) = (A ×ˢ B).map f := by
    ext ⟨⟨a₁, x⟩, ⟨a₂, y⟩⟩
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_map, Prod.exists, f]
    constructor
    · rintro ⟨⟨rfl, hx⟩, ⟨rfl, hy⟩⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x', y', ⟨hx', hy'⟩, heq⟩
      have h1 := Prod.mk.inj (Prod.mk.inj heq).1
      have h2 := Prod.mk.inj (Prod.mk.inj heq).2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      exact ⟨⟨rfl, hx'⟩, ⟨rfl, hy'⟩⟩
  rw [commonNeighborMultiset_def, commonNeighborMultiset_def, hprod, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_val, Finset.mem_product] at hp
  exact h p.1 hp.1 p.2 hp.2

private lemma sdiff_singleton_prod_decomp (i : W) (P : WQHPartition V) :
    Finset.univ \ ({i} ×ˢ P.S) =
      ({i} ×ˢ P.Y) ∪ ((Finset.univ.erase i) ×ˢ P.Y) ∪ ((Finset.univ.erase i) ×ˢ P.S) := by
  ext ⟨h, y⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_union, Finset.mem_erase, ← P.notMem_S_iff_mem_Y]
  tauto

/-- Part (c) of the weak-tensor WQH theorem (external multiset change): under `IsWQHType G P`,
`(W1)`, `(W2)`, `(W3)`, and `∃ j ≠ i, λ_H^+(i, j) > 0`, the external common-neighbour multiset
of `X_i = {i} × S` changes under WQH-switching. -/
theorem extCommonNeighborMultiset_weakTensorProd_ne {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    {i : W} (hj : ∃ j : W, j ≠ i ∧ 0 < twoWalkCount H i j) :
    extCommonNeighborMultiset (weakTensorProd H G) ({i} ×ˢ P.S) ≠
      extCommonNeighborMultiset (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        ({i} ×ˢ P.S) := by
  let HG := weakTensorProd H G
  let HG' := wqhSwitch HG (fibreWQHPartition H P i)
  let Y₁ : Finset (W × V) := {i} ×ˢ P.Y
  let Y₂ : Finset (W × V) := (Finset.univ.erase i) ×ˢ P.Y
  let Y₃ : Finset (W × V) := (Finset.univ.erase i) ×ˢ P.S
  have hdisj₁₂ : Disjoint Y₁ Y₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Y₁, Y₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h₁ h₂
    exact h₂.1.1 h₁.1
  have hdisj₁₃ : Disjoint Y₁ Y₃ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₃
    simp only [Y₁, Y₃, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h₁ h₃
    exact h₃.1.1 h₁.1
  have hdisj₂₃ : Disjoint Y₂ Y₃ := disjoint_product_of_disjoint_right _ _ P.disj_Y_S
  have hdisj₁₂_₃ : Disjoint (Y₁ ∪ Y₂) Y₃ := Finset.disjoint_union_left.mpr ⟨hdisj₁₃, hdisj₂₃⟩
  have hW2' : commonNeighborMultiset G P.S P.Y =
      commonNeighborMultiset (wqhSwitch G P) P.S P.Y := by
    simpa [extCommonNeighborMultiset_def, P.sdiff_S_eq_Y] using hW2
  have hM₁ : commonNeighborMultiset HG ({i} ×ˢ P.S) Y₁ =
      commonNeighborMultiset HG' ({i} ×ˢ P.S) Y₁ := by
    rw [commonNeighborMultiset_prod_singleton (K := G)
        (fun x _ y _ ↦ commonNeighborsCount_weakTensorProd H G i i x y),
      commonNeighborMultiset_prod_singleton (K := wqhSwitch G P)
        (fun x _ y _ ↦ commonNeighborsCount_wqhSwitch_weakTensorProd_same hG hW1 i x y),
      hW2']
  have hM₂ : commonNeighborMultiset HG ({i} ×ˢ P.S) Y₂ =
      commonNeighborMultiset HG' ({i} ×ˢ P.S) Y₂ := by
    change commonNeighborMultiset HG ({i} ×ˢ P.S) ((Finset.univ.erase i) ×ˢ P.Y) =
      commonNeighborMultiset HG' ({i} ×ˢ P.S) ((Finset.univ.erase i) ×ˢ P.Y)
    have hsub : ∀ U : Finset W, U ⊆ Finset.univ.erase i →
        commonNeighborMultiset HG ({i} ×ˢ P.S) (U ×ˢ P.Y) =
          commonNeighborMultiset HG' ({i} ×ˢ P.S) (U ×ˢ P.Y) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp
      | @insert h U hmem ih =>
        have hdisjU : Disjoint ({h} ×ˢ P.Y) (U ×ˢ P.Y) := by
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h₁ h₂
          simp only [Finset.mem_product, Finset.mem_singleton] at h₁ h₂
          exact hmem (h₁.1 ▸ h₂.1)
        have hhi : h ≠ i := (Finset.mem_erase.mp (hU (Finset.mem_insert_self h U))).1
        have hins : insert h U ×ˢ P.Y = ({h} ×ˢ P.Y) ∪ (U ×ˢ P.Y) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union,
            Finset.mem_singleton]
          tauto
        rw [hins, commonNeighborMultiset_disjUnion_right hdisjU,
          commonNeighborMultiset_disjUnion_right hdisjU,
          ih (hU.trans' (Finset.subset_insert h U))]
        congr 1
        rw [commonNeighborMultiset_prod_singleton (K := G)
            (fun x _ y _ ↦ commonNeighborsCount_weakTensorProd H G i h x y),
          commonNeighborMultiset_prod_singleton (K := wqhSwitch G P)
            (fun x _ y hy ↦ commonNeighborsCount_wqhSwitch_weakTensorProd_off_Y
              hG hW1 hhi x hy),
          hW2']
    exact hsub (Finset.univ.erase i) (Finset.Subset.refl _)
  obtain ⟨x₀, hx₀, hW3_all⟩ := (exists_sSup_rowSwitchedMatrix_lt_iff G P).mp hW3
  obtain ⟨m₀, hm₀⟩ := rowSwitchedMatrix_mul_adjMatrix_nonneg_int hG hW1 x₀ x₀
  have hk₀_pos : 0 < G.degree x₀ := by
    have hlt := hW3_all x₀ hx₀ x₀ hx₀
    rw [hm₀] at hlt
    exact Nat.cast_pos.mp (lt_of_le_of_lt (Nat.cast_nonneg m₀) hlt)
  obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hj
  let T : Finset ℕ := (Finset.univ.erase i).image (twoWalkCount H i)
  have hTne : T.Nonempty := ⟨twoWalkCount H i j₀,
    Finset.mem_image.mpr ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩, rfl⟩⟩
  let ρ : ℕ := T.max' hTne
  have hρ_mem : ρ ∈ T := Finset.max'_mem T hTne
  obtain ⟨hhat, hhhat_mem, hρ_eq⟩ := Finset.mem_image.mp hρ_mem
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hj₀_pos (Finset.le_max' T _
    (Finset.mem_image.mpr ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩, rfl⟩))
  have hM₃_mem : ρ * G.degree x₀ ∈ commonNeighborMultiset HG ({i} ×ˢ P.S) Y₃ := by
    refine mem_commonNeighborMultiset.mpr ⟨(i, x₀),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, hx₀⟩,
      (hhat, x₀), Finset.mem_product.mpr ⟨hhhat_mem, hx₀⟩, ?_⟩
    rw [commonNeighborsCount_weakTensorProd, hρ_eq, commonNeighborsCount_self]
  have hM₃_notMem : ρ * G.degree x₀ ∉ commonNeighborMultiset HG' ({i} ×ˢ P.S) Y₃ := by
    intro hmem
    obtain ⟨⟨u, x⟩, hux, ⟨h, y⟩, hhy, hcnt⟩ := mem_commonNeighborMultiset.mp hmem
    rw [Finset.mem_product, Finset.mem_singleton] at hux
    rw [Finset.mem_product, Finset.mem_erase] at hhy
    rcases hux with ⟨hui, hx⟩
    have hhi : h ≠ i := hhy.1.1
    have hy : y ∈ P.S := hhy.2
    obtain ⟨m, hm⟩ := rowSwitchedMatrix_mul_adjMatrix_nonneg_int hG hW1 x y
    have hm_lt : m < G.degree x₀ := by
      have hlt := hW3_all x hx y hy
      rw [hm] at hlt
      exact Nat.cast_lt.mp hlt
    have hm_le : m ≤ G.degree x₀ - 1 := Nat.le_sub_one_of_lt hm_lt
    have hwalk_le : twoWalkCount H i h ≤ ρ := Finset.le_max' T _
      (Finset.mem_image.mpr ⟨h, Finset.mem_erase.mpr ⟨hhi, Finset.mem_univ h⟩, rfl⟩)
    have hprod_eq : ρ * G.degree x₀ = twoWalkCount H i h * m := by
      apply Nat.cast_injective (R := ℝ)
      dsimp only at hui
      rw [← hcnt, hui, commonNeighborsCount_wqhSwitch_weakTensorProd_off_real hG hW1 hhi x y,
        hm, Nat.cast_mul]
    have hprod_le : twoWalkCount H i h * m ≤ ρ * (G.degree x₀ - 1) :=
      Nat.mul_le_mul hwalk_le hm_le
    have hlt_prod : ρ * (G.degree x₀ - 1) < ρ * G.degree x₀ :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk₀_pos Nat.one_pos) hρ_pos
    omega
  intro heq
  rw [extCommonNeighborMultiset_def, extCommonNeighborMultiset_def,
    sdiff_singleton_prod_decomp i P] at heq
  change commonNeighborMultiset HG ({i} ×ˢ P.S) (Y₁ ∪ Y₂ ∪ Y₃) =
    commonNeighborMultiset HG' ({i} ×ˢ P.S) (Y₁ ∪ Y₂ ∪ Y₃) at heq
  rw [commonNeighborMultiset_disjUnion_right hdisj₁₂_₃,
    commonNeighborMultiset_disjUnion_right hdisj₁₂_₃,
    commonNeighborMultiset_disjUnion_right hdisj₁₂,
    commonNeighborMultiset_disjUnion_right hdisj₁₂, hM₁, hM₂] at heq
  have hM₃_eq : commonNeighborMultiset HG ({i} ×ˢ P.S) Y₃ =
      commonNeighborMultiset HG' ({i} ×ˢ P.S) Y₃ := add_left_cancel heq
  exact hM₃_notMem (hM₃_eq ▸ hM₃_mem)

/-- Part (c) of the weak-tensor WQH theorem (non-isomorphism): adding `|D₁| = |D₂|`,
`weakTensorProd H G` and `wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)` are
non-isomorphic. -/
theorem isEmpty_iso_weakTensorProd_wqhSwitch {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    {i : W} (hj : ∃ j : W, j ≠ i ∧ 0 < twoWalkCount H i j)
    (hD : P.D₁.card = P.D₂.card) :
    IsEmpty (weakTensorProd H G ≃g wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)) := by
  have hWQH := isWQHType_weakTensorProd (H := H) hG hW1 i
  have hD' : (fibreWQHPartition H P i).D₁.card = (fibreWQHPartition H P i).D₂.card := by
    simp [hD]
  have hext : extCommonNeighborMultiset (weakTensorProd H G) (fibreWQHPartition H P i).S ≠
      extCommonNeighborMultiset (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        (fibreWQHPartition H P i).S := by
    rw [fibreWQHPartition_S]
    exact extCommonNeighborMultiset_weakTensorProd_ne hG hW1 hW2 hW3 hj
  exact hWQH.isEmpty_iso_wqhSwitch_of_extCommonNeighborMultiset_ne hD' hext

/-- Combined WQH-switching theorem for weak tensor products: under `IsWQHType G P`, `(W1)`, `(W2)`,
`(W3)`, and `∃ j ≠ i, λ_H^+(i, j) > 0`, the fibre-switched matrix defines the WQH-switching of
`weakTensorProd H G` along `fibreWQHPartition H P i`, the two graphs are cospectral, the external
common-neighbour multiset of `X_i = {i} × S` changes, and if `|D₁| = |D₂|`, the two graphs are
non-isomorphic. -/
theorem weakTensorProd_wqhSwitch_main {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    {i : W} (hj : ∃ j : W, j ≠ i ∧ 0 < twoWalkCount H i j) :
    IsWQHType (weakTensorProd H G) (fibreWQHPartition H P i) ∧
    (fibreSwitchedMatrix H G P i =
      (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)).adjMatrix ℝ ∧
      (fibreSwitchedMatrix H G P i).IsAdjMatrix) ∧
    (weakTensorProd H G).AreCospectral
      (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)) ∧
    (extCommonNeighborMultiset (weakTensorProd H G) ({i} ×ˢ P.S) ≠
      extCommonNeighborMultiset (wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i))
        ({i} ×ˢ P.S) ∧
      (P.D₁.card = P.D₂.card →
        IsEmpty (weakTensorProd H G ≃g
          wqhSwitch (weakTensorProd H G) (fibreWQHPartition H P i)))) :=
  ⟨isWQHType_weakTensorProd hG hW1 i,
    ⟨fibreSwitchedMatrix_eq_adjMatrix_wqhSwitch hG hW1 i,
      isAdjMatrix_fibreSwitchedMatrix hG hW1 i⟩,
    areCospectral_weakTensorProd_wqhSwitch hG hW1 i,
    ⟨extCommonNeighborMultiset_weakTensorProd_ne hG hW1 hW2 hW3 hj,
      fun hD ↦ isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 hj hD⟩⟩

end WeakTensorTheorem

end Papers.arxiv_2606_13510
