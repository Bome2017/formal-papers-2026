module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.Defs
public import TauCeti.Analysis.Convex.Subdifferential
public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.GroupSparse

/-!
# Structural Properties of the Lifting Operator, Subdifferential Calculus, and Optimality

Properties of the lifting operator $L$, extended support projections, the lifted $\ell_{1,2}$
subdifferential, the effective lifting operator $\widehat{L}$, and KKT / proximal optimality.

## Main declarations

* `rowSupport`, `card_rowSupport_eq`, `liftMatrix_transpose_mul_self`, `liftOp_injective`,
  `liftMatrix_unique_in_block`: support $\mathscr{K}_i$, Gram identity, and injectivity of $L$.
* `extLiftedCoordSupp_subset_extGroupSupp` through
  `liftMatrix_transpose_diag_extGroup_mul_liftMatrix`: extended support projection identities.
* `mem_subdifferential_liftedGroupL12Norm_iff`, `mem_subdifferential_liftedGroupL12Norm_liftOp_iff`,
  `coordProj_extLifted_compl_coordProj_extGroup_of_mem_subdiff`: lifted subdifferential.
* `effGramDiag`, `effLiftMatrix_transpose_mul_self`, `effLiftMatrix_gram_posDef`,
  `effLiftMatrix_gram_inv_apply`, `effLiftOp_injective`, `liftOp_adjoint_comp_effLiftOp`,
  `effLift_leakage_adjoint_eq_zero`, `liftOp_adjoint_eq_effLiftOp_adjoint_of_mem_subdiff`:
  properties of $\widehat{L}$.
* `subdifferential_overlappingGroupNorm_eq`, `isMinOn_groupLassoObj_iff_*`, `kktResidual`:
  chain rule, KKT residual, and proximal optimality (`main.tex` ,
  , , , ,
  , , , ).

## Formalization notes

None.
-/

open Filter Finset Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2601_20697

public section
noncomputable section

private lemma sum_subtype_ite {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (c : ℝ) :
    (∑ m : s, if i = m.1 then c else 0) = if i ∈ s then c else 0 := by
  by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte]
  · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun m _ hm ↦ ite_eq_right fun h ↦ hm (Subtype.ext h.symm))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun (h : i = m.1) ↦ hi (h ▸ m.2)

private lemma coordOf_mem_of_mem_extLifted {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] {G : γ → Finset ι} {w : γ → ℝ} {I : Finset γ} {k : LiftedIdx G}
    (hk : k ∈ extLiftedCoordSupp G w I) : coordOf k ∈ extCoordSupp G I := by
  rw [extLiftedCoordSupp_def, mem_vecSupport_iff, liftOp_apply, coordProj_apply,
    onesVec_apply] at hk
  by_contra hnot; simp [hnot] at hk

section LiftingOperatorFacts
variable {ι γ : Type*}

/-- Column support $\mathscr{K}_i = \{ k \mid j_k = i \}$ of primal coordinate $i$. -/
def rowSupport [Fintype γ] (G : γ → Finset ι) (i : ι) : Finset (LiftedIdx G) := by
  classical exact Finset.univ.filter fun k ↦ coordOf k = i

/-- Definitional formula for `rowSupport`. -/
theorem rowSupport_def [Fintype γ] (G : γ → Finset ι) (i : ι) :
    rowSupport G i = by classical exact Finset.univ.filter fun k ↦ coordOf k = i := by rfl

/-- Membership characterization for `rowSupport`. -/
@[simp, grind =]
theorem mem_rowSupport_iff [Fintype γ] {G : γ → Finset ι} {i : ι} {k : LiftedIdx G} :
    k ∈ rowSupport G i ↔ coordOf k = i := by classical simp [rowSupport_def]

/-- Under nonzero weights, `rowSupport G i` equals the nonzero support of column `i` of $L$. -/
theorem mem_rowSupport_iff_liftMatrix_ne_zero [Fintype γ] {G : γ → Finset ι} {w : γ → ℝ}
    (hw : ∀ t, w t ≠ 0) {i : ι} {k : LiftedIdx G} :
    k ∈ rowSupport G i ↔ liftMatrix G w k i ≠ 0 := by
  classical rw [mem_rowSupport_iff, liftMatrix_apply]
  by_cases h : i = coordOf k <;> simp [h, ne_comm, hw (groupOf k)]

/-- The cardinality of `rowSupport G i` equals the number of groups containing `i`. -/
theorem card_rowSupport_eq [Fintype γ] [DecidableEq ι] (G : γ → Finset ι) (i : ι) :
    (rowSupport G i).card = (Finset.univ.filter fun t : γ ↦ i ∈ G t).card := by
  classical
  refine Finset.card_bij (fun k _ ↦ groupOf k)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mem_rowSupport_iff.mp hk ▸ coordOf_mem_groupOf k⟩)
    (fun k₁ hk₁ k₂ hk₂ hgrp ↦ ?_) (fun t ht ↦ ⟨⟨t, ⟨i, (Finset.mem_filter.mp ht).2⟩⟩,
      mem_rowSupport_iff.mpr (coordOf_mk t _), groupOf_mk t _⟩)
  rcases k₁ with ⟨t₁, ⟨j₁, _⟩⟩; rcases k₂ with ⟨t₂, ⟨j₂, _⟩⟩
  simp only [mem_rowSupport_iff, groupOf_mk, coordOf_mk] at hk₁ hk₂ hgrp
  have hj : j₁ = j₂ := hk₁.trans hk₂.symm; subst hgrp hj; rfl

/-- Every row of `liftMatrix G w` vanishes away from its unique column `coordOf k`. -/
theorem liftMatrix_row_eq_zero_of_ne (G : γ → Finset ι) (w : γ → ℝ) {k : LiftedIdx G} {j : ι}
    (hj : j ≠ coordOf k) : liftMatrix G w k j = 0 := by
  classical rw [liftMatrix_apply, ite_eq_right hj]

/-- Entry of row `k` of `liftMatrix G w` at column `coordOf k`. -/
@[simp, grind =]
theorem liftMatrix_row_coordOf (G : γ → Finset ι) (w : γ → ℝ) (k : LiftedIdx G) :
    liftMatrix G w k (coordOf k) = w (groupOf k) := by
  classical rw [liftMatrix_apply, ite_eq_left rfl]

/-- Gram identity $L^\top L = \mathrm{diag}\big(\sum_{t : i \in G_t} w_t^2\big)$. -/
theorem liftMatrix_transpose_mul_self [Fintype γ] [DecidableEq ι] (G : γ → Finset ι)
    (w : γ → ℝ) :
    (liftMatrix G w)ᵀ * liftMatrix G w =
      Matrix.diagonal fun i : ι ↦ ∑ t : γ with i ∈ G t, (w t) ^ 2 := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [Matrix.transpose_apply, liftMatrix_apply, groupOf_mk, coordOf_mk]
    exact (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [sq]).trans
      (sum_subtype_ite (G t) i ((w t) ^ 2))
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, liftMatrix_apply]; split_ifs <;> simp_all

/-- Coordinatewise action of $L^\top L$ on `x : EuclideanSpace ℝ ι`. -/
theorem liftOp_adjoint_liftOp_apply [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ((liftOp G w).adjoint (liftOp G w x)) i = (∑ t : γ with i ∈ G t, (w t) ^ 2) * x i := by
  rw [liftOp_adjoint_apply, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t <;> simp [hi, liftOp_apply, sq, mul_assoc]

/-- Full column rank of `liftOp G w` when `G` covers `ι` and all weights are nonzero. -/
theorem liftOp_injective [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, w t ≠ 0) : Function.Injective (liftOp G w) := by
  rw [injective_iff_map_eq_zero]; intro x hx; ext i
  have hadj : ((liftOp G w).adjoint (liftOp G w x)) i = 0 := by simp [hx]
  rw [liftOp_adjoint_liftOp_apply] at hadj; obtain ⟨t, ht⟩ := hcov i
  have hpos : 0 < ∑ s : γ with i ∈ G s, (w s) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero (hw t))
    (Finset.single_le_sum (fun s _ ↦ sq_nonneg (w s)) (mem_filter.mpr ⟨mem_univ t, ht⟩))
  exact (mul_eq_zero.mp hadj).resolve_left hpos.ne'

/-- Uniqueness of `k` in block $J_{\phi(k)}$ and column $j_k$ when $w_{\phi(k)} \neq 0$. -/
theorem liftMatrix_unique_in_block [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    {k : LiftedIdx G} (hw : w (groupOf k) ≠ 0) :
    coordOf k ∈ G (groupOf k) ∧ liftMatrix G w k (coordOf k) ≠ 0 ∧
      ∀ k' ∈ liftedGroup G (groupOf k), liftMatrix G w k' (coordOf k) ≠ 0 → k' = k := by
  refine ⟨coordOf_mem_groupOf k, by rwa [liftMatrix_row_coordOf], fun k' hk' hnz ↦ ?_⟩
  rw [mem_liftedGroup_iff] at hk'
  have hc : coordOf k = coordOf k' := by_contra fun h ↦ hnz (liftMatrix_row_eq_zero_of_ne G w h)
  rcases k with ⟨t, ⟨j, _⟩⟩; rcases k' with ⟨t', ⟨j', _⟩⟩
  simp only [groupOf_mk, coordOf_mk] at hk' hc; subst hk' hc; rfl
end LiftingOperatorFacts

section ProjectionIdentities
variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Support inclusion $\mathrm{supp}(x) \subseteq \mathcal{E}_x$ (`main.tex:252`). -/
theorem vecSupport_subset_extCoordSupp (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) :
    vecSupport x ⊆ extCoordSupp G (activeGroups G x) := by
  intro i hi
  rw [mem_vecSupport_iff] at hi
  rw [mem_extCoordSupp_iff]
  intro t hit
  rw [mem_activeGroups_iff]
  intro h0
  exact hi ((groupSlice_eq_zero_iff G x t).mp h0 i hit)

/-- Active-group union inclusion $\mathcal{E}_x(I) \subseteq \bigcup_{t \in I} G_t$
(`main.tex:252`) when `G` covers `ι`. -/
theorem extCoordSupp_subset_biUnion {G : γ → Finset ι} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (I : Finset γ) : extCoordSupp G I ⊆ I.biUnion G := by
  intro i hi
  obtain ⟨t, hit⟩ := hcov i
  exact Finset.mem_biUnion.mpr ⟨t, (mem_extCoordSupp_iff.mp hi) t hit, hit⟩

/-- Lifted support inclusion $\mathrm{supp}(L x) \subseteq \mathcal{E}_z$ (`main.tex:259`). -/
theorem vecSupport_liftOp_subset_extGroupSupp (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    vecSupport (liftOp G w x) ⊆ extGroupSupp G (activeGroups G x) := by
  intro k hk
  rw [mem_vecSupport_iff, liftOp_apply] at hk
  have hx : x (coordOf k) ≠ 0 := right_ne_zero_of_mul hk
  rw [mem_extGroupSupp_iff, mem_activeGroups_iff]
  intro h0
  exact hx ((groupSlice_eq_zero_iff G x (groupOf k)).mp h0 (coordOf k) (coordOf_mem_groupOf k))

/-- Inclusion $\mathcal{E}_L(I) \subseteq \mathcal{E}_z(I)$. -/
theorem extLiftedCoordSupp_subset_extGroupSupp (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    extLiftedCoordSupp G w I ⊆ extGroupSupp G I := fun k hk ↦
  mem_extGroupSupp_iff.mpr ((mem_extCoordSupp_iff.mp (coordOf_mem_of_mem_extLifted hk))
    (groupOf k) (coordOf_mem_groupOf k))

/-- Subspace inclusion $\mathcal{T}_L(I) \subseteq \mathcal{T}_z(I)$. -/
theorem coordSubspace_extLiftedCoordSupp_le (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    coordSubspace (extLiftedCoordSupp G w I) ≤ coordSubspace (extGroupSupp G I) :=
  fun _ hz ↦ mem_coordSubspace_iff.mpr fun k hk ↦
    (mem_coordSubspace_iff.mp hz) k fun h ↦ hk (extLiftedCoordSupp_subset_extGroupSupp G w I h)

/-- Projection annihilation $P_{\mathcal{T}_L^\bot} L P_{\mathcal{T}_x} = 0$. -/
theorem coordProj_extLifted_compl_comp_liftOp_coordProj (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (coordProj (extLiftedCoordSupp G w I)ᶜ).comp
        ((liftOp G w).comp (coordProj (extCoordSupp G I))) = 0 := by
  ext x k; simp only [ContinuousLinearMap.comp_apply, coordProj_apply, liftOp_apply, zero_apply,
    PiLp.zero_apply]
  by_cases hk : k ∈ extLiftedCoordSupp G w I
  · simp [hk]
  · rw [extLiftedCoordSupp_def, mem_vecSupport_iff, liftOp_apply, coordProj_apply,
      onesVec_apply, not_not] at hk
    by_cases hc : coordOf k ∈ extCoordSupp G I <;> simp_all

/-- Projection annihilation $P_{\mathcal{T}_L} L P_{\mathcal{T}_x^\bot} = 0$. -/
theorem coordProj_extLifted_comp_liftOp_coordProj_compl (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (coordProj (extLiftedCoordSupp G w I)).comp
        ((liftOp G w).comp (coordProj (extCoordSupp G I)ᶜ)) = 0 := by
  ext x k; simp only [ContinuousLinearMap.comp_apply, coordProj_apply, liftOp_apply, zero_apply,
    PiLp.zero_apply]
  by_cases hk : k ∈ extLiftedCoordSupp G w I <;>
    [simp [hk, coordOf_mem_of_mem_extLifted hk]; simp [hk]]

/-- Projection intertwining $P_{\mathcal{T}_L^\bot} L = L P_{\mathcal{T}_x^\bot}$. -/
theorem coordProj_extLifted_compl_comp_liftOp (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (coordProj (extLiftedCoordSupp G w I)ᶜ).comp (liftOp G w) =
      (liftOp G w).comp (coordProj (extCoordSupp G I)ᶜ) := by
  ext x k; simp only [ContinuousLinearMap.comp_apply, coordProj_apply, liftOp_apply]
  by_cases hk : k ∈ extLiftedCoordSupp G w I
  · simp [hk, coordOf_mem_of_mem_extLifted hk]
  · have hk' := hk
    rw [extLiftedCoordSupp_def, mem_vecSupport_iff, liftOp_apply, coordProj_apply,
      onesVec_apply, not_not] at hk'
    by_cases hc : coordOf k ∈ extCoordSupp G I <;> simp_all

/-- Active-group invariance $P_{\mathcal{T}_z} L P_{\mathcal{T}_x} = L P_{\mathcal{T}_x}$. -/
theorem coordProj_extGroup_comp_liftOp_coordProj (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (coordProj (extGroupSupp G I)).comp ((liftOp G w).comp (coordProj (extCoordSupp G I))) =
      (liftOp G w).comp (coordProj (extCoordSupp G I)) := by
  ext x k; simp only [ContinuousLinearMap.comp_apply, coordProj_apply, liftOp_apply]
  by_cases hc : coordOf k ∈ extCoordSupp G I <;> [simp [hc, mem_extGroupSupp_iff.mpr
    ((mem_extCoordSupp_iff.mp hc) (groupOf k) (coordOf_mem_groupOf k))]; simp [hc]]

/-- Complementary active-group annihilation $P_{\mathcal{T}_z^\bot} L P_{\mathcal{T}_x} = 0$. -/
theorem coordProj_extGroup_compl_comp_liftOp_coordProj (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (coordProj (extGroupSupp G I)ᶜ).comp ((liftOp G w).comp (coordProj (extCoordSupp G I))) =
      0 := by
  rw [coordProj_compl, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    coordProj_extGroup_comp_liftOp_coordProj, sub_self]

private lemma adjoint_comp_proj_eq_of_compl {G : γ → Finset ι} {S : Finset (LiftedIdx G)}
    {T : Finset ι} {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G)}
    (h0 : (coordProj Sᶜ).comp (L.comp (coordProj T)) = 0) :
    (coordProj T).comp (L.adjoint.comp (coordProj S)) = (coordProj T).comp L.adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint h0
  simp only [ContinuousLinearMap.adjoint_comp, coordProj_adjoint, map_zero] at h
  rw [coordProj_compl, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_assoc, sub_eq_zero] at h; exact h.symm

/-- Adjoint identity $P_{\mathcal{T}_x} L^\top P_{\mathcal{T}_L} = P_{\mathcal{T}_x} L^\top$. -/
theorem coordProj_extCoord_comp_liftOp_adjoint_extLifted (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (coordProj (extCoordSupp G I)).comp ((liftOp G w).adjoint.comp
        (coordProj (extLiftedCoordSupp G w I))) =
      (coordProj (extCoordSupp G I)).comp (liftOp G w).adjoint :=
  adjoint_comp_proj_eq_of_compl (coordProj_extLifted_compl_comp_liftOp_coordProj G w I)

/-- Adjoint identity $P_{\mathcal{T}_x} L^\top P_{\mathcal{T}_z} = P_{\mathcal{T}_x} L^\top$. -/
theorem coordProj_extCoord_comp_liftOp_adjoint_extGroup (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (coordProj (extCoordSupp G I)).comp
        ((liftOp G w).adjoint.comp (coordProj (extGroupSupp G I))) =
      (coordProj (extCoordSupp G I)).comp (liftOp G w).adjoint :=
  adjoint_comp_proj_eq_of_compl (coordProj_extGroup_compl_comp_liftOp_coordProj G w I)

/-- Coordinatewise action of $L^\top P_{\mathcal{T}_z} L$. -/
theorem liftOp_adjoint_coordProj_extGroup_liftOp_apply (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ((liftOp G w).adjoint.comp ((coordProj (extGroupSupp G I)).comp (liftOp G w))) x i =
      (∑ t ∈ I with i ∈ G t, (w t) ^ 2) * x i := by
  simp only [ContinuousLinearMap.comp_apply, liftOp_adjoint_apply, coordProj_apply, liftOp_apply,
    groupOf_mk, coordOf_mk, mem_extGroupSupp_iff]
  rw [Finset.sum_filter, ← Finset.univ_inter I, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hI : t ∈ I <;> by_cases hi : i ∈ G t <;> simp [hI, hi, sq, mul_assoc]
end ProjectionIdentities

section ProjectionMatrixIdentity
variable {ι γ : Type*} [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Matrix identity
$L^\top P_{\mathcal{T}_z} L = \mathrm{diag}(\sum_{t \in I, i \in G_t} w_t^2)$. -/
theorem liftMatrix_transpose_diag_extGroup_mul_liftMatrix (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) :
    (liftMatrix G w)ᵀ *
        Matrix.diagonal (fun k : LiftedIdx G ↦ if k ∈ extGroupSupp G I then (1 : ℝ) else 0) *
        liftMatrix G w =
      Matrix.diagonal fun i : ι ↦ ∑ t ∈ I with i ∈ G t, (w t) ^ 2 := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, Fintype.sum_sigma]
    conv_rhs => rw [Finset.sum_filter, ← Finset.univ_inter I, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ((Finset.sum_congr rfl fun m _ ↦ ?_).trans
      (sum_subtype_ite (G t) i (if t ∈ I then (w t) ^ 2 else 0))).trans ?_
    · simp only [liftMatrix_apply, mem_extGroupSupp_iff, groupOf_mk, coordOf_mk]
      split_ifs <;> simp [sq]
    · by_cases hI : t ∈ I <;> by_cases hi : i ∈ G t <;> simp [hI, hi]
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [liftMatrix_apply]; split_ifs <;> simp_all
end ProjectionMatrixIdentity

section LiftedSubdifferential
variable {ι γ : Type*}

private lemma convex_epigraph_of_convexOn {H : Type*} [AddCommGroup H] [Module ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  have h := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))

/-- Properness of the lifted $\ell_{1,2}$-norm coerced to `EReal`. -/
theorem isProper_liftedGroupL12Norm [Fintype γ] (G : γ → Finset ι) :
    TauCeti.IsProper
      (fun z : EuclideanSpace ℝ (LiftedIdx G) ↦ (liftedGroupL12Norm G z : EReal)) :=
  TauCeti.isProper_coe (liftedGroupL12Norm G)

/-- Continuity of the lifted $\ell_{1,2}$-norm on `EuclideanSpace ℝ (LiftedIdx G)`. -/
@[continuity, fun_prop]
theorem continuous_liftedGroupL12Norm [Fintype γ] (G : γ → Finset ι) :
    Continuous (liftedGroupL12Norm G : EuclideanSpace ℝ (LiftedIdx G) → ℝ) := by
  rw [show (liftedGroupL12Norm G : EuclideanSpace ℝ (LiftedIdx G) → ℝ) =
      fun z ↦ Optimization.weightedGroupL21 1 (liftedEquiv G z) from
    funext (liftedGroupL12Norm_eq_weightedGroupL21 G)]
  exact (Optimization.continuous_weightedGroupL21 1).comp (liftedEquiv G).continuous

/-- Lower semicontinuity of the lifted $\ell_{1,2}$-norm coerced to `EReal`. -/
theorem lowerSemicontinuous_liftedGroupL12Norm [Fintype γ] (G : γ → Finset ι) :
    LowerSemicontinuous
      (fun z : EuclideanSpace ℝ (LiftedIdx G) ↦ (liftedGroupL12Norm G z : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_liftedGroupL12Norm G)).lowerSemicontinuous

/-- Convexity of the real epigraph of `liftedGroupL12Norm G`. -/
theorem convex_epigraph_liftedGroupL12Norm [Fintype γ] (G : γ → Finset ι) :
    Convex ℝ
      {p : EuclideanSpace ℝ (LiftedIdx G) × ℝ | (liftedGroupL12Norm G p.1 : EReal) ≤ p.2} := by
  refine convex_epigraph_of_convexOn ?_
  rw [show (liftedGroupL12Norm G : EuclideanSpace ℝ (LiftedIdx G) → ℝ) =
      fun z ↦ Optimization.weightedGroupL21 1 (liftedEquiv G z) from
    funext (liftedGroupL12Norm_eq_weightedGroupL21 G)]
  exact (Optimization.convexOn_weightedGroupL21 (by norm_num : (0 : ℝ) ≤ 1) (γ := γ)
    (H := fun t ↦ EuclideanSpace ℝ (G t))).comp_linearMap (liftedEquiv G).toLinearMap

/-- Characterization of $\partial \norm{z}_{1,2}$ by block norms and normalization. -/
theorem mem_subdifferential_liftedGroupL12Norm_iff [Fintype γ] (G : γ → Finset ι)
    (z u : EuclideanSpace ℝ (LiftedIdx G)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) z ↔
      (∀ t : γ, ‖liftedBlock G u t‖ ≤ 1) ∧
        (∀ t : γ, liftedBlock G z t ≠ 0 →
          liftedBlock G u t = (‖liftedBlock G z t‖⁻¹) • liftedBlock G z t) := by
  trans (liftedEquiv G u ∈ TauCeti.subdifferential
      (innerₗ (PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t))))
      (fun b ↦ (Optimization.weightedGroupL21 1 b : EReal)) (liftedEquiv G z))
  · rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
    simp only [innerₗ_apply_apply, liftedGroupL12Norm_eq_weightedGroupL21]
    exact ⟨fun h b ↦ let ⟨z', hz'⟩ := (liftedEquiv G).surjective b; hz' ▸
        (by simpa only [← map_sub, (liftedEquiv G).inner_map_map] using h z'),
      fun h z' ↦ by
        simpa only [← map_sub, (liftedEquiv G).inner_map_map] using h (liftedEquiv G z')⟩
  · rw [Optimization.mem_subdifferential_weightedGroupL21_iff (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [liftedEquiv_apply, one_div]

/-- Characterization of $\partial \norm{L x}_{1,2}$ for positive weights $w_t > 0$. -/
theorem mem_subdifferential_liftedGroupL12Norm_liftOp_iff [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 < w t)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ (LiftedIdx G)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) (liftOp G w x) ↔
      (∀ t : γ, ‖liftedBlock G u t‖ ≤ 1) ∧
        (∀ t : γ, groupSlice G x t ≠ 0 →
          liftedBlock G u t = (‖groupSlice G x t‖⁻¹) • groupSlice G x t) := by
  rw [mem_subdifferential_liftedGroupL12Norm_iff]; simp only [liftedBlock_liftOp]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  have hwt : w t ≠ 0 := (hw t).ne'
  simp [hwt, norm_smul, Real.norm_of_nonneg (hw t).le, mul_inv_rev, smul_smul]

/-- Orthogonality of active-group subgradient components to $\mathcal{T}_L^\bot$: for $w_t > 0$
and $u \in \partial \norm{L x}_{1,2}$, $P_{\mathcal{T}_L^\bot} P_{\mathcal{T}_z} u = 0$. -/
theorem coordProj_extLifted_compl_coordProj_extGroup_of_mem_subdiff [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 < w t)
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) (liftOp G w x)) :
    (coordProj (extLiftedCoordSupp G w (activeGroups G x))ᶜ)
      (coordProj (extGroupSupp G (activeGroups G x)) u) = 0 := by
  ext ⟨t, ⟨j, hj⟩⟩; rw [PiLp.zero_apply, coordProj_apply, coordProj_apply]
  by_cases hkL : (⟨t, ⟨j, hj⟩⟩ : LiftedIdx G) ∈ extLiftedCoordSupp G w (activeGroups G x)
  · simp [hkL]
  · by_cases hkG : (⟨t, ⟨j, hj⟩⟩ : LiftedIdx G) ∈ extGroupSupp G (activeGroups G x) <;>
      [skip; simp [hkL, hkG]]
    rw [ite_eq_left (Finset.mem_compl.mpr hkL), ite_eq_left hkG]
    rw [mem_extGroupSupp_iff, groupOf_mk, mem_activeGroups_iff] at hkG
    have hpt := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v ⟨j, hj⟩)
      (((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 t hkG)
    rw [mem_extLiftedCoordSupp_iff (fun s ↦ (hw s).ne'), coordOf_mk, mem_extCoordSupp_iff] at hkL
    push Not at hkL; obtain ⟨s, hjs, hs⟩ := hkL
    rw [mem_activeGroups_iff, not_not, groupSlice_eq_zero_iff] at hs
    simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
    rw [hpt, hs j hjs, mul_zero]
end LiftedSubdifferential

section EffectiveLiftingProperties
variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Diagonal entries of the effective Gram matrix $\widehat{L}_I^\top \widehat{L}_I$. -/
def effGramDiag (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) (i : ι) : ℝ :=
  if i ∈ extCoordSupp G I then ∑ t : γ with i ∈ G t, (w t) ^ 2
  else ∑ t : γ with t ∉ I ∧ i ∈ G t, (w t) ^ 2

/-- Definitional formula for `effGramDiag`. -/
theorem effGramDiag_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) (i : ι) :
    effGramDiag G w I i =
      if i ∈ extCoordSupp G I then ∑ t : γ with i ∈ G t, (w t) ^ 2
      else ∑ t : γ with t ∉ I ∧ i ∈ G t, (w t) ^ 2 := by rfl

/-- Strict positivity of every diagonal entry of $\widehat{L}_I^\top \widehat{L}_I$ under full
covering and nonzero weights. -/
theorem effGramDiag_pos {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, w t ≠ 0) (I : Finset γ) (i : ι) : 0 < effGramDiag G w I i := by
  rw [effGramDiag_def]; split_ifs with hi
  · obtain ⟨t, ht⟩ := hcov i; exact lt_of_lt_of_le (sq_pos_of_ne_zero (hw t))
      (Finset.single_le_sum (fun s _ ↦ sq_nonneg (w s)) (mem_filter.mpr ⟨mem_univ t, ht⟩))
  · rw [mem_extCoordSupp_iff] at hi; push Not at hi; obtain ⟨t, hti, htI⟩ := hi
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hw t)) (Finset.single_le_sum
      (fun s _ ↦ sq_nonneg (w s)) (mem_filter.mpr ⟨mem_univ t, ⟨htI, hti⟩⟩))

/-- Diagonal Gram identity
$\widehat{L}_I^\top \widehat{L}_I = \mathrm{diag}(\mathrm{effGramDiag})$. -/
theorem effLiftMatrix_transpose_mul_self (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (effLiftMatrix G w I)ᵀ * effLiftMatrix G w I = Matrix.diagonal (effGramDiag G w I) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, effGramDiag_def, Fintype.sum_sigma]
    have hterm (t : γ) (m : G t) :
        (effLiftMatrix G w I)ᵀ i ⟨t, m⟩ * effLiftMatrix G w I ⟨t, m⟩ i =
          if i = m.1 then (if t ∈ I ∧ i ∉ extCoordSupp G I then 0 else (w t) ^ 2) else 0 := by
      simp only [Matrix.transpose_apply, effLiftMatrix_apply, groupOf_mk, coordOf_mk]
      split_ifs <;> simp_all [sq]
    simp_rw [hterm, sum_subtype_ite]; split_ifs with hi <;> rw [Finset.sum_filter] <;>
      refine Finset.sum_congr rfl fun t _ ↦ ?_
    · by_cases hG : i ∈ G t <;> simp [hi, hG]
    · by_cases htI : t ∈ I <;> by_cases hG : i ∈ G t <;> simp [hi, htI, hG]
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, effLiftMatrix_apply]; split_ifs <;> simp_all

/-- Positive definiteness of $\widehat{L}_I^\top \widehat{L}_I$ under full covering and nonzero
weights. -/
theorem effLiftMatrix_gram_posDef {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) (I : Finset γ) :
    ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I).PosDef := by
  rw [effLiftMatrix_transpose_mul_self]
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ rfl), fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * Matrix.diagonal (effGramDiag G w I) i j * xj) =
      ∑ i ∈ x.support, effGramDiag G w I i * (x i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Ne.symm hji]) (absurd hi),
      ite_eq_left rfl]; ring
  rw [hsum]; obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact lt_of_lt_of_le (mul_pos (effGramDiag_pos hcov hw I i₀)
      (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (effGramDiag_pos hcov hw I i).le
      (sq_nonneg (x i))) hi₀)

/-- Invertibility (`IsUnit`) of $\widehat{L}_I^\top \widehat{L}_I$. -/
theorem effLiftMatrix_gram_isUnit {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) (I : Finset γ) :
    IsUnit ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I) := by
  rw [effLiftMatrix_transpose_mul_self, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun i ↦ (effGramDiag_pos hcov hw I i).ne'.isUnit

/-- Coordinatewise formula for $(\widehat{L}_I^\top \widehat{L}_I)^{-1} b$. -/
theorem effLiftMatrix_gram_inv_apply {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0)
    (I : Finset γ) (b : ι → ℝ) (i : ι) :
    (((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ *ᵥ b) i = b i / effGramDiag G w I i := by
  rw [effLiftMatrix_transpose_mul_self, show (Matrix.diagonal (effGramDiag G w I))⁻¹ =
      Matrix.diagonal (fun j ↦ (effGramDiag G w I j)⁻¹) from Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]; ext j k
    by_cases hjk : j = k
    · subst hjk; simp [mul_inv_cancel₀ (effGramDiag_pos hcov hw I j).ne']
    · simp [hjk], Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- Coordinatewise action of $\widehat{L}_I^\top \widehat{L}_I$ on `x : EuclideanSpace ℝ ι`. -/
theorem effLiftOp_adjoint_effLiftOp_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ((effLiftOp G w I).adjoint (effLiftOp G w I x)) i = effGramDiag G w I i * x i := by
  rw [effLiftOp_adjoint_apply, effGramDiag_def]; split_ifs with hi <;>
    rw [Finset.sum_filter, Finset.sum_mul] <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
  · by_cases hG : i ∈ G t <;> simp [hG, hi, effLiftOp_apply, sq, mul_assoc]
  · by_cases hG : i ∈ G t <;> by_cases htI : t ∈ I <;>
      simp [hG, htI, hi, effLiftOp_apply, sq, mul_assoc]

/-- Full column rank of $\widehat{L}_I$ when `G` covers `ι` and all weights are nonzero. -/
theorem effLiftOp_injective {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t : γ, w t ≠ 0) (I : Finset γ) :
    Function.Injective (effLiftOp G w I) := by
  rw [injective_iff_map_eq_zero]; intro x hx; ext i
  have hadj : ((effLiftOp G w I).adjoint (effLiftOp G w I x)) i = 0 := by simp [hx]
  rw [effLiftOp_adjoint_effLiftOp_apply] at hadj
  exact (mul_eq_zero.mp hadj).resolve_left (effGramDiag_pos hcov hw I i).ne'

/-- Matrix identity $L^\top \widehat{L}_I = \widehat{L}_I^\top \widehat{L}_I$. -/
theorem liftMatrix_transpose_mul_effLiftMatrix (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (liftMatrix G w)ᵀ * effLiftMatrix G w I = (effLiftMatrix G w I)ᵀ * effLiftMatrix G w I := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, liftMatrix_apply, effLiftMatrix_apply]; split_ifs <;> simp_all

/-- Operator identity $L^\top \widehat{L}_I = \widehat{L}_I^\top \widehat{L}_I$. -/
theorem liftOp_adjoint_comp_effLiftOp (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (liftOp G w).adjoint.comp (effLiftOp G w I) =
      (effLiftOp G w I).adjoint.comp (effLiftOp G w I) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, liftOp_adjoint_apply, effLiftOp_adjoint_apply,
    effLiftOp_apply, groupOf_mk, coordOf_mk]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t <;> [simp only [hi, ↓reduceDIte]; simp [hi]]; split_ifs <;> simp

/-- Vanishing of the adjoint leakage term
$(P_{\mathcal{T}_z} L P_{\mathcal{T}_x^\bot})^\top u = 0$
for $u \in \partial \norm{L x}_{1,2}$ with positive weights. -/
theorem effLift_leakage_adjoint_eq_zero (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 < w t)
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) (liftOp G w x)) :
    ((coordProj (extGroupSupp G (activeGroups G x))).comp
        ((liftOp G w).comp (coordProj (extCoordSupp G (activeGroups G x))ᶜ))).adjoint u = 0 := by
  conv_lhs => rw [← coordProj_extLifted_compl_comp_liftOp]
  simp only [ContinuousLinearMap.adjoint_comp, coordProj_adjoint, ContinuousLinearMap.comp_apply]
  rw [coordProj_extLifted_compl_coordProj_extGroup_of_mem_subdiff G hw hu, map_zero]

/-- Equivalence $L^\top u = \widehat{L}_x^\top u$ for every $u \in \partial \norm{L x}_{1,2}$
when all weights are positive. -/
theorem liftOp_adjoint_eq_effLiftOp_adjoint_of_mem_subdiff (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 < w t) {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) (liftOp G w x)) :
    (liftOp G w).adjoint u = (effLiftOp G w (activeGroups G x)).adjoint u := by
  rw [effLiftOp_def, map_sub, sub_apply, effLift_leakage_adjoint_eq_zero G hw hu, sub_zero]
end EffectiveLiftingProperties

section SubdifferentialAndOptimality
variable {ι γ κ : Type*}

/-- Properness of `overlappingGroupNorm G w` coerced to `EReal`. -/
theorem isProper_overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ ι ↦ (overlappingGroupNorm G w x : EReal)) :=
  TauCeti.isProper_coe (overlappingGroupNorm G w)

/-- Convexity of `overlappingGroupNorm G w` on `Set.univ` for nonnegative weights $w_t \ge 0$. -/
theorem convexOn_overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ ι)) (overlappingGroupNorm G w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [overlappingGroupNorm_def, groupSlice_add, groupSlice_smul, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h := (norm_add_le (a • groupSlice G x t) (b • groupSlice G y t)).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  linarith [mul_le_mul_of_nonneg_left h (hw t)]

/-- Convexity of the real epigraph of `overlappingGroupNorm G w` for nonnegative weights. -/
theorem convex_epigraph_overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (overlappingGroupNorm G w p.1 : EReal) ≤ p.2} :=
  convex_epigraph_of_convexOn (convexOn_overlappingGroupNorm G hw)

/-- Continuity of `overlappingGroupNorm G w` on `EuclideanSpace ℝ ι`. -/
@[continuity, fun_prop]
theorem continuous_overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    Continuous (overlappingGroupNorm G w : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (overlappingGroupNorm G w : EuclideanSpace ℝ ι → ℝ) =
      fun x ↦ ∑ t : γ, w t * ‖WithLp.toLp 2 (fun i : G t ↦ x i.1)‖ from
    funext fun x ↦ by simp [overlappingGroupNorm_def, groupSlice_def]]
  have hslice : ∀ t : γ, Continuous fun x : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 (fun i : G t ↦ x i.1) := fun t ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply i.1).comp (PiLp.continuous_ofLp 2 _))
  fun_prop

/-- Lower semicontinuity of `overlappingGroupNorm G w` coerced to `EReal`. -/
theorem lowerSemicontinuous_overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ ι ↦ (overlappingGroupNorm G w x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_overlappingGroupNorm G w)).lowerSemicontinuous

/-- Moreau–Rockafellar subdifferential chain rule
$\partial R(x) = L^\top \partial \norm{L x}_{1,2}$ for nonnegative weights $w_t \ge 0$. -/
theorem subdifferential_overlappingGroupNorm_eq [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t) (x : EuclideanSpace ℝ ι) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (overlappingGroupNorm G w z : EReal)) x =
      (liftOp G w).adjoint ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
          (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) := by
  have hqual : ∃ x₀ : EuclideanSpace ℝ ι, ((0 : ℝ) : EReal) ≠ ⊤ ∧
      (liftedGroupL12Norm G (liftOp G w x₀) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ z in 𝓝 (liftOp G w x₀), (liftedGroupL12Norm G z : EReal) ≤ M :=
    ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, 1,
      ((continuous_liftedGroupL12Norm G).continuousAt.eventually
        (isOpen_Iio.mem_nhds (by simp : liftedGroupL12Norm G (liftOp G w 0) < 1))).mono
          fun _ hz ↦ EReal.coe_le_coe_iff.mpr hz.le⟩
  have hc := TauCeti.subdifferential_innerₗ_add_comp_eq (liftOp G w)
    (convex_epigraph_of_convexOn (convexOn_const (0 : ℝ) convex_univ))
    (convex_epigraph_liftedGroupL12Norm G) (fun _ ↦ EReal.coe_ne_bot _)
    (fun _ ↦ EReal.coe_ne_bot _) hqual x
  simp_rw [← EReal.coe_add, zero_add, ← overlappingGroupNorm_eq_liftedGroupL12Norm G hw] at hc
  have hzero : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun _ ↦ ((0 : ℝ) : EReal)) x = {0} := by
    ext v; rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
    refine ⟨fun hv ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg v)),
      fun h ↦ h ▸ fun _ ↦ by simp⟩
    have h1 := hv (x + v)
    simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq,
      zero_add] at h1
    nlinarith [norm_nonneg v]
  rw [hzero, Set.singleton_add] at hc; simpa using hc

private lemma tendsto_slope_at_zero_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → ℝ} {g x : H}
    (hF : HasGradientAt F g x) (v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) := by
  have hg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp := (HasFDerivAt.comp_hasDerivAt 0 (by simpa using hF.hasFDerivAt)
    hg).tendsto_slope_zero_right
  simpa [smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hcomp

private lemma convexOn_secant_le {H : Type*} [AddCommGroup H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x z : H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t • (z - x)) - f x ≤ t * (f z - f x) := by
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, show (1 - t) • x + t • z = x + t • (z - x) by module] at h; linarith

/-- First-order Fermat optimality equivalence for the sum of a convex differentiable functional
and a convex regularizer on a real Hilbert space. -/
theorem isMinOn_add_iff_neg_gradient_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F R : H → ℝ} {g x : H}
    (hF_conv : ConvexOn ℝ Set.univ F) (hR_conv : ConvexOn ℝ Set.univ R)
    (hF_grad : HasGradientAt F g x) :
    IsMinOn (fun z ↦ F z + R z) Set.univ x ↔
      -g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (R z : EReal)) x := by
  rw [isMinOn_univ_iff, TauCeti.mem_subdifferential_coe_iff]; constructor
  · intro hmin z
    have hle : -(R z - R x) ≤ ⟪g, z - x⟫_ℝ :=
      ge_of_tendsto (tendsto_slope_at_zero_of_hasGradientAt hF_grad (z - x)) <| by
        filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        have hmin_t := hmin (x + t • (z - x))
        have hR_t := convexOn_secant_le hR_conv x z ht.1.le ht.2
        simpa [mul_assoc, inv_mul_cancel_left₀ ht.1.ne'] using mul_le_mul_of_nonneg_left
          (show -(t * (R z - R x)) ≤ F (x + t • (z - x)) - F x by linarith) (inv_nonneg.mpr ht.1.le)
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]; linarith
  · intro hsub z
    have hF_le : ⟪g, z - x⟫_ℝ ≤ F z - F x :=
      le_of_tendsto (tendsto_slope_at_zero_of_hasGradientAt hF_grad (z - x)) <| by
        filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        simpa [mul_assoc, inv_mul_cancel_left₀ ht.1.ne'] using mul_le_mul_of_nonneg_left
          (convexOn_secant_le hF_conv x z ht.1.le ht.2) (inv_nonneg.mpr ht.1.le)
    have hR_le := hsub z; rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hR_le
    linarith

/-- Convexity of the least-squares fidelity `dataFidelity A y` on `Set.univ`. -/
theorem convexOn_dataFidelity [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ ι)) (dataFidelity A y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dataFidelity_def, smul_eq_mul]
  have hlin : A (a • x₁ + b • x₂) - y = a • (A x₁ - y) + b • (A x₂ - y) := by
    rw [map_add, map_smul, map_smul]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (a * (A x₁) i + b * (A x₂) i) - y i
        = (a * (A x₁) i + b * (A x₂) i) - (a + b) * y i := by rw [hab, one_mul]
      _ = a * ((A x₁) i - y i) + b * ((A x₂) i - y i) := by ring
  have htri : ‖a • (A x₁ - y) + b • (A x₂ - y)‖ ≤ a * ‖A x₁ - y‖ + b * ‖A x₂ - y‖ :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hdiff : (a + b) * (a * ‖A x₁ - y‖ ^ 2 + b * ‖A x₂ - y‖ ^ 2) -
      (a * ‖A x₁ - y‖ + b * ‖A x₂ - y‖) ^ 2 = a * b * (‖A x₁ - y‖ - ‖A x₂ - y‖) ^ 2 := by ring
  rw [hab, one_mul] at hdiff
  rw [hlin]
  have hsq : ‖a • (A x₁ - y) + b • (A x₂ - y)‖ ^ 2 ≤ (a * ‖A x₁ - y‖ + b * ‖A x₂ - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hnn : 0 ≤ a * b * (‖A x₁ - y‖ - ‖A x₂ - y‖) ^ 2 := by positivity
  linarith

/-- Exact Fréchet gradient of `dataFidelity A y`: $\nabla F(x) = A^\top (A x - y)$. -/
theorem hasGradientAt_dataFidelity [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (dataFidelity A y) (A.adjoint (A x - y)) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
    (by positivity : 0 < 2 * c / (‖A‖ ^ 2 + 1))] with h hh
  have hdiff : dataFidelity A y (x + h) - dataFidelity A y x -
      ⟪A.adjoint (A x - y), h⟫_ℝ = (1 / 2 : ℝ) * ‖A h‖ ^ 2 := by
    simp only [dataFidelity_def, map_add, ContinuousLinearMap.adjoint_inner_left]
    rw [show A x + A h - y = (A x - y) + A h by abel, norm_add_sq_real]; ring
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hlt : ‖A‖ ^ 2 * ‖h‖ ≤ 2 * c :=
    (mul_le_mul (by linarith : ‖A‖ ^ 2 ≤ ‖A‖ ^ 2 + 1)
      (by simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le) (norm_nonneg h)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hAh : ‖A h‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm h) 2).trans_eq (mul_pow ‖A‖ ‖h‖ 2)
  nlinarith [norm_nonneg h]

/-- General differentiable-fidelity KKT optimality equivalence for
$\frac{1}{\lambda} F(x) + R(x)$. -/
theorem isMinOn_scaled_fidelity_add_overlappingGroupNorm_iff [Fintype ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t) {F : EuclideanSpace ℝ ι → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) {lam : ℝ} (hlam : 0 < lam) {g x : EuclideanSpace ℝ ι}
    (hF_grad : HasGradientAt F g x) :
    IsMinOn (fun z ↦ (1 / lam) * F z + overlappingGroupNorm G w z) Set.univ x ↔
      (-(1 / lam)) • g ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
          (fun z ↦ (overlappingGroupNorm G w z : EReal)) x := by
  have hgrad : HasGradientAt (fun z ↦ (1 / lam) * F z) ((1 / lam) • g) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hF_grad.hasFDerivAt.const_smul (1 / lam)
  rw [isMinOn_add_iff_neg_gradient_mem_subdifferential
      (by simpa only [smul_eq_mul] using hF_conv.smul (by positivity : 0 ≤ 1 / lam))
      (convexOn_overlappingGroupNorm G hw) hgrad, neg_smul]

/-- LASSO-certificate optimality equivalence for `groupLassoObj`. -/
theorem isMinOn_groupLassoObj_iff_lassoCert_mem_subdifferential [Fintype ι] [Fintype γ]
    [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ↔
      lassoCert A y lam x ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
          (fun z ↦ (overlappingGroupNorm G w z : EReal)) x := by
  rw [show groupLassoObj G w A y lam = fun z ↦ (1 / lam) * dataFidelity A y z +
      overlappingGroupNorm G w z from funext (groupLassoObj_def G w A y lam), lassoCert_def]
  exact isMinOn_scaled_fidelity_add_overlappingGroupNorm_iff G hw
    (convexOn_dataFidelity A y) hlam (hasGradientAt_dataFidelity A y x)

/-- Lifted subgradient optimality equivalence for `groupLassoObj`. -/
theorem isMinOn_groupLassoObj_iff_exists_lifted_subgrad [Fintype ι] [DecidableEq ι] [Fintype γ]
    [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ↔
      ∃ u : EuclideanSpace ℝ (LiftedIdx G),
        u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
          (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) ∧
        (liftOp G w).adjoint u = lassoCert A y lam x := by
  rw [isMinOn_groupLassoObj_iff_lassoCert_mem_subdifferential G hw A y hlam x,
    subdifferential_overlappingGroupNorm_eq G hw x, Set.mem_image]

/-- Proximal fixed-point characterization of optimality:
$x = \mathrm{prox}_R\big(x - \frac{1}{\lambda} A^\top (A x - y)\big)$. -/
theorem isMinOn_groupLassoObj_iff_proximalMap_eq_self [Fintype ι] [Fintype γ] [Fintype κ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ↔
      TauCeti.proximalMap (fun z ↦ (overlappingGroupNorm G w z : EReal)) 1
        (x - (1 / lam) • A.adjoint (A x - y)) = x := by
  rw [isMinOn_groupLassoObj_iff_lassoCert_mem_subdifferential G hw A y hlam x, eq_comm,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_overlappingGroupNorm G w) (convex_epigraph_overlappingGroupNorm G hw)
      (lowerSemicontinuous_overlappingGroupNorm G w) zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_overlappingGroupNorm G w) (convex_epigraph_overlappingGroupNorm G hw) zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul, sub_sub_cancel_left, ← neg_smul, lassoCert_def]

/-- KKT residual mapping $\mathcal{R}(x) = x - \mathrm{prox}_R\big(x - \frac{1}{\lambda}
A^\top (A x - y)\big)$. -/
def kktResidual [Fintype ι] [Fintype γ] [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - TauCeti.proximalMap (fun z ↦ (overlappingGroupNorm G w z : EReal)) 1
    (x - (1 / lam) • A.adjoint (A x - y))

/-- Definitional formula for `kktResidual`. -/
theorem kktResidual_def [Fintype ι] [Fintype γ] [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    kktResidual G w A y lam x =
      x - TauCeti.proximalMap (fun z ↦ (overlappingGroupNorm G w z : EReal)) 1
        (x - (1 / lam) • A.adjoint (A x - y)) := by rfl

/-- KKT residual characterization of optimality: $\mathcal{R}(x) = 0$. -/
theorem isMinOn_groupLassoObj_iff_kktResidual_eq_zero [Fintype ι] [Fintype γ] [Fintype κ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ↔ kktResidual G w A y lam x = 0 := by
  rw [kktResidual_def, sub_eq_zero, eq_comm,
    isMinOn_groupLassoObj_iff_proximalMap_eq_self G hw A y hlam x]
end SubdifferentialAndOptimality
end
end
end Papers.arxiv_2601_20697
