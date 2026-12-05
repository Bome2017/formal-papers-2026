module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2609_38749.TensorFourierAnova

import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# ANOVA Dimension Bounds and Tensor Sampling Well-Posedness

This module formalizes Lemma 1 (`\label{LemEstimK}`) and Proposition 2 (`\label{PropNecCond}` and
the inductive DFT uniqueness argument `\label{IndHyp}`) of Simon Foucart and Jingchun Shao,
*Worst-Case Completion of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`),
entirely under standard Lean axioms, together with the explicit inverse-DFT orthonormal basis of
$V_s$ from Section 3.2.

## Main declarations

- `Papers.«arxiv-2609.38749».trace_tensorAnovaSetProj`,
  `Papers.«arxiv-2609.38749».finrank_tensorAnovaTermProj_range`,
  `Papers.«arxiv-2609.38749».finrank_tensorAnovaSpace`,
  `Papers.«arxiv-2609.38749».finrank_tensorAnovaSpace_const`,
  `Papers.«arxiv-2609.38749».le_finrank_tensorAnovaSpace_const`,
  `Papers.«arxiv-2609.38749».finrank_tensorAnovaSpace_const_le`:
  Lemma 1 (`\label{LemEstimK}`) computing exact ranks, $\dim(V_s)$, and equal-mode bounds.
- `Papers.«arxiv-2609.38749».anovaObsIdx`,
  `Papers.«arxiv-2609.38749».card_anovaObsIdx_eq_finrank_tensorAnovaSpace`,
  `Papers.«arxiv-2609.38749».tensorObsMap`, `Papers.«arxiv-2609.38749».tensorObsMap_comp_adjoint`,
  `Papers.«arxiv-2609.38749».tensorAnovaSpace_not_isOrtho_ker_tensorObsMap`,
  `Papers.«arxiv-2609.38749».dft_eq_zero_of_support_anovaObsIdx`,
  `Papers.«arxiv-2609.38749».tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot`:
  minimal observation set $\mathcal{I}_{d,s}$, sampling map $\Lambda$ with
  $\Lambda\Lambda^* = \mathrm{Id}$, non-orthogonality, `\label{IndHyp}`, and `\label{PropNecCond}`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`):
- Section 2.2, Lemma 1 (`\label{LemEstimK}`, L670-709, with $n \ge 2$, $1 \le s \le d$ for the
  upper bound since at $n = 1$ we have $\dim(V_s) = 1$).
- Section 2.2-2.3, Proposition (`\label{PropNecCond}`, L716-728, L876-1014) and `\label{IndHyp}`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_38749

/-! ### 1. Trace Identities, Exact Dimension, and Bounds for $V_s$ (Section 2.2, Lemma 1) -/

section DimensionAndBounds

variable {d : ℕ}

private theorem commOpProd_tensorCoordAvg_single (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (T : Finset (Fin d)) (i₀ i : TensorIdx n) :
    commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T
        (EuclideanSpace.single i₀ (1 : 𝕜)) i =
      if ∀ j ∉ T, i j = i₀ j then ∏ l ∈ T, (n l : 𝕜)⁻¹ else 0 := by
  induction T using Finset.induction generalizing i with
  | empty =>
    rw [commOpProd_empty, one_apply_eq_self, PiLp.single_apply]
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.prod_empty]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, funext_iff.not.mp h]
  | @insert a T ha ih =>
    rw [commOpProd_insert _ _ ha, mul_apply_eq_comp, tensorCoordAvg_apply]
    have hsplit (k : ZMod (n a)) :
        (∀ j ∉ T, Function.update i a k j = i₀ j) ↔
          (∀ j ∉ insert a T, i j = i₀ j) ∧ k = i₀ a := by
      refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, by simpa using h a ha⟩, fun ⟨hrest, hk⟩ j hj ↦ ?_⟩
      · have hja : j ≠ a := fun hja ↦ hj (hja ▸ Finset.mem_insert_self a T)
        simpa [Function.update_of_ne hja] using h j fun hjT ↦ hj (Finset.mem_insert_of_mem hjT)
      · by_cases hja : j = a
        · subst hja; simp [hk]
        · rw [Function.update_of_ne hja]
          exact hrest j fun hmem ↦ (Finset.mem_insert.mp hmem).elim (fun h ↦ hja h) hj
    simp_rw [ih, hsplit]
    by_cases hrest : ∀ j ∉ insert a T, i j = i₀ j
    · have heq :
          ∑ k : ZMod (n a),
              (if (∀ j ∉ insert a T, i j = i₀ j) ∧ k = i₀ a then ∏ l ∈ T, (n l : 𝕜)⁻¹ else 0) =
            ∑ k : ZMod (n a), if k = i₀ a then ∏ l ∈ T, (n l : 𝕜)⁻¹ else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ if_congr (and_iff_right hrest) rfl rfl
      rw [heq, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.prod_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd hrest h)]
    · have h0 :
          ∑ k : ZMod (n a),
              (if (∀ j ∉ insert a T, i j = i₀ j) ∧ k = i₀ a then ∏ l ∈ T, (n l : 𝕜)⁻¹ else 0) =
            0 := Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hrest
      rw [h0, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hrest)]

private theorem commOpProd_tensorCoordAvg_idem (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (T : Finset (Fin d)) :
    commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T *
        commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T =
      commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [commOpProd_insert _ _ ha]
    have hcomm :
        commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T * tensorCoordAvg 𝕜 n a =
          tensorCoordAvg 𝕜 n a * commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T := by
      clear ih ha
      induction T using Finset.induction with
      | empty => simp
      | @insert b T' hb ih' =>
        rw [commOpProd_insert _ _ hb, mul_assoc, ih', ← mul_assoc, tensorCoordAvg_comm 𝕜 n b a,
          mul_assoc]
    rw [mul_assoc, ← mul_assoc _ (tensorCoordAvg 𝕜 n a) _, hcomm, ← mul_assoc,
      ← mul_assoc (tensorCoordAvg 𝕜 n a) (tensorCoordAvg 𝕜 n a), tensorCoordAvg_idem, mul_assoc,
      ih]

/-- **Trace identity for subset averaging projectors** (Section 2.2, Lemma 1):
$\mathrm{tr}(P_R) = \prod_{j \in R} n_j$. -/
theorem trace_tensorAnovaSetProj (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (R : Finset (Fin d)) :
    LinearMap.trace 𝕜 (TensorSpace 𝕜 n) (tensorAnovaSetProj 𝕜 n R).toLinearMap =
      ∏ j ∈ R, (n j : 𝕜) := by
  let b : Module.Basis (TensorIdx n) 𝕜 (TensorSpace 𝕜 n) :=
    (EuclideanSpace.basisFun (TensorIdx n) 𝕜).toBasis
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  have hdiag (i₀ : TensorIdx n) :
      b.repr (tensorAnovaSetProj 𝕜 n R (b i₀)) i₀ = ∏ l ∈ Rᶜ, (n l : 𝕜)⁻¹ := by
    have hb1 : b i₀ = EuclideanSpace.single i₀ (1 : 𝕜) :=
      EuclideanSpace.basisFun_apply (TensorIdx n) 𝕜 i₀
    have hb2 (x : TensorSpace 𝕜 n) : b.repr x i₀ = x i₀ := rfl
    rw [hb2, hb1, tensorAnovaSetProj_def, anovaSetProj_def, commOpProd_tensorCoordAvg_single]
    simp
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_tensorIdx, Nat.cast_prod]
  rw [← Finset.prod_mul_prod_compl R (fun j : Fin d ↦ (n j : 𝕜)), mul_assoc,
    ← Finset.prod_mul_distrib]
  have hinv : ∏ l ∈ Rᶜ, (n l : 𝕜) * (n l : 𝕜)⁻¹ = 1 :=
    Finset.prod_eq_one fun l _ ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (n l)))
  rw [hinv, mul_one]

/-- Rank of a subset averaging projector: $\mathrm{rank}(P_R) = \prod_{j \in R} n_j$. -/
theorem finrank_tensorAnovaSetProj_range (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (R : Finset (Fin d)) :
    Module.finrank 𝕜 (LinearMap.range (tensorAnovaSetProj 𝕜 n R).toLinearMap) =
      ∏ j ∈ R, n j := by
  have hidem : IsIdempotentElem (tensorAnovaSetProj 𝕜 n R).toLinearMap := by
    rw [IsIdempotentElem, ← ContinuousLinearMap.toLinearMap_mul, tensorAnovaSetProj_def,
      anovaSetProj_def, commOpProd_tensorCoordAvg_idem]
  have htr := LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem
  rw [trace_tensorAnovaSetProj, ← Nat.cast_prod] at htr
  exact Nat.cast_injective htr.symm

/-- **Trace identity for ANOVA component projectors** (Section 2.2, Lemma 1):
$\mathrm{tr}(\Pi_S) = \prod_{j \in S} (n_j - 1)$. -/
theorem trace_tensorAnovaTermProj (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) :
    LinearMap.trace 𝕜 (TensorSpace 𝕜 n) (tensorAnovaTermProj 𝕜 n S).toLinearMap =
      ∏ j ∈ S, ((n j : 𝕜) - 1) := by
  rw [tensorAnovaTermProj_def,
    anovaTermProj_eq_alt_sum (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
      (tensorCoordAvg_idem 𝕜 n) S,
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  have htr :
      ∑ R ∈ S.powerset,
          LinearMap.trace 𝕜 (TensorSpace 𝕜 n)
            (((-1 : 𝕜) ^ (S.card - R.card) •
              anovaSetProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) R) :
              TensorSpace 𝕜 n →L[𝕜] TensorSpace 𝕜 n).toLinearMap =
        ∑ R ∈ S.powerset, (∏ j ∈ R, (n j : 𝕜)) * (∏ j ∈ S \ R, (-1 : 𝕜)) := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, ← tensorAnovaSetProj_def,
      trace_tensorAnovaSetProj, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR), mul_comm]
  rw [htr, ← Finset.prod_add]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- **Rank of an ANOVA component projector** (Section 2.2, Lemma 1):
$\mathrm{rank}(\Pi_S) = \prod_{j \in S} (n_j - 1)$. -/
theorem finrank_tensorAnovaTermProj_range (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (S : Finset (Fin d)) :
    Module.finrank 𝕜 (LinearMap.range (tensorAnovaTermProj 𝕜 n S).toLinearMap) =
      ∏ j ∈ S, (n j - 1) := by
  have hidem : IsIdempotentElem (tensorAnovaTermProj 𝕜 n S).toLinearMap := by
    rw [IsIdempotentElem, ← ContinuousLinearMap.toLinearMap_mul, tensorAnovaTermProj_def,
      anovaTermProj_idem (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
        (tensorCoordAvg_idem 𝕜 n) S]
  have htr := LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem
  rw [trace_tensorAnovaTermProj] at htr
  have hcast : (∏ j ∈ S, ((n j : 𝕜) - 1)) = ((∏ j ∈ S, (n j - 1) : ℕ) : 𝕜) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos (n j))), Nat.cast_one]
  rw [hcast] at htr
  exact Nat.cast_injective htr.symm

/-- Pairwise orthogonality of distinct ANOVA component subspaces. -/
theorem isOrtho_tensorAnovaTermProj_range_of_ne (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] {S S' : Finset (Fin d)} (hne : S ≠ S') :
    LinearMap.range (tensorAnovaTermProj 𝕜 n S).toLinearMap ⟂
      LinearMap.range (tensorAnovaTermProj 𝕜 n S').toLinearMap := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, tensorAnovaTermProj_def]
  exact inner_anovaTermProj_eq_zero_of_ne (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
    (isSelfAdjoint_tensorCoordAvg 𝕜 n) (tensorCoordAvg_idem 𝕜 n) hne x y

/-- **Orthogonal-sum characterization (`\label{DefSpaceVs}`, L628–630)**:
$V_s = \bigoplus_{|S| \le s}^\perp \mathrm{range}(\Pi_S) = \mathrm{range}(\Pi_{\le s})$. -/
theorem tensorAnovaSpace_eq_iSup (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) :
    tensorAnovaSpace 𝕜 n s =
      ⨆ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
        LinearMap.range (tensorAnovaTermProj 𝕜 n S).toLinearMap := by
  apply le_antisymm
  · intro y hy
    rw [tensorAnovaSpace_def, anovaSpace_def, LinearMap.mem_range] at hy
    obtain ⟨X, rfl⟩ := hy
    change anovaTruncProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s X ∈ _
    rw [anovaTruncProj_def, sum_apply]
    refine Submodule.sum_mem _ fun S hS ↦
      Submodule.mem_iSup_of_mem S
        (Submodule.mem_iSup_of_mem hS ⟨X, by simp [tensorAnovaTermProj_def]⟩)
  · refine iSup₂_le fun S hS y hy ↦ ?_
    obtain ⟨X, rfl⟩ := hy
    change tensorAnovaTermProj 𝕜 n S X ∈ tensorAnovaSpace 𝕜 n s
    rw [tensorAnovaSpace_def, anovaSpace_def, LinearMap.mem_range]
    refine ⟨tensorAnovaTermProj 𝕜 n S X, ?_⟩
    change anovaTruncProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s
        (tensorAnovaTermProj 𝕜 n S X) = tensorAnovaTermProj 𝕜 n S X
    rw [anovaTruncProj_def, sum_apply, Finset.sum_eq_single S]
    · have h := DFunLike.congr_fun
        (anovaTermProj_idem (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
          (tensorCoordAvg_idem 𝕜 n) S) X
      simpa [tensorAnovaTermProj_def] using h
    · intro S' _ hne
      have h := DFunLike.congr_fun
        (anovaTermProj_comp_of_ne (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
          (tensorCoordAvg_idem 𝕜 n) hne) X
      simpa [tensorAnovaTermProj_def] using h
    · intro hnot; exact absurd hS hnot

/-- **Lemma 1 (`\label{LemEstimK}`, `\label{dimVs_exact}`, L670–701)**:
$k_s = \dim(V_s) = \sum_{|S| \le s} \prod_{j \in S} (n_j - 1)$. -/
theorem finrank_tensorAnovaSpace (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) :
    Module.finrank 𝕜 (tensorAnovaSpace 𝕜 n s) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s), ∏ j ∈ S, (n j - 1) := by
  have hidem : IsIdempotentElem (tensorAnovaTruncProj 𝕜 n s).toLinearMap := by
    rw [IsIdempotentElem, ← ContinuousLinearMap.toLinearMap_mul, tensorAnovaTruncProj_def,
      anovaTruncProj_idem (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
        (tensorCoordAvg_idem 𝕜 n) s]
  have htr := LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem
  have hrange : LinearMap.range (tensorAnovaTruncProj 𝕜 n s).toLinearMap =
      tensorAnovaSpace 𝕜 n s := by
    rw [tensorAnovaSpace_def, anovaSpace_def, tensorAnovaTruncProj_def]
  rw [hrange] at htr
  rw [tensorAnovaTruncProj_def, anovaTruncProj_def, ContinuousLinearMap.toLinearMap_sum,
    map_sum] at htr
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
          LinearMap.trace 𝕜 (TensorSpace 𝕜 n)
            (anovaTermProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) S).toLinearMap =
        ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
            ∏ j ∈ S, (n j - 1) : ℕ) : 𝕜) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← tensorAnovaTermProj_def, trace_tensorAnovaTermProj, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos (n j))), Nat.cast_one]
  rw [hsum] at htr
  exact Nat.cast_injective htr.symm

/-- **Lemma 1 (equal-mode exact formula, L705)**: for $n_1 = \cdots = n_d = n$,
$\dim(V_s) = \sum_{r=0}^s \binom{d}{r} (n - 1)^r$. -/
theorem finrank_tensorAnovaSpace_const (𝕜 : Type*) [RCLike 𝕜] (d n s : ℕ) [NeZero n] :
    Module.finrank 𝕜 (tensorAnovaSpace 𝕜 (fun _ : Fin d ↦ n) s) =
      ∑ r ∈ Finset.range (s + 1), d.choose r * (n - 1) ^ r := by
  rw [finrank_tensorAnovaSpace]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s))
    (t := Finset.range (s + 1)) (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))
    (fun S ↦ (n - 1) ^ S.card)
  rw [Finset.sum_congr rfl (fun S _ ↦ by simp : ∀ S ∈ _, ∏ _j ∈ S, (n - 1) = (n - 1) ^ S.card),
    ← hfib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s)).filter
      (fun S : Finset (Fin d) ↦ S.card = r) = Finset.powersetCard r Finset.univ := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr_le, h⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- When $n = 1$, every tensor is constant, so $\dim(V_s) = 1$ for every $s \in \mathbb{N}$
(showing why $n \ge 2$ is required in the equal-mode upper bound of Lemma 1 for $s \ge 1$). -/
theorem finrank_tensorAnovaSpace_const_one (𝕜 : Type*) [RCLike 𝕜] (d s : ℕ) :
    Module.finrank 𝕜 (tensorAnovaSpace 𝕜 (fun _ : Fin d ↦ 1) s) = 1 := by
  rw [finrank_tensorAnovaSpace_const, Finset.sum_eq_single 0] <;> simp +contextual

private theorem div_pow_le_choose_real {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    ((d : ℝ) / s) ^ s ≤ (d.choose s : ℝ) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose d s
  rw [← Nat.descFactorial_self s, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range] at hdesc
  have hcast :
      (∏ k ∈ Finset.range s, ((s : ℝ) - k)) * (d.choose s : ℝ) =
        ∏ k ∈ Finset.range s, ((d : ℝ) - k) := by
    have hsub (m : ℕ) (hm : s ≤ m) :
        ∏ k ∈ Finset.range s, ((m : ℝ) - k) = ((∏ k ∈ Finset.range s, (m - k) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun k hk ↦
        (Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hm)).symm
    rw [hsub s le_rfl, hsub d hsd, ← Nat.cast_mul]; exact_mod_cast hdesc.symm
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hprod_s_pos : 0 < ∏ k ∈ Finset.range s, ((s : ℝ) - k) :=
    Finset.prod_pos fun k hk ↦ sub_pos.mpr (by exact_mod_cast Finset.mem_range.mp hk)
  have hdiv : (d.choose s : ℝ) =
      (∏ k ∈ Finset.range s, ((d : ℝ) - k)) / (∏ k ∈ Finset.range s, ((s : ℝ) - k)) :=
    (eq_div_iff hprod_s_pos.ne').mpr (by rw [mul_comm]; exact hcast)
  rw [hdiv, ← Finset.prod_div_distrib,
    show ((d : ℝ) / s) ^ s = ∏ _k ∈ Finset.range s, ((d : ℝ) / s) by
      rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
  have hsk_pos : (0 : ℝ) < (s : ℝ) - k := sub_pos.mpr (by exact_mod_cast Finset.mem_range.mp hk)
  rw [div_le_div_iff₀ hs_pos hsk_pos]
  have hsd_r : (s : ℝ) ≤ d := by exact_mod_cast hsd
  nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- **Lemma 1 (`\label{LemEstimK}`, lower bound, L679)**: for $n_1 = \cdots = n_d = n \ge 1$ and
$1 \le s \le d$, $\bigl(\frac{d(n-1)}{s}\bigr)^s \le \dim(V_s)$. -/
theorem le_finrank_tensorAnovaSpace_const (𝕜 : Type*) [RCLike 𝕜] {d n s : ℕ} [NeZero n]
    (hs : 1 ≤ s) (hsd : s ≤ d) :
    ((d * ((n : ℝ) - 1)) / s) ^ s ≤
      (Module.finrank 𝕜 (tensorAnovaSpace 𝕜 (fun _ : Fin d ↦ n) s) : ℝ) := by
  rw [finrank_tensorAnovaSpace_const, Nat.cast_sum]
  have hn1_le : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1_le, Nat.cast_one]
  have hterm : ((d * ((n : ℝ) - 1)) / s) ^ s ≤ ((d.choose s * (n - 1) ^ s : ℕ) : ℝ) := by
    rw [mul_div_right_comm, mul_pow, Nat.cast_mul, Nat.cast_pow, hn_cast]
    have hnonneg : 0 ≤ ((n : ℝ) - 1) ^ s := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_le
      exact pow_nonneg (by linarith) s
    exact mul_le_mul_of_nonneg_right (div_pow_le_choose_real hs hsd) hnonneg
  exact hterm.trans (Finset.single_le_sum (f := fun r ↦ ((d.choose r * (n - 1) ^ r : ℕ) : ℝ))
    (fun r _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self s)))

/-- **Lemma 1 (`\label{LemEstimK}`, upper bound, L682–683)**: for $n_1 = \cdots = n_d = n \ge 2$
and $1 \le s \le d$, $\dim(V_s) \le \bigl(\frac{e d (n-1)}{s}\bigr)^s$. -/
theorem finrank_tensorAnovaSpace_const_le (𝕜 : Type*) [RCLike 𝕜] {d n s : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsd : s ≤ d) :
    (Module.finrank 𝕜 (tensorAnovaSpace 𝕜 (fun _ : Fin d ↦ n) s) : ℝ) ≤
      (Real.exp 1 * d * ((n : ℝ) - 1) / s) ^ s := by
  rw [finrank_tensorAnovaSpace_const, Nat.cast_sum]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos n)), Nat.cast_one]
  have hsum1 :
      ∑ r ∈ Finset.range (s + 1), ((d.choose r * (n - 1) ^ r : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.range (s + 1), (d.choose r : ℝ) * ((n : ℝ) - 1) ^ s := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, hn_cast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (Nat.cast_nonneg _)
  have hsum2 :
      ∑ r ∈ Finset.range (s + 1), (d.choose r : ℝ) * ((n : ℝ) - 1) ^ s ≤
        (Real.exp 1 * d / s) ^ s * ((n : ℝ) - 1) ^ s := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hs hsd) (pow_nonneg (by linarith) s)
  refine hsum1.trans (hsum2.trans_eq ?_)
  rw [← mul_pow, div_mul_eq_mul_div]

end DimensionAndBounds

/-! ### 2. Minimal Observation Set, Sampling Operator, and Necessary Condition (Proposition 2) -/

section SamplingWellPosedness

variable {d : ℕ}

local instance instNeZeroCastSucc (n : Fin (d + 1) → ℕ) [∀ j, NeZero (n j)] (j : Fin d) :
    NeZero (n j.castSucc) :=
  inferInstanceAs (NeZero (n j.castSucc))

/-- Canonical minimal observation multi-index set
$\mathcal{I}_{d,s} = \{ \mathbf{i} \in \prod_{j=1}^d \mathbb{Z}/n_j\mathbb{Z} :
|\{ j : i_j \neq 0 \}| \le s \}$ (corresponding to $i_j \neq 1$ in $1$-based indexing). -/
def anovaObsIdx (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) : Finset (TensorIdx n) :=
  Finset.univ.filter fun i : TensorIdx n ↦ (Finset.univ.filter fun j : Fin d ↦ i j ≠ 0).card ≤ s

/-- Defining equation for `anovaObsIdx`. -/
theorem anovaObsIdx_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    anovaObsIdx n s = Finset.univ.filter fun i : TensorIdx n ↦
      (Finset.univ.filter fun j : Fin d ↦ i j ≠ 0).card ≤ s := by
  unfold anovaObsIdx; rfl

/-- Membership characterization for `anovaObsIdx`. -/
@[simp, grind =]
theorem mem_anovaObsIdx_iff (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) (i : TensorIdx n) :
    i ∈ anovaObsIdx n s ↔ (Finset.univ.filter fun j : Fin d ↦ i j ≠ 0).card ≤ s := by
  simp [anovaObsIdx_def]

/-- Cardinality of $\mathcal{I}_{d,s}$:
$|\mathcal{I}_{d,s}| = \sum_{|S| \le s} \prod_{j \in S} (n_j - 1)$. -/
theorem card_anovaObsIdx (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    (anovaObsIdx n s).card =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s), ∏ j ∈ S, (n j - 1) := by
  let supp : TensorIdx n → Finset (Fin d) := fun i ↦ Finset.univ.filter fun j : Fin d ↦ i j ≠ 0
  let T : Finset (Finset (Fin d)) := Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ s
  rw [anovaObsIdx_def]
  have hmaps : ((Finset.univ.filter (fun i : TensorIdx n ↦ (supp i).card ≤ s) :
      Finset (TensorIdx n)) : Set (TensorIdx n)).MapsTo supp T := fun i hi ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T] at hi ⊢; exact hi
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_le : S.card ≤ s := (Finset.mem_filter.mp hS).2
  let fiberPi : Finset (TensorIdx n) :=
    Fintype.piFinset fun j : Fin d ↦ if j ∈ S then Finset.univ.erase (0 : ZMod (n j)) else {0}
  have hfiber :
      (Finset.univ.filter fun i : TensorIdx n ↦ (supp i).card ≤ s).filter
          (fun a ↦ supp a = S) = fiberPi := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiberPi]
    constructor
    · rintro ⟨_, rfl⟩ j
      by_cases hj : j ∈ supp i
      · simp [hj, (Finset.mem_filter.mp hj).2]
      · have hij : i j = 0 := by_contra fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [hj, hij]
    · intro hi
      have hsupp : supp i = S := by
        ext j; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        have hij := hi j
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hij
          exact ⟨fun _ ↦ hj, fun _ ↦ hij⟩
        · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hij
          exact ⟨fun hne ↦ absurd hij hne, fun hmem ↦ absurd hmem hj⟩
      exact ⟨hsupp ▸ hS_le, hsupp⟩
  rw [hfiber, Fintype.card_piFinset]
  have hprod :
      ∏ j : Fin d, (if j ∈ S then Finset.univ.erase (0 : ZMod (n j)) else {0}).card =
        ∏ j : Fin d, if j ∈ S then (n j - 1) else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [hj, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod (n j))), ZMod.card]
    · simp [hj]
  rw [hprod, Finset.prod_ite_mem, Finset.univ_inter]

/-- Minimal observation cardinality equals $\dim(V_s)$:
$|\mathcal{I}_{d,s}| = \dim(V_s)$ (L665, L878). -/
theorem card_anovaObsIdx_eq_finrank_tensorAnovaSpace (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (s : ℕ) :
    (anovaObsIdx n s).card = Module.finrank 𝕜 (tensorAnovaSpace 𝕜 n s) := by
  rw [card_anovaObsIdx, finrank_tensorAnovaSpace]

/-- Tensor coordinate sampling operator $\Lambda : X \mapsto (X[\mathbf{i}])_{\mathbf{i} \in
\mathcal{O}}$ from `TensorSpace 𝕜 n` to `EuclideanSpace 𝕜 O`. -/
noncomputable def tensorObsMap (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) : TensorSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 O :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun i : O ↦ X i.1
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- Defining equation for `tensorObsMap`. -/
theorem tensorObsMap_def (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) (X : TensorSpace 𝕜 n) :
    tensorObsMap 𝕜 n O X = WithLp.toLp 2 fun i : O ↦ X i.1 := by
  unfold tensorObsMap; rfl

/-- Pointwise evaluation formula for `tensorObsMap`. -/
@[simp, grind =]
theorem tensorObsMap_apply (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) (X : TensorSpace 𝕜 n) (i : O) :
    tensorObsMap 𝕜 n O X i = X i.1 := by
  unfold tensorObsMap; rfl

/-- Explicit entrywise formula for the adjoint $\Lambda^*$ of the observation map (Section 4.2,
L1578–1580): $\Lambda^*(y) = \sum_{\mathbf{i} \in \mathcal{O}} y_{\mathbf{i}} E_{\mathbf{i}}$. -/
theorem tensorObsMap_adjoint_apply (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) (y : EuclideanSpace 𝕜 O) (i : TensorIdx n) :
    (ContinuousLinearMap.adjoint (tensorObsMap 𝕜 n O) y) i =
      if h : i ∈ O then y ⟨i, h⟩ else 0 := by
  let ei : TensorSpace 𝕜 n := EuclideanSpace.single i (1 : 𝕜)
  have hlhs :
      (ContinuousLinearMap.adjoint (tensorObsMap 𝕜 n O) y) i =
        ⟪ei, ContinuousLinearMap.adjoint (tensorObsMap 𝕜 n O) y⟫_𝕜 := by
    have h1 := EuclideanSpace.inner_single_left i (1 : 𝕜)
      (ContinuousLinearMap.adjoint (tensorObsMap 𝕜 n O) y)
    simpa [ei] using h1.symm
  rw [hlhs, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  split_ifs with hiO
  · rw [Finset.sum_eq_single (⟨i, hiO⟩ : O)]
    · simp [ei]
    · intro j _ hj
      have hne : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
      simp [ei, hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hiO⟩ : O)) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 ≠ i := fun h ↦ hiO (h ▸ j.2)
    simp [ei, hne]

/-- **Right-invertibility of sampling**: $\Lambda \circ \Lambda^* = \mathrm{Id}$ on
`EuclideanSpace 𝕜 O` (Section 3.1 L1189, Section 4.2 L1575). -/
theorem tensorObsMap_comp_adjoint (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) :
    (tensorObsMap 𝕜 n O).comp (ContinuousLinearMap.adjoint (tensorObsMap 𝕜 n O)) =
      ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 O) := by
  ext y i; simp [ContinuousLinearMap.comp_apply, tensorObsMap_adjoint_apply, i.2]

/-- Whenever $\mathcal{O} \subsetneq \prod_j \mathbb{Z}/n_j\mathbb{Z}$, the ANOVA subspace $V_s$
and $\ker(\Lambda)$ are never orthogonal. -/
theorem tensorAnovaSpace_not_isOrtho_ker_tensorObsMap (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (s : ℕ) {O : Finset (TensorIdx n)} (hO : O ≠ Finset.univ) :
    ¬ (tensorAnovaSpace 𝕜 n s ⟂ LinearMap.ker (tensorObsMap 𝕜 n O).toLinearMap) := by
  have hex : ∃ i₀ : TensorIdx n, i₀ ∉ O := by
    by_contra h; push Not at h; exact hO (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i₀, hi₀⟩ := hex
  let oneTensor : TensorSpace 𝕜 n := WithLp.toLp 2 fun _ ↦ (1 : 𝕜)
  have havg (l : Fin d) : tensorCoordAvg 𝕜 n l oneTensor = oneTensor := by
    have hnl : (n l : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n l))
    ext i; simp [oneTensor, tensorCoordAvg_apply, inv_mul_cancel₀ hnl]
  have hterm0 : anovaTermProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) ∅ oneTensor =
      oneTensor := by
    rw [anovaTermProj_def, anovaSetProj_def, commOpProd_empty, one_mul, Finset.compl_empty]
    have hcomm : ∀ T : Finset (Fin d),
        commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T oneTensor = oneTensor := by
      intro T; induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih => rw [commOpProd_insert _ _ ha, mul_apply_eq_comp, ih, havg a]
    exact hcomm Finset.univ
  have hone_mem : oneTensor ∈ tensorAnovaSpace 𝕜 n s := by
    rw [tensorAnovaSpace_def, anovaSpace_def, LinearMap.mem_range]
    refine ⟨oneTensor, ?_⟩
    change anovaTruncProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s oneTensor = oneTensor
    rw [anovaTruncProj_def, sum_apply, Finset.sum_eq_single (∅ : Finset (Fin d))]
    · exact hterm0
    · intro S _ hSne
      have hcomp := DFunLike.congr_fun
        (anovaTermProj_comp_of_ne (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
          (tensorCoordAvg_idem 𝕜 n) hSne) oneTensor
      simpa [hterm0] using hcomp
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (∅ : Finset (Fin d)), by simp⟩) hmem
  let e : TensorSpace 𝕜 n := EuclideanSpace.single i₀ (1 : 𝕜)
  have he_ker : e ∈ LinearMap.ker (tensorObsMap 𝕜 n O).toLinearMap := by
    rw [LinearMap.mem_ker]; ext j
    change tensorObsMap 𝕜 n O e j = 0
    have hne : j.1 ≠ i₀ := fun h ↦ hi₀ (h ▸ j.2)
    simp [e, hne]
  intro horth
  rw [Submodule.isOrtho_iff_inner_eq] at horth
  have h0 := horth oneTensor hone_mem e he_ker
  have h1 : ⟪oneTensor, e⟫_𝕜 = 1 := by
    simpa [oneTensor, e] using EuclideanSpace.inner_single_right i₀ (1 : 𝕜) oneTensor
  rw [h1] at h0; exact one_ne_zero h0

private theorem neg_mem_anovaObsIdx_iff (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    (i : TensorIdx n) :
    -i ∈ anovaObsIdx n s ↔ i ∈ anovaObsIdx n s := by
  simp [mem_anovaObsIdx_iff]

private theorem mem_anovaObsIdx_snoc_zero_iff (n : Fin (d + 1) → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) (k' : ∀ j : Fin d, ZMod (n j.castSucc)) :
    Fin.snoc k' (0 : ZMod (n (Fin.last d))) ∈ anovaObsIdx n s ↔
      k' ∈ anovaObsIdx (fun j : Fin d ↦ n j.castSucc) s := by
  simp only [mem_anovaObsIdx_iff, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem mem_anovaObsIdx_snoc_succ_of_ne (n : Fin (d + 1) → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) (k' : ∀ j : Fin d, ZMod (n j.castSucc)) {k_last : ZMod (n (Fin.last d))}
    (hk : k_last ≠ 0) :
    Fin.snoc k' k_last ∈ anovaObsIdx n (s + 1) ↔
      k' ∈ anovaObsIdx (fun j : Fin d ↦ n j.castSucc) s := by
  simp only [mem_anovaObsIdx_iff, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq, hk, not_false_eq_true, ↓reduceIte]
  exact Nat.add_le_add_iff_right

private theorem tensorAddChar_snoc_neg (n : Fin (d + 1) → ℕ) [∀ j, NeZero (n j)]
    (i' k' : ∀ j : Fin d, ZMod (n j.castSucc)) (i_last k_last : ZMod (n (Fin.last d))) :
    tensorAddChar n (Fin.snoc i' i_last) (-(Fin.snoc k' k_last)) =
      tensorAddChar (fun j : Fin d ↦ n j.castSucc) i' (-k') *
        ZMod.stdAddCharHom i_last (-k_last) := by
  rw [tensorAddChar_apply, Fin.prod_univ_castSucc, tensorAddChar_apply]; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [Pi.neg_apply, Fin.snoc_castSucc]
  · simp [Pi.neg_apply, Fin.snoc_last]

/-- **Inductive DFT uniqueness (`\label{IndHyp}`, L904–1013)**: if $Z \in \mathbb{C}^{n_1 \times
\cdots \times n_d}$ is supported on $\mathcal{I}_{d,s}$ and $\mathcal{F}(Z)$ vanishes on
$\mathcal{I}_{d,s}$, then $Z = 0$. -/
theorem dft_eq_zero_of_support_anovaObsIdx :
    ∀ (d : ℕ) (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) (Z : TensorSpace ℂ n),
      (∀ k, k ∉ anovaObsIdx n s → Z k = 0) →
      (∀ i ∈ anovaObsIdx n s, tensorDFT n Z i = 0) →
      Z = 0 := by
  intro d; induction d with
  | zero =>
    intro n _ s Z _ hvan
    have hdft : tensorDFT n Z = 0 := by
      ext i; exact hvan i (by rw [mem_anovaObsIdx_iff]; simp)
    exact (tensorDFT n).injective (hdft.trans (map_zero (tensorDFT n)).symm)
  | succ d ih =>
    intro n _ s Z hsupp hvan
    rcases s with _ | s
    · have hdft0 := hvan 0 (by rw [mem_anovaObsIdx_iff]; simp)
      rw [tensorDFT_apply] at hdft0
      have hsum0 : ∑ k : TensorIdx n, tensorAddChar n 0 (-k) * Z k = 0 :=
        (mul_eq_zero.mp hdft0).resolve_left (inv_ne_zero (sqrt_prod_ne_zero_complex n))
      have hnot0 : ∀ k : TensorIdx n, k ≠ 0 → k ∉ anovaObsIdx n 0 := fun k hk hmem ↦ by
        rw [mem_anovaObsIdx_iff, Nat.le_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hmem
        exact hk (funext fun j ↦ by_contra fun hj ↦ hmem (Finset.mem_univ j) hj)
      have hZ0 : Z 0 = 0 := by
        rw [Finset.sum_eq_single 0] at hsum0
        · simpa using hsum0
        · intro k _ hk; rw [hsupp k (hnot0 k hk), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ (0 : TensorIdx n)) hmem
      ext k; by_cases hk : k = 0
      · subst hk; exact hZ0
      · exact hsupp k (hnot0 k hk)
    · let n' : Fin d → ℕ := fun j ↦ n j.castSucc
      have hn' : ∀ j : Fin d, NeZero (n' j) := fun j ↦ inferInstanceAs (NeZero (n j.castSucc))
      let m : ℕ := n (Fin.last d)
      let e := Fin.snocEquiv (fun j : Fin (d + 1) ↦ ZMod (n j))
      let W : ZMod m → TensorSpace ℂ n' := fun i_last ↦
        WithLp.toLp 2 fun k' : TensorIdx n' ↦
          ∑ k_last : ZMod m, ZMod.stdAddCharHom i_last (-k_last) * Z (Fin.snoc k' k_last)
      have hfactor (i' : TensorIdx n') (i_last : ZMod m) :
          (Real.sqrt (∏ j : Fin (d + 1), (n j : ℝ)) : ℂ) *
              tensorDFT n Z (Fin.snoc i' i_last) =
            (Real.sqrt (∏ j : Fin d, (n' j : ℝ)) : ℂ) * tensorDFT n' (W i_last) i' := by
        rw [tensorDFT_apply, tensorDFT_apply, ← mul_assoc,
          mul_inv_cancel₀ (sqrt_prod_ne_zero_complex n), one_mul, ← mul_assoc,
          mul_inv_cancel₀ (sqrt_prod_ne_zero_complex n'), one_mul]
        have hsum_e :
            ∑ k : TensorIdx n, tensorAddChar n (Fin.snoc i' i_last) (-k) * Z k =
              ∑ p : ZMod m × TensorIdx n',
                tensorAddChar n (Fin.snoc i' i_last) (-(e p)) * Z (e p) :=
          (Fintype.sum_equiv e (fun p ↦ tensorAddChar n (Fin.snoc i' i_last) (-(e p)) * Z (e p))
            (fun k ↦ tensorAddChar n (Fin.snoc i' i_last) (-k) * Z k) fun _ ↦ rfl).symm
        rw [hsum_e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        dsimp [W]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k_last _ ↦ ?_
        rw [show e (k_last, k') = Fin.snoc k' k_last from rfl,
          tensorAddChar_snoc_neg n i' k' i_last k_last]
        ring
      have hvan_W (i_last : ZMod m) (s' : ℕ)
          (h_mem : ∀ i' ∈ anovaObsIdx n' s', Fin.snoc i' i_last ∈ anovaObsIdx n (s + 1)) :
          ∀ i' ∈ anovaObsIdx n' s', tensorDFT n' (W i_last) i' = 0 := fun i' hi' ↦ by
        have hfac := hfactor i' i_last
        rw [hvan (Fin.snoc i' i_last) (h_mem i' hi'), mul_zero] at hfac
        exact (mul_eq_zero.mp hfac.symm).resolve_left (sqrt_prod_ne_zero_complex n')
      have hW0_zero : W 0 = 0 := by
        refine ih n' (s + 1) (W 0) (fun k' hk' ↦ Finset.sum_eq_zero fun k_last _ ↦ ?_)
          (hvan_W 0 (s + 1) fun i' hi' ↦ (mem_anovaObsIdx_snoc_zero_iff n (s + 1) i').mpr hi')
        have hnot : Fin.snoc k' k_last ∉ anovaObsIdx n (s + 1) := by
          by_cases hkl : k_last = 0
          · subst hkl; rwa [mem_anovaObsIdx_snoc_zero_iff n (s + 1) k']
          · rw [mem_anovaObsIdx_snoc_succ_of_ne n s k' hkl]
            exact fun hm ↦ hk' (by rw [mem_anovaObsIdx_iff] at hm ⊢; exact hm.trans (Nat.le_succ s))
        rw [hsupp (Fin.snoc k' k_last) hnot, mul_zero]
      have hZ_diff_zero :
          ∀ k' : TensorIdx n', k' ∈ anovaObsIdx n' (s + 1) → k' ∉ anovaObsIdx n' s →
            Z (Fin.snoc k' (0 : ZMod m)) = 0 := fun k' _ hk's ↦ by
        have h0 := congrArg (fun Y : TensorSpace ℂ n' ↦ Y k') hW0_zero
        dsimp [W] at h0
        simp only [ZMod.stdAddCharHom_zero, AddChar.zero_apply, one_mul] at h0
        rw [Finset.sum_eq_single (0 : ZMod m)] at h0
        · exact h0
        · intro k_last _ hk_last
          exact hsupp (Fin.snoc k' k_last)
            (by rw [mem_anovaObsIdx_snoc_succ_of_ne n s k' hk_last]; exact hk's)
        · intro hmem; exact absurd (Finset.mem_univ (0 : ZMod m)) hmem
      have hWi_zero : ∀ i_last : ZMod m, i_last ≠ 0 → W i_last = 0 := fun i_last hi_last ↦ by
        refine ih n' s (W i_last) (fun k' hk' ↦ Finset.sum_eq_zero fun k_last _ ↦ ?_)
          (hvan_W i_last s fun i' hi' ↦ (mem_anovaObsIdx_snoc_succ_of_ne n s i' hi_last).mpr hi')
        by_cases hkl : k_last = 0
        · subst hkl
          by_cases hk's1 : k' ∈ anovaObsIdx n' (s + 1)
          · rw [hZ_diff_zero k' hk's1 hk', mul_zero]
          · rw [hsupp (Fin.snoc k' 0) (by rwa [mem_anovaObsIdx_snoc_zero_iff n (s + 1) k']),
              mul_zero]
        · rw [hsupp (Fin.snoc k' k_last)
            (by rw [mem_anovaObsIdx_snoc_succ_of_ne n s k' hkl]; exact hk'), mul_zero]
      have hZ_inner_zero :
          ∀ k' : TensorIdx n', k' ∈ anovaObsIdx n' s →
            ∀ k_last : ZMod m, Z (Fin.snoc k' k_last) = 0 := fun k' _ ↦ by
        let f : ZMod m → ℂ := fun k_last ↦ Z (Fin.snoc k' k_last)
        have hdft_f : AddChar.dft f = 0 := by
          ext χ; obtain ⟨i_last, rfl⟩ := (ZMod.stdAddCharEquiv m).surjective χ
          have hW : W i_last k' = 0 := by
            by_cases hi0 : i_last = 0
            · subst hi0; exact congrArg (fun Y : TensorSpace ℂ n' ↦ Y k') hW0_zero
            · exact congrArg (fun Y : TensorSpace ℂ n' ↦ Y k') (hWi_zero i_last hi0)
          simpa [AddChar.dft_apply, f, W] using hW
        exact congrFun (AddChar.dft_injective (hdft_f.trans AddChar.dft_zero.symm))
      ext k; rw [← Fin.snoc_init_self k]
      by_cases hks : (Fin.init k : TensorIdx n') ∈ anovaObsIdx n' s
      · exact hZ_inner_zero (Fin.init k) hks (k (Fin.last d))
      · by_cases hkl : k (Fin.last d) = 0
        · rw [hkl]
          by_cases hks1 : (Fin.init k : TensorIdx n') ∈ anovaObsIdx n' (s + 1)
          · exact hZ_diff_zero (Fin.init k) hks1 hks
          · exact hsupp (Fin.snoc (Fin.init k) 0)
              (by rwa [mem_anovaObsIdx_snoc_zero_iff n (s + 1) (Fin.init k)])
        · exact hsupp (Fin.snoc (Fin.init k) (k (Fin.last d)))
            (by rwa [mem_anovaObsIdx_snoc_succ_of_ne n s (Fin.init k) hkl])

/-- Pointwise inversion symmetry between `(tensorDFT n).symm` and `tensorDFT n`. -/
theorem tensorDFT_symm_apply_eq_tensorDFT_neg (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (Z : TensorSpace ℂ n) (i : TensorIdx n) :
    (tensorDFT n).symm Z i = tensorDFT n Z (-i) := by
  rw [tensorDFT_symm_apply, tensorDFT_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  simp only [tensorAddChar_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, ZMod.stdAddCharHom_apply, mul_neg, neg_neg, mul_comm]

private theorem tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot_complex (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (s : ℕ) {O : Finset (TensorIdx n)} (hO : anovaObsIdx n s ⊆ O) :
    tensorAnovaSpace ℂ n s ⊓ LinearMap.ker (tensorObsMap ℂ n O).toLinearMap = ⊥ := by
  rw [eq_bot_iff]; rintro X ⟨hXV, hXker⟩; rw [Submodule.mem_bot]
  have hfix : tensorAnovaTruncProj ℂ n s X = X := by
    rw [tensorAnovaTruncProj_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hXV
  let Z : TensorSpace ℂ n := tensorHadamard (tensorAnovaTruncMask n s) (tensorDFT n X)
  have hXZ : X = (tensorDFT n).symm Z := hfix.symm.trans (tensorAnovaTruncProj_eq_dft_mask n s X)
  have hZ0 : Z = 0 := by
    refine dft_eq_zero_of_support_anovaObsIdx d n s Z (fun k hk ↦ ?_) (fun i hi ↦ ?_)
    · rw [tensorHadamard_apply, tensorAnovaTruncMask_apply,
        ite_eq_right_iff.mpr (by simpa [mem_anovaObsIdx_iff] using hk), zero_mul]
    · have hiO : (-i) ∈ O := hO ((neg_mem_anovaObsIdx_iff n s i).mpr hi)
      have hXi : X (-i) = 0 := congrArg (fun v : EuclideanSpace ℂ O ↦ v ⟨-i, hiO⟩)
        (LinearMap.mem_ker.mp hXker)
      rw [← neg_neg i, ← tensorDFT_symm_apply_eq_tensorDFT_neg, ← hXZ, hXi]
  rw [hXZ, hZ0, map_zero]

/-- **Proposition (`\label{PropNecCond}`, L716–728, L876–1014)**: whenever
$\mathcal{O} \supseteq \mathcal{I}_{d,s}$, the ANOVA space $V_s$ and $\ker(\Lambda)$ satisfy
$V_s \cap \ker(\Lambda) = \{0\}$ (so $\Lambda|_{V_s}$ is injective). -/
theorem tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (s : ℕ) {O : Finset (TensorIdx n)} (hO : anovaObsIdx n s ⊆ O) :
    tensorAnovaSpace 𝕜 n s ⊓ LinearMap.ker (tensorObsMap 𝕜 n O).toLinearMap = ⊥ := by
  rw [eq_bot_iff]; rintro X ⟨hXV, hXker⟩; rw [Submodule.mem_bot]
  have hfix : tensorAnovaTruncProj 𝕜 n s X = X := by
    rw [tensorAnovaTruncProj_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hXV
  have hzero (φ : 𝕜 →ₗ[ℝ] ℂ) : scalarMapTensor φ n X = 0 := by
    have hmem : scalarMapTensor φ n X ∈
        tensorAnovaSpace ℂ n s ⊓ LinearMap.ker (tensorObsMap ℂ n O).toLinearMap := by
      refine ⟨?_, ?_⟩
      · rw [tensorAnovaSpace_def, anovaSpace_def, SetLike.mem_coe, LinearMap.mem_range]
        refine ⟨scalarMapTensor φ n X, ?_⟩
        rw [← tensorAnovaTruncProj_def]
        exact (tensorAnovaTruncProj_scalarMapTensor φ n s X).trans
          (congrArg (scalarMapTensor φ n) hfix)
      · rw [SetLike.mem_coe, LinearMap.mem_ker]; ext j
        have hXj : X j.1 = 0 := congrArg (fun v : EuclideanSpace 𝕜 O ↦ v j)
          (LinearMap.mem_ker.mp hXker)
        simp [tensorObsMap_apply, scalarMapTensor_apply, hXj]
    rwa [tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot_complex n s hO, Submodule.mem_bot] at hmem
  ext i
  have hre : RCLike.re (X i) = 0 := by
    have h1 := congrArg (fun Z : TensorSpace ℂ n ↦ Z i) (hzero (ofRealLm.comp RCLike.reLm))
    rw [scalarMapTensor_apply, LinearMap.comp_apply, ofRealLm_apply] at h1
    exact Complex.ofReal_eq_zero.mp (by simpa using h1)
  have him : RCLike.im (X i) = 0 := by
    have h1 := congrArg (fun Z : TensorSpace ℂ n ↦ Z i) (hzero (ofRealLm.comp RCLike.imLm))
    rw [scalarMapTensor_apply, LinearMap.comp_apply, ofRealLm_apply] at h1
    exact Complex.ofReal_eq_zero.mp (by simpa using h1)
  exact RCLike.ext (by simpa using hre) (by simpa using him)

end SamplingWellPosedness

end Papers.arxiv_2609_38749
