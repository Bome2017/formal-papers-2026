module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.SingularBlock.Witnesses
public import Papers.arxiv_2607_28808.UpwindModel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Singular Block Spectral Analysis, Multi-Cut, Multidimensional, and Bounded-Flux Schemes

This module formalizes Sections 4–8 of Justo E. Karell, *"Spectral Analysis and Redistribution
Threshold for Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`), in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.singular_block_unbounded_spectrum` and
  `Papers.arxiv_2607_28808.singular_block_invariant_subspace_proj`: paper-level spectral
  clustering, `O(1)` diagonalizable eigenvalue refinement, and `O(α ^ p)` invariant-subspace
  orthogonal projector convergence for `Matrix.SingularBlockFamily`.
* `Papers.arxiv_2607_28808.AreNonAdjacentCutCells`,
  `Papers.arxiv_2607_28808.multiCutLocalCFL`, `Papers.arxiv_2607_28808.multiCutUpwindMatrix`,
  and `Papers.arxiv_2607_28808.multi_cut_separated_spectrum_and_subspace`: periodic first-order
  upwind discretization with `m` separated cut cells shrinking at comparable rates `θ k * alpha`,
  establishing `m` unbounded eigenvalues `-lam / (θ k * alpha) + O(1)` and `O(alpha)` projector
  convergence onto `span {e_{j_1}, ..., e_{j_m}}`.
* `Papers.arxiv_2607_28808.dDimGrid`, `Papers.arxiv_2607_28808.dDimUpwindNeighbor`,
  `Papers.arxiv_2607_28808.dDimSummedCFL`, `Papers.arxiv_2607_28808.dDimCutCellUpwindMatrix`,
  and `Papers.arxiv_2607_28808.ddim_cut_cell_localized_mode`: periodic `d`-dimensional
  one-cut-cell upwind operator, its unique unbounded eigenvalue `-λ_Σ / alpha + O(1)`, and its
  normalized eigenvector `v_alpha` satisfying `(v_alpha)_c = 1` and `‖v_alpha - e_c‖_2 = O(alpha)`.
* `Papers.arxiv_2607_28808.assembledSingularBlockFamily` and
  `Papers.arxiv_2607_28808.assembledOperator_isAsymptoticCutCell`: sufficient block-level
  conditions on an assembled operator family `A_α` ensuring `IsAsymptoticCutCell`.
* `Papers.arxiv_2607_28808.boundedFluxMatrix`,
  `Papers.arxiv_2607_28808.cutCellFluxDiffCoeff`,
  `Papers.arxiv_2607_28808.bounded_flux_isAsymptoticCutCell_and_spectrum`, and
  `Papers.arxiv_2607_28808.boundedFluxMatrix_upwind_eq_cutCellUpwindMatrix`: one-dimensional
  linearized bounded-flux cut-cell schemes, leading cut-cell coefficient `Γ_0` from `g_α`, and
  consistency with the positive-speed upwind model.
* `Papers.arxiv_2607_28808.concrete_two_cut_six_cell` and
  `Papers.arxiv_2607_28808.concrete_two_dim_cut_cell`: concrete non-vacuity benchmarks.

## Source correspondence

* Section 4 (Assumption 4.1 `ass:sb`, Theorem 4.2 `thm:singular`, `\eqref{eq:scaled-spectrum}`,
  `\eqref{eq:large-O1}`, Theorem 4.3 `thm:proj`, `\eqref{eq:proj}`):
  `singular_block_unbounded_spectrum`, `singular_block_invariant_subspace_proj`.
* Section 5 (`\eqref{eq:comparable-alpha}`, Corollary 5.1 `thm:multi`, `\eqref{eq:multi-eigs}`,
  `\eqref{eq:multi-proj}`): `AreNonAdjacentCutCells`, `multiCutLocalCFL`, `multiCutUpwindMatrix`,
  `multi_cut_separated_spectrum_and_subspace`, `concrete_two_cut_six_cell`.
* Section 6 (`\eqref{eq:Add}`, Corollary 6.1 `thm:ddim`, `\eqref{eq:mudd}`, `\eqref{eq:vdd}`):
  `dDimGrid`, `dDimUpwindNeighbor`, `dDimSummedCFL`, `dDimCutCellUpwindMatrix`,
  `ddim_cut_cell_localized_mode`, `concrete_two_dim_cut_cell`.
* Section 7 (Theorem 7.1 `thm:characterization`, `\eqref{eq:JJlimit}`, `\eqref{eq:blockbounds}`):
  `assembledSingularBlockFamily`, `assembledSingularBlockFamily_matrix`,
  `assembledOperator_isAsymptoticCutCell`.
* Section 8 (`\eqref{eq:linearized_flux}`, `\eqref{eq:g-alpha}`, Theorem 8.1 `thm:gamma_formula`):
  `boundedFluxMatrix`, `cutCellFluxDiffCoeff`,
  `bounded_flux_isAsymptoticCutCell_and_spectrum`, `cutCellFluxDiffCoeff_upwind`,
  `boundedFluxMatrix_upwind_eq_cutCellUpwindMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Matrix Metric Polynomial Set Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_28808

/-! ### Section 4: Block-matrix spectral clustering, subspace projector, and rank-1 localization -/

/-- Unbounded eigenvalue cluster and `O(1)` diagonalizable refinement for a singular cut-cell
block family `S`: under `S.IsAsymptoticCutCell`, `S.matrix α` has `m` unbounded eigenvalues
satisfying `α ^ p * μ_k(α) → -γ_k` and `n` uniformly bounded eigenvalues; when `S.Gamma` is
diagonalizable and `‖S.R α‖ = O(1)`, the unbounded branches satisfy
`μ_k(α) = -γ_k / α ^ p + O(1)`. -/
theorem singular_block_unbounded_spectrum {m n : ℕ} {p : ℝ}
    (S : Matrix.SingularBlockFamily m n p) (hS : S.IsAsymptoticCutCell) {γ : Fin m → ℂ}
    (hγ : Multiset.ofList (List.ofFn γ) = S.Gamma.charpoly.roots) :
    (∃ (M₀ : ℝ) (μ : ℝ → Fin m → ℂ), 0 < M₀ ∧
      (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        (S.matrix α).charpoly.roots = Multiset.ofList (List.ofFn (μ α)) + ρ_rem ∧
          ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ∀ k : Fin m,
        Filter.Tendsto (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) * μ α k) (𝓝[>] 0) (𝓝 (-γ k))) ∧
    (Matrix.IsDiagonalizable S.Gamma →
      (fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) →
      ∃ (M₀ : ℝ) (μ : ℝ → Fin m → ℂ), 0 < M₀ ∧
        (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
          (S.matrix α).charpoly.roots = Multiset.ofList (List.ofFn (μ α)) + ρ_rem ∧
            ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
        ∀ k : Fin m,
          (fun α : ℝ ↦ μ α k + γ k / ((α ^ p : ℝ) : ℂ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  refine ⟨S.exists_unboundedEigenvalues_tendsto hS hγ, fun hdiag hR ↦ ?_⟩
  obtain ⟨M₀, μ, hM₀, hsplit, hO⟩ := S.exists_unboundedEigenvalues_sub_isBigO hS hdiag hR hγ
  refine ⟨M₀, μ, hM₀, hsplit, fun k ↦ (hO k).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [Real.rpow_neg hα.le, Complex.ofReal_inv, inv_mul_eq_div]

/-- Dimension, invariance, and `O(α ^ p)` Euclidean orthogonal projector convergence of the
unbounded spectral subspace `S.unboundedSubspace α r` to `Matrix.cutCellSubspace m n`. -/
theorem singular_block_invariant_subspace_proj {m n : ℕ} {p : ℝ}
    (S : Matrix.SingularBlockFamily m n p) (hS : S.IsAsymptoticCutCell) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    (∀ᶠ α in 𝓝[>] 0, Module.finrank ℂ (S.unboundedSubspace α r) = m) ∧
    (∀ᶠ α in 𝓝[>] 0, ∀ x ∈ S.unboundedSubspace α r,
      Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α) x ∈
        S.unboundedSubspace α r) ∧
    ((fun α : ℝ ↦
      ‖(S.unboundedSubspace α r).starProjection - (Matrix.cutCellSubspace m n).starProjection‖)
        =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ p)) :=
  ⟨S.finrank_unboundedSubspace_eventually_eq hS hr_pos hr_lt,
    (S.unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace hS hr_pos hr_lt).mono
      fun _ h ↦ h.1,
    S.norm_starProjection_unboundedSubspace_sub_isBigO hS hr_pos hr_lt⟩

private lemma norm_single_one_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) :
    ‖(EuclideanSpace.single c (1 : ℂ) : EuclideanSpace ℂ ι)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma single_mem_cutCellSubspacePerm_one {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι) (e : (Fin 1 ⊕ Fin n) ≃ ι) (he : e (Sum.inl 0) = c) :
    EuclideanSpace.single c (1 : ℂ) ∈ Matrix.cutCellSubspacePerm 1 n e := by
  rw [Matrix.cutCellSubspacePerm_eq_span]
  apply Submodule.subset_span
  exact ⟨0, by simp [he]⟩

/-- Rank-1 normalized vector extraction from `O(α ^ p)` orthogonal projection convergence onto a
single cut-cell coordinate `c`. -/
private lemma exists_normalized_vector_of_starProjection_isBigO {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι) (e : (Fin 1 ⊕ Fin n) ≃ ι) (he : e (Sum.inl 0) = c) {p : ℝ}
    (hp : 0 < p) (U : ℝ → Submodule ℂ (EuclideanSpace ℂ ι))
    (hproj : (fun α : ℝ ↦
      ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖)
        =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ p)) :
    ∃ v : ℝ → EuclideanSpace ℂ ι,
      (∀ᶠ α in 𝓝[>] 0, v α ∈ U α ∧ v α c = 1) ∧
      (fun α : ℝ ↦ ‖v α - EuclideanSpace.single c (1 : ℂ)‖) =O[𝓝[>] 0] (fun α : ℝ ↦ α ^ p) := by
  let ec : EuclideanSpace ℂ ι := EuclideanSpace.single c (1 : ℂ)
  have hec_norm : ‖ec‖ = 1 := norm_single_one_euclidean c
  have hec_mem : ec ∈ Matrix.cutCellSubspacePerm 1 n e :=
    single_mem_cutCellSubspacePerm_one c e he
  have hPC_ec : (Matrix.cutCellSubspacePerm 1 n e).starProjection ec = ec :=
    Submodule.starProjection_eq_self_iff.mpr hec_mem
  let w : ℝ → EuclideanSpace ℂ ι := fun α ↦ (U α).starProjection ec
  let v : ℝ → EuclideanSpace ℂ ι := fun α ↦ (w α c)⁻¹ • w α
  have hδ_tendsto : Filter.Tendsto
      (fun α : ℝ ↦ ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖)
      (𝓝[>] 0) (𝓝 0) :=
    hproj.trans_tendsto (Matrix.SingularBlockFamily.tendsto_rpow_nhdsGT_zero hp)
  have hδ_small : ∀ᶠ α in 𝓝[>] 0,
      ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ ≤ 1 / 2 := by
    have hlt := (Metric.tendsto_nhds.mp hδ_tendsto) (1 / 2) (by norm_num)
    filter_upwards [hlt] with α hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hα
    exact hα.le
  have hw_sub : ∀ α : ℝ,
      ‖w α - ec‖ ≤ ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
    intro α
    have hdiff : w α - ec =
        ((U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection) ec := by
      simp [w, hPC_ec]
    rw [hdiff]
    calc ‖((U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection) ec‖
        ≤ ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ * ‖ec‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
          rw [hec_norm, mul_one]
  have hw_coord : ∀ α : ℝ,
      ‖(1 : ℂ) - w α c‖ ≤
        ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
    intro α
    have h1 : (1 : ℂ) - w α c = -(w α - ec) c := by simp [ec]
    rw [h1, norm_neg]
    exact (PiLp.norm_apply_le (w α - ec) c).trans (hw_sub α)
  have hv_props : ∀ᶠ α in 𝓝[>] 0,
      (v α ∈ U α ∧ v α c = 1) ∧
      ‖v α - ec‖ ≤
        4 * ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
    filter_upwards [hδ_small] with α hδ
    have hwc_ge : (1 / 2 : ℝ) ≤ ‖w α c‖ := by
      have h1 : ‖(1 : ℂ) - w α c‖ ≤ 1 / 2 := (hw_coord α).trans hδ
      have h2 : ‖(1 : ℂ)‖ - ‖w α c‖ ≤ ‖(1 : ℂ) - w α c‖ := norm_sub_norm_le 1 (w α c)
      rw [norm_one] at h2
      linarith
    have hwc_ne : w α c ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv_le : ‖(w α c)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      calc ‖w α c‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hwc_ge
        _ = 2 := by norm_num
    have hv_mem : v α ∈ U α :=
      Submodule.smul_mem (U α) (w α c)⁻¹ (Submodule.starProjection_apply_mem _ _)
    have hv_c : v α c = 1 := by
      change (w α c)⁻¹ * w α c = 1
      exact inv_mul_cancel₀ hwc_ne
    have hv_eq : v α - ec = (w α c)⁻¹ • ((w α - ec) + ((1 : ℂ) - w α c) • ec) := by
      ext i
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      calc (w α c)⁻¹ * w α i - ec i
          = (w α c)⁻¹ * w α i - ((w α c)⁻¹ * w α c) * ec i := by
            rw [inv_mul_cancel₀ hwc_ne, one_mul]
        _ = (w α c)⁻¹ * ((w α i - ec i) + (1 - w α c) * ec i) := by ring
    have hv_norm : ‖v α - ec‖ ≤
        4 * ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
      rw [hv_eq, norm_smul]
      have hsum_le : ‖(w α - ec) + ((1 : ℂ) - w α c) • ec‖ ≤
          2 * ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
        calc ‖(w α - ec) + ((1 : ℂ) - w α c) • ec‖
            ≤ ‖w α - ec‖ + ‖((1 : ℂ) - w α c) • ec‖ := norm_add_le _ _
          _ = ‖w α - ec‖ + ‖(1 : ℂ) - w α c‖ := by rw [norm_smul, hec_norm, mul_one]
          _ ≤ 2 * ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by
              linarith [hw_sub α, hw_coord α]
      calc ‖(w α c)⁻¹‖ * ‖(w α - ec) + ((1 : ℂ) - w α c) • ec‖
          ≤ 2 * (2 * ‖(U α).starProjection -
              (Matrix.cutCellSubspacePerm 1 n e).starProjection‖) :=
            mul_le_mul hinv_le hsum_le (norm_nonneg _) (by norm_num)
        _ = 4 * ‖(U α).starProjection -
              (Matrix.cutCellSubspacePerm 1 n e).starProjection‖ := by ring
    exact ⟨⟨hv_mem, hv_c⟩, hv_norm⟩
  refine ⟨v, hv_props.mono fun α h ↦ h.1, ?_⟩
  have hO1 : (fun α : ℝ ↦ ‖v α - ec‖) =O[𝓝[>] 0]
      (fun α : ℝ ↦
        ‖(U α).starProjection - (Matrix.cutCellSubspacePerm 1 n e).starProjection‖) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [hv_props] with α hα
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact hα.2
  exact hO1.trans hproj

/-- Complete `m = 1` localized mode theorem for a reindexed singular block family: extracts the
unique unbounded eigenvalue branch `μ(α) = -γ₀ / α ^ p + O(1)` and a normalized eigenvector
family `v(α)` with `v(α) c = 1` and `‖v(α) - e_c‖ = O(α ^ p)`. -/
private lemma rank_one_localized_mode_of_perm {n : ℕ} {p : ℝ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Matrix.SingularBlockFamily 1 n p) (c : ι)
    (e : (Fin 1 ⊕ Fin n) ≃ ι) (he : e (Sum.inl 0) = c) (A : ℝ → Matrix ι ι ℂ)
    (hA : ∀ α : ℝ, (A α).reindex e.symm e.symm = S.matrix α)
    (hS : S.IsAsymptoticCutCell) {γ₀ : ℂ} (hGamma : S.Gamma = Matrix.scalar (Fin 1) γ₀)
    (hR : (fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (∃ (M₀ : ℝ) (μ : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ ι), 0 < M₀ ∧
      (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        (A α).charpoly.roots = {μ α} + ρ_rem ∧ ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ((fun α : ℝ ↦ μ α + ((α ^ (-p) : ℝ) : ℂ) * γ₀) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) ∧
      (∀ᶠ α in 𝓝[>] 0,
        (A α).mulVec (fun i ↦ v α i) = μ α • (fun i ↦ v α i) ∧ v α c = 1) ∧
      ((fun α : ℝ ↦ ‖v α - EuclideanSpace.single c (1 : ℂ)‖) =O[𝓝[>] 0]
        (fun α : ℝ ↦ α ^ p))) := by
  have hγ_ne : γ₀ ≠ 0 := by
    have hdet := hS.det_ne_zero
    rw [hGamma] at hdet
    simpa [Matrix.scalar_apply] using hdet
  have hγ_roots : Multiset.ofList (List.ofFn (fun _ : Fin 1 ↦ γ₀)) = S.Gamma.charpoly.roots := by
    have hcp : S.Gamma.charpoly = Polynomial.X - Polynomial.C γ₀ := by
      rw [hGamma, Matrix.charpoly, Matrix.det_fin_one]
      simp [Matrix.scalar_apply]
    rw [hcp, Polynomial.roots_X_sub_C]
    rfl
  have hdiag : Matrix.IsDiagonalizable S.Gamma := by
    rw [hGamma]
    exact Matrix.isDiagonalizable_scalar γ₀
  obtain ⟨M₀, μ, hM₀, hsplit, hO⟩ :=
    S.exists_unboundedEigenvalues_sub_isBigO hS hdiag hR hγ_roots
  let r : ℝ := ‖γ₀‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hγ_ne)
  have hr_lt : ∀ z ∈ S.Gamma.charpoly.roots, r < ‖z‖ := by
    intro z hz
    rw [← hγ_roots] at hz
    simp only [List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton,
      Multiset.mem_singleton] at hz
    subst hz
    exact half_lt_self (norm_pos_iff.mpr hγ_ne)
  have hperm := S.exists_perm_unboundedRieszSubspace e A hA hS hr_pos hr_lt
  obtain ⟨v, hv_mem, hv_O⟩ := exists_normalized_vector_of_starProjection_isBigO c e he hS.p_pos
    (fun α ↦ Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p))) hperm.2.2
  have hinj : Function.Injective (fun _ : Fin 1 ↦ γ₀) := fun i j _ ↦ Subsingleton.elim i j
  obtain ⟨μ', hμ'_tendsto, hInt_ev⟩ :=
    S.directSum_isInternal_unboundedSubspace_eventually hS hr_pos hr_lt hinj hγ_roots
  have hμ'_big : ∀ᶠ α in 𝓝[>] 0, M₀ < ‖μ' α 0‖ := by
    have ht1 : Filter.Tendsto (fun α : ℝ ↦ ‖((α ^ p : ℝ) : ℂ) * μ' α 0‖) (𝓝[>] 0) (𝓝 ‖γ₀‖) := by
      rw [← norm_neg γ₀]
      exact (continuous_norm.tendsto (-γ₀)).comp (hμ'_tendsto 0)
    have ht2 := (Metric.tendsto_nhds.mp ht1) (‖γ₀‖ / 2) hr_pos
    have hR_gt : ∀ᶠ α in 𝓝[>] 0, M₀ < r * α ^ (-p) := by
      have hpos_p : Filter.Tendsto (fun α : ℝ ↦ α ^ p) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Matrix.SingularBlockFamily.tendsto_rpow_nhdsGT_zero hS.p_pos)
          (eventually_mem_nhdsWithin.mono fun α hα ↦ Real.rpow_pos_of_pos hα p)
      have htp : Filter.Tendsto (fun α : ℝ ↦ α ^ (-p)) (𝓝[>] 0) Filter.atTop :=
        (tendsto_inv_nhdsGT_zero.comp hpos_p).congr'
          (eventually_mem_nhdsWithin.mono fun α (hα : 0 < α) ↦ (Real.rpow_neg hα.le p).symm)
      exact (htp.const_mul_atTop hr_pos).eventually (Filter.eventually_gt_atTop M₀)
    filter_upwards [self_mem_nhdsWithin, ht2, hR_gt] with α (hα : 0 < α) hdist hM_lt
    rw [Real.dist_eq, norm_mul, Matrix.SingularBlockFamily.norm_complex_rpow hα p] at hdist
    have hgt : r < α ^ p * ‖μ' α 0‖ := by
      have := abs_lt.mp hdist
      linarith [show r = ‖γ₀‖ / 2 from rfl]
    have hαnp_pos : 0 < α ^ (-p) := Real.rpow_pos_of_pos hα (-p)
    have hmul := mul_lt_mul_of_pos_right hgt hαnp_pos
    have h1 : α ^ p * ‖μ' α 0‖ * α ^ (-p) = ‖μ' α 0‖ := by
      calc α ^ p * ‖μ' α 0‖ * α ^ (-p) = (α ^ p * α ^ (-p)) * ‖μ' α 0‖ := by ring
        _ = ‖μ' α 0‖ := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h1] at hmul
    exact hM_lt.trans hmul
  have hcp_eq : ∀ α : ℝ, (A α).charpoly = (S.matrix α).charpoly := fun α ↦ by
    rw [← hA α, Matrix.charpoly_reindex]
  refine ⟨M₀, fun α ↦ μ α 0, v, hM₀, ?_, hO 0, ?_, hv_O⟩
  · filter_upwards [hsplit] with α ⟨ρ_rem, hroots, hbdd⟩
    refine ⟨ρ_rem, ?_, hbdd⟩
    rw [hcp_eq α, hroots]
    rfl
  · let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    filter_upwards [hsplit, hv_mem, hInt_ev, hμ'_big] with
      α ⟨ρ_rem, hroots, hbdd⟩ ⟨hvU, hvc⟩ hInt hM_lt
    have hA_eq : A α = (S.matrix α).reindex e e := by
      rw [← hA α]
      ext i j
      simp
    have hU_map : Matrix.unboundedRieszSubspace (A α) (r * α ^ (-p)) =
        (S.unboundedSubspace α r).map Φ.toLinearMap := by
      rw [hA_eq, Matrix.unboundedRieszSubspace_reindex]
      rfl
    rw [hU_map, Submodule.mem_map] at hvU
    obtain ⟨u, hu_mem, huv⟩ := hvU
    have htop := hInt.submodule_iSup_eq_top
    rw [ciSup_unique] at htop
    have hu_top : (⟨u, hu_mem⟩ : S.unboundedSubspace α r) ∈ (⊤ : Submodule ℂ _) :=
      Submodule.mem_top
    rw [← htop, Submodule.mem_comap, Module.End.mem_eigenspace_iff] at hu_top
    have hdef : (default : Fin 1) = 0 := rfl
    rw [hdef] at hu_top
    change Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin n) (𝕜 := ℂ) (S.matrix α) u =
      μ' α 0 • u at hu_top
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, map_zero] at huv
      rw [← huv] at hvc
      exact zero_ne_one hvc
    have hmul_u : (S.matrix α).mulVec (fun j ↦ u j) = μ' α 0 • (fun j ↦ u j) := by
      have h1 := congrArg WithLp.ofLp hu_top
      rwa [Matrix.ofLp_toEuclideanCLM] at h1
    have hroot_μ' : (S.matrix α).charpoly.IsRoot (μ' α 0) := by
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,
        Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        not_not, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun j ↦ u j, ?_, ?_⟩
      · intro h0
        apply hu_ne
        ext j
        exact congrFun h0 j
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul_u, sub_self]
    have hmem_roots : μ' α 0 ∈ (S.matrix α).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot_μ'
    rw [hroots] at hmem_roots
    simp only [List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton, Multiset.singleton_add,
      Multiset.mem_cons] at hmem_roots
    have hμ_eq : μ' α 0 = μ α 0 := by
      rcases hmem_roots with h | h
      · exact h
      · exact absurd (hbdd _ h) (not_le_of_gt hM_lt)
    rw [hμ_eq] at hu_top
    have hv_clm : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A α) (v α) = μ α 0 • v α := by
      rw [hA_eq, Matrix.toEuclideanCLM_reindex, ← huv]
      have hsymm : Φ.symm (Φ u) = u := Φ.symm_apply_apply u
      change Φ (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)
        (Φ.symm (Φ u))) = μ α 0 • Φ u
      rw [hsymm, hu_top, map_smul]
    have hv_mulVec : (A α).mulVec (fun i ↦ v α i) = μ α 0 • (fun i ↦ v α i) := by
      have h1 := congrArg WithLp.ofLp hv_clm
      rwa [Matrix.ofLp_toEuclideanCLM] at h1
    exact ⟨hv_mulVec, hvc⟩

/-! ### Section 5: Multiple non-adjacent cut cells (`thm:multi`) -/

/-- Cut-cell index embedding `j : Fin m ↪ Fin N` is non-adjacent if the upwind neighbor `j k - 1`
of every cut cell `j k` is a regular cell outside `Set.range j`. -/
@[expose] def AreNonAdjacentCutCells {N m : ℕ} [NeZero N] (j : Fin m ↪ Fin N) : Prop :=
  ∀ k : Fin m, j k - 1 ∉ Set.range j

/-- Definitional equation for `AreNonAdjacentCutCells`. -/
theorem areNonAdjacentCutCells_def {N m : ℕ} [NeZero N] (j : Fin m ↪ Fin N) :
    AreNonAdjacentCutCells j = ∀ k : Fin m, j k - 1 ∉ Set.range j :=
  rfl

@[simp]
theorem areNonAdjacentCutCells_iff {N m : ℕ} [NeZero N] (j : Fin m ↪ Fin N) :
    AreNonAdjacentCutCells j ↔ ∀ k : Fin m, j k - 1 ∉ Set.range j :=
  Iff.rfl

/-- Local cell CFL number on `N` cells with `m` cut cells `j : Fin m ↪ Fin N` of volume fractions
`θ k * alpha` and background CFL `lam`. -/
@[expose] def multiCutLocalCFL (N : ℕ) {m : ℕ} (j : Fin m ↪ Fin N) (θ : Fin m → ℝ)
    (lam alpha : ℝ) (i : Fin N) : ℝ :=
  if h : ∃ k : Fin m, j k = i then lam / (θ h.choose * alpha) else lam

/-- Definitional equation for `multiCutLocalCFL`. -/
theorem multiCutLocalCFL_def (N : ℕ) {m : ℕ} (j : Fin m ↪ Fin N) (θ : Fin m → ℝ)
    (lam alpha : ℝ) (i : Fin N) :
    multiCutLocalCFL N j θ lam alpha i =
      if h : ∃ k : Fin m, j k = i then lam / (θ h.choose * alpha) else lam :=
  rfl

@[simp]
theorem multiCutLocalCFL_cut (N : ℕ) {m : ℕ} (j : Fin m ↪ Fin N) (θ : Fin m → ℝ)
    (lam alpha : ℝ) (k : Fin m) :
    multiCutLocalCFL N j θ lam alpha (j k) = lam / (θ k * alpha) := by
  rw [multiCutLocalCFL_def]
  split_ifs with h
  · rw [j.injective h.choose_spec]
  · exact False.elim (h ⟨k, rfl⟩)

theorem multiCutLocalCFL_regular (N : ℕ) {m : ℕ} (j : Fin m ↪ Fin N) (θ : Fin m → ℝ)
    (lam alpha : ℝ) {i : Fin N} (hi : i ∉ Set.range j) :
    multiCutLocalCFL N j θ lam alpha i = lam := by
  rw [multiCutLocalCFL_def]
  split_ifs with h
  · exact False.elim (hi h)
  · rfl

/-- Periodic first-order positive-speed upwind matrix on `N` cells with `m` cut cells
`j : Fin m ↪ Fin N` of volume fractions `θ k * alpha` and background CFL `lam`. -/
@[expose] def multiCutUpwindMatrix (N : ℕ) [NeZero N] {m : ℕ} (j : Fin m ↪ Fin N)
    (θ : Fin m → ℝ) (lam alpha : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i l ↦
    let lam_i := multiCutLocalCFL N j θ lam alpha i
    (if l = i then 1 - lam_i else 0) + (if l = i - 1 then lam_i else 0)

/-- Definitional equation for `multiCutUpwindMatrix`. -/
theorem multiCutUpwindMatrix_def (N : ℕ) [NeZero N] {m : ℕ} (j : Fin m ↪ Fin N)
    (θ : Fin m → ℝ) (lam alpha : ℝ) :
    multiCutUpwindMatrix N j θ lam alpha =
      Matrix.of fun i l ↦
        let lam_i := multiCutLocalCFL N j θ lam alpha i
        (if l = i then 1 - lam_i else 0) + (if l = i - 1 then lam_i else 0) :=
  rfl

@[simp]
theorem multiCutUpwindMatrix_apply (N : ℕ) [NeZero N] {m : ℕ} (j : Fin m ↪ Fin N)
    (θ : Fin m → ℝ) (lam alpha : ℝ) (i l : Fin N) :
    multiCutUpwindMatrix N j θ lam alpha i l =
      (if l = i then 1 - multiCutLocalCFL N j θ lam alpha i else 0) +
        (if l = i - 1 then multiCutLocalCFL N j θ lam alpha i else 0) :=
  rfl

@[simp]
theorem multiCutUpwindMatrix_mulVec (N : ℕ) [NeZero N] {m : ℕ} (j : Fin m ↪ Fin N)
    (θ : Fin m → ℝ) (lam alpha : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    (multiCutUpwindMatrix N j θ lam alpha).mulVec U i =
      (1 - multiCutLocalCFL N j θ lam alpha i) * U i +
        multiCutLocalCFL N j θ lam alpha i * U (i - 1) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

private lemma fin_sub_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) : i - 1 ≠ i := by
  intro h
  have h1 : (0 : Fin N) = 1 := by
    have := congrArg (· + 1) h
    simpa [sub_add_cancel] using this.symm
  have hval := congrArg Fin.val h1
  simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)] at hval
  omega

private def multiCutEquiv {N m : ℕ} (j : Fin m ↪ Fin N) : (Fin m ⊕ Fin (N - m)) ≃ Fin N := by
  let e_cut : Fin m ≃ {x : Fin N // x ∈ Set.range j} := Equiv.ofInjective j j.injective
  have hm_le : m ≤ N := by
    simpa using Fintype.card_le_of_injective j j.injective
  have hcard_cut : Fintype.card {x : Fin N // x ∈ Set.range j} = m := by
    rw [← Fintype.card_congr e_cut, Fintype.card_fin]
  have hcard_sum :
      Fintype.card {x : Fin N // x ∈ Set.range j} +
        Fintype.card {x : Fin N // x ∉ Set.range j} = N := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range j)), Fintype.card_fin]
  have hcard_reg : Fintype.card {x : Fin N // x ∉ Set.range j} = N - m := by omega
  let e_reg : Fin (N - m) ≃ {x : Fin N // x ∉ Set.range j} :=
    (Fintype.equivFinOfCardEq hcard_reg).symm
  exact (Equiv.sumCongr e_cut e_reg).trans (Equiv.sumCompl (· ∈ Set.range j))

private lemma multiCutEquiv_inl {N m : ℕ} (j : Fin m ↪ Fin N) (k : Fin m) :
    multiCutEquiv j (Sum.inl k) = j k := by
  simp [multiCutEquiv]

private lemma multiCutEquiv_inr_notMem {N m : ℕ} (j : Fin m ↪ Fin N) (r : Fin (N - m)) :
    multiCutEquiv j (Sum.inr r) ∉ Set.range j := by
  simp only [multiCutEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr]
  exact @Subtype.prop (Fin N) (fun x ↦ x ∉ Set.range j) _

private lemma roots_charpoly_diagonal {m : ℕ} (d : Fin m → ℂ) :
    Multiset.ofList (List.ofFn d) = (Matrix.diagonal d).charpoly.roots := by
  rw [Matrix.charpoly_diagonal]
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin m)), Polynomial.X - Polynomial.C (d k) ≠ 0 :=
    fun k _ ↦ Polynomial.X_sub_C_ne_zero (d k)
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)]
  simp only [Polynomial.roots_X_sub_C]
  have huniv : (Finset.univ : Finset (Fin m)).val = Multiset.ofList (List.finRange m) := rfl
  rw [huniv, List.ofFn_eq_map]
  simp [Multiset.bind_singleton]

private lemma isBigO_const_complex_one (c : ℂ) :
    (fun _ : ℝ ↦ c) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero

/-- Unbounded spectrum and `O(alpha)` invariant-subspace concentration for periodic first-order
upwind with `m` non-adjacent cut cells shrinking at comparable rates `θ k * alpha`
(`0 < θ_min ≤ θ k ≤ θ_max`). -/
theorem multi_cut_separated_spectrum_and_subspace {N m : ℕ} [NeZero N]
    (j : Fin m ↪ Fin N) (hsep : AreNonAdjacentCutCells j) {θ : Fin m → ℝ}
    {θ_min θ_max : ℝ} (hθ_min : 0 < θ_min) (hθ : ∀ k : Fin m, θ_min ≤ θ k ∧ θ k ≤ θ_max)
    {lam : ℝ} (hlam : 0 < lam) :
    (∃ (M₀ : ℝ) (μ : ℝ → Fin m → ℂ), 0 < M₀ ∧
      (∀ᶠ alpha in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        ((multiCutUpwindMatrix N j θ lam alpha).map Complex.ofReal).charpoly.roots =
          Multiset.ofList (List.ofFn (μ alpha)) + ρ_rem ∧
        ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ∀ k : Fin m,
        (fun alpha : ℝ ↦ μ alpha k + ((lam / (θ k * alpha) : ℝ) : ℂ)) =O[𝓝[>] 0]
          (fun _ ↦ (1 : ℝ))) ∧
    (∃ (r : ℝ) (e : (Fin m ⊕ Fin (N - m)) ≃ Fin N),
      0 < r ∧ (∀ k : Fin m, e (Sum.inl k) = j k) ∧
      Matrix.cutCellSubspacePerm m (N - m) e =
        Submodule.span ℂ (Set.range fun k : Fin m ↦ EuclideanSpace.single (j k) (1 : ℂ)) ∧
      (∀ᶠ alpha in 𝓝[>] 0,
        Module.finrank ℂ
          (Matrix.unboundedRieszSubspace
            ((multiCutUpwindMatrix N j θ lam alpha).map Complex.ofReal) (r * alpha⁻¹)) = m) ∧
      ((fun alpha : ℝ ↦
        ‖(Matrix.unboundedRieszSubspace
            ((multiCutUpwindMatrix N j θ lam alpha).map Complex.ofReal)
            (r * alpha⁻¹)).starProjection -
          (Submodule.span ℂ
            (Set.range fun k : Fin m ↦ EuclideanSpace.single (j k) (1 : ℂ))).starProjection‖)
        =O[𝓝[>] 0] id)) := by
  let e := multiCutEquiv j
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun alpha ↦ (multiCutUpwindMatrix N j θ lam alpha).map Complex.ofReal
  let d : Fin m → ℂ := fun k ↦ ((lam / θ k : ℝ) : ℂ)
  let S : Matrix.SingularBlockFamily m (N - m) 1 :=
    { Gamma := Matrix.diagonal d
      R := fun _ ↦ 1
      B := fun alpha ↦ Matrix.of fun k r ↦ A alpha (e (Sum.inl k)) (e (Sum.inr r))
      C := fun alpha ↦ Matrix.of fun r k ↦ A alpha (e (Sum.inr r)) (e (Sum.inl k))
      Q := fun alpha ↦ Matrix.of fun r s ↦ A alpha (e (Sum.inr r)) (e (Sum.inr s)) }
  have hθ_pos : ∀ k : Fin m, 0 < θ k := fun k ↦ hθ_min.trans_le (hθ k).1
  have hA_reindex : ∀ alpha : ℝ, (A alpha).reindex e.symm e.symm = S.matrix alpha := by
    intro alpha
    ext x y
    cases x with
    | inl k =>
      cases y with
      | inl l =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.SingularBlockFamily.matrix_apply_inl_inl, S, d, A, e, multiCutEquiv_inl,
          Matrix.map_apply, multiCutUpwindMatrix_apply, multiCutLocalCFL_cut, Real.rpow_neg_one]
        have hne_prev : j l ≠ j k - 1 := fun h ↦ hsep k ⟨l, h⟩
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_prev h), add_zero]
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          have hdiv : lam / (θ k * alpha) = alpha⁻¹ * (lam / θ k) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
          rw [hdiv]
          push_cast
          ring
        · have hjl : j l ≠ j k := fun h ↦ hkl (j.injective h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjl h),
            Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl]
          simp
      | inr r => rfl
    | inr r =>
      cases y with
      | inl l => rfl
      | inr s => rfl
  have hS : S.IsAsymptoticCutCell := by
    refine Matrix.SingularBlockFamily.IsAsymptoticCutCell.of_entrywise S zero_lt_one ?_ ?_ ?_ ?_ ?_
    · rw [show S.Gamma = Matrix.diagonal d from rfl, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro k _
      exact Complex.ofReal_ne_zero.mpr (div_pos hlam (hθ_pos k)).ne'
    · intro k l
      by_cases hkl : k = l
      · subst hkl
        have ht : Filter.Tendsto (fun alpha : ℝ ↦ ((alpha ^ (1 : ℝ) : ℝ) : ℂ) * 1)
            (𝓝[>] 0) (𝓝 0) := by
          have hc : Filter.Tendsto (fun alpha : ℝ ↦ (alpha : ℂ)) (𝓝[>] 0) (𝓝 0) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa [Real.rpow_one] using hc
        simpa [S] using ht
      · simp [S, Matrix.one_apply_ne hkl]
    · intro k r
      have hjk_ne : e (Sum.inr r) ≠ j k := fun h ↦ multiCutEquiv_inr_notMem j r ⟨k, h.symm⟩
      by_cases hprev : e (Sum.inr r) = j k - 1
      · refine Asymptotics.isBigO_iff.mpr ⟨lam / θ k, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with alpha (hα : 0 < alpha)
        have hpos : 0 < lam / θ k := div_pos hlam (hθ_pos k)
        have hentry : S.B alpha k r = (((lam / θ k) * alpha⁻¹ : ℝ) : ℂ) := by
          simp only [S, A, e, Matrix.of_apply, multiCutEquiv_inl, Matrix.map_apply,
            multiCutUpwindMatrix_apply, multiCutLocalCFL_cut]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjk_ne h), zero_add,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hprev)]
          congr 1
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
        rw [hentry, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos hpos (inv_pos.mpr hα)), Real.rpow_neg_one, Real.norm_eq_abs,
          abs_inv, abs_of_pos hα]
      · have hzero : (fun alpha : ℝ ↦ S.B alpha k r) = fun _ ↦ 0 := by
          ext alpha
          simp only [S, A, e, Matrix.of_apply, multiCutEquiv_inl, Matrix.map_apply,
            multiCutUpwindMatrix_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjk_ne h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hprev h)]
          simp
        rw [hzero]
        exact Asymptotics.isBigO_zero _ _
    · intro r k
      have hreg : ∀ alpha : ℝ, multiCutLocalCFL N j θ lam alpha (e (Sum.inr r)) = lam :=
        fun alpha ↦ multiCutLocalCFL_regular N j θ lam alpha (multiCutEquiv_inr_notMem j r)
      have hconst : (fun alpha : ℝ ↦ S.C alpha r k) = fun _ ↦
          (((if e (Sum.inl k) = e (Sum.inr r) then 1 - lam else 0) +
            (if e (Sum.inl k) = e (Sum.inr r) - 1 then lam else 0) : ℝ) : ℂ) := by
        ext alpha
        simp [S, A, hreg alpha]
      rw [hconst]
      exact isBigO_const_complex_one _
    · intro r s
      have hreg : ∀ alpha : ℝ, multiCutLocalCFL N j θ lam alpha (e (Sum.inr r)) = lam :=
        fun alpha ↦ multiCutLocalCFL_regular N j θ lam alpha (multiCutEquiv_inr_notMem j r)
      have hconst : (fun alpha : ℝ ↦ S.Q alpha r s) = fun _ ↦
          (((if e (Sum.inr s) = e (Sum.inr r) then 1 - lam else 0) +
            (if e (Sum.inr s) = e (Sum.inr r) - 1 then lam else 0) : ℝ) : ℂ) := by
        ext alpha
        simp [S, A, hreg alpha]
      rw [hconst]
      exact isBigO_const_complex_one _
  have hdiag : Matrix.IsDiagonalizable S.Gamma := Matrix.isDiagonalizable_diagonal d
  have hR_bdd : (fun alpha : ℝ ↦ ‖S.R alpha‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_of_tendsto
      (y := ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖) tendsto_const_nhds one_ne_zero
  have hγ : Multiset.ofList (List.ofFn d) = S.Gamma.charpoly.roots := roots_charpoly_diagonal d
  obtain ⟨M₀, μ, hM₀, hsplit, hO⟩ := S.exists_unboundedEigenvalues_sub_isBigO hS hdiag hR_bdd hγ
  refine ⟨⟨M₀, μ, hM₀, ?_, fun k ↦ (hO k).congr' ?_ EventuallyEq.rfl⟩, ?_⟩
  · filter_upwards [hsplit] with alpha ⟨ρ_rem, hroots, hbdd⟩
    refine ⟨ρ_rem, ?_, hbdd⟩
    have hcp : (A alpha).charpoly = (S.matrix alpha).charpoly := by
      rw [← hA_reindex alpha, Matrix.charpoly_reindex]
    rw [hcp, hroots]
  · filter_upwards with alpha
    simp only [Real.rpow_neg_one, d, ← Complex.ofReal_mul]
    congr 2
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · have hspan : Matrix.cutCellSubspacePerm m (N - m) e =
        Submodule.span ℂ (Set.range fun k : Fin m ↦ EuclideanSpace.single (j k) (1 : ℂ)) := by
      rw [Matrix.cutCellSubspacePerm_eq_span]
      simp [e, multiCutEquiv_inl]
    obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨1, zero_lt_one, fun γ hmem ↦ ?_⟩
        rw [← hγ] at hmem
        simp at hmem
      · have hθ_max_pos : 0 < θ_max :=
          (hθ_pos ⟨0, hm⟩).trans_le (hθ ⟨0, hm⟩).2
        refine ⟨lam / (2 * θ_max), by positivity, fun γ hmem ↦ ?_⟩
        rw [← hγ, Multiset.mem_coe, List.mem_ofFn] at hmem
        obtain ⟨k, rfl⟩ := hmem
        have hpos_k : 0 < lam / θ k := div_pos hlam (hθ_pos k)
        simp only [d, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_k]
        calc lam / (2 * θ_max) < lam / θ_max :=
              div_lt_div_of_pos_left hlam hθ_max_pos (by linarith)
          _ ≤ lam / θ k :=
              div_le_div_of_nonneg_left hlam.le (hθ_pos k) (hθ k).2
    have hperm := S.exists_perm_unboundedRieszSubspace e A hA_reindex hS hr_pos hr_lt
    refine ⟨r, e, hr_pos, multiCutEquiv_inl j, hspan, ?_, ?_⟩
    · exact hperm.1.mono fun alpha h ↦ by dsimp only [A] at h; rwa [Real.rpow_neg_one] at h
    · have hpow_id : (fun alpha : ℝ ↦ alpha ^ (1 : ℝ)) = id := funext Real.rpow_one
      have hp2 := hperm.2.2
      rw [hspan, hpow_id] at hp2
      exact hp2.congr' (Filter.Eventually.of_forall fun alpha ↦ by
        dsimp only [A]; rw [Real.rpow_neg_one]) EventuallyEq.rfl

/-! ### Section 6: One cut cell in `d` dimensions (`thm:ddim`) -/

/-- Periodic `d`-dimensional grid index type `∏ r : Fin d, Fin (dims r)`. -/
abbrev dDimGrid {d : ℕ} (dims : Fin d → ℕ) : Type :=
  (r : Fin d) → Fin (dims r)

/-- Upwind grid neighbor `i - e_r` obtained by stepping backward by `1` in coordinate `r`. -/
@[expose] def dDimUpwindNeighbor {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (i : dDimGrid dims) (r : Fin d) : dDimGrid dims :=
  Function.update i r (i r - 1)

/-- Definitional equation for `dDimUpwindNeighbor`. -/
theorem dDimUpwindNeighbor_def {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (i : dDimGrid dims) (r : Fin d) :
    dDimUpwindNeighbor dims i r = Function.update i r (i r - 1) :=
  rfl

@[simp]
theorem dDimUpwindNeighbor_apply_same {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (i : dDimGrid dims) (r : Fin d) :
    dDimUpwindNeighbor dims i r r = i r - 1 := by
  simp [dDimUpwindNeighbor_def]

@[simp]
theorem dDimUpwindNeighbor_apply_ne {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (i : dDimGrid dims) {r s : Fin d} (h : s ≠ r) :
    dDimUpwindNeighbor dims i r s = i s := by
  simp [dDimUpwindNeighbor_def, h]

/-- Summed directional background CFL number `∑ r : Fin d, lam r`. -/
@[expose] def dDimSummedCFL {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, lam r

/-- Definitional equation for `dDimSummedCFL`. -/
theorem dDimSummedCFL_def {d : ℕ} (lam : Fin d → ℝ) :
    dDimSummedCFL lam = ∑ r : Fin d, lam r :=
  rfl

/-- Periodic first-order positive-speed `d`-dimensional upwind matrix with one cut cell `c` of
volume fraction `alpha` and directional background CFL numbers `lam : Fin d → ℝ`. -/
@[expose] def dDimCutCellUpwindMatrix {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (c : dDimGrid dims) (lam : Fin d → ℝ) (alpha : ℝ) :
    Matrix (dDimGrid dims) (dDimGrid dims) ℝ :=
  Matrix.of fun i j ↦
    if i = c then
      (if j = c then 1 - dDimSummedCFL lam / alpha else 0) +
        ∑ r : Fin d, if j = dDimUpwindNeighbor dims c r then lam r / alpha else 0
    else
      (if j = i then 1 - dDimSummedCFL lam else 0) +
        ∑ r : Fin d, if j = dDimUpwindNeighbor dims i r then lam r else 0

/-- Definitional equation for `dDimCutCellUpwindMatrix`. -/
theorem dDimCutCellUpwindMatrix_def {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (c : dDimGrid dims) (lam : Fin d → ℝ) (alpha : ℝ) :
    dDimCutCellUpwindMatrix dims c lam alpha =
      Matrix.of fun i j ↦
        if i = c then
          (if j = c then 1 - dDimSummedCFL lam / alpha else 0) +
            ∑ r : Fin d, if j = dDimUpwindNeighbor dims c r then lam r / alpha else 0
        else
          (if j = i then 1 - dDimSummedCFL lam else 0) +
            ∑ r : Fin d, if j = dDimUpwindNeighbor dims i r then lam r else 0 :=
  rfl

@[simp]
theorem dDimCutCellUpwindMatrix_mulVec {d : ℕ} (dims : Fin d → ℕ) [∀ r, NeZero (dims r)]
    (c : dDimGrid dims) (lam : Fin d → ℝ) (alpha : ℝ) (U : dDimGrid dims → ℝ) (i : dDimGrid dims) :
    (dDimCutCellUpwindMatrix dims c lam alpha).mulVec U i =
      if i = c then
        (1 - dDimSummedCFL lam / alpha) * U c +
          ∑ r : Fin d, (lam r / alpha) * U (dDimUpwindNeighbor dims c r)
      else
        (1 - dDimSummedCFL lam) * U i +
          ∑ r : Fin d, lam r * U (dDimUpwindNeighbor dims i r) := by
  simp only [Matrix.mulVec, dotProduct, dDimCutCellUpwindMatrix_def, Matrix.of_apply]
  split_ifs with hi
  · subst hi
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp

private def singleCutEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) {n : ℕ}
    (hn : Fintype.card ι - 1 = n) : (Fin 1 ⊕ Fin n) ≃ ι := by
  let e_cut : Fin 1 ≃ {x : ι // x = c} :=
    { toFun := fun _ ↦ ⟨c, rfl⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim _ _
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm }
  have hcard_cut : Fintype.card {x : ι // x = c} = 1 := by
    rw [← Fintype.card_congr e_cut, Fintype.card_fin]
  have hcard_sum : Fintype.card {x : ι // x = c} + Fintype.card {x : ι // x ≠ c} =
      Fintype.card ι := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· = c))]
  have hcard_reg : Fintype.card {x : ι // x ≠ c} = n := by omega
  let e_reg : Fin n ≃ {x : ι // x ≠ c} := (Fintype.equivFinOfCardEq hcard_reg).symm
  exact (Equiv.sumCongr e_cut e_reg).trans (Equiv.sumCompl (· = c))

private lemma singleCutEquiv_inl {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) {n : ℕ}
    (hn : Fintype.card ι - 1 = n) :
    singleCutEquiv c hn (Sum.inl 0) = c :=
  rfl

private lemma singleCutEquiv_inr_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) {n : ℕ}
    (hn : Fintype.card ι - 1 = n) (r : Fin n) :
    singleCutEquiv c hn (Sum.inr r) ≠ c := by
  simp only [singleCutEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr]
  exact @Subtype.prop ι (fun x ↦ x ≠ c) _

/-- Unique unbounded eigenvalue `-λ_Σ / alpha + O(1)` and normalized localized eigenvector
`v_alpha` (`v_alpha c = 1`, `‖v_alpha - e_c‖_2 = O(alpha)`) for the `d`-dimensional one-cut-cell
periodic upwind operator. -/
theorem ddim_cut_cell_localized_mode {d : ℕ} {dims : Fin d → ℕ} [∀ r, NeZero (dims r)]
    (hdims : ∀ r : Fin d, 2 ≤ dims r) (c : dDimGrid dims) {lam : Fin d → ℝ}
    (hlam : 0 < dDimSummedCFL lam) :
    ∃ (M₀ : ℝ) (μ : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ (dDimGrid dims)), 0 < M₀ ∧
      (∀ᶠ alpha in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        ((dDimCutCellUpwindMatrix dims c lam alpha).map Complex.ofReal).charpoly.roots =
          {μ alpha} + ρ_rem ∧
        ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ((fun alpha : ℝ ↦ μ alpha + ((dDimSummedCFL lam / alpha : ℝ) : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ))) ∧
      (∀ᶠ alpha in 𝓝[>] 0,
        ((dDimCutCellUpwindMatrix dims c lam alpha).map Complex.ofReal).mulVec
          (fun i ↦ v alpha i) = μ alpha • (fun i ↦ v alpha i) ∧
        v alpha c = 1) ∧
      ((fun alpha : ℝ ↦ ‖v alpha - EuclideanSpace.single c (1 : ℂ)‖) =O[𝓝[>] 0] id) := by
  have hcard : Fintype.card (dDimGrid dims) - 1 = (∏ r : Fin d, dims r) - 1 := by
    simp [dDimGrid]
  let n := (∏ r : Fin d, dims r) - 1
  let e := singleCutEquiv c hcard
  let A : ℝ → Matrix (dDimGrid dims) (dDimGrid dims) ℂ :=
    fun alpha ↦ (dDimCutCellUpwindMatrix dims c lam alpha).map Complex.ofReal
  let γ₀ : ℂ := ((dDimSummedCFL lam : ℝ) : ℂ)
  let S : Matrix.SingularBlockFamily 1 n 1 :=
    { Gamma := Matrix.scalar (Fin 1) γ₀
      R := fun _ ↦ 1
      B := fun alpha ↦ Matrix.of fun i r ↦ A alpha (e (Sum.inl i)) (e (Sum.inr r))
      C := fun alpha ↦ Matrix.of fun r i ↦ A alpha (e (Sum.inr r)) (e (Sum.inl i))
      Q := fun alpha ↦ Matrix.of fun r s ↦ A alpha (e (Sum.inr r)) (e (Sum.inr s)) }
  have hnb_ne : ∀ r : Fin d, dDimUpwindNeighbor dims c r ≠ c := by
    intro r h
    have hr := congrFun h r
    rw [dDimUpwindNeighbor_apply_same] at hr
    exact fin_sub_one_ne_self (hdims r) (c r) hr
  have hA_reindex : ∀ alpha : ℝ, (A alpha).reindex e.symm e.symm = S.matrix alpha := by
    intro alpha
    ext x y
    cases x with
    | inl i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      cases y with
      | inl j =>
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hsum0 : (∑ r : Fin d,
            if c = dDimUpwindNeighbor dims c r then lam r / alpha else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦
            ite_eq_right_iff.mpr fun h ↦ False.elim ((hnb_ne r) h.symm)
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.SingularBlockFamily.matrix_apply_inl_inl, S, γ₀, A, e, singleCutEquiv_inl,
          Matrix.map_apply, dDimCutCellUpwindMatrix_def, Matrix.of_apply, ↓reduceIte, hsum0,
          add_zero, Real.rpow_neg_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq]
        push_cast
        rw [div_eq_mul_inv]
        ring
      | inr r => rfl
    | inr r =>
      cases y with
      | inl j => rfl
      | inr s => rfl
  have hS : S.IsAsymptoticCutCell := by
    refine Matrix.SingularBlockFamily.IsAsymptoticCutCell.of_entrywise S zero_lt_one ?_ ?_ ?_ ?_ ?_
    · have hne : γ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      simpa [S, Matrix.scalar_apply] using hne
    · intro i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have ht : Filter.Tendsto (fun alpha : ℝ ↦ (alpha : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [S, Real.rpow_one] using ht
    · intro i r
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      let C_r : ℝ := ∑ s : Fin d, if e (Sum.inr r) = dDimUpwindNeighbor dims c s then lam s else 0
      refine Asymptotics.isBigO_iff.mpr ⟨|C_r|, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with alpha (hα : 0 < alpha)
      have hentry : S.B alpha 0 r = ((C_r * alpha⁻¹ : ℝ) : ℂ) := by
        simp only [S, A, e, singleCutEquiv_inl, Matrix.of_apply, Matrix.map_apply,
          dDimCutCellUpwindMatrix_def, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_c h), zero_add]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> [rw [div_eq_mul_inv]; ring]
      rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, Real.rpow_neg_one,
        Real.norm_eq_abs, abs_inv, abs_of_pos hα]
    · intro r j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      have hconst : (fun alpha : ℝ ↦ S.C alpha r 0) = fun _ ↦
          ((((if c = e (Sum.inr r) then 1 - dDimSummedCFL lam else 0) +
            ∑ s : Fin d, if c = dDimUpwindNeighbor dims (e (Sum.inr r)) s then lam s else 0) : ℝ) :
            ℂ) := by
        ext alpha
        simp only [S, A, e, singleCutEquiv_inl, Matrix.of_apply, Matrix.map_apply,
          dDimCutCellUpwindMatrix_def]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_c h)]
        rfl
      rw [hconst]
      exact isBigO_const_complex_one _
    · intro r s
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      have hconst : (fun alpha : ℝ ↦ S.Q alpha r s) = fun _ ↦
          ((((if e (Sum.inr s) = e (Sum.inr r) then 1 - dDimSummedCFL lam else 0) +
            ∑ q : Fin d,
              if e (Sum.inr s) = dDimUpwindNeighbor dims (e (Sum.inr r)) q then lam q else 0) : ℝ) :
            ℂ) := by
        ext alpha
        simp only [S, A, Matrix.of_apply, Matrix.map_apply, dDimCutCellUpwindMatrix_def]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_c h)]
      rw [hconst]
      exact isBigO_const_complex_one _
  have hR_bdd : (fun alpha : ℝ ↦ ‖S.R alpha‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_of_tendsto
      (y := ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖) tendsto_const_nhds one_ne_zero
  obtain ⟨M₀, μ, v, hM₀, hsplit, hO, hv, hv_O⟩ :=
    rank_one_localized_mode_of_perm S c e (singleCutEquiv_inl c hcard) A hA_reindex hS rfl hR_bdd
  refine ⟨M₀, μ, v, hM₀, hsplit, hO.congr' ?_ EventuallyEq.rfl, hv, ?_⟩
  · filter_upwards with alpha
    simp only [Real.rpow_neg_one, γ₀]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  · have hpow_id : (fun alpha : ℝ ↦ alpha ^ (1 : ℝ)) = id := funext Real.rpow_one
    simpa only [hpow_id] using hv_O

/-! ### Section 7: Sufficient assembled-operator conditions (`thm:characterization`) -/

/-- Singular block-matrix decomposition of an assembled `(m + n) × (m + n)` operator family `A`
with exponent `p` and leading cut-cell coefficient `Gamma`. -/
@[expose] def assembledSingularBlockFamily {m n : ℕ} (p : ℝ) (Gamma : Matrix (Fin m) (Fin m) ℂ)
    (A : ℝ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    Matrix.SingularBlockFamily m n p where
  Gamma := Gamma
  R := fun α ↦ (A α).toBlocks₁₁ + ((α ^ (-p) : ℝ) : ℂ) • Gamma
  B := fun α ↦ (A α).toBlocks₁₂
  C := fun α ↦ (A α).toBlocks₂₁
  Q := fun α ↦ (A α).toBlocks₂₂

/-- Definitional equation for `assembledSingularBlockFamily`. -/
theorem assembledSingularBlockFamily_def {m n : ℕ} (p : ℝ) (Gamma : Matrix (Fin m) (Fin m) ℂ)
    (A : ℝ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    assembledSingularBlockFamily p Gamma A =
      { Gamma := Gamma
        R := fun α ↦ (A α).toBlocks₁₁ + ((α ^ (-p) : ℝ) : ℂ) • Gamma
        B := fun α ↦ (A α).toBlocks₁₂
        C := fun α ↦ (A α).toBlocks₂₁
        Q := fun α ↦ (A α).toBlocks₂₂ } :=
  rfl

/-- The assembled singular block family reconstructs `A α` identically for every `α : ℝ`. -/
@[simp]
theorem assembledSingularBlockFamily_matrix {m n : ℕ} (p : ℝ) (Gamma : Matrix (Fin m) (Fin m) ℂ)
    (A : ℝ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (α : ℝ) :
    (assembledSingularBlockFamily p Gamma A).matrix α = A α := by
  rw [Matrix.SingularBlockFamily.matrix_def, assembledSingularBlockFamily_def]
  have h11 : -((α ^ (-p) : ℝ) : ℂ) • Gamma + ((A α).toBlocks₁₁ + ((α ^ (-p) : ℝ) : ℂ) • Gamma) =
      (A α).toBlocks₁₁ := by
    ext i j
    simp
  dsimp only
  rw [h11, Matrix.fromBlocks_toBlocks]

/-- Sufficient assembled-operator block conditions ensuring `IsAsymptoticCutCell`: if
`α ^ p • (A α).toBlocks₁₁ → -Gamma` with `Gamma.det ≠ 0`, `‖(A α).toBlocks₁₂‖ = O(α ^ (-p))`, and
`‖(A α).toBlocks₂₁‖ + ‖(A α).toBlocks₂₂‖ = O(1)`, then
`(assembledSingularBlockFamily p Gamma A).IsAsymptoticCutCell`. -/
theorem assembledOperator_isAsymptoticCutCell {m n : ℕ} {p : ℝ} (hp : 0 < p)
    {Gamma : Matrix (Fin m) (Fin m) ℂ} (hGamma : Gamma.det ≠ 0)
    {A : ℝ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ}
    (hJJ : Filter.Tendsto (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) • (A α).toBlocks₁₁) (𝓝[>] 0) (𝓝 (-Gamma)))
    (hB : (fun α : ℝ ↦ ‖(A α).toBlocks₁₂‖) =O[𝓝[>] 0] (fun α ↦ α ^ (-p)))
    (hCQ : (fun α : ℝ ↦ ‖(A α).toBlocks₂₁‖ + ‖(A α).toBlocks₂₂‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (assembledSingularBlockFamily p Gamma A).IsAsymptoticCutCell := by
  refine ⟨hp, hGamma, ?_, hB, ?_, ?_⟩
  · have ht0 : Filter.Tendsto
        (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) • (A α).toBlocks₁₁ + Gamma) (𝓝[>] 0) (𝓝 0) := by
      simpa using hJJ.add (tendsto_const_nhds (x := Gamma))
    have htR : Filter.Tendsto
        (fun α : ℝ ↦
          ((α ^ p : ℝ) : ℂ) • ((A α).toBlocks₁₁ + ((α ^ (-p) : ℝ) : ℂ) • Gamma))
        (𝓝[>] 0) (𝓝 0) := by
      refine ht0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [smul_add, smul_smul, Matrix.SingularBlockFamily.complex_rpow_mul_neg_rpow hα p, one_smul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp htR
  · have hle : (fun α : ℝ ↦ ‖(A α).toBlocks₂₁‖) =O[𝓝[>] 0]
        (fun α : ℝ ↦ ‖(A α).toBlocks₂₁‖ + ‖(A α).toBlocks₂₂‖) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards with α
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    exact hle.trans hCQ
  · have hle : (fun α : ℝ ↦ ‖(A α).toBlocks₂₂‖) =O[𝓝[>] 0]
        (fun α : ℝ ↦ ‖(A α).toBlocks₂₁‖ + ‖(A α).toBlocks₂₂‖) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards with α
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), one_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
    exact hle.trans hCQ

/-! ### Section 8: One-dimensional bounded-flux schemes (`thm:gamma_formula`) -/

/-- Assembled one-dimensional one-cut-cell linearized bounded-flux update operator on `N` cells
with cut cell `c` of width `alpha * h`, step ratio `ratio`, linearized adjacent face flux
coefficients `β_plus, β_minus : ℝ → Fin N → ℝ`, and regular-row entries `A_reg`. -/
@[expose] def boundedFluxMatrix (N : ℕ) (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (A_reg : ℝ → Fin N → Fin N → ℝ) (alpha : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = c then
      (if j = c then 1 else 0) - (ratio / alpha) * (β_plus alpha j - β_minus alpha j)
    else
      A_reg alpha i j

/-- Definitional equation for `boundedFluxMatrix`. -/
theorem boundedFluxMatrix_def (N : ℕ) (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (A_reg : ℝ → Fin N → Fin N → ℝ) (alpha : ℝ) :
    boundedFluxMatrix N c ratio β_plus β_minus A_reg alpha =
      Matrix.of fun i j ↦
        if i = c then
          (if j = c then 1 else 0) - (ratio / alpha) * (β_plus alpha j - β_minus alpha j)
        else
          A_reg alpha i j :=
  rfl

@[simp]
theorem boundedFluxMatrix_apply_cut (N : ℕ) (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (A_reg : ℝ → Fin N → Fin N → ℝ) (alpha : ℝ) (j : Fin N) :
    boundedFluxMatrix N c ratio β_plus β_minus A_reg alpha c j =
      (if j = c then 1 else 0) - (ratio / alpha) * (β_plus alpha j - β_minus alpha j) := by
  simp [boundedFluxMatrix_def]

@[simp]
theorem boundedFluxMatrix_apply_regular (N : ℕ) (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (A_reg : ℝ → Fin N → Fin N → ℝ) (alpha : ℝ)
    {i : Fin N} (hi : i ≠ c) (j : Fin N) :
    boundedFluxMatrix N c ratio β_plus β_minus A_reg alpha i j = A_reg alpha i j := by
  simp [boundedFluxMatrix_def, hi]

/-- Cut-cell row update formula in terms of the right and left linearized numerical fluxes. -/
theorem boundedFluxMatrix_mulVec_cut (N : ℕ) (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (A_reg : ℝ → Fin N → Fin N → ℝ) (alpha : ℝ)
    (U : Fin N → ℝ) :
    (boundedFluxMatrix N c ratio β_plus β_minus A_reg alpha).mulVec U c =
      U c - (ratio / alpha) *
        ((∑ j : Fin N, β_plus alpha j * U j) - (∑ j : Fin N, β_minus alpha j * U j)) := by
  simp only [Matrix.mulVec, dotProduct, boundedFluxMatrix_apply_cut, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dimensionless linearized cut-cell diagonal flux difference
`g_α = ratio * (β_plus α c - β_minus α c)`. -/
@[expose] def cutCellFluxDiffCoeff {N : ℕ} (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (alpha : ℝ) : ℝ :=
  ratio * (β_plus alpha c - β_minus alpha c)

/-- Definitional equation for `cutCellFluxDiffCoeff`. -/
theorem cutCellFluxDiffCoeff_def {N : ℕ} (c : Fin N) (ratio : ℝ)
    (β_plus β_minus : ℝ → Fin N → ℝ) (alpha : ℝ) :
    cutCellFluxDiffCoeff c ratio β_plus β_minus alpha =
      ratio * (β_plus alpha c - β_minus alpha c) :=
  rfl

/-- Leading cut-cell coefficient and unbounded spectral scaling for one-dimensional bounded-flux
schemes: when `β_plus`, `β_minus`, and regular rows `A_reg` are `O(1)` and
`cutCellFluxDiffCoeff c ratio β_plus β_minus α = Γ₀ + O(α)` with `Γ₀ ≠ 0`, the assembled operator
satisfies `IsAsymptoticCutCell` with `m = 1`, `p = 1`, scalar leading block `Γ₀`, bounded `R_α`,
and unique unbounded eigenvalue `-Γ₀ / α + O(1)`. -/
theorem bounded_flux_isAsymptoticCutCell_and_spectrum {N : ℕ} (c : Fin N)
    (ratio : ℝ) {β_plus β_minus : ℝ → Fin N → ℝ} {A_reg : ℝ → Fin N → Fin N → ℝ}
    (hβ_plus : ∀ j : Fin N, (fun α : ℝ ↦ β_plus α j) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    (hβ_minus : ∀ j : Fin N, (fun α : ℝ ↦ β_minus α j) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    (hA_reg : ∀ i : Fin N, i ≠ c → ∀ j : Fin N,
      (fun α : ℝ ↦ A_reg α i j) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    {Γ₀ : ℝ} (hg : (fun α : ℝ ↦ cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀) =O[𝓝[>] 0] id)
    (hΓ₀ : Γ₀ ≠ 0) :
    ∃ (e : (Fin 1 ⊕ Fin (N - 1)) ≃ Fin N) (S : Matrix.SingularBlockFamily 1 (N - 1) 1),
      e (Sum.inl 0) = c ∧
      S.Gamma = Matrix.of (fun _ _ ↦ (Γ₀ : ℂ)) ∧
      (∀ α : ℝ,
        ((boundedFluxMatrix N c ratio β_plus β_minus A_reg α).map Complex.ofReal).reindex
          e.symm e.symm = S.matrix α) ∧
      S.IsAsymptoticCutCell ∧
      ((fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) ∧
      ∃ (M₀ : ℝ) (μ : ℝ → ℂ), 0 < M₀ ∧
        (∀ᶠ α in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
          ((boundedFluxMatrix N c ratio β_plus β_minus A_reg α).map Complex.ofReal).charpoly.roots =
            {μ α} + ρ_rem ∧
          ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
        ((fun α : ℝ ↦ μ α + ((Γ₀ / α : ℝ) : ℂ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  have hcard : Fintype.card (Fin N) - 1 = N - 1 := by simp
  let e := singleCutEquiv c hcard
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun α ↦ (boundedFluxMatrix N c ratio β_plus β_minus A_reg α).map Complex.ofReal
  let r_diag : ℝ → ℝ := fun α ↦
    1 - (ratio / α) * (β_plus α c - β_minus α c) + α⁻¹ * Γ₀
  let S : Matrix.SingularBlockFamily 1 (N - 1) 1 :=
    { Gamma := Matrix.of fun _ _ ↦ (Γ₀ : ℂ)
      R := fun α ↦ Matrix.of fun _ _ ↦ (r_diag α : ℂ)
      B := fun α ↦ Matrix.of fun i r ↦ A α (e (Sum.inl i)) (e (Sum.inr r))
      C := fun α ↦ Matrix.of fun r i ↦ A α (e (Sum.inr r)) (e (Sum.inl i))
      Q := fun α ↦ Matrix.of fun r s ↦ A α (e (Sum.inr r)) (e (Sum.inr s)) }
  have hA_reindex : ∀ α : ℝ, (A α).reindex e.symm e.symm = S.matrix α := by
    intro α
    ext x y
    cases x with
    | inl i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      cases y with
      | inl j =>
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.SingularBlockFamily.matrix_apply_inl_inl, S, A, e, singleCutEquiv_inl,
          Matrix.map_apply, boundedFluxMatrix_apply_cut, ↓reduceIte, Matrix.of_apply,
          Real.rpow_neg_one, r_diag]
        push_cast
        ring
      | inr r => rfl
    | inr r =>
      cases y with
      | inl j => rfl
      | inr s => rfl
  obtain ⟨Cg, hCg_ev⟩ := hg.bound
  have hr_diag_O : (fun α : ℝ ↦ (r_diag α : ℂ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1 + max Cg 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hCg_ev] with α (hα : 0 < α) hCg
    have hid : r_diag α = 1 - (cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀) / α := by
      simp only [r_diag, cutCellFluxDiffCoeff_def]
      field_simp [hα.ne']
      ring
    rw [hid, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one]
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hα] at hCg
    have hdiv_le : |cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀| / α ≤ max Cg 0 := by
      rw [div_le_iff₀ hα]
      exact hCg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hα.le)
    calc |1 - (cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀) / α|
        ≤ |1| + |(cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀) / α| := abs_sub _ _
      _ = 1 + |cutCellFluxDiffCoeff c ratio β_plus β_minus α - Γ₀| / α := by
          rw [abs_one, abs_div, abs_of_pos hα]
      _ ≤ 1 + max Cg 0 := by linarith
  have hS : S.IsAsymptoticCutCell := by
    refine Matrix.SingularBlockFamily.IsAsymptoticCutCell.of_entrywise S zero_lt_one ?_ ?_ ?_ ?_ ?_
    · have hne : (Γ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ₀
      simpa [S, Matrix.det_fin_one] using hne
    · intro i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain ⟨Cr, hCr_ev⟩ := hr_diag_O.bound
      have ht : Filter.Tendsto (fun α : ℝ ↦ ((α ^ (1 : ℝ) : ℝ) : ℂ) * S.R α 0 0) (𝓝[>] 0)
          (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := ε / (max Cr 1 + 1)
        have hδ : 0 < δ := div_pos hε (by positivity)
        filter_upwards [Ioo_mem_nhdsGT hδ, hCr_ev] with α ⟨hα0, hαδ⟩ hCr
        rw [dist_zero_right, norm_mul, Matrix.SingularBlockFamily.norm_complex_rpow hα0 1,
          Real.rpow_one]
        rw [Real.norm_of_nonneg zero_le_one, mul_one] at hCr
        have h1 : ‖S.R α 0 0‖ ≤ max Cr 1 := hCr.trans (le_max_left _ _)
        calc α * ‖S.R α 0 0‖ ≤ α * (max Cr 1) := mul_le_mul_of_nonneg_left h1 hα0.le
          _ < δ * (max Cr 1 + 1) := by nlinarith [le_max_right Cr 1]
          _ = ε := div_mul_cancel₀ ε (by positivity)
      exact ht
    · intro i r
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      have hdiff_O : (fun α : ℝ ↦ β_plus α (e (Sum.inr r)) - β_minus α (e (Sum.inr r))) =O[𝓝[>] 0]
          (fun _ ↦ (1 : ℝ)) :=
        (hβ_plus (e (Sum.inr r))).sub (hβ_minus (e (Sum.inr r)))
      obtain ⟨Cb, hCb_ev⟩ := hdiff_O.bound
      refine Asymptotics.isBigO_iff.mpr ⟨|ratio| * max Cb 0, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hCb_ev] with α (hα : 0 < α) hCb
      have hentry : S.B α 0 r =
          ((-(ratio / α * (β_plus α (e (Sum.inr r)) - β_minus α (e (Sum.inr r)))) : ℝ) : ℂ) := by
        simp only [S, A, e, singleCutEquiv_inl, Matrix.of_apply, Matrix.map_apply,
          boundedFluxMatrix_apply_cut]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_c h), zero_sub]
      rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_of_pos hα,
        Real.rpow_neg_one, Real.norm_eq_abs, abs_inv, abs_of_pos hα]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hCb
      have hCb' : |β_plus α (e (Sum.inr r)) - β_minus α (e (Sum.inr r))| ≤ max Cb 0 :=
        hCb.trans (le_max_left _ _)
      calc |ratio| / α * |β_plus α (e (Sum.inr r)) - β_minus α (e (Sum.inr r))|
          ≤ |ratio| / α * max Cb 0 :=
            mul_le_mul_of_nonneg_left hCb' (div_nonneg (abs_nonneg _) hα.le)
        _ = |ratio| * max Cb 0 * α⁻¹ := by rw [div_eq_mul_inv]; ring
    · intro r j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      have hC_eq : (fun α : ℝ ↦ S.C α r 0) =
          fun α ↦ (A_reg α (e (Sum.inr r)) c : ℂ) := by
        ext α
        simp [S, A, e, singleCutEquiv_inl, hne_c]
      rw [hC_eq]
      obtain ⟨Ca, hCa⟩ := (hA_reg (e (Sum.inr r)) hne_c c).bound
      exact Asymptotics.isBigO_iff.mpr ⟨Ca, hCa.mono fun α h ↦ by simpa using h⟩
    · intro r s
      have hne_c : e (Sum.inr r) ≠ c := singleCutEquiv_inr_ne c hcard r
      have hQ_eq : (fun α : ℝ ↦ S.Q α r s) =
          fun α ↦ (A_reg α (e (Sum.inr r)) (e (Sum.inr s)) : ℂ) := by
        ext α
        simp [S, A, hne_c]
      rw [hQ_eq]
      obtain ⟨Ca, hCa⟩ := (hA_reg (e (Sum.inr r)) hne_c (e (Sum.inr s))).bound
      exact Asymptotics.isBigO_iff.mpr ⟨Ca, hCa.mono fun α h ↦ by simpa using h⟩
  have hR_bdd : (fun α : ℝ ↦ ‖S.R α‖) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    have hR_smul : ∀ α : ℝ, S.R α = (r_diag α : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      intro α
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [S]
    obtain ⟨Cr, hCr⟩ := hr_diag_O.bound
    refine Asymptotics.isBigO_iff.mpr ⟨max Cr 0 * ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖, ?_⟩
    filter_upwards [hCr] with α hα
    rw [hR_smul α, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg zero_le_one, mul_one]
    rw [Real.norm_of_nonneg zero_le_one, mul_one] at hα
    exact mul_le_mul_of_nonneg_right (hα.trans (le_max_left _ _)) (norm_nonneg _)
  have hGamma_scalar : S.Gamma = Matrix.scalar (Fin 1) (Γ₀ : ℂ) := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [S, Matrix.scalar_apply]
  obtain ⟨M₀, μ, _, hM₀, hsplit, hO, _, _⟩ :=
    rank_one_localized_mode_of_perm S c e (singleCutEquiv_inl c hcard) A hA_reindex hS
      hGamma_scalar hR_bdd
  refine ⟨e, S, singleCutEquiv_inl c hcard, rfl, hA_reindex, hS, hR_bdd, M₀, μ, hM₀, hsplit, ?_⟩
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards with α
  simp only [Real.rpow_neg_one]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-- For positive-speed first-order upwind (`β_plus _ j = if j = c then a else 0`,
`β_minus _ j = if j = c - 1 then a else 0`), the cut-cell diagonal flux difference `g_α` equals the
background CFL `a * ratio`. -/
theorem cutCellFluxDiffCoeff_upwind {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    (a ratio alpha : ℝ) :
    cutCellFluxDiffCoeff c ratio (fun _ j ↦ if j = c then a else 0)
      (fun _ j ↦ if j = c - 1 then a else 0) alpha = a * ratio := by
  have hne : c ≠ c - 1 := (fin_sub_one_ne_self hN c).symm
  simp only [cutCellFluxDiffCoeff_def, ↓reduceIte]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), sub_zero, mul_comm]

/-- Positive-speed first-order upwind specialization: `boundedFluxMatrix` with upwind face fluxes
and `backgroundUpwindMatrix` regular rows coincides identically with `cutCellUpwindMatrix`. -/
theorem boundedFluxMatrix_upwind_eq_cutCellUpwindMatrix {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (c : Fin N) (a ratio alpha : ℝ) :
    boundedFluxMatrix N c ratio (fun _ j ↦ if j = c then a else 0)
      (fun _ j ↦ if j = c - 1 then a else 0)
      (fun _ i j ↦ backgroundUpwindMatrix N (a * ratio) i j) alpha =
      cutCellUpwindMatrix N c alpha (a * ratio) := by
  have hne : c - 1 ≠ c := fin_sub_one_ne_self hN c
  ext i j
  by_cases hi : i = c
  · rw [hi, boundedFluxMatrix_apply_cut, cutCellUpwindMatrix_apply]
    simp only [↓reduceIte]
    split_ifs with hjc hjm
    · exact False.elim (hne (hjm.symm.trans hjc))
    · simp only [div_eq_mul_inv]; ring
    · simp only [div_eq_mul_inv]; ring
    · ring
  · rw [boundedFluxMatrix_apply_regular _ _ _ _ _ _ _ hi, cutCellUpwindMatrix_apply,
      backgroundUpwindMatrix_apply]
    simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]

/-! ### Section 9: Concrete non-vacuity witnesses -/

/-- Concrete 6-cell benchmark with `m = 2` non-adjacent cut cells `j = ![0, 2]`, volume-scale
factors `θ = ![1, 2]`, and background CFL `lam = 1 / 2`, exhibiting two unbounded eigenvalue
branches `-1 / (2 * alpha) + O(1)` and `-1 / (4 * alpha) + O(1)` and `O(alpha)` projector
convergence onto `span {e_0, e_2}`. -/
theorem concrete_two_cut_six_cell :
    let j : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
    let θ : Fin 2 → ℝ := ![1, 2]
    (∃ (M₀ : ℝ) (μ : ℝ → Fin 2 → ℂ), 0 < M₀ ∧
      (∀ᶠ alpha in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        ((multiCutUpwindMatrix 6 j θ (1 / 2) alpha).map Complex.ofReal).charpoly.roots =
          Multiset.ofList (List.ofFn (μ alpha)) + ρ_rem ∧
        ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ((fun alpha : ℝ ↦ μ alpha 0 + (((1 / (2 * alpha)) : ℝ) : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ))) ∧
      ((fun alpha : ℝ ↦ μ alpha 1 + (((1 / (4 * alpha)) : ℝ) : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ)))) ∧
    (∃ r : ℝ, 0 < r ∧
      (∀ᶠ alpha in 𝓝[>] 0,
        Module.finrank ℂ
          (Matrix.unboundedRieszSubspace
            ((multiCutUpwindMatrix 6 j θ (1 / 2) alpha).map Complex.ofReal) (r * alpha⁻¹)) = 2) ∧
      ((fun alpha : ℝ ↦
        ‖(Matrix.unboundedRieszSubspace
            ((multiCutUpwindMatrix 6 j θ (1 / 2) alpha).map Complex.ofReal)
            (r * alpha⁻¹)).starProjection -
          (Submodule.span ℂ
            (Set.range fun k : Fin 2 ↦ EuclideanSpace.single (j k) (1 : ℂ))).starProjection‖)
        =O[𝓝[>] 0] id)) := by
  let j : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
  let θ : Fin 2 → ℝ := ![1, 2]
  have hsep : AreNonAdjacentCutCells j := by
    rw [areNonAdjacentCutCells_iff]
    rintro k ⟨l, hl⟩
    fin_cases k <;> fin_cases l <;> revert hl <;> decide
  have hθ : ∀ k : Fin 2, (1 : ℝ) ≤ θ k ∧ θ k ≤ 2 := by
    intro k
    fin_cases k <;> simp [θ]
  obtain ⟨⟨M₀, μ, hM₀, hsplit, hO⟩, ⟨r, _, hr_pos, _, _, hfin, hproj⟩⟩ :=
    multi_cut_separated_spectrum_and_subspace j hsep
      (by norm_num : (0 : ℝ) < 1) hθ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨⟨M₀, μ, hM₀, hsplit, ?_, ?_⟩, ⟨r, hr_pos, hfin, hproj⟩⟩
  · refine (hO 0).congr' ?_ EventuallyEq.rfl
    filter_upwards with alpha
    simp only [θ, Matrix.cons_val_zero]
    push_cast
    ring
  · refine (hO 1).congr' ?_ EventuallyEq.rfl
    filter_upwards with alpha
    simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring

/-- Concrete `2`-dimensional `3 × 3` periodic grid benchmark with cut cell `c = (0, 0)` and
directional CFL numbers `lam = ![1 / 4, 1 / 3]` (`λ_Σ = 7 / 12`), exhibiting a unique unbounded
eigenvalue `-7 / (12 * alpha) + O(1)` and a normalized localized eigenvector `v_alpha`. -/
theorem concrete_two_dim_cut_cell :
    let dims : Fin 2 → ℕ := ![3, 3]
    have : ∀ r : Fin 2, NeZero (dims r) := fun r ↦ by fin_cases r <;> exact ⟨by decide⟩
    let c : dDimGrid dims := fun _ ↦ 0
    let lam : Fin 2 → ℝ := ![1 / 4, 1 / 3]
    ∃ (M₀ : ℝ) (μ : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ (dDimGrid dims)), 0 < M₀ ∧
      (∀ᶠ alpha in 𝓝[>] 0, ∃ ρ_rem : Multiset ℂ,
        ((dDimCutCellUpwindMatrix dims c lam alpha).map Complex.ofReal).charpoly.roots =
          {μ alpha} + ρ_rem ∧
        ∀ z ∈ ρ_rem, ‖z‖ ≤ M₀) ∧
      ((fun alpha : ℝ ↦ μ alpha + (((7 / (12 * alpha)) : ℝ) : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ))) ∧
      (∀ᶠ alpha in 𝓝[>] 0,
        ((dDimCutCellUpwindMatrix dims c lam alpha).map Complex.ofReal).mulVec
          (fun i ↦ v alpha i) = μ alpha • (fun i ↦ v alpha i) ∧
        v alpha c = 1) ∧
      ((fun alpha : ℝ ↦ ‖v alpha - EuclideanSpace.single c (1 : ℂ)‖) =O[𝓝[>] 0] id) := by
  let dims : Fin 2 → ℕ := ![3, 3]
  have hinst : ∀ r : Fin 2, NeZero (dims r) := fun r ↦ by fin_cases r <;> exact ⟨by decide⟩
  let c : dDimGrid dims := fun _ ↦ 0
  let lam : Fin 2 → ℝ := ![1 / 4, 1 / 3]
  have hdims : ∀ r : Fin 2, 2 ≤ dims r := fun r ↦ by fin_cases r <;> decide
  have hsum : dDimSummedCFL lam = 7 / 12 := by
    rw [dDimSummedCFL_def, Fin.sum_univ_two]
    simp [lam]
    norm_num
  have hlam : 0 < dDimSummedCFL lam := by linarith
  obtain ⟨M₀, μ, v, hM₀, hsplit, hO, hv, hv_O⟩ :=
    @ddim_cut_cell_localized_mode 2 dims hinst hdims c lam hlam
  refine ⟨M₀, μ, v, hM₀, hsplit, hO.congr' ?_ EventuallyEq.rfl, hv, hv_O⟩
  filter_upwards with alpha
  rw [hsum]
  push_cast
  ring

end Papers.arxiv_2607_28808
