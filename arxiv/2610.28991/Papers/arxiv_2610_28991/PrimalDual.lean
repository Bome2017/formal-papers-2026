module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28991.PrimalDualCone
public import Papers.arxiv_2610_28991.Sensitivity
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Matrix.PosDef

/-!
# Schur Complements and Optimal RDP Covariance Calibrations

This module formalizes the Schur complement characterizations and finite-domain Rényi differential
privacy (RDP) calibration theorems of Section 5 (`\label{sec:primal-dual}`) of
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordinary, generalized, and rank-one Schur complement characterizations**:
   - Rank-one Loewner characterization `blockF_posSemidef_iff_sub_vecMulVec` and
     `blockF_posSemidef_iff_vecMulVec_le`, positive-definite Mahalanobis equivalence
     `blockF_posSemidef_iff_mahalanobis_le`, and singular Moore–Penrose pseudoinverse equivalence
     `blockF_posSemidef_iff_mem_range_and_pseudoInverse_le`, together with `PrimalFeasible`
     corollaries for $\eta > 0$, $\eta = 0$, and rank-one outer products.
2. **Fixed-query and uniform-query RDP SDP instantiations**:
   - Exact $m(m - 1)$ two-record SDP equivalence
     `primalFeasible_offDiag_twoPointShift_iff_isRenyiDP` and optimal calibration
     `exists_optimal_covariance_twoPointShift_rdp` for a fixed query $g$.
   - Uniform-query SDP equivalence `primalFeasible_offDiag_sub_iff_forall_isRenyiDP` and optimal
     calibration `exists_optimal_covariance_uniform_rdp` across all queries $g \in \mathbb{R}^d$.

## Main declarations

* `Papers.«arxiv-2610.28991».blockF_posSemidef_iff_sub_vecMulVec`,
  `Papers.«arxiv-2610.28991».blockF_posSemidef_iff_vecMulVec_le`,
  `Papers.«arxiv-2610.28991».blockF_posSemidef_iff_mahalanobis_le`,
  `Papers.«arxiv-2610.28991».blockF_posSemidef_iff_mem_range_and_pseudoInverse_le`.
* `Papers.«arxiv-2610.28991».primalFeasible_iff_mahalanobis_le`,
  `Papers.«arxiv-2610.28991».primalFeasible_zero_iff_mem_range_and_pseudoInverse_le`,
  `Papers.«arxiv-2610.28991».primalFeasible_iff_sub_vecMulVec`.
* `Papers.«arxiv-2610.28991».primalFeasible_offDiag_twoPointShift_iff_isRenyiDP`,
  `Papers.«arxiv-2610.28991».exists_optimal_covariance_twoPointShift_rdp`,
  `Papers.«arxiv-2610.28991».primalFeasible_offDiag_sub_iff_forall_isRenyiDP`,
  `Papers.«arxiv-2610.28991».exists_optimal_covariance_uniform_rdp`.

## Source correspondence

* Section 5 (`\label{sec:primal-dual}`, `\label{eq:primal}`):
  `blockF_posSemidef_iff_sub_vecMulVec`, `blockF_posSemidef_iff_vecMulVec_le`,
  `blockF_posSemidef_iff_mahalanobis_le`, `blockF_posSemidef_iff_mem_range_and_pseudoInverse_le`,
  `primalFeasible_iff_mahalanobis_le`, `primalFeasible_zero_iff_mem_range_and_pseudoInverse_le`,
  `primalFeasible_iff_sub_vecMulVec`.
* Finite-domain SDP instantiations (`\label{thm:twopoint}`, `\label{cor:allqueries}`,
  `\label{thm:dual}`): `primalFeasible_offDiag_twoPointShift_iff_isRenyiDP`,
  `exists_optimal_covariance_twoPointShift_rdp`, `primalFeasible_offDiag_sub_iff_forall_isRenyiDP`,
  `exists_optimal_covariance_uniform_rdp`.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_28991

/-! ### 1. Ordinary and generalized Schur complement characterizations -/

section SchurComplements

variable {d : ℕ}

private lemma toEuclideanLin_shiftCol (s : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ Unit) :
    (shiftCol s).toEuclideanLin u = u.ofLp () • s := by
  ext i
  rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) (shiftCol s) u]
  simp [Matrix.mulVec, mul_comm]

private lemma scalarUnitMatrix_eq_smul_one (c : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ c) = c • (1 : Matrix Unit Unit ℝ) := by
  ext ⟨⟩ ⟨⟩
  simp

private lemma scalarUnitMatrix_posDef {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Unit ↦ c).PosDef := by
  rw [scalarUnitMatrix_eq_smul_one]
  exact Matrix.PosDef.one.smul hc

private lemma scalarUnitMatrix_posSemidef_iff (c : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ c).PosSemidef ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.diag_nonneg (i := ()), fun hc ↦ ?_⟩
  rw [scalarUnitMatrix_eq_smul_one]
  exact Matrix.PosSemidef.one.smul hc

private lemma transpose_shiftCol_mul_mul_shiftCol (s : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (shiftCol s)ᵀ * M * shiftCol s = Matrix.of fun _ _ ↦ ⟪s, M.toEuclideanLin s⟫ := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftCol_apply, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toLpLin (p := 2) (q := 2) M s, Matrix.toLin'_apply, dotProduct, Matrix.mulVec]
  calc ∑ i : Fin d, (∑ j : Fin d, s.ofLp j * M j i) * s.ofLp i
    _ = ∑ i : Fin d, ∑ j : Fin d, s.ofLp j * (M j i * s.ofLp i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin d, s.ofLp j * ∑ i : Fin d, M j i * s.ofLp i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin d, (∑ i : Fin d, M j i * s.ofLp i) * s.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma range_shiftCol_le_iff (s : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.range (shiftCol s).toEuclideanLin ≤ LinearMap.range S.toEuclideanLin ↔
      s ∈ LinearMap.range S.toEuclideanLin := by
  refine ⟨fun h ↦ h ⟨WithLp.toLp 2 fun _ ↦ 1, ?_⟩, ?_⟩
  · simpa using toEuclideanLin_shiftCol s (WithLp.toLp 2 fun _ ↦ 1)
  · rintro h _ ⟨u, rfl⟩
    rw [toEuclideanLin_shiftCol]
    exact Submodule.smul_mem _ _ h

/-- Rank-one Loewner characterization of the primal block constraint when `0 < ρ`:
`blockF ρ s S` is positive semidefinite iff $S - \rho^{-1} s s^{\mathsf{T}} \succeq 0$. -/
theorem blockF_posSemidef_iff_sub_vecMulVec {ρ : ℝ} (hρ : 0 < ρ)
    (s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    (blockF ρ s S).PosSemidef ↔
      (S - ρ⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp).PosSemidef := by
  set D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ρ
  have hD : D.PosDef := scalarUnitMatrix_posDef hρ
  have hker : shiftCol s * (1 - D * D.hermitianPseudoInverse) = 0 := by
    rw [Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef hD, Matrix.mul_zero]
  have hDinv : D.hermitianPseudoInverse = ρ⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hD]
    refine Matrix.inv_eq_right_inv ?_
    rw [show D = ρ • (1 : Matrix Unit Unit ℝ) from scalarUnitMatrix_eq_smul_one ρ]
    simp [hρ.ne']
  have hschur : shiftCol s * D.hermitianPseudoInverse * (shiftCol s)ᵀ =
      ρ⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp := by
    rw [hDinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      shiftCol_mul_transpose_eq_vecMulVec]
  rw [blockF_def, show (Matrix.of fun _ _ : Unit ↦ ρ) = D from rfl,
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
  simp only [hD.posSemidef, hker, hschur, true_and]

open scoped MatrixOrder in
/-- Loewner-order form of `blockF_posSemidef_iff_sub_vecMulVec` for `0 < ρ`:
`(blockF ρ s S).PosSemidef` iff `ρ⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp ≤ S`. -/
theorem blockF_posSemidef_iff_vecMulVec_le {ρ : ℝ} (hρ : 0 < ρ)
    (s : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    (blockF ρ s S).PosSemidef ↔ ρ⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp ≤ S := by
  rw [blockF_posSemidef_iff_sub_vecMulVec hρ, Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]

/-- Ordinary Schur complement characterization when `S` is positive definite:
`(blockF ρ s S).PosSemidef` iff $\langle s, S^{-1} s \rangle \le \rho$. -/
theorem blockF_posSemidef_iff_mahalanobis_le (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (blockF ρ s S).PosSemidef ↔ ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ ρ := by
  rw [blockF_def, Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁]
  have hker := Matrix.one_sub_mul_hermitianPseudoInverse_mul_of_posDef hS (shiftCol s)
  have hpinv := Matrix.hermitianPseudoInverse_of_posDef hS
  have hquad : (Matrix.of fun _ _ : Unit ↦ ρ) -
      (shiftCol s)ᵀ * S.hermitianPseudoInverse * shiftCol s =
      Matrix.of fun _ _ : Unit ↦ ρ - ⟪s, S⁻¹.toEuclideanLin s⟫ := by
    rw [hpinv, transpose_shiftCol_mul_mul_shiftCol]
    ext ⟨⟩ ⟨⟩
    simp
  simp only [hS.posSemidef, hker, hquad, scalarUnitMatrix_posSemidef_iff, sub_nonneg, true_and]

/-- Albert generalized Schur complement characterization when `S` is positive semidefinite:
`(blockF ρ s S).PosSemidef` iff $s \in \mathrm{range}(S)$ and
$\langle s, S^{\dagger} s \rangle \le \rho$. -/
theorem blockF_posSemidef_iff_mem_range_and_pseudoInverse_le (ρ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (blockF ρ s S).PosSemidef ↔
      s ∈ LinearMap.range S.toEuclideanLin ∧
        ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫ ≤ ρ := by
  rw [blockF_def, Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁]
  have hcov : S.hermitianPseudoInverse = S.covariancePseudoInverse := by
    rw [Matrix.covariancePseudoInverse_of_posSemidef hS, Matrix.hermitianPseudoInverse_def]
  have hrange : (1 - S * S.hermitianPseudoInverse) * shiftCol s = 0 ↔
      s ∈ LinearMap.range S.toEuclideanLin := by
    rw [← Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hS.isHermitian, range_shiftCol_le_iff]
  have hquad : (Matrix.of fun _ _ : Unit ↦ ρ) -
      (shiftCol s)ᵀ * S.hermitianPseudoInverse * shiftCol s =
      Matrix.of fun _ _ : Unit ↦ ρ - ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫ := by
    rw [hcov, transpose_shiftCol_mul_mul_shiftCol]
    ext ⟨⟩ ⟨⟩
    simp
  simp only [hS, hrange, hquad, scalarUnitMatrix_posSemidef_iff, sub_nonneg, true_and]

/-- When $\eta > 0$, `PrimalFeasible` is equivalent to $S - \eta I \succeq 0$ and the ordinary
Mahalanobis bounds $\langle s_j, S^{-1} s_j \rangle \le \rho$. -/
theorem primalFeasible_iff_mahalanobis_le {ι : Type*} {ρ η : ℝ} (hη : 0 < η)
    (s : ι → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible ρ η s S ↔
      (S - η • 1).PosSemidef ∧ ∀ j, ⟪s j, S⁻¹.toEuclideanLin (s j)⟫ ≤ ρ := by
  rw [primalFeasible_iff]
  refine ⟨fun ⟨hS, hF⟩ ↦ ⟨hS, fun j ↦ ?_⟩, fun ⟨hS, hF⟩ ↦ ⟨hS, fun j ↦ ?_⟩⟩
  · have hSdef : S.PosDef := (primalFeasible_iff ρ η s S |>.mpr ⟨hS, hF⟩).posDef hη
    exact (blockF_posSemidef_iff_mahalanobis_le ρ (s j) hSdef).mp (hF j)
  · have hSdef : S.PosDef :=
      (sub_add_cancel S (η • 1)).symm ▸
        Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul hη)
    exact (blockF_posSemidef_iff_mahalanobis_le ρ (s j) hSdef).mpr (hF j)

/-- When $\eta = 0$, `PrimalFeasible` is equivalent to $S \succeq 0$ together with the generalized
Schur conditions $s_j \in \mathrm{range}(S)$ and $\langle s_j, S^\dagger s_j \rangle \le \rho$. -/
theorem primalFeasible_zero_iff_mem_range_and_pseudoInverse_le {ι : Type*} (ρ : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible ρ 0 s S ↔
      S.PosSemidef ∧ ∀ j,
        s j ∈ LinearMap.range S.toEuclideanLin ∧
        ⟪s j, S.covariancePseudoInverse.toEuclideanLin (s j)⟫ ≤ ρ := by
  rw [primalFeasible_iff, zero_smul, sub_zero]
  refine ⟨fun ⟨hS, hF⟩ ↦ ⟨hS, fun j ↦ ?_⟩, fun ⟨hS, hF⟩ ↦ ⟨hS, fun j ↦ ?_⟩⟩
  · exact (blockF_posSemidef_iff_mem_range_and_pseudoInverse_le ρ (s j) hS).mp (hF j)
  · exact (blockF_posSemidef_iff_mem_range_and_pseudoInverse_le ρ (s j) hS).mpr (hF j)

/-- When $\rho > 0$, `PrimalFeasible` is equivalent to $S - \eta I \succeq 0$ and
$S - \rho^{-1} s_j s_j^{\mathsf{T}} \succeq 0$ for all $j$. -/
theorem primalFeasible_iff_sub_vecMulVec {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ)
    (s : ι → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible ρ η s S ↔
      (S - η • 1).PosSemidef ∧
        ∀ j, (S - ρ⁻¹ • Matrix.vecMulVec (s j).ofLp (s j).ofLp).PosSemidef := by
  rw [primalFeasible_iff]
  exact and_congr_right fun _ ↦
    forall_congr' fun j ↦ blockF_posSemidef_iff_sub_vecMulVec hρ (s j) S

end SchurComplements

/-! ### 2. Fixed-query and uniform-query RDP SDP instantiations -/

section Instantiations

variable {d : ℕ}

private lemma posDef_of_sub_smul_one {η : ℝ} (hη : 0 < η) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : (S - η • 1).PosSemidef) : S.PosDef :=
  (sub_add_cancel S (η • 1)).symm ▸
    Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul hη)

private lemma sSup_image_coe_le_of_forall {α : Type*} (F : Finset α) (f : α → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : ∀ p : {p // p ∈ F}, f p.1 ≤ ρ) :
    sSup (f '' (F : Set α)) ≤ ρ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [hρ]
  · refine csSup_le (hne.to_set.image f) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hf ⟨p, hp⟩

private lemma isRenyiDP_idealDenoiser_iff {K : Set (EuclideanSpace ℝ (Fin d))} {σ α ε : ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hα : 0 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α ε ↔
      ∀ v ∈ addRemoveSensitivitySet σ g K, ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ 2 * ε / α := by
  classical
  rw [isRenyiDP_iff, addRemoveSensitivitySet_eq_image_adjacent]
  refine ⟨fun h v ⟨D, D', hadj, hv⟩ ↦ ?_, fun h D D' hadj ↦ ?_⟩
  · have hsym : addRemoveAdjacent K D' D := (addRemoveAdjacent_symm K).symm D D' hadj
    have hren := h D' D hsym
    rw [idealDenoiserMechanism_def, idealDenoiserMechanism_def,
      renyiDiv_multivariateGaussian_same_cov _ _ hS hα,
      ENNReal.ofReal_le_ofReal_iff hε, ← hv] at hren
    exact (le_div_iff₀' hα).mpr (by linarith)
  · have hmem : posteriorMean σ g D' - posteriorMean σ g D ∈
        {v | ∃ D₁ D₂, addRemoveAdjacent K D₁ D₂ ∧
          v = posteriorMean σ g D₁ - posteriorMean σ g D₂} :=
      ⟨D', D, (addRemoveAdjacent_symm K).symm D D' hadj, rfl⟩
    have hle : α * ⟪posteriorMean σ g D' - posteriorMean σ g D,
        S⁻¹.toEuclideanLin (posteriorMean σ g D' - posteriorMean σ g D)⟫ ≤ 2 * ε :=
      (le_div_iff₀' hα).mp (h _ hmem)
    rw [idealDenoiserMechanism_def, idealDenoiserMechanism_def,
      renyiDiv_multivariateGaussian_same_cov _ _ hS hα, ENNReal.ofReal_le_ofReal_iff hε]
    linarith

/-- Fixed-query finite-domain SDP equivalence: for finite domain `K`, positive floor $\eta > 0$,
and Rényi parameters $\alpha > 0$, $\varepsilon \ge 0$, `PrimalFeasible` on the $m(m - 1)$
off-diagonal shifts `twoPointShift σ g x y` is equivalent to $S - \eta I \succeq 0$ and
$(\alpha, \varepsilon)$-RDP for the ideal denoiser mechanism. -/
theorem primalFeasible_offDiag_twoPointShift_iff_isRenyiDP
    (K : Finset (EuclideanSpace ℝ (Fin d))) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {η α ε : ℝ} (hη : 0 < η) (hα : 0 < α) (hε : 0 ≤ ε) (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible (2 * ε / α) η
      (fun p : {p // p ∈ offDiagPairs K} ↦ twoPointShift σ g p.1.1 p.1.2) S ↔
      (S - η • 1).PosSemidef ∧
        IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent (K : Set _)) α ε := by
  let ρ : ℝ := 2 * ε / α
  have hρ : 0 ≤ ρ := div_nonneg (mul_nonneg zero_le_two hε) hα.le
  rw [primalFeasible_iff_mahalanobis_le hη]
  refine ⟨fun ⟨hS, hoff⟩ ↦ ?_, fun ⟨hS, hrdp⟩ ↦ ⟨hS, fun p ↦ ?_⟩⟩
  · have hSdef := posDef_of_sub_smul_one hη hS
    refine ⟨hS, (isRenyiDP_idealDenoiser_iff hSdef hα hε).mpr fun v hv ↦ ?_⟩
    have hbdd := bddAbove_mahalanobis_addRemoveSensitivitySet σ g K.finite_toSet.isBounded S⁻¹
    have hle_sup : ⟪v, S⁻¹.toEuclideanLin v⟫ ≤
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g (K : Set _)) :=
      le_csSup hbdd ⟨v, hv, rfl⟩
    rw [sSup_mahalanobis_finset_eq_offDiag σ g K hSdef.posSemidef] at hle_sup
    exact hle_sup.trans (sSup_image_coe_le_of_forall (offDiagPairs K) _ hρ hoff)
  · have hSdef := posDef_of_sub_smul_one hη hS
    have hsens := (isRenyiDP_idealDenoiser_iff hSdef hα hε).mp hrdp
    exact hsens _ (twoPointShift_mem_addRemoveSensitivitySet σ g
      (mem_offDiagPairs.mp p.2).1 (mem_offDiagPairs.mp p.2).2.1)

/-- **Optimal fixed-query RDP covariance theorem**: for finite domain `K`, positive-definite loss
weight $W \succ 0$, noise floor $\eta > 0$, and positive Rényi parameters $\alpha > 0$,
$\varepsilon > 0$, there exists an optimal covariance `S*` minimizing `primalObj W S` over all
covariances satisfying $S - \eta I \succeq 0$ and $(\alpha, \varepsilon)$-RDP for the ideal
denoiser at query `g`, certified by a dual feasible tuple `(A*, b*, γ*, H*)` on at most
`K.card * (K.card - 1)` off-diagonal shift constraints. -/
theorem exists_optimal_covariance_twoPointShift_rdp
    (K : Finset (EuclideanSpace ℝ (Fin d))) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {η α ε : ℝ} (hη : 0 < η) (hα : 0 < α) (hε : 0 < ε) :
    let ι := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p ∈ offDiagPairs K}
    let s : ι → EuclideanSpace ℝ (Fin d) := fun p ↦ twoPointShift σ g p.1.1 p.1.2
    ∃ (S : Matrix (Fin d) (Fin d) ℝ)
      (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
      (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
      Fintype.card ι = K.card * (K.card - 1) ∧
      (S - η • 1).PosSemidef ∧
      IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent (K : Set _)) α ε ∧
      DualFeasible W A b γ H ∧
      primalObj W S = dualObj η (2 * ε / α) s b γ H ∧
      IsLeast {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
        (S' - η • 1).PosSemidef ∧
        IsRenyiDP (idealDenoiserMechanism σ g S') (addRemoveAdjacent (K : Set _)) α ε ∧
        r = primalObj W S'} (primalObj W S) := by
  have hρ : 0 < 2 * ε / α := div_pos (mul_pos zero_lt_two hε) hα
  let ι := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p ∈ offDiagPairs K}
  let s : ι → EuclideanSpace ℝ (Fin d) := fun p ↦ twoPointShift σ g p.1.1 p.1.2
  obtain ⟨S, A, b, γ, H, hP, hD, heq, _, _, hleast, _⟩ :=
    strong_duality_and_attainment hW hρ hη.le s
  have hS_rdp := (primalFeasible_offDiag_twoPointShift_iff_isRenyiDP K σ g hη hα hε.le S).mp hP
  refine ⟨S, A, b, γ, H, by simpa [ι] using card_offDiagPairs K, hS_rdp.1, hS_rdp.2, hD, heq, ?_⟩
  have hset : {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      (S' - η • 1).PosSemidef ∧
      IsRenyiDP (idealDenoiserMechanism σ g S') (addRemoveAdjacent (K : Set _)) α ε ∧
      r = primalObj W S'} =
      {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ, PrimalFeasible (2 * ε / α) η s S' ∧
        r = primalObj W S'} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun S' ↦ ?_
    rw [primalFeasible_offDiag_twoPointShift_iff_isRenyiDP K σ g hη hα hε.le S']
    tauto
  rwa [hset]

private lemma sSup_diff_finset_eq_offDiag (K : Finset (EuclideanSpace ℝ (Fin d)))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    sSup {val | ∃ x ∈ (K : Set _), ∃ y ∈ (K : Set _),
      val = ⟪x - y, B.toEuclideanLin (x - y)⟫} =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪p.1 - p.2, B.toEuclideanLin (p.1 - p.2)⟫) ''
        ((offDiagPairs K : Finset _) : Set _)) := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ⟪p.1 - p.2, B.toEuclideanLin (p.1 - p.2)⟫
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ by
    dsimp [f]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.ofLp_toLpLin (p := 2) (q := 2) B (p.1 - p.2), Matrix.toLin'_apply, dotProduct_comm]
    exact hB.dotProduct_mulVec_nonneg _
  have hall_eq : {val | ∃ x ∈ (K : Set _), ∃ y ∈ (K : Set _), val = f (x, y)} =
      f '' ((K ×ˢ K : Finset _) : Set _) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h.symm⟩,
      fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩
  rw [hall_eq]
  by_cases hoff_empty : offDiagPairs K = ∅
  · rw [Finset.coe_eq_empty.mpr hoff_empty, Set.image_empty, Real.sSup_empty]
    by_cases hkk_empty : K ×ˢ K = ∅
    · rw [Finset.coe_eq_empty.mpr hkk_empty, Set.image_empty, Real.sSup_empty]
    · obtain ⟨⟨x, y⟩, hxy⟩ := Finset.nonempty_iff_ne_empty.mpr hkk_empty
      have hdiag : ∀ a b, (a, b) ∈ K ×ˢ K → a = b := fun a b hab ↦ by
        have hnot : (a, b) ∉ offDiagPairs K := hoff_empty ▸ Finset.notMem_empty _
        rw [mem_offDiagPairs] at hnot
        rw [Finset.mem_product] at hab
        tauto
      have himg_zero : f '' ((K ×ˢ K : Finset _) : Set _) = {0} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨x, y⟩, hxy, ?_⟩, ?_⟩
        · simp [f, hdiag x y hxy]
        · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
          simp [f, hdiag a b hab]
      rw [himg_zero, csSup_singleton]
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hoff_empty
    have hoff_sub : offDiagPairs K ⊆ K ×ˢ K := fun p hp ↦
      Finset.mem_product.mpr ⟨(mem_offDiagPairs.mp hp).1, (mem_offDiagPairs.mp hp).2.1⟩
    have hoff_ne : ((offDiagPairs K : Finset _) : Set _).Nonempty := ⟨p₀, hp₀⟩
    have hkk_ne : ((K ×ˢ K : Finset _) : Set _).Nonempty := ⟨p₀, hoff_sub hp₀⟩
    have hbdd_all : BddAbove (f '' ((K ×ˢ K : Finset _) : Set _)) :=
      (K ×ˢ K).finite_toSet.image f |>.bddAbove
    have hbdd_off : BddAbove (f '' ((offDiagPairs K : Finset _) : Set _)) :=
      (offDiagPairs K).finite_toSet.image f |>.bddAbove
    refine le_antisymm ?_ (csSup_le_csSup hbdd_all (hoff_ne.image f)
      (Set.image_mono (Finset.coe_subset.mpr hoff_sub)))
    refine csSup_le (hkk_ne.image f) ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    by_cases h12 : a = b
    · subst h12
      simp only [f, sub_self, map_zero, inner_zero_right]
      exact (hf_nonneg p₀).trans (le_csSup hbdd_off ⟨p₀, hp₀, rfl⟩)
    · rw [Finset.mem_coe, Finset.mem_product] at hab
      exact le_csSup hbdd_off ⟨(a, b), mem_offDiagPairs.mpr ⟨hab.1, hab.2, h12⟩, rfl⟩

/-- Uniform-query finite-domain SDP equivalence: for finite domain `K`, nonzero scale `σ ≠ 0`,
positive floor $\eta > 0$, and Rényi parameters $\alpha > 0$, $\varepsilon \ge 0$, `PrimalFeasible`
on the pairwise domain differences $\{x - y \mid (x, y) \in \mathrm{offDiag}(K)\}$ is equivalent
to $S - \eta I \succeq 0$ and uniform $(\alpha, \varepsilon)$-RDP across every query
$g \in \mathbb{R}^d$. -/
theorem primalFeasible_offDiag_sub_iff_forall_isRenyiDP
    (K : Finset (EuclideanSpace ℝ (Fin d))) {σ : ℝ} (hσ : σ ≠ 0)
    {η α ε : ℝ} (hη : 0 < η) (hα : 0 < α) (hε : 0 ≤ ε) (S : Matrix (Fin d) (Fin d) ℝ) :
    PrimalFeasible (2 * ε / α) η
      (fun p : {p // p ∈ offDiagPairs K} ↦ p.1.1 - p.1.2) S ↔
      (S - η • 1).PosSemidef ∧
        ∀ g : EuclideanSpace ℝ (Fin d),
          IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent (K : Set _)) α ε := by
  let ρ : ℝ := 2 * ε / α
  have hρ : 0 ≤ ρ := div_nonneg (mul_nonneg zero_le_two hε) hα.le
  rw [primalFeasible_iff_mahalanobis_le hη]
  refine ⟨fun ⟨hS, hoff⟩ ↦ ?_, fun ⟨hS, hrdp⟩ ↦ ⟨hS, fun p ↦ ?_⟩⟩
  · have hSdef := posDef_of_sub_smul_one hη hS
    refine ⟨hS, fun g ↦ (isRenyiDP_idealDenoiser_iff hSdef hα hε).mpr fun v hv ↦ ?_⟩
    have hbdd_g := bddAbove_mahalanobis_addRemoveSensitivitySet σ g K.finite_toSet.isBounded S⁻¹
    have hle_sup_g : ⟪v, S⁻¹.toEuclideanLin v⟫ ≤
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g (K : Set _)) :=
      le_csSup hbdd_g ⟨v, hv, rfl⟩
    have hbdd_all : BddAbove {val | ∃ x ∈ (K : Set _), ∃ y ∈ (K : Set _),
        val = ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫} := by
      have hset : {val | ∃ x ∈ (K : Set _), ∃ y ∈ (K : Set _),
          val = ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫} =
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ⟪p.1 - p.2, S⁻¹.toEuclideanLin (p.1 - p.2)⟫) '' ((K ×ˢ K : Finset _) : Set _) := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Prod.exists]
        exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h.symm⟩,
          fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩
      rw [hset]
      exact ((K ×ˢ K).finite_toSet.image _).bddAbove
    have hbdd_range : BddAbove (Set.range fun g' : EuclideanSpace ℝ (Fin d) ↦
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) ''
          addRemoveSensitivitySet σ g' (K : Set _))) := by
      obtain ⟨M, hM⟩ := hbdd_all
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨g', rfl⟩
      dsimp only
      rw [sSup_mahalanobis_addRemoveSensitivitySet_eq σ g' (K : Set _) hSdef.posSemidef]
      rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · refine csSup_le ⟨_, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hpt : ⟪twoPointShift σ g' x y, S⁻¹.toEuclideanLin (twoPointShift σ g' x y)⟫ ≤
            ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫ := by
          rw [twoPointShift_def, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          set c := gaussianWeight σ g' x / (gaussianWeight σ g' x + gaussianWeight σ g' y)
          have hc0 : 0 ≤ c := div_nonneg (gaussianWeight_nonneg _ _ _)
            (add_nonneg (gaussianWeight_nonneg _ _ _) (gaussianWeight_nonneg _ _ _))
          have hc1 : c ≤ 1 := div_le_one_of_le₀
            (le_add_of_nonneg_right (gaussianWeight_nonneg _ _ _))
            (add_nonneg (gaussianWeight_nonneg _ _ _) (gaussianWeight_nonneg _ _ _))
          have hnn : 0 ≤ ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (x - y), Matrix.toLin'_apply,
              dotProduct_comm]
            exact hSdef.posSemidef.inv.dotProduct_mulVec_nonneg _
          exact mul_le_of_le_one_left hnn hc1 |>.trans'
            (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnn hc1) hc0)
        exact hpt.trans ((hM ⟨x, hx, y, hy, rfl⟩).trans (le_max_left M 0))
    have hsup_le_iSup :
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g (K : Set _)) ≤
        ⨆ g' : EuclideanSpace ℝ (Fin d),
          sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g' (K : Set _)) :=
      le_ciSup hbdd_range g
    rw [iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq hσ (K : Set _) hSdef.posSemidef,
      sSup_diff_finset_eq_offDiag K hSdef.posSemidef.inv] at hsup_le_iSup
    exact (hle_sup_g.trans hsup_le_iSup).trans
      (sSup_image_coe_le_of_forall (offDiagPairs K) _ hρ hoff)
  · have hSdef := posDef_of_sub_smul_one hη hS
    have hsens : ∀ g : EuclideanSpace ℝ (Fin d),
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g (K : Set _)) ≤
        ρ := fun g ↦ by
      have hg := (isRenyiDP_idealDenoiser_iff hSdef hα hε).mp (hrdp g)
      rcases (addRemoveSensitivitySet σ g (K : Set _)).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Set.image_empty, Real.sSup_empty]
        exact hρ
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact hg v hv
    have hiSup_le : (⨆ g : EuclideanSpace ℝ (Fin d),
        sSup ((fun u ↦ ⟪u, S⁻¹.toEuclideanLin u⟫) '' addRemoveSensitivitySet σ g (K : Set _))) ≤
        ρ := ciSup_le hsens
    rw [iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq hσ (K : Set _) hSdef.posSemidef,
      sSup_diff_finset_eq_offDiag K hSdef.posSemidef.inv] at hiSup_le
    have hbdd_off : BddAbove ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪q.1 - q.2, S⁻¹.toEuclideanLin (q.1 - q.2)⟫) '' ((offDiagPairs K : Finset _) : Set _)) :=
      ((offDiagPairs K).finite_toSet.image _).bddAbove
    exact (le_csSup hbdd_off ⟨p.1, p.2, rfl⟩).trans hiSup_le

/-- **Optimal uniform-query RDP covariance theorem**: for finite domain `K`, nonzero scale `σ ≠ 0`,
positive-definite loss weight $W \succ 0$, noise floor $\eta > 0$, and positive Rényi parameters
$\alpha > 0$, $\varepsilon > 0$, there exists an optimal covariance `S*` minimizing `primalObj W S`
over all covariances satisfying $S - \eta I \succeq 0$ and $(\alpha, \varepsilon)$-RDP uniformly
over every query $g \in \mathbb{R}^d$, certified by a dual feasible tuple `(A*, b*, γ*, H*)` on
at most `K.card * (K.card - 1)` pairwise difference constraints. -/
theorem exists_optimal_covariance_uniform_rdp
    (K : Finset (EuclideanSpace ℝ (Fin d))) {σ : ℝ} (hσ : σ ≠ 0)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {η α ε : ℝ} (hη : 0 < η) (hα : 0 < α) (hε : 0 < ε) :
    let ι := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p ∈ offDiagPairs K}
    let s : ι → EuclideanSpace ℝ (Fin d) := fun p ↦ p.1.1 - p.1.2
    ∃ (S : Matrix (Fin d) (Fin d) ℝ)
      (A : ι → Matrix (Fin d) (Fin d) ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
      (γ : ι → ℝ) (H : Matrix (Fin d) (Fin d) ℝ),
      Fintype.card ι = K.card * (K.card - 1) ∧
      (S - η • 1).PosSemidef ∧
      (∀ g : EuclideanSpace ℝ (Fin d),
        IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent (K : Set _)) α ε) ∧
      DualFeasible W A b γ H ∧
      primalObj W S = dualObj η (2 * ε / α) s b γ H ∧
      IsLeast {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
        (S' - η • 1).PosSemidef ∧
        (∀ g : EuclideanSpace ℝ (Fin d),
          IsRenyiDP (idealDenoiserMechanism σ g S') (addRemoveAdjacent (K : Set _)) α ε) ∧
        r = primalObj W S'} (primalObj W S) := by
  have hρ : 0 < 2 * ε / α := div_pos (mul_pos zero_lt_two hε) hα
  let ι := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p ∈ offDiagPairs K}
  let s : ι → EuclideanSpace ℝ (Fin d) := fun p ↦ p.1.1 - p.1.2
  obtain ⟨S, A, b, γ, H, hP, hD, heq, _, _, hleast, _⟩ :=
    strong_duality_and_attainment hW hρ hη.le s
  have hS_rdp := (primalFeasible_offDiag_sub_iff_forall_isRenyiDP K hσ hη hα hε.le S).mp hP
  refine ⟨S, A, b, γ, H, by simpa [ι] using card_offDiagPairs K, hS_rdp.1, hS_rdp.2, hD, heq, ?_⟩
  have hset : {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      (S' - η • 1).PosSemidef ∧
      (∀ g : EuclideanSpace ℝ (Fin d),
        IsRenyiDP (idealDenoiserMechanism σ g S') (addRemoveAdjacent (K : Set _)) α ε) ∧
      r = primalObj W S'} =
      {r : ℝ | ∃ S' : Matrix (Fin d) (Fin d) ℝ, PrimalFeasible (2 * ε / α) η s S' ∧
        r = primalObj W S'} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun S' ↦ ?_
    rw [primalFeasible_offDiag_sub_iff_forall_isRenyiDP K hσ hη hα hε.le S']
    tauto
  rwa [hset]

end Instantiations

end Papers.arxiv_2610_28991
