module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Alexander Heinlein, Harald
   Monsuur, Hongliang Mu, "Model reduction of port-Hamiltonian systems via neural networks",
   arXiv:2608.30788v1, https://arxiv.org/abs/2608.30788v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2608_30788.GMGReduction
public import Papers.arxiv_2608_30788.PortHamiltonian
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius

/-!
# Neural Network-Learned Structure-Preserving Reduced-Order Port-Hamiltonian Systems

Formalization under standard Lean axioms of Section 3 and the Sections 1--4 synthesis of Glas,
Heinlein, Monsuur, and Mu, *"Model reduction of port-Hamiltonian systems via neural networks"*
(`arXiv:2608.30788`), covering: (1) the GMG--port-Hamiltonian bridge and $N \times N$
inverse-pencil identity; (2) triangular splitting (`strictUpperTri`, `lowerTri`), `annThetaJR`
with `reluAct`, structure maps $\Phi_J, \Phi_R$, expressivity, and nonsingularity; (3) reduced
snapshots $\check{X} = V^\dagger X$, regularized Cholesky $\mathrm{chol}(\check{R}_k + 10^{-14}
I_r)$, Hadamard z-score recovery, and a $2 \times 2$ witness showing direct $\Phi_R$ scaling breaks
PSD; (4) skew/symmetric Frobenius orthogonality, decoupled composite training loss $L(\theta)$, and
ODE vector-field bounds; and (5) end-to-end `GMG-POD-NN-ROM` structure preservation, Willems
passivity, and joint non-vacuity (`msd_gmg_pod_nn_joint_nonvacuity`) on the $n = 2$ nonlinear MSD.

## Main declarations

- `linGmg_isBoundedBelowStateDepPH`, `linGmg_isStateDepPH_of_mem_range`,
  `linGmg_isStateDepPH_of_coercive`, `gmgPodRom_isBoundedBelowStateDepPH`,
  `gmgPodRom_isStateDepPH_of_coercive`, `linGmg_sub_eq_inv_pencil_of_stateDepPH`,
  `strictUpperTri`, `lowerTri`, `eq_lowerTri_add_strictUpperTri`, `lowerTri_strictUpperTri_unique`,
  `reluAct`, `annThetaJR`, `thetaJ`, `thetaR`, `phiJ`, `phiR`, `phiJ_skewSymm`, `phiR_posSemidef`,
  `exists_thetaJR_reconstruct_skewSymm_posSemidef`, `exists_ann_reconstruct_const_skewSymm_psd`,
  `phiJ_sub_phiR_det_ne_zero_of_isLowerTriangular`, `reducedSnapshotMatrix`, `reducedSnapshotCol`,
  `sampleReducedJ`, `sampleReducedR`, `sampleReducedGradH`, `choleskyRegEps`, `regCholeskyFactor`,
  `regCholeskyFactor_diag_pos`, `frobenius_norm_regCholeskyFactor_mul_transpose_sub`,
  `sampleMatrixMean`, `sampleMatrixStd`, `sampleMatrixZScore`,
  `sampleMatrixMean_add_std_hadamard_zScore`, `tildeThetaJ`, `tildeThetaR`, `tildePhiJ`,
  `tildePhiR`, `direct_standardization_destroys_posSemidef_witness`, `nnLossJR`, `nnLossRhs`,
  `nnTotalLoss`, `frobenius_inner_eq_zero_of_skewSymm_of_isSymm`,
  `frobenius_norm_sub_sq_of_skewSymm_of_isSymm`, `nnLossJR_eq_decoupled_sum`,
  `nnLossJR_eq_zero_iff`, `nnTotalLoss_eq_zero_iff`, `nnLossRhs_le_mul_nnLossJR`,
  `gmgRomVectorField`, `nnRomVectorField`, `norm_nnRomVectorField_sub_gmgRomVectorField_le`,
  `nnLossRhs_eq_mean_sq_vectorField_diff`, `gmgPodNnPhiJ`, `gmgPodNnPhiR`,
  `gmgPodNnRom_isBoundedBelowStateDepPH`, `gmgPodNnRom_isStateDepPH_of_mem_range`,
  `gmgPodNnRom_isStateDepPH_of_coercive`, `gmgPodNnRom_dissipation_inequality`,
  `gmgPodNnRom_isNonsingularStateDepPH`, `msd_gmg_pod_nn_joint_nonvacuity`.

## Source correspondence

`pH_GMG_NN.tex` (`arXiv:2608.30788`), Section 3 (lines 485--569)
and Sections 1--4 synthesis (lines 124--984).
-/
public section
open Matrix MeasureTheory intervalIntegral
open scoped Matrix InnerProductSpace
namespace Papers.arxiv_2608_30788

/-! ### 1. Bridge Between `PortHamiltonian` and `GMGReduction` and Inverse-Pencil Formula -/
section GMGPortHamiltonianBridge
variable {N r m : Type*} [Fintype N] [DecidableEq N] [Fintype r] [DecidableEq r]
/-- Linear GMG reduction of a nonsingular state-dependent port-Hamiltonian system yields a
nonsingular bounded-below reduced port-Hamiltonian system with collocated output and residual
equivalence. -/
theorem linGmg_isBoundedBelowStateDepPH [Fintype m] {J R : (N → ℝ) → Matrix N N ℝ}
    {B : Matrix N m ℝ} {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ}
    (hPH : IsStateDepPH J R H gradH) (hNS : IsNonsingularStateDepPH J R)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hG : IsLinGmgNonsingular J R V) :
    IsBoundedBelowStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) ∧
      (∀ x_r, linGmgPortB J R V B x_r = V.pinv * B) ∧
      (∀ x_r, stateDepPHOutput (V.pinv * B) (linGmgGradH gradH V) x_r =
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r) ∧
      (∀ x_r dx_r u, (linGmgBasis J R V x_r)ᵀ *ᵥ
          gmgResidual J R B gradH (fun z ↦ V *ᵥ z) (fun _ ↦ V) x_r dx_r u = 0 ↔
        dx_r = stateDepPHVectorField (linGmgReducedJ J R V) (linGmgReducedR J R V)
          (V.pinv * B) (linGmgGradH gradH V) x_r u) := by
  rw [isStateDepPH_iff] at hPH; rw [isNonsingularStateDepPH_iff] at hNS
  obtain ⟨hJ, hR, hH, hmin⟩ := hPH; rw [hasMinimumCondition_iff] at hmin
  obtain ⟨hJr, hRr, hNSr, hHr, _, hBdd, hPort, hOut, hRes, _⟩ :=
    linGmg_structure_preservation_bddBelow J R B H gradH V 0 hJ hR hH hmin hNS hBV hG
  refine ⟨isBoundedBelowStateDepPH_iff.mpr ⟨hJr, hRr, hHr, hBdd⟩,
    isNonsingularStateDepPH_iff.mpr hNSr, hPort, fun x_r ↦ ?_, fun x_r dx_r u ↦ ?_⟩
  · rw [stateDepPHOutput_def, hOut x_r, gmgReducedOutput_apply]
  · rw [stateDepPHVectorField_def]; exact hRes x_r dx_r u
/-- Full `IsStateDepPH` preservation under linear GMG reduction when $x_e \in \mathrm{range}(V)$. -/
theorem linGmg_isStateDepPH_of_mem_range {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ} {x_e : N → ℝ}
    (hPH : IsStateDepPH J R H gradH) (hNS : IsNonsingularStateDepPH J R)
    (hG : IsLinGmgNonsingular J R V) (hgrad : gradH x_e = 0) (hmin : ∀ x, H x_e ≤ H x)
    (hrange : x_e ∈ LinearMap.range V.mulVecLin) :
    IsStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) := by
  have hBV0 : LinearMap.range (0 : Matrix N (Fin 0) ℝ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro _ ⟨_, rfl⟩; exact ⟨0, by simp⟩
  obtain ⟨hbdd, hNSr, _, _, _⟩ := linGmg_isBoundedBelowStateDepPH hPH hNS hBV0 hG
  rw [isBoundedBelowStateDepPH_iff] at hbdd
  exact ⟨isStateDepPH_iff.mpr ⟨hbdd.1, hbdd.2.1, hbdd.2.2.1,
    hasMinimumCondition_iff.mpr (linGmg_hasMinimumCondition_of_mem_range hgrad hmin hrange)⟩, hNSr⟩
/-- Full `IsStateDepPH` preservation under linear GMG reduction for coercive $H$. -/
theorem linGmg_isStateDepPH_of_coercive {J R : (N → ℝ) → Matrix N N ℝ} {H : (N → ℝ) → ℝ}
    {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N r ℝ}
    (hPH : IsStateDepPH J R H gradH) (hNS : IsNonsingularStateDepPH J R)
    (hcoerc : Filter.Tendsto H (Filter.cocompact (N → ℝ)) Filter.atTop)
    (hG : IsLinGmgNonsingular J R V) :
    IsStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) := by
  have hBV0 : LinearMap.range (0 : Matrix N (Fin 0) ℝ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro _ ⟨_, rfl⟩; exact ⟨0, by simp⟩
  obtain ⟨hbdd, hNSr, _, _, _⟩ := linGmg_isBoundedBelowStateDepPH hPH hNS hBV0 hG
  rw [isBoundedBelowStateDepPH_iff] at hbdd
  exact ⟨isStateDepPH_iff.mpr ⟨hbdd.1, hbdd.2.1, hbdd.2.2.1, hasMinimumCondition_iff.mpr
    (linGmg_hasMinimumCondition_of_coercive (isStateDepPH_iff.mp hPH).2.2.1 hcoerc hG)⟩, hNSr⟩
/-- Structure preservation of `GMG-POD-ROM` on `podAugmentedBasis B (choosePodBasis hk B X)`. -/
theorem gmgPodRom_isBoundedBelowStateDepPH {N₀ m₀ k s : ℕ} (hk : k ≤ N₀)
    {J R : (Fin N₀ → ℝ) → Matrix (Fin N₀) (Fin N₀) ℝ}
    (B : Matrix (Fin N₀) (Fin m₀) ℝ) (X : Matrix (Fin N₀) (Fin s) ℝ)
    {H : (Fin N₀ → ℝ) → ℝ} {gradH : (Fin N₀ → ℝ) → (Fin N₀ → ℝ)}
    (hPH : IsStateDepPH J R H gradH) (hNS : IsNonsingularStateDepPH J R)
    (hG : IsLinGmgNonsingular J R (podAugmentedBasis B (choosePodBasis hk B X))) :
    let V := podAugmentedBasis B (choosePodBasis hk B X)
    IsBoundedBelowStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) ∧
      (∀ x_r, linGmgPortB J R V B x_r = V.pinv * B) ∧
      (∀ x_r, stateDepPHOutput (V.pinv * B) (linGmgGradH gradH V) x_r =
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r) := by
  dsimp only
  obtain ⟨hbdd, hNSr, hPort, hOut, _⟩ :=
    linGmg_isBoundedBelowStateDepPH hPH hNS (podAugmentedBasis_range_port_le B _) hG
  exact ⟨hbdd, hNSr, hPort, hOut⟩
/-- Full `IsStateDepPH` preservation of `GMG-POD-ROM` for coercive full-order Hamiltonians. -/
theorem gmgPodRom_isStateDepPH_of_coercive {N₀ m₀ k s : ℕ} (hk : k ≤ N₀)
    {J R : (Fin N₀ → ℝ) → Matrix (Fin N₀) (Fin N₀) ℝ}
    (B : Matrix (Fin N₀) (Fin m₀) ℝ) (X : Matrix (Fin N₀) (Fin s) ℝ)
    {H : (Fin N₀ → ℝ) → ℝ} {gradH : (Fin N₀ → ℝ) → (Fin N₀ → ℝ)}
    (hPH : IsStateDepPH J R H gradH) (hNS : IsNonsingularStateDepPH J R)
    (hcoerc : Filter.Tendsto H (Filter.cocompact (Fin N₀ → ℝ)) Filter.atTop)
    (hG : IsLinGmgNonsingular J R (podAugmentedBasis B (choosePodBasis hk B X))) :
    let V := podAugmentedBasis B (choosePodBasis hk B X)
    IsStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) :=
  linGmg_isStateDepPH_of_coercive hPH hNS hcoerc hG
/-- Congruence and $N \times N$ inverse-pencil identities for $\check{J}(x_r) - \check{R}(x_r)$. -/
theorem linGmg_sub_eq_inv_pencil_of_stateDepPH {J R : (N → ℝ) → Matrix N N ℝ} {V : Matrix N r ℝ}
    (hNS : IsNonsingularStateDepPH J R) (hG : IsLinGmgNonsingular J R V) (x_r : r → ℝ) :
    linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r =
        (linGmgBasis J R V x_r)ᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r)) * linGmgBasis J R V x_r ∧
      linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r =
        (Vᵀ * (J (V *ᵥ x_r) - R (V *ᵥ x_r))⁻¹ * V)⁻¹ :=
  ⟨by rw [linGmgReducedJ_def, linGmgReducedR_def, Matrix.mul_sub, Matrix.sub_mul],
   linGmg_reduced_sub_eq_inv_pencil ((isNonsingularStateDepPH_iff.mp hNS) (V *ᵥ x_r))
     (isLinGmgNonsingularAt_iff.mpr ((isLinGmgNonsingular_iff.mp hG) x_r))⟩
end GMGPortHamiltonianBridge

/-! ### 2. Triangular Splitting and Neural Network Parameterization of $(\Phi_J, \Phi_R)$ -/
section TriangularAndNeuralParam
section OrderedIndex
variable {r : Type*} [LinearOrder r]
/-- Strictly upper-triangular part $\mathrm{triu}(M)$ of a square matrix $M$ ($i < j$). -/
def strictUpperTri (M : Matrix r r ℝ) : Matrix r r ℝ :=
  Matrix.of fun i j ↦ if i < j then M i j else 0
/-- Definitional expansion of `strictUpperTri`. -/
theorem strictUpperTri_def (M : Matrix r r ℝ) :
    strictUpperTri M = Matrix.of fun i j ↦ if i < j then M i j else 0 := by rfl
/-- Entrywise evaluation of `strictUpperTri`. -/
@[simp, grind =] theorem strictUpperTri_apply (M : Matrix r r ℝ) (i j : r) :
    strictUpperTri M i j = if i < j then M i j else 0 := by rfl
/-- Below and on the diagonal ($j \le i$), `strictUpperTri M` vanishes. -/
theorem strictUpperTri_apply_of_le (M : Matrix r r ℝ) {i j : r} (h : j ≤ i) :
    strictUpperTri M i j = 0 := by simp [strictUpperTri_apply, not_lt_of_ge h]
/-- Strictly above the diagonal ($i < j$), `strictUpperTri M` agrees with `M`. -/
theorem strictUpperTri_apply_of_lt (M : Matrix r r ℝ) {i j : r} (h : i < j) :
    strictUpperTri M i j = M i j := by simp [strictUpperTri_apply, h]
/-- Lower-triangular part (including the main diagonal, $j \le i$) of a square matrix $M$. -/
def lowerTri (M : Matrix r r ℝ) : Matrix r r ℝ := Matrix.of fun i j ↦ if j ≤ i then M i j else 0
/-- Definitional expansion of `lowerTri`. -/
theorem lowerTri_def (M : Matrix r r ℝ) :
    lowerTri M = Matrix.of fun i j ↦ if j ≤ i then M i j else 0 := by rfl
/-- Entrywise evaluation of `lowerTri`. -/
@[simp, grind =] theorem lowerTri_apply (M : Matrix r r ℝ) (i j : r) :
    lowerTri M i j = if j ≤ i then M i j else 0 := by rfl
/-- On and below the diagonal ($j \le i$), `lowerTri M` agrees with `M`. -/
theorem lowerTri_apply_of_le (M : Matrix r r ℝ) {i j : r} (h : j ≤ i) : lowerTri M i j = M i j := by
  simp [lowerTri_apply, h]
/-- Strictly above the diagonal ($i < j$), `lowerTri M` vanishes. -/
theorem lowerTri_apply_of_lt (M : Matrix r r ℝ) {i j : r} (h : i < j) : lowerTri M i j = 0 := by
  simp [lowerTri_apply, not_le_of_gt h]
/-- `lowerTri M` is lower triangular (`Matrix.IsLowerTriangular`). -/
theorem isLowerTriangular_lowerTri (M : Matrix r r ℝ) : (lowerTri M).IsLowerTriangular :=
  fun _ _ hij ↦ lowerTri_apply_of_lt M hij
/-- Every square matrix decomposes as $M = \mathrm{lowerTri}(M) + \mathrm{strictUpperTri}(M)$. -/
theorem eq_lowerTri_add_strictUpperTri (M : Matrix r r ℝ) : M = lowerTri M + strictUpperTri M := by
  ext i j; rw [Matrix.add_apply, lowerTri_apply, strictUpperTri_apply]
  by_cases hji : j ≤ i <;> [simp [hji, not_lt_of_ge hji]; simp [hji, lt_of_not_ge hji]]
/-- Simplification `lowerTri M + strictUpperTri M = M`. -/
@[simp, grind =] theorem lowerTri_add_strictUpperTri (M : Matrix r r ℝ) :
    lowerTri M + strictUpperTri M = M := (eq_lowerTri_add_strictUpperTri M).symm

/-- Uniqueness of $M = L + U$ for lower-triangular $L$ and strictly upper-triangular $U$. -/
theorem lowerTri_strictUpperTri_unique {M L U : Matrix r r ℝ} (hL : L.IsLowerTriangular)
    (hU : ∀ i j, j ≤ i → U i j = 0) (hM : M = L + U) : L = lowerTri M ∧ U = strictUpperTri M := by
  refine ⟨?_, ?_⟩ <;> ext i j
  · rw [hM, lowerTri_apply, Matrix.add_apply]
    split_ifs with hji <;> [rw [hU i j hji, add_zero]; exact hL (lt_of_not_ge hji)]
  · rw [hM, strictUpperTri_apply, Matrix.add_apply]
    split_ifs with hij <;> [rw [hL hij, zero_add]; exact hU i j (le_of_not_gt hij)]
/-- Continuity of `strictUpperTri` on `Matrix r r ℝ`. -/
theorem continuous_strictUpperTri : Continuous (strictUpperTri (r := r)) :=
  continuous_matrix fun i j ↦ by
    have hc : Continuous (fun M : Matrix r r ℝ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    by_cases hij : i < j
    · simpa only [strictUpperTri_apply, hij, ↓reduceIte, Function.comp_def] using hc
    · simpa only [strictUpperTri_apply, hij, ↓reduceIte] using continuous_const
/-- Continuity of `lowerTri` on `Matrix r r ℝ`. -/
theorem continuous_lowerTri : Continuous (lowerTri (r := r)) :=
  continuous_matrix fun i j ↦ by
    have hc : Continuous (fun M : Matrix r r ℝ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    by_cases hji : j ≤ i
    · simpa only [lowerTri_apply, hji, ↓reduceIte, Function.comp_def] using hc
    · simpa only [lowerTri_apply, hji, ↓reduceIte] using continuous_const
/-- Strictly upper-triangular component $\Theta_J(x_r)$ of $\Theta_{JR}$. -/
def thetaJ (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) : Matrix r r ℝ := strictUpperTri (Θ_JR x_r)
/-- Definitional expansion of `thetaJ`. -/
theorem thetaJ_def (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    thetaJ Θ_JR x_r = strictUpperTri (Θ_JR x_r) := by rfl
/-- Entrywise evaluation of `thetaJ`. -/
@[simp, grind =] theorem thetaJ_apply (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) (i j : r) :
    thetaJ Θ_JR x_r i j = if i < j then Θ_JR x_r i j else 0 := by rfl
/-- Lower-triangular component $\Theta_R(x_r) = \mathrm{lowerTri}(\Theta_{JR}(x_r))$. -/
def thetaR (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) : Matrix r r ℝ := lowerTri (Θ_JR x_r)
/-- Definitional expansion of `thetaR`. -/
theorem thetaR_def (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    thetaR Θ_JR x_r = lowerTri (Θ_JR x_r) := by rfl
/-- Entrywise evaluation of `thetaR`. -/
@[simp, grind =] theorem thetaR_apply (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) (i j : r) :
    thetaR Θ_JR x_r i j = if j ≤ i then Θ_JR x_r i j else 0 := by rfl
/-- `thetaR Θ_JR x_r` is lower triangular at every reduced state $x_r$. -/
theorem isLowerTriangular_thetaR (Θ_JR : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    (thetaR Θ_JR x_r).IsLowerTriangular := isLowerTriangular_lowerTri (Θ_JR x_r)
/-- Exact skew-symmetric reconstruction $\mathrm{triu}(J_0) - \mathrm{triu}(J_0)^\top = J_0$. -/
theorem strictUpperTri_sub_transpose_of_skewSymm {J₀ : Matrix r r ℝ} (hJ₀ : J₀ᵀ = -J₀) :
    strictUpperTri J₀ - (strictUpperTri J₀)ᵀ = J₀ := by
  ext i j
  have hij_skew : J₀ j i = -J₀ i j := by
    have h := congrFun (congrFun hJ₀ i) j; rwa [transpose_apply] at h
  rw [Matrix.sub_apply, transpose_apply, strictUpperTri_apply, strictUpperTri_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp only [lt_irrefl, ↓reduceIte, sub_zero]; linarith [hij_skew]
  · simp [hji, not_lt_of_gt hji, hij_skew]
end OrderedIndex
/-- Scalar rectified linear unit (ReLU) activation $\mathrm{reluAct}(s) = \max(0, s)$. -/
def reluAct (s : ℝ) : ℝ := max 0 s
/-- Definitional expansion of `reluAct`. -/
theorem reluAct_def (s : ℝ) : reluAct s = max 0 s := by rfl
/-- Evaluation of `reluAct`. -/
@[simp, grind =] theorem reluAct_apply (s : ℝ) : reluAct s = max 0 s := by rfl
/-- Nonnegativity of `reluAct`. -/
theorem reluAct_nonneg (s : ℝ) : 0 ≤ reluAct s := le_max_left 0 s
/-- Continuity of `reluAct`. -/
theorem continuous_reluAct : Continuous reluAct := continuous_const.max continuous_id
/-- Matrix-valued realization $\Theta_{JR} : \mathbb{R}^r \to \mathbb{R}^{r \times r}$ of an ANN. -/
def annThetaJR {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (x_r : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Φ.realizeAt a hin hout x_r (finProdFinEquiv (i, j))
/-- Definitional expansion of `annThetaJR`. -/
theorem annThetaJR_def {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (x_r : Fin r → ℝ) : annThetaJR Φ a hin hout x_r =
      Matrix.of fun i j ↦ Φ.realizeAt a hin hout x_r (finProdFinEquiv (i, j)) := by rfl
/-- Entrywise evaluation of `annThetaJR`. -/
@[simp, grind =] theorem annThetaJR_apply {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r * r) (x_r : Fin r → ℝ) (i j : Fin r) :
    annThetaJR Φ a hin hout x_r i j = Φ.realizeAt a hin hout x_r (finProdFinEquiv (i, j)) := by rfl
/-- Continuity of `annThetaJR Φ a hin hout` whenever the scalar activation $a$ is continuous. -/
theorem continuous_annThetaJR {r : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r * r) : Continuous (annThetaJR Φ a hin hout) :=
  continuous_matrix fun i j ↦
    (continuous_apply (finProdFinEquiv (i, j))).comp (Φ.continuous_realizeAt ha hin hout)
/-- Continuity of `thetaJ` and `thetaR` applied to `annThetaJR Φ a hin hout` for continuous $a$. -/
theorem continuous_thetaJ_and_thetaR_annThetaJR {r : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r) :
    Continuous (thetaJ (annThetaJR Φ a hin hout)) ∧
      Continuous (thetaR (annThetaJR Φ a hin hout)) :=
  ⟨continuous_strictUpperTri.comp (continuous_annThetaJR Φ ha hin hout),
   continuous_lowerTri.comp (continuous_annThetaJR Φ ha hin hout)⟩
/-- Skew-symmetric interconnection map $\Phi_J(x_r) = \Theta_J(x_r) - \Theta_J(x_r)^\top$. -/
def phiJ {r : Type*} (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) : Matrix r r ℝ :=
  Θ_J x_r - (Θ_J x_r)ᵀ
/-- Definitional expansion of `phiJ`. -/
theorem phiJ_def {r : Type*} (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    phiJ Θ_J x_r = Θ_J x_r - (Θ_J x_r)ᵀ := by rfl
/-- Entrywise evaluation of `phiJ`. -/
@[simp, grind =] theorem phiJ_apply {r : Type*} (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ)
    (i j : r) : phiJ Θ_J x_r i j = Θ_J x_r i j - Θ_J x_r j i := by rfl
/-- Positive semidefinite dissipation map $\Phi_R(x_r) = \Theta_R(x_r) \Theta_R(x_r)^\top$. -/
def phiR {r : Type*} [Fintype r] (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) : Matrix r r ℝ :=
  Θ_R x_r * (Θ_R x_r)ᵀ
/-- Definitional expansion of `phiR`. -/
theorem phiR_def {r : Type*} [Fintype r] (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    phiR Θ_R x_r = Θ_R x_r * (Θ_R x_r)ᵀ := by rfl
/-- Entrywise evaluation of `phiR`. -/
@[simp, grind =] theorem phiR_apply {r : Type*} [Fintype r]
    (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) (i j : r) :
    phiR Θ_R x_r i j = ∑ l : r, Θ_R x_r i l * Θ_R x_r j l := by simp [phiR_def, Matrix.mul_apply]
/-- Unconditional skew-symmetry $(\Phi_J(x_r))^\top = -\Phi_J(x_r)$ for all $\Theta_J$ and $x_r$. -/
theorem phiJ_skewSymm {r : Type*} (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    (phiJ Θ_J x_r)ᵀ = -phiJ Θ_J x_r := by rw [phiJ_def, transpose_sub, transpose_transpose, neg_sub]
/-- Unconditional symmetry $(\Phi_R(x_r))^\top = \Phi_R(x_r)$ for all $\Theta_R$ and $x_r$. -/
theorem phiR_isSymm {r : Type*} [Fintype r] (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    (phiR Θ_R x_r).IsSymm := by rw [Matrix.IsSymm, phiR_def, transpose_mul, transpose_transpose]
/-- Unconditional positive semidefiniteness of $\Phi_R(x_r) = \Theta_R(x_r) \Theta_R(x_r)^\top$. -/
theorem phiR_posSemidef {r : Type*} [Fintype r] (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    (phiR Θ_R x_r).PosSemidef := by
  have hgram : phiR Θ_R x_r = ((Θ_R x_r)ᵀ)ᴴ * (Θ_R x_r)ᵀ := by
    rw [phiR_def, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [hgram]; exact Matrix.posSemidef_conjTranspose_mul_self (Θ_R x_r)ᵀ
/-- Continuity of `phiJ Θ_J` whenever `Θ_J` is continuous. -/
theorem continuous_phiJ {r : Type*} {Θ_J : (r → ℝ) → Matrix r r ℝ} (hΘ : Continuous Θ_J) :
    Continuous (phiJ Θ_J) := hΘ.sub hΘ.matrix_transpose
/-- Continuity of `phiR Θ_R` whenever `Θ_R` is continuous. -/
theorem continuous_phiR {r : Type*} [Fintype r] {Θ_R : (r → ℝ) → Matrix r r ℝ}
    (hΘ : Continuous Θ_R) : Continuous (phiR Θ_R) := hΘ.matrix_mul hΘ.matrix_transpose
/-- Exact joint expressivity of the triangular parameterization over skew-symmetric/PSD pairs. -/
theorem exists_thetaJR_reconstruct_skewSymm_posSemidef {r : Type*} [Fintype r] [LinearOrder r]
    {J₀ R₀ : Matrix r r ℝ} (hJ₀ : J₀ᵀ = -J₀) (hR₀ : R₀.PosSemidef) :
    ∃ M : Matrix r r ℝ, (∀ i, 0 ≤ lowerTri M i i) ∧
      strictUpperTri M - (strictUpperTri M)ᵀ = J₀ ∧ lowerTri M * (lowerTri M)ᵀ = R₀ := by
  obtain ⟨L, hL_tri, hL_diag, hR_eq⟩ := hR₀.exists_isLowerTriangular_mul_transpose_self
  obtain ⟨hL_eq, hU_eq⟩ := lowerTri_strictUpperTri_unique hL_tri
    (fun i j hji ↦ strictUpperTri_apply_of_le J₀ hji) (rfl : L + strictUpperTri J₀ = _)
  exact ⟨L + strictUpperTri J₀, fun i ↦ hL_eq ▸ hL_diag i,
    hU_eq ▸ strictUpperTri_sub_transpose_of_skewSymm hJ₀, hL_eq ▸ hR_eq.symm⟩
/-- State-dependent surjectivity onto any skew-symmetric/PSD matrix families. -/
theorem exists_thetaJR_reconstruct_maps {r : Type*} [Fintype r] [LinearOrder r]
    {J_map R_map : (r → ℝ) → Matrix r r ℝ}
    (hJ : ∀ x_r, (J_map x_r)ᵀ = -J_map x_r) (hR : ∀ x_r, (R_map x_r).PosSemidef) :
    ∃ Θ_JR : (r → ℝ) → Matrix r r ℝ, (∀ x_r i, 0 ≤ thetaR Θ_JR x_r i i) ∧
      (∀ x_r, phiJ (thetaJ Θ_JR) x_r = J_map x_r) ∧
      (∀ x_r, phiR (thetaR Θ_JR) x_r = R_map x_r) := by
  choose M hM using fun x_r ↦ exists_thetaJR_reconstruct_skewSymm_posSemidef (hJ x_r) (hR x_r)
  exact ⟨M, fun x_r i ↦ (hM x_r).1 i, fun x_r ↦ (hM x_r).2.1, fun x_r ↦ (hM x_r).2.2⟩
/-- Exact depth-2 ReLU `NeuralNetwork.ANN` realization of any constant $(J_0, R_0)$ ($0 < r$). -/
theorem exists_ann_reconstruct_const_skewSymm_psd {r : ℕ} (hr : 0 < r)
    {J₀ R₀ : Matrix (Fin r) (Fin r) ℝ} (hJ₀ : J₀ᵀ = -J₀) (hR₀ : R₀.PosSemidef) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r),
      Φ.length = 2 ∧ Φ.HasPosDims ∧
      (∀ x_r, phiJ (thetaJ (annThetaJR Φ reluAct hin hout)) x_r = J₀) ∧
      (∀ x_r, phiR (thetaR (annThetaJR Φ reluAct hin hout)) x_r = R₀) := by
  obtain ⟨M, _, hMJ, hMR⟩ := exists_thetaJR_reconstruct_skewSymm_posSemidef hJ₀ hR₀
  let b_out : Fin (r * r) → ℝ :=
    fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  let Φ : NeuralNetwork.ANN :=
    ⟨r, r * r, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer r r)
      (.single ⟨0, b_out⟩)⟩
  have hTheta : ∀ x_r : Fin r → ℝ, annThetaJR Φ reluAct rfl rfl x_r = M := fun x_r ↦ by
    ext i j; simp only [annThetaJR_apply, Φ, NeuralNetwork.ANN.realizeAt_rfl,
      NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.zero_mulVec, Pi.zero_apply, zero_add, b_out, Equiv.symm_apply_apply]
  refine ⟨Φ, rfl, rfl, rfl, by simp [Φ, hr, Nat.mul_pos hr hr], fun x_r ↦ ?_, fun x_r ↦ ?_⟩
  · rw [phiJ_def, thetaJ_def, hTheta x_r]; exact hMJ
  · rw [phiR_def, thetaR_def, hTheta x_r]; exact hMR
/-- If $\det(\Theta_R(x_r)) \neq 0$, then $\Phi_R(\Theta_R)(x_r)$ is strictly positive definite. -/
theorem phiR_posDef_of_isUnit_det {r : Type*} [Fintype r] [DecidableEq r]
    {Θ_R : (r → ℝ) → Matrix r r ℝ} {x_r : r → ℝ} (hdet : (Θ_R x_r).det ≠ 0) :
    (phiR Θ_R x_r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (phiR_posSemidef Θ_R x_r).isHermitian fun v hv ↦ ?_
  simp only [star_trivial, phiR_def, ← mulVec_mulVec]; rw [dotProduct_mulVec, ← mulVec_transpose]
  have hw_ne : (Θ_R x_r)ᵀ *ᵥ v ≠ 0 := fun hw0 ↦ hv <| by
    have hunit : IsUnit ((Θ_R x_r)ᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
    rw [← one_mulVec v, ← Matrix.nonsing_inv_mul _ hunit, ← mulVec_mulVec, hw0, mulVec_zero]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm fun h0 ↦ hw_ne ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
/-- Nonsingularity $\det(\Phi_J(x_r) - \Phi_R(x_r)) \neq 0$ when $\det(\Theta_R(x_r)) \neq 0$. -/
theorem phiJ_sub_phiR_det_ne_zero {r : Type*} [Fintype r] [DecidableEq r]
    (Θ_J : (r → ℝ) → Matrix r r ℝ) {Θ_R : (r → ℝ) → Matrix r r ℝ} {x_r : r → ℝ}
    (hdet : (Θ_R x_r).det ≠ 0) : (phiJ Θ_J x_r - phiR Θ_R x_r).det ≠ 0 :=
  det_sub_ne_zero_of_skewSymm_of_posDef (phiJ_skewSymm Θ_J x_r) (phiR_posDef_of_isUnit_det hdet)
/-- Nonsingularity of $\Phi_J(x_r) - \Phi_R(x_r)$ for lower-triangular $\Theta_R(x_r)$ with nonzero
diagonal. -/
theorem phiJ_sub_phiR_det_ne_zero_of_isLowerTriangular {r : Type*} [Fintype r] [LinearOrder r]
    (Θ_J : (r → ℝ) → Matrix r r ℝ) {Θ_R : (r → ℝ) → Matrix r r ℝ} {x_r : r → ℝ}
    (hL : (Θ_R x_r).IsLowerTriangular) (hdiag : ∀ i, Θ_R x_r i i ≠ 0) :
    (phiJ Θ_J x_r - phiR Θ_R x_r).det ≠ 0 := by
  refine phiJ_sub_phiR_det_ne_zero Θ_J ?_
  rw [Matrix.det_of_isLowerTriangular _ hL]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
end TriangularAndNeuralParam

/-! ### 3. Training Dataset, Regularized Cholesky, and Hadamard Standardization -/
section TrainingDatasetAndStandardization
/-- Cholesky regularization constant $\varepsilon = 10^{-14}$ used for singular $\check{R}_k$. -/
noncomputable def choleskyRegEps : ℝ := (10 : ℝ) ^ (-14 : ℤ)
/-- Definitional expansion of `choleskyRegEps`. -/
theorem choleskyRegEps_def : choleskyRegEps = (10 : ℝ) ^ (-14 : ℤ) := by rfl
/-- Strict positivity $0 < 10^{-14}$ of `choleskyRegEps`. -/
theorem choleskyRegEps_pos : 0 < choleskyRegEps := by rw [choleskyRegEps_def]; positivity
/-- Adding $\varepsilon I_r$ ($\varepsilon > 0$) to PSD $M$ yields PosDef $M + \varepsilon I_r$. -/
theorem posDef_add_smul_one_of_posSemidef {r : Type*} [Finite r] [DecidableEq r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix r r ℝ)).PosDef := by
  cases nonempty_fintype r
  have hHerm : (M + ε • (1 : Matrix r r ℝ)).IsHermitian := by
    ext i j; have hMij := congrFun (congrFun hM.isHermitian i) j
    simp only [conjTranspose_apply, star_trivial] at hMij
    simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, hMij]
    by_cases hij : j = i <;> [simp [hij]; simp [hij, show i ≠ j from Ne.symm hij]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hM_nn : 0 ≤ v ⬝ᵥ M *ᵥ v := by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
  have hv_pos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) (Ne.symm fun h0 ↦ hv <| by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0
      ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))
  nlinarith
/-- Nonsingularity $\det(M + \varepsilon I_r) \neq 0$ for PSD $M$ and $\varepsilon > 0$. -/
theorem det_add_smul_one_ne_zero_of_posSemidef {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix r r ℝ)).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : 0 < v ⬝ᵥ (M + ε • (1 : Matrix r r ℝ)) *ᵥ v := by
    simpa only [star_trivial] using
      (posDef_add_smul_one_of_posSemidef hM hε).dotProduct_mulVec_pos hv_ne
  rw [hv_eq, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
/-- Regularized lower-triangular outer Cholesky factor $L = \mathrm{chol}(M + \varepsilon I_r)$. -/
noncomputable def regCholeskyFactor {r : Type*} [Fintype r] [LinearOrder r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) : Matrix r r ℝ :=
  (posDef_add_smul_one_of_posSemidef
    hM hε).posSemidef.exists_isLowerTriangular_mul_transpose_self.choose
/-- Definitional expansion of `regCholeskyFactor`. -/
theorem regCholeskyFactor_def {r : Type*} [Fintype r] [LinearOrder r] {M : Matrix r r ℝ}
    (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) : regCholeskyFactor hM hε =
      (posDef_add_smul_one_of_posSemidef
        hM hε).posSemidef.exists_isLowerTriangular_mul_transpose_self.choose := by rfl
/-- `regCholeskyFactor hM hε` is lower triangular. -/
theorem isLowerTriangular_regCholeskyFactor {r : Type*} [Fintype r] [LinearOrder r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (regCholeskyFactor hM hε).IsLowerTriangular :=
  (posDef_add_smul_one_of_posSemidef
    hM hε).posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.1
/-- Outer Cholesky reconstruction identity $L L^\top = M + \varepsilon I_r$. -/
@[simp, grind =] theorem regCholeskyFactor_mul_transpose_self {r : Type*} [Fintype r]
    [LinearOrder r] {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    regCholeskyFactor hM hε * (regCholeskyFactor hM hε)ᵀ = M + ε • (1 : Matrix r r ℝ) :=
  (posDef_add_smul_one_of_posSemidef
    hM hε).posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.2.symm
/-- Every diagonal entry of `regCholeskyFactor hM hε` is strictly positive ($0 < L_{ii}$). -/
theorem regCholeskyFactor_diag_pos {r : Type*} [Fintype r] [LinearOrder r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) (i : r) :
    0 < regCholeskyFactor hM hε i i := by
  have hnn : 0 ≤ regCholeskyFactor hM hε i i := (posDef_add_smul_one_of_posSemidef
    hM hε).posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.1 i
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  have hdet_ne := det_add_smul_one_ne_zero_of_posSemidef hM hε
  rw [← regCholeskyFactor_mul_transpose_self hM hε, det_mul, det_transpose,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_regCholeskyFactor hM hε)] at hdet_ne
  have hp0 : (∏ j : r, regCholeskyFactor hM hε j j) = 0 :=
    Finset.prod_eq_zero (f := fun j ↦ regCholeskyFactor hM hε j j) (Finset.mem_univ i) h0
  exact hdet_ne (by rw [hp0, zero_mul])
open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius approximation error $\|L L^\top - M\|_F = \varepsilon \sqrt{|r|}$. -/
theorem frobenius_norm_regCholeskyFactor_mul_transpose_sub {r : Type*} [Fintype r] [LinearOrder r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ‖regCholeskyFactor hM hε * (regCholeskyFactor hM hε)ᵀ - M‖ =
      ε * Real.sqrt (Fintype.card r : ℝ) := by
  rw [regCholeskyFactor_mul_transpose_self, add_sub_cancel_left, Matrix.frobenius_norm_smul_one,
    Real.norm_of_nonneg hε.le]
section DatasetTargets
variable {N r s : Type*} [Fintype N] [Fintype r]
/-- Reduced snapshot matrix $\check{X} = V^\dagger X \in \mathbb{R}^{r \times s}$. -/
noncomputable def reducedSnapshotMatrix (V : Matrix N r ℝ) (X : Matrix N s ℝ) : Matrix r s ℝ :=
  V.pinv * X
/-- Definitional expansion of `reducedSnapshotMatrix`. -/
theorem reducedSnapshotMatrix_def (V : Matrix N r ℝ) (X : Matrix N s ℝ) :
    reducedSnapshotMatrix V X = V.pinv * X := by rfl
/-- Entrywise evaluation of `reducedSnapshotMatrix`. -/
@[simp, grind =] theorem reducedSnapshotMatrix_apply
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (i : r) (k : s) :
    reducedSnapshotMatrix V X i k = (V.pinv * X) i k := by rfl
/-- $k$-th reduced state snapshot $\check{x}_k \in \mathbb{R}^r$ (column $k$ of $\check{X}$). -/
noncomputable def reducedSnapshotCol (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : r → ℝ :=
  fun i ↦ reducedSnapshotMatrix V X i k
/-- Definitional expansion of `reducedSnapshotCol`. -/
theorem reducedSnapshotCol_def (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    reducedSnapshotCol V X k = fun i ↦ reducedSnapshotMatrix V X i k := by rfl
/-- Entrywise evaluation of `reducedSnapshotCol`. -/
@[simp, grind =] theorem reducedSnapshotCol_apply
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) (i : r) :
    reducedSnapshotCol V X k i = (V.pinv * X) i k := by rfl
/-- Columnwise identity $\check{x}_k = V^\dagger X_{:, k}$. -/
theorem reducedSnapshotCol_eq_pinv_mulVec (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    reducedSnapshotCol V X k = V.pinv *ᵥ (fun j ↦ X j k) := by
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Sample target interconnection matrix $\check{J}_k = \check{J}(\check{x}_k)$. -/
noncomputable def sampleReducedJ [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : Matrix r r ℝ :=
  linGmgReducedJ J R V (reducedSnapshotCol V X k)
/-- Definitional expansion of `sampleReducedJ`. -/
theorem sampleReducedJ_def [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    sampleReducedJ J R V X k = linGmgReducedJ J R V (reducedSnapshotCol V X k) := by rfl
/-- Sample target dissipation matrix $\check{R}_k = \check{R}(\check{x}_k)$. -/
noncomputable def sampleReducedR [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : Matrix r r ℝ :=
  linGmgReducedR J R V (reducedSnapshotCol V X k)
/-- Definitional expansion of `sampleReducedR`. -/
theorem sampleReducedR_def [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    sampleReducedR J R V X k = linGmgReducedR J R V (reducedSnapshotCol V X k) := by rfl
/-- Sample reduced Hamiltonian gradient $D\check{H}_k = V^\top \nabla H(V \check{x}_k)$. -/
noncomputable def sampleReducedGradH (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ)
    (X : Matrix N s ℝ) (k : s) : r → ℝ := Vᵀ *ᵥ gradH (V *ᵥ reducedSnapshotCol V X k)
/-- Definitional expansion of `sampleReducedGradH`. -/
theorem sampleReducedGradH_def (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ)
    (X : Matrix N s ℝ) (k : s) :
    sampleReducedGradH gradH V X k = Vᵀ *ᵥ gradH (V *ᵥ reducedSnapshotCol V X k) := by rfl
/-- Identification of `sampleReducedGradH` with `linGmgGradH` evaluated at $\check{x}_k$. -/
@[simp, grind =] theorem sampleReducedGradH_eq_linGmgGradH (gradH : (N → ℝ) → (N → ℝ))
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    sampleReducedGradH gradH V X k = linGmgGradH gradH V (reducedSnapshotCol V X k) := by
  rw [sampleReducedGradH_def, linGmgGradH_def]
/-- Skew-symmetry of `sampleReducedJ J R V X k` when $J$ is pointwise skew-symmetric. -/
theorem sampleReducedJ_skewSymm [DecidableEq N] [DecidableEq r]
    {J : (N → ℝ) → Matrix N N ℝ} (R : (N → ℝ) → Matrix N N ℝ) (hJ : ∀ x, (J x)ᵀ = -J x)
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    (sampleReducedJ J R V X k)ᵀ = -sampleReducedJ J R V X k := by
  rw [sampleReducedJ_def, linGmgReducedJ_def]; exact Dynamics.congruence_skewSymm (hJ _) _
/-- Positive semidefiniteness of `sampleReducedR J R V X k` when $R$ is pointwise PSD. -/
theorem sampleReducedR_posSemidef [DecidableEq N] [DecidableEq r]
    (J : (N → ℝ) → Matrix N N ℝ) {R : (N → ℝ) → Matrix N N ℝ} (hR : ∀ x, (R x).PosSemidef)
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : (sampleReducedR J R V X k).PosSemidef := by
  rw [sampleReducedR_def, linGmgReducedR_def]; exact Dynamics.congruence_posSemidef (hR _) _
/-- Pre-standardization strictly upper-triangular sample matrix $\mathrm{triu}(\check{J}_k)$. -/
noncomputable def sampleJTriu [DecidableEq N] [LinearOrder r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : Matrix r r ℝ :=
  strictUpperTri (sampleReducedJ J R V X k)
/-- Definitional expansion of `sampleJTriu`. -/
theorem sampleJTriu_def [DecidableEq N] [LinearOrder r]
    (J R : (N → ℝ) → Matrix N N ℝ) (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) :
    sampleJTriu J R V X k = strictUpperTri (sampleReducedJ J R V X k) := by rfl
/-- Pre-standardization regularized Cholesky sample matrix $\mathrm{chol}(\check{R}_k + \varepsilon
I_r)$. -/
noncomputable def sampleRChol [DecidableEq N] [LinearOrder r]
    (J : (N → ℝ) → Matrix N N ℝ) {R : (N → ℝ) → Matrix N N ℝ} (hR : ∀ x, (R x).PosSemidef)
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : Matrix r r ℝ :=
  regCholeskyFactor (sampleReducedR_posSemidef J hR V X k) choleskyRegEps_pos
/-- Definitional expansion of `sampleRChol`. -/
theorem sampleRChol_def [DecidableEq N] [LinearOrder r]
    (J : (N → ℝ) → Matrix N N ℝ) {R : (N → ℝ) → Matrix N N ℝ} (hR : ∀ x, (R x).PosSemidef)
    (V : Matrix N r ℝ) (X : Matrix N s ℝ) (k : s) : sampleRChol J hR V X k =
      regCholeskyFactor (sampleReducedR_posSemidef J hR V X k) choleskyRegEps_pos := by rfl
end DatasetTargets
section SampleStatistics
variable {r s : Type*} [Fintype s]
/-- Elementwise sample mean $|s|^{-1} \sum_{k \in s} A_k$ of a finite family of matrices. -/
noncomputable def sampleMatrixMean (A : s → Matrix r r ℝ) : Matrix r r ℝ :=
  (Fintype.card s : ℝ)⁻¹ • ∑ k : s, A k
/-- Definitional expansion of `sampleMatrixMean`. -/
theorem sampleMatrixMean_def (A : s → Matrix r r ℝ) :
    sampleMatrixMean A = (Fintype.card s : ℝ)⁻¹ • ∑ k : s, A k := by rfl
/-- Entrywise evaluation of `sampleMatrixMean`. -/
@[simp, grind =] theorem sampleMatrixMean_apply (A : s → Matrix r r ℝ) (i j : r) :
    sampleMatrixMean A i j = (Fintype.card s : ℝ)⁻¹ * ∑ k : s, A k i j := by
  simp [sampleMatrixMean_def, Matrix.sum_apply]
/-- `sampleMatrixMean A` preserves lower triangularity of sample matrices. -/
theorem isLowerTriangular_sampleMatrixMean [LinearOrder r] {A : s → Matrix r r ℝ}
    (hA : ∀ k, (A k).IsLowerTriangular) : (sampleMatrixMean A).IsLowerTriangular := fun i j hij ↦ by
  rw [sampleMatrixMean_apply, Finset.sum_eq_zero fun k _ ↦ hA k hij, mul_zero]
/-- `sampleMatrixMean A` preserves strict positivity of diagonal entries on nonempty $s$. -/
theorem sampleMatrixMean_diag_pos [Nonempty s] {A : s → Matrix r r ℝ}
    (hA : ∀ k i, 0 < A k i i) (i : r) : 0 < sampleMatrixMean A i i := by
  rw [sampleMatrixMean_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun k _ ↦ hA k i) Finset.univ_nonempty)
/-- Elementwise sample standard deviation of a finite family of $r \times r$ matrices. -/
noncomputable def sampleMatrixStd (A : s → Matrix r r ℝ) : Matrix r r ℝ := Matrix.of fun i j ↦
  Real.sqrt ((Fintype.card s : ℝ)⁻¹ * ∑ k : s, (A k i j - sampleMatrixMean A i j) ^ 2)
/-- Definitional expansion of `sampleMatrixStd`. -/
theorem sampleMatrixStd_def (A : s → Matrix r r ℝ) : sampleMatrixStd A = Matrix.of fun i j ↦
  Real.sqrt ((Fintype.card s : ℝ)⁻¹ * ∑ k : s, (A k i j - sampleMatrixMean A i j) ^ 2) := by rfl
/-- Entrywise evaluation of `sampleMatrixStd`. -/
@[simp, grind =] theorem sampleMatrixStd_apply (A : s → Matrix r r ℝ) (i j : r) :
    sampleMatrixStd A i j =
      Real.sqrt ((Fintype.card s : ℝ)⁻¹ * ∑ k : s, (A k i j - sampleMatrixMean A i j) ^ 2) := by rfl
/-- Every entry of `sampleMatrixStd A` is nonnegative. -/
theorem sampleMatrixStd_nonneg (A : s → Matrix r r ℝ) (i j : r) : 0 ≤ sampleMatrixStd A i j :=
  Real.sqrt_nonneg _
/-- On nonempty $s$, `sampleMatrixStd A i j = 0` iff $A_k(i, j) = \mu_{ij}$ for all $k \in s$. -/
theorem sampleMatrixStd_apply_eq_zero_iff [Nonempty s] (A : s → Matrix r r ℝ) (i j : r) :
    sampleMatrixStd A i j = 0 ↔ ∀ k : s, A k i j = sampleMatrixMean A i j := by
  have hcard : (0 : ℝ) < Fintype.card s := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleMatrixStd_apply, Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.mpr hcard.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), mul_eq_zero]
  refine ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 (inv_ne_zero hcard.ne')) fun hs k ↦ sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs k
      (Finset.mem_univ k))),
    fun h ↦ Or.inr (Finset.sum_eq_zero fun k _ ↦ by rw [h k, sub_self, sq, mul_zero])⟩
/-- Elementwise z-score standardized matrix $(A_k - \mu) / \sigma$. -/
noncomputable def sampleMatrixZScore (A : s → Matrix r r ℝ) (k : s) : Matrix r r ℝ :=
  Matrix.of fun i j ↦ (A k i j - sampleMatrixMean A i j) / sampleMatrixStd A i j
/-- Definitional expansion of `sampleMatrixZScore`. -/
theorem sampleMatrixZScore_def (A : s → Matrix r r ℝ) (k : s) : sampleMatrixZScore A k =
  Matrix.of fun i j ↦ (A k i j - sampleMatrixMean A i j) / sampleMatrixStd A i j := by rfl
/-- Entrywise evaluation of `sampleMatrixZScore`. -/
@[simp, grind =] theorem sampleMatrixZScore_apply (A : s → Matrix r r ℝ) (k : s) (i j : r) :
    sampleMatrixZScore A k i j =
      (A k i j - sampleMatrixMean A i j) / sampleMatrixStd A i j := by rfl
/-- Exact Hadamard z-score recovery on any nonempty sample set $s$. -/
theorem sampleMatrixMean_add_std_hadamard_zScore [Nonempty s] (A : s → Matrix r r ℝ) (k : s) :
    sampleMatrixMean A + sampleMatrixStd A ⊙ sampleMatrixZScore A k = A k := by
  ext i j; simp only [Matrix.add_apply, Matrix.hadamard_apply, sampleMatrixZScore_apply]
  by_cases hstd : sampleMatrixStd A i j = 0
  · rw [hstd, zero_mul, add_zero, ((sampleMatrixStd_apply_eq_zero_iff A i j).mp hstd k)]
  · rw [mul_div_cancel₀ _ hstd, add_sub_cancel]
end SampleStatistics
section StandardizationMaps
variable {r : Type*}
/-- Destandardized interconnection factor $J_{\mathrm{mean}} + J_{\mathrm{std}} \odot
\Theta_J(x_r)$. -/
def tildeThetaJ (J_mean J_std : Matrix r r ℝ) (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    Matrix r r ℝ := J_mean + J_std ⊙ Θ_J x_r
/-- Definitional expansion of `tildeThetaJ`. -/
theorem tildeThetaJ_def (J_mean J_std : Matrix r r ℝ) (Θ_J : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : tildeThetaJ J_mean J_std Θ_J x_r = J_mean + J_std ⊙ Θ_J x_r := by rfl
/-- Entrywise evaluation of `tildeThetaJ`. -/
@[simp, grind =] theorem tildeThetaJ_apply (J_mean J_std : Matrix r r ℝ)
    (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) (i j : r) :
    tildeThetaJ J_mean J_std Θ_J x_r i j = J_mean i j + J_std i j * Θ_J x_r i j := by rfl
/-- Destandardized dissipation Cholesky factor $R_{\mathrm{mean}} + R_{\mathrm{std}} \odot
\Theta_R(x_r)$. -/
def tildeThetaR (R_mean R_std : Matrix r r ℝ) (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    Matrix r r ℝ := R_mean + R_std ⊙ Θ_R x_r
/-- Definitional expansion of `tildeThetaR`. -/
theorem tildeThetaR_def (R_mean R_std : Matrix r r ℝ) (Θ_R : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : tildeThetaR R_mean R_std Θ_R x_r = R_mean + R_std ⊙ Θ_R x_r := by rfl
/-- Entrywise evaluation of `tildeThetaR`. -/
@[simp, grind =] theorem tildeThetaR_apply (R_mean R_std : Matrix r r ℝ)
    (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) (i j : r) :
    tildeThetaR R_mean R_std Θ_R x_r i j = R_mean i j + R_std i j * Θ_R x_r i j := by rfl
/-- Lower-triangularity preservation of `tildeThetaR`. -/
theorem isLowerTriangular_tildeThetaR [LinearOrder r] {R_mean : Matrix r r ℝ}
    (hmean : R_mean.IsLowerTriangular) (R_std : Matrix r r ℝ)
    {Θ_R : (r → ℝ) → Matrix r r ℝ} {x_r : r → ℝ} (hΘ : (Θ_R x_r).IsLowerTriangular) :
    (tildeThetaR R_mean R_std Θ_R x_r).IsLowerTriangular := fun i j hij ↦ by
  rw [tildeThetaR_apply, hmean hij, hΘ hij, mul_zero, add_zero]
/-- Continuity of `tildeThetaJ` and `tildeThetaR` whenever `Θ_J` and `Θ_R` are continuous. -/
theorem continuous_tildeThetaJ_and_tildeThetaR (J_mean J_std R_mean R_std : Matrix r r ℝ)
    {Θ_J Θ_R : (r → ℝ) → Matrix r r ℝ} (hJ : Continuous Θ_J) (hR : Continuous Θ_R) :
    Continuous (tildeThetaJ J_mean J_std Θ_J) ∧ Continuous (tildeThetaR R_mean R_std Θ_R) :=
  ⟨continuous_matrix fun i j ↦ continuous_const.add
     (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hJ))),
   continuous_matrix fun i j ↦ continuous_const.add
     (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hR)))⟩
/-- Standardized neural interconnection matrix $\widetilde{\Phi}_J(x_r)$. -/
def tildePhiJ (J_mean J_std : Matrix r r ℝ) (Θ_J : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) :
    Matrix r r ℝ := phiJ (tildeThetaJ J_mean J_std Θ_J) x_r
/-- Definitional expansion of `tildePhiJ`. -/
theorem tildePhiJ_def (J_mean J_std : Matrix r r ℝ) (Θ_J : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : tildePhiJ J_mean J_std Θ_J x_r =
      phiJ (tildeThetaJ J_mean J_std Θ_J) x_r := by rfl
/-- Standardized neural dissipation matrix $\widetilde{\Phi}_R(x_r)$. -/
def tildePhiR [Fintype r] (R_mean R_std : Matrix r r ℝ) (Θ_R : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : Matrix r r ℝ := phiR (tildeThetaR R_mean R_std Θ_R) x_r
/-- Definitional expansion of `tildePhiR`. -/
theorem tildePhiR_def [Fintype r] (R_mean R_std : Matrix r r ℝ) (Θ_R : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : tildePhiR R_mean R_std Θ_R x_r =
      phiR (tildeThetaR R_mean R_std Θ_R) x_r := by rfl
/-- Replacing $\Theta_J$ by $\widetilde{\Theta}_J$ preserves skew-symmetry unconditionally. -/
theorem tildePhiJ_skewSymm (J_mean J_std : Matrix r r ℝ) (Θ_J : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : (tildePhiJ J_mean J_std Θ_J x_r)ᵀ = -tildePhiJ J_mean J_std Θ_J x_r :=
  phiJ_skewSymm (tildeThetaJ J_mean J_std Θ_J) x_r
/-- Replacing $\Theta_R$ by $\widetilde{\Theta}_R$ preserves symmetry unconditionally. -/
theorem tildePhiR_isSymm [Fintype r] (R_mean R_std : Matrix r r ℝ) (Θ_R : (r → ℝ) → Matrix r r ℝ)
    (x_r : r → ℝ) : (tildePhiR R_mean R_std Θ_R x_r).IsSymm :=
  phiR_isSymm (tildeThetaR R_mean R_std Θ_R) x_r
/-- Replacing $\Theta_R$ by $\widetilde{\Theta}_R$ preserves PSD unconditionally. -/
theorem tildePhiR_posSemidef [Fintype r] (R_mean R_std : Matrix r r ℝ)
    (Θ_R : (r → ℝ) → Matrix r r ℝ) (x_r : r → ℝ) : (tildePhiR R_mean R_std Θ_R x_r).PosSemidef :=
  phiR_posSemidef (tildeThetaR R_mean R_std Θ_R) x_r
end StandardizationMaps
/-- Concrete $2 \times 2$ witness showing that applying elementwise destandardization directly to
$\Phi_R = \Theta_R \Theta_R^\top$ destroys positive semidefiniteness. -/
theorem direct_standardization_destroys_posSemidef_witness :
    ∃ (R_sample : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (Θ_R₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, (R_sample k).PosSemidef) ∧ (sampleMatrixMean R_sample).PosSemidef ∧
      (∀ i j, 0 ≤ sampleMatrixStd R_sample i j) ∧ (Θ_R₀ * Θ_R₀ᵀ).PosSemidef ∧
      ¬ (sampleMatrixMean R_sample + sampleMatrixStd R_sample ⊙ (Θ_R₀ * Θ_R₀ᵀ)).PosSemidef := by
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
  let R_sample : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then L₀ * L₀ᵀ else L₁ * L₁ᵀ
  let Θ_R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 0]]
  have hpsd_outer : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (A * Aᵀ).PosSemidef := fun A ↦ by
    simpa only [phiR_def] using phiR_posSemidef (fun _ : Fin 2 → ℝ ↦ A) 0
  have hL0 : L₀ * L₀ᵀ = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hL1 : L₁ * L₁ᵀ = Matrix.of ![![1, -1], ![-1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hΘ : Θ_R₀ * Θ_R₀ᵀ = Matrix.of ![![1, 2], ![2, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Θ_R₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hmean : sampleMatrixMean R_sample = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sampleMatrixMean_apply, R_sample, hL0, hL1, Fin.sum_univ_two]
  have hstd : sampleMatrixStd R_sample = Matrix.of ![![0, 1], ![1, 0]] := by
    ext i j
    have hsq : (Fintype.card (Fin 2) : ℝ)⁻¹ *
        ∑ k : Fin 2, (R_sample k i j - sampleMatrixMean R_sample i j) ^ 2 =
        (Matrix.of ![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      rw [hmean]; fin_cases i <;> fin_cases j <;> norm_num [R_sample, hL0, hL1, Fin.sum_univ_two]
    rw [sampleMatrixStd_apply, hsq]; fin_cases i <;> fin_cases j <;> simp
  refine ⟨R_sample, Θ_R₀, fun k ↦ ?_, hmean ▸ Matrix.PosSemidef.one,
    fun i j ↦ sampleMatrixStd_nonneg R_sample i j, hpsd_outer Θ_R₀, ?_⟩
  · dsimp only [R_sample]; split_ifs <;> [exact hpsd_outer L₀; exact hpsd_outer L₁]
  · rw [hmean, hstd, hΘ]; intro hpsd
    have hnn : 0 ≤ (![(1 : ℝ), -1] ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Matrix.of ![![0, 1], ![1, 0]] ⊙ Matrix.of ![![1, 2], ![2, 4]]) *ᵥ ![(1 : ℝ), -1]) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hnn
end TrainingDatasetAndStandardization

/-! ### 4. Composite Training Loss, Frobenius Orthogonality, and Vector-Field Bounds -/
section CompositeLossAndBounds
open scoped Matrix.Norms.Frobenius
/-- Equivalence of squared Euclidean vector norms with `dotProduct`. -/
theorem euclidean_norm_sq_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 = v ⬝ᵥ v ∧ ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  have h1 : (EuclideanSpace.equiv n ℝ).symm v = WithLp.toLp 2 v := rfl
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  exact ⟨h1 ▸ h2, h2⟩
/-- Skew-symmetric and symmetric matrices are orthogonal in the Frobenius inner product. -/
theorem frobenius_inner_eq_zero_of_skewSymm_of_isSymm {n : Type*} [Fintype n]
    {A S : Matrix n n ℝ} (hA : Aᵀ = -A) (hS : Sᵀ = S) : ⟪A, S⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  have h1 : (Aᵀ * S).trace = -(A * S).trace := by rw [hA, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : (Aᵀ * S).trace = (A * S).trace := by
    calc (Aᵀ * S).trace = (Aᵀ * S)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Sᵀ * A).trace := by rw [transpose_mul, transpose_transpose]
      _ = (A * S).trace := by rw [hS, Matrix.trace_mul_comm]
  linarith
/-- Pythagorean Frobenius norm identity $\|A - S\|_F^2 = \|A\|_F^2 + \|S\|_F^2$. -/
theorem frobenius_norm_sub_sq_of_skewSymm_of_isSymm {n : Type*} [Fintype n]
    {A S : Matrix n n ℝ} (hA : Aᵀ = -A) (hS : Sᵀ = S) : ‖A - S‖ ^ 2 = ‖A‖ ^ 2 + ‖S‖ ^ 2 := by
  rw [norm_sub_sq_real, frobenius_inner_eq_zero_of_skewSymm_of_isSymm hA hS]; ring
/-- Pointwise Frobenius decoupling for skew-symmetric $J_1, J_2$ and symmetric $R_1, R_2$. -/
theorem frobenius_norm_pencil_diff_sq {n : Type*} [Fintype n] {J₁ J₂ R₁ R₂ : Matrix n n ℝ}
    (hJ₁ : J₁ᵀ = -J₁) (hJ₂ : J₂ᵀ = -J₂) (hR₁ : R₁.IsSymm) (hR₂ : R₂.IsSymm) :
    ‖(J₁ - R₁) - (J₂ - R₂)‖ ^ 2 = ‖J₁ - J₂‖ ^ 2 + ‖R₁ - R₂‖ ^ 2 := by
  have heq : (J₁ - R₁) - (J₂ - R₂) = (J₁ - J₂) - (R₁ - R₂) := by abel
  have hskew : (J₁ - J₂)ᵀ = -(J₁ - J₂) := by rw [transpose_sub, hJ₁, hJ₂]; abel
  rw [heq, frobenius_norm_sub_sq_of_skewSymm_of_isSymm hskew
    (by rw [transpose_sub, hR₁.eq, hR₂.eq])]
/-- Rowwise Cauchy--Schwarz Frobenius action inequality $\|M v\|_2^2 \le \|M\|_F^2 \|v\|_2^2$. -/
theorem euclidean_norm_mulVec_sq_le_frobenius_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let ve : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hfrob : ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm
  rw [PiLp.norm_sq_eq_of_L2, hfrob, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let row_i : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ M i j)
  have hinner : (M *ᵥ v) i = ⟪ve, row_i⟫_ℝ := by
    simp [ve, row_i, PiLp.inner_apply, Matrix.mulVec, dotProduct]
  have hrow_sq : ‖row_i‖ ^ 2 = ∑ j : n, M i j ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [row_i]
  calc ‖(WithLp.toLp 2 (M *ᵥ v)) i‖ ^ 2 = |(M *ᵥ v) i| ^ 2 := by rw [Real.norm_eq_abs]
    _ = |⟪ve, row_i⟫_ℝ| ^ 2 := by rw [hinner]
    _ ≤ (‖ve‖ * ‖row_i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ve row_i) 2
    _ = (∑ j : n, M i j ^ 2) * ‖ve‖ ^ 2 := by rw [mul_pow, hrow_sq, mul_comm]
/-- Euclidean norm submultiplicativity $\|M v\|_2 \le \|M\|_F \|v\|_2$. -/
theorem euclidean_norm_mulVec_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  have hsq := euclidean_norm_mulVec_sq_le_frobenius_sq M v; rw [← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
section LossFunctions
variable {r : ℕ} {s : Type*}
/-- Mean-squared Frobenius matrix-pencil loss $L_{J, R}$. -/
noncomputable def nnLossJR (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (1 / ((r : ℝ) ^ 2 * (χ.card : ℝ))) *
    ∑ k ∈ χ, ‖(Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)‖ ^ 2
/-- Definitional expansion of `nnLossJR`. -/
theorem nnLossJR_def (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) :
    nnLossJR χ Phi_J Phi_R x_sample J_target R_target = (1 / ((r : ℝ) ^ 2 * (χ.card : ℝ))) *
      ∑ k ∈ χ, ‖(Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)‖ ^ 2 := by rfl
/-- Mean-squared Euclidean right-hand-side dynamics loss $L_{\mathrm{rhs}}$. -/
noncomputable def nnLossRhs (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ)
    (dH_sample : s → Fin r → ℝ) : ℝ :=
  (1 / ((r : ℝ) * (χ.card : ℝ))) * ∑ k ∈ χ, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
    (((Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)) *ᵥ dH_sample k)‖ ^ 2
/-- Definitional expansion of `nnLossRhs`. -/
theorem nnLossRhs_def (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ)
    (dH_sample : s → Fin r → ℝ) : nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample =
      (1 / ((r : ℝ) * (χ.card : ℝ))) * ∑ k ∈ χ, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
        (((Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)) *ᵥ
          dH_sample k)‖ ^ 2 := by rfl
/-- Weighted composite training loss $L(\theta) = \lambda L_{J, R} + (1 - \lambda)
L_{\mathrm{rhs}}$. -/
noncomputable def nnTotalLoss (lam : ℝ) (χ : Finset s)
    (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ) (x_sample : s → Fin r → ℝ)
    (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) (dH_sample : s → Fin r → ℝ) : ℝ :=
  lam * nnLossJR χ Phi_J Phi_R x_sample J_target R_target +
    (1 - lam) * nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample
/-- Definitional expansion of `nnTotalLoss`. -/
theorem nnTotalLoss_def (lam : ℝ) (χ : Finset s)
    (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ) (x_sample : s → Fin r → ℝ)
    (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) (dH_sample : s → Fin r → ℝ) :
    nnTotalLoss lam χ Phi_J Phi_R x_sample J_target R_target dH_sample =
      lam * nnLossJR χ Phi_J Phi_R x_sample J_target R_target +
        (1 - lam) * nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample := by rfl
/-- Nonnegativity of `nnLossJR`. -/
theorem nnLossJR_nonneg (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ nnLossJR χ Phi_J Phi_R x_sample J_target R_target := by
  rw [nnLossJR_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Nonnegativity of `nnLossRhs`. -/
theorem nnLossRhs_nonneg (χ : Finset s) (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (x_sample : s → Fin r → ℝ) (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ)
    (dH_sample : s → Fin r → ℝ) :
    0 ≤ nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample := by
  rw [nnLossRhs_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Exact decoupled decomposition of `nnLossJR` into $J$ and $R$ squared Frobenius errors. -/
theorem nnLossJR_eq_decoupled_sum (χ : Finset s)
    {Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ} (x_sample : s → Fin r → ℝ)
    {J_target R_target : s → Matrix (Fin r) (Fin r) ℝ}
    (hPhiJ : ∀ k ∈ χ, (Phi_J (x_sample k))ᵀ = -Phi_J (x_sample k))
    (hJ : ∀ k ∈ χ, (J_target k)ᵀ = -J_target k)
    (hPhiR : ∀ k ∈ χ, (Phi_R (x_sample k)).IsSymm) (hR : ∀ k ∈ χ, (R_target k).IsSymm) :
    nnLossJR χ Phi_J Phi_R x_sample J_target R_target = (1 / ((r : ℝ) ^ 2 * (χ.card : ℝ))) *
      ∑ k ∈ χ, (‖Phi_J (x_sample k) - J_target k‖ ^ 2 + ‖Phi_R (x_sample k) - R_target k‖ ^ 2) := by
  rw [nnLossJR_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    frobenius_norm_pencil_diff_sq (hPhiJ k hk) (hJ k hk) (hPhiR k hk) (hR k hk)
/-- Exact zero-loss characterization of `nnLossJR` for $0 < r$ and nonempty $\chi$. -/
theorem nnLossJR_eq_zero_iff (hr : 0 < r) {χ : Finset s} (hχ : χ.Nonempty)
    {Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ} {x_sample : s → Fin r → ℝ}
    {J_target R_target : s → Matrix (Fin r) (Fin r) ℝ}
    (hPhiJ : ∀ k ∈ χ, (Phi_J (x_sample k))ᵀ = -Phi_J (x_sample k))
    (hJ : ∀ k ∈ χ, (J_target k)ᵀ = -J_target k)
    (hPhiR : ∀ k ∈ χ, (Phi_R (x_sample k)).IsSymm) (hR : ∀ k ∈ χ, (R_target k).IsSymm) :
    nnLossJR χ Phi_J Phi_R x_sample J_target R_target = 0 ↔
      ∀ k ∈ χ, Phi_J (x_sample k) = J_target k ∧ Phi_R (x_sample k) = R_target k := by
  rw [nnLossJR_eq_decoupled_sum χ x_sample hPhiJ hJ hPhiR hR]
  have hden_pos : 0 < (r : ℝ) ^ 2 * (χ.card : ℝ) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hr) 2) (Nat.cast_pos.mpr hχ.card_pos)
  rw [mul_eq_zero, or_iff_right (one_div_ne_zero hden_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun k _ ↦ ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  have h1 : ‖Phi_J (x_sample k) - J_target k‖ ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖Phi_R (x_sample k) - R_target k‖]) (sq_nonneg _)
  have h2 : ‖Phi_R (x_sample k) - R_target k‖ ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖Phi_J (x_sample k) - J_target k‖]) (sq_nonneg _)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))⟩
/-- Nonnegativity and exact zero-loss characterization of `nnTotalLoss` for $\lambda \in (0, 1)$. -/
theorem nnTotalLoss_eq_zero_iff (hr : 0 < r) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {χ : Finset s} (hχ : χ.Nonempty) {Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    {x_sample : s → Fin r → ℝ} {J_target R_target : s → Matrix (Fin r) (Fin r) ℝ}
    (dH_sample : s → Fin r → ℝ)
    (hPhiJ : ∀ k ∈ χ, (Phi_J (x_sample k))ᵀ = -Phi_J (x_sample k))
    (hJ : ∀ k ∈ χ, (J_target k)ᵀ = -J_target k)
    (hPhiR : ∀ k ∈ χ, (Phi_R (x_sample k)).IsSymm) (hR : ∀ k ∈ χ, (R_target k).IsSymm) :
    0 ≤ nnTotalLoss lam χ Phi_J Phi_R x_sample J_target R_target dH_sample ∧
      (nnTotalLoss lam χ Phi_J Phi_R x_sample J_target R_target dH_sample = 0 ↔
        ∀ k ∈ χ, Phi_J (x_sample k) = J_target k ∧ Phi_R (x_sample k) = R_target k) := by
  obtain ⟨hlam0, hlam1⟩ := hlam; have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hJR_nn := nnLossJR_nonneg χ Phi_J Phi_R x_sample J_target R_target
  have hRhs_nn := nnLossRhs_nonneg χ Phi_J Phi_R x_sample J_target R_target dH_sample
  refine ⟨by rw [nnTotalLoss_def]; nlinarith, ⟨fun htot ↦ ?_, fun hall ↦ ?_⟩⟩
  · rw [nnTotalLoss_def] at htot
    exact (nnLossJR_eq_zero_iff hr hχ hPhiJ hJ hPhiR hR).mp (by nlinarith)
  · have hJR0 := (nnLossJR_eq_zero_iff hr hχ hPhiJ hJ hPhiR hR).mpr hall
    have hRhs0 : nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample = 0 := by
      rw [nnLossRhs_def]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ ?_)
      obtain ⟨hJk, hRk⟩ := hall k hk; simp [hJk, hRk]
    rw [nnTotalLoss_def, hJR0, hRhs0, mul_zero, mul_zero, add_zero]
/-- Dominance $L_{\mathrm{rhs}} \le r \, B_{dH}^2 \, L_{J, R}$ for bounded $\|D\check{H}_k\|_2$. -/
theorem nnLossRhs_le_mul_nnLossJR (χ : Finset s)
    (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ) (x_sample : s → Fin r → ℝ)
    (J_target R_target : s → Matrix (Fin r) (Fin r) ℝ) (dH_sample : s → Fin r → ℝ) {B_dH : ℝ}
    (hB : ∀ k ∈ χ, ‖WithLp.toLp 2 (dH_sample k)‖ ≤ B_dH) :
    nnLossRhs χ Phi_J Phi_R x_sample J_target R_target dH_sample ≤
      (r : ℝ) * B_dH ^ 2 * nnLossJR χ Phi_J Phi_R x_sample J_target R_target := by
  by_cases hr : r = 0
  · subst hr; simp [nnLossRhs_def, nnLossJR_def]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    rw [nnLossRhs_def, nnLossJR_def]
    have hsum : (∑ k ∈ χ, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (((Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)) *ᵥ
            dH_sample k)‖ ^ 2) ≤ B_dH ^ 2 * ∑ k ∈ χ,
          ‖(Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      set Δ := (Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)
      change ‖WithLp.toLp 2 (Δ *ᵥ dH_sample k)‖ ^ 2 ≤ B_dH ^ 2 * ‖Δ‖ ^ 2
      have hcs := euclidean_norm_mulVec_sq_le_frobenius_sq Δ (dH_sample k)
      have hd := pow_le_pow_left₀ (norm_nonneg _) (hB k hk) 2
      nlinarith [sq_nonneg ‖Δ‖]
    have hrc : 1 / ((r : ℝ) * (χ.card : ℝ)) =
        (r : ℝ) * (1 / ((r : ℝ) ^ 2 * (χ.card : ℝ))) := by
      by_cases hc : (χ.card : ℝ) = 0 <;> [simp [hc]; field_simp [hr_pos.ne', hc]]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / ((r : ℝ) * (χ.card : ℝ)))
    linarith [show (1 / ((r : ℝ) * (χ.card : ℝ))) * (B_dH ^ 2 * ∑ k ∈ χ,
        ‖(Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)‖ ^ 2) =
      (r : ℝ) * B_dH ^ 2 * ((1 / ((r : ℝ) ^ 2 * (χ.card : ℝ))) * ∑ k ∈ χ,
        ‖(Phi_J (x_sample k) - Phi_R (x_sample k)) - (J_target k - R_target k)‖ ^ 2) by
      rw [hrc]; ring]
end LossFunctions
section VectorFieldDiscrepancy
variable {N r m : Type*} [Fintype N] [Fintype r] [Fintype m]
/-- Reduced ODE vector field of `GMG-POD-ROM`. -/
noncomputable def gmgRomVectorField [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) : r → ℝ :=
  stateDepPHVectorField (linGmgReducedJ J R V) (linGmgReducedR J R V)
    (V.pinv * B) (linGmgGradH gradH V) x_r u
/-- Definitional expansion of `gmgRomVectorField`. -/
theorem gmgRomVectorField_def [DecidableEq N] [DecidableEq r]
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) :
    gmgRomVectorField J R B gradH V x_r u = stateDepPHVectorField (linGmgReducedJ J R V)
      (linGmgReducedR J R V) (V.pinv * B) (linGmgGradH gradH V) x_r u := by rfl
/-- Reduced ODE vector field of `GMG-POD-NN-ROM`. -/
noncomputable def nnRomVectorField (Phi_J Phi_R : (r → ℝ) → Matrix r r ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) : r → ℝ :=
  stateDepPHVectorField Phi_J Phi_R (V.pinv * B) (linGmgGradH gradH V) x_r u
/-- Definitional expansion of `nnRomVectorField`. -/
theorem nnRomVectorField_def (Phi_J Phi_R : (r → ℝ) → Matrix r r ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) :
    nnRomVectorField Phi_J Phi_R B gradH V x_r u =
      stateDepPHVectorField Phi_J Phi_R (V.pinv * B) (linGmgGradH gradH V) x_r u := by rfl
/-- Exact input-port cancellation between `nnRomVectorField` and `gmgRomVectorField`. -/
theorem nnRomVectorField_sub_gmgRomVectorField [DecidableEq N] [DecidableEq r]
    (Phi_J Phi_R : (r → ℝ) → Matrix r r ℝ) (J R : (N → ℝ) → Matrix N N ℝ)
    (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) :
    nnRomVectorField Phi_J Phi_R B gradH V x_r u - gmgRomVectorField J R B gradH V x_r u =
      ((Phi_J x_r - Phi_R x_r) -
        (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r)) *ᵥ linGmgGradH gradH V x_r := by
  rw [nnRomVectorField_def, gmgRomVectorField_def, stateDepPHVectorField_def,
    stateDepPHVectorField_def, add_sub_add_right_eq_sub, ← sub_mulVec]
/-- Pointwise Euclidean ODE vector-field discrepancy bound uniformly over all port inputs $u$. -/
theorem norm_nnRomVectorField_sub_gmgRomVectorField_le [DecidableEq N] [DecidableEq r]
    (Phi_J Phi_R : (r → ℝ) → Matrix r r ℝ) (J R : (N → ℝ) → Matrix N N ℝ)
    (B : Matrix N m ℝ) (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N r ℝ) (x_r : r → ℝ) (u : m → ℝ) :
    ‖WithLp.toLp 2 (nnRomVectorField Phi_J Phi_R B gradH V x_r u -
        gmgRomVectorField J R B gradH V x_r u)‖ ≤
      ‖(Phi_J x_r - Phi_R x_r) - (linGmgReducedJ J R V x_r - linGmgReducedR J R V x_r)‖ *
        ‖WithLp.toLp 2 (linGmgGradH gradH V x_r)‖ := by
  rw [nnRomVectorField_sub_gmgRomVectorField]; exact euclidean_norm_mulVec_le_frobenius _ _
end VectorFieldDiscrepancy
/-- `nnLossRhs` equals the normalized mean-squared Euclidean ODE vector-field error. -/
theorem nnLossRhs_eq_mean_sq_vectorField_diff {N m : Type*} {r : ℕ} {s : Type*}
    [Fintype N] [DecidableEq N] [Fintype m] (χ : Finset s)
    (Phi_J Phi_R : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (J R : (N → ℝ) → Matrix N N ℝ) (B : Matrix N m ℝ)
    (gradH : (N → ℝ) → (N → ℝ)) (V : Matrix N (Fin r) ℝ) (X : Matrix N s ℝ) (u : s → m → ℝ) :
    nnLossRhs χ Phi_J Phi_R (reducedSnapshotCol V X)
        (sampleReducedJ J R V X) (sampleReducedR J R V X) (sampleReducedGradH gradH V X) =
      (1 / ((r : ℝ) * (χ.card : ℝ))) * ∑ k ∈ χ,
        ‖WithLp.toLp 2 (nnRomVectorField Phi_J Phi_R B gradH V (reducedSnapshotCol V X k) (u k) -
          gmgRomVectorField J R B gradH V (reducedSnapshotCol V X k) (u k))‖ ^ 2 := by
  rw [nnLossRhs_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nnRomVectorField_sub_gmgRomVectorField, sampleReducedJ_def, sampleReducedR_def,
    sampleReducedGradH_eq_linGmgGradH]; rfl
end CompositeLossAndBounds

/-! ### 5. End-to-End `GMG-POD-NN-ROM` Structure Preservation and MSD Benchmark Synthesis -/

section EndToEndAndMSDNonVacuity
/-- Online neural interconnection matrix $\widetilde{\Phi}_J$ of `GMG-POD-NN-ROM`. -/
def gmgPodNnPhiJ {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (J_mean J_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ := tildePhiJ J_mean J_std (thetaJ (annThetaJR Φ a hin hout)) x_r
/-- Definitional expansion of `gmgPodNnPhiJ`. -/
theorem gmgPodNnPhiJ_def {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (J_mean J_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    gmgPodNnPhiJ Φ a hin hout J_mean J_std x_r =
      tildePhiJ J_mean J_std (thetaJ (annThetaJR Φ a hin hout)) x_r := by rfl
/-- Online neural dissipation matrix $\widetilde{\Phi}_R$ of `GMG-POD-NN-ROM`. -/
def gmgPodNnPhiR {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (R_mean R_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ := tildePhiR R_mean R_std (thetaR (annThetaJR Φ a hin hout)) x_r
/-- Definitional expansion of `gmgPodNnPhiR`. -/
theorem gmgPodNnPhiR_def {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (R_mean R_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    gmgPodNnPhiR Φ a hin hout R_mean R_std x_r =
      tildePhiR R_mean R_std (thetaR (annThetaJR Φ a hin hout)) x_r := by rfl
/-- Unconditional skew-symmetry of `gmgPodNnPhiJ`. -/
theorem gmgPodNnPhiJ_skewSymm {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (J_mean J_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    (gmgPodNnPhiJ Φ a hin hout J_mean J_std x_r)ᵀ = -gmgPodNnPhiJ Φ a hin hout J_mean J_std x_r :=
  tildePhiJ_skewSymm J_mean J_std _ x_r
/-- Unconditional symmetry of `gmgPodNnPhiR`. -/
theorem gmgPodNnPhiR_isSymm {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (R_mean R_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    (gmgPodNnPhiR Φ a hin hout R_mean R_std x_r).IsSymm := tildePhiR_isSymm R_mean R_std _ x_r
/-- Unconditional positive semidefiniteness of `gmgPodNnPhiR`. -/
theorem gmgPodNnPhiR_posSemidef {r : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r * r) (R_mean R_std : Matrix (Fin r) (Fin r) ℝ) (x_r : Fin r → ℝ) :
    (gmgPodNnPhiR Φ a hin hout R_mean R_std x_r).PosSemidef :=
  tildePhiR_posSemidef R_mean R_std _ x_r
/-- Continuity of `gmgPodNnPhiJ` and `gmgPodNnPhiR` for any continuous scalar activation $a$. -/
theorem continuous_gmgPodNnPhiJ_and_PhiR {r : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std R_mean R_std : Matrix (Fin r) (Fin r) ℝ) :
    Continuous (gmgPodNnPhiJ Φ a hin hout J_mean J_std) ∧
      Continuous (gmgPodNnPhiR Φ a hin hout R_mean R_std) := by
  obtain ⟨hΘJ, hΘR⟩ := continuous_thetaJ_and_thetaR_annThetaJR Φ ha hin hout
  obtain ⟨htJ, htR⟩ := continuous_tildeThetaJ_and_tildeThetaR J_mean J_std R_mean R_std hΘJ hΘR
  exact ⟨continuous_phiJ htJ, continuous_phiR htR⟩
section OnlineROM
variable {N m : Type*} {r : ℕ} [Fintype N] [Fintype m]
  {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ}
  {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N (Fin r) ℝ}
/-- Bounded-below structure preservation and collocated output of `GMG-POD-NN-ROM`. -/
theorem gmgPodNnRom_isBoundedBelowStateDepPH (hPH : IsStateDepPH J R H gradH)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std R_mean R_std : Matrix (Fin r) (Fin r) ℝ) :
    IsBoundedBelowStateDepPH
        (gmgPodNnPhiJ Φ a hin hout J_mean J_std) (gmgPodNnPhiR Φ a hin hout R_mean R_std)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      (∀ x_r, stateDepPHOutput (V.pinv * B) (linGmgGradH gradH V) x_r =
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r) := by
  obtain ⟨_, _, hH, hmin⟩ := isStateDepPH_iff.mp hPH
  obtain ⟨x_e, _, hle⟩ := hasMinimumCondition_iff.mp hmin
  have hHeq : linGmgHamiltonian H V = fun z ↦ H (V *ᵥ z) := funext (linGmgHamiltonian_apply H V)
  refine ⟨isBoundedBelowStateDepPH_iff.mpr
    ⟨gmgPodNnPhiJ_skewSymm Φ a hin hout J_mean J_std,
     gmgPodNnPhiR_posSemidef Φ a hin hout R_mean R_std,
     fun x_r ↦ by
       rw [hHeq, linGmgGradH_apply]; exact Dynamics.hasFDerivAt_comp_mulVec V x_r (hH (V *ᵥ x_r)),
     ⟨H x_e, by rintro _ ⟨x_r, rfl⟩; rw [linGmgHamiltonian_apply]; exact hle (V *ᵥ x_r)⟩⟩,
    fun x_r ↦ by rw [stateDepPHOutput_def, linGmg_output_eq_collocated gradH hBV x_r,
      gmgReducedOutput_apply]⟩
/-- Full `IsStateDepPH` preservation of `GMG-POD-NN-ROM` when $x_e \in \mathrm{range}(V)$. -/
theorem gmgPodNnRom_isStateDepPH_of_mem_range {x_e : N → ℝ} (hPH : IsStateDepPH J R H gradH)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hle : ∀ x, H x_e ≤ H x) (hrange : x_e ∈ LinearMap.range V.mulVecLin)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std R_mean R_std : Matrix (Fin r) (Fin r) ℝ) :
    IsStateDepPH
        (gmgPodNnPhiJ Φ a hin hout J_mean J_std) (gmgPodNnPhiR Φ a hin hout R_mean R_std)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      (∀ x_r, stateDepPHOutput (V.pinv * B) (linGmgGradH gradH V) x_r =
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r) := by
  obtain ⟨hbdd, hOut⟩ :=
    gmgPodNnRom_isBoundedBelowStateDepPH hPH hBV Φ a hin hout J_mean J_std R_mean R_std
  rw [isBoundedBelowStateDepPH_iff] at hbdd
  have hgrad : gradH x_e = 0 :=
    gradH_eq_zero_of_forall_le ((isStateDepPH_iff.mp hPH).2.2.1 x_e) hle
  exact ⟨isStateDepPH_iff.mpr ⟨hbdd.1, hbdd.2.1, hbdd.2.2.1,
    hasMinimumCondition_iff.mpr (linGmg_hasMinimumCondition_of_mem_range hgrad hle hrange)⟩, hOut⟩
end OnlineROM
private lemma tendsto_cocompact_mulVec_of_inj {N : Type*} {r : ℕ} [Finite N]
    {V : Matrix N (Fin r) ℝ} (hV : Function.Injective V.mulVec) :
    Filter.Tendsto (fun z ↦ V *ᵥ z)
      (Filter.cocompact (Fin r → ℝ)) (Filter.cocompact (N → ℝ)) := by
  cases nonempty_fintype N
  have hunit : IsUnit (Vᴴ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hV)
  have hpinv : V.pinv * V = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hV, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  rw [Filter.tendsto_def]; intro s hs; obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  refine Filter.mem_cocompact.mpr ⟨(fun x : N → ℝ ↦ V.pinv *ᵥ x) '' K,
    hK.image (continuous_const.matrix_mulVec continuous_id), fun z hz ↦ hKs fun hVz ↦ hz ?_⟩
  exact ⟨V *ᵥ z, hVz, by change V.pinv *ᵥ (V *ᵥ z) = z; rw [mulVec_mulVec, hpinv, one_mulVec]⟩
section OnlineROMCoerciveAndPassivity
variable {N m : Type*} {r : ℕ} [Fintype N] [Fintype m]
  {J R : (N → ℝ) → Matrix N N ℝ} {B : Matrix N m ℝ}
  {H : (N → ℝ) → ℝ} {gradH : (N → ℝ) → (N → ℝ)} {V : Matrix N (Fin r) ℝ}
/-- Full `IsStateDepPH` preservation of `GMG-POD-NN-ROM` for coercive $H$ and injective $V$. -/
theorem gmgPodNnRom_isStateDepPH_of_coercive (hPH : IsStateDepPH J R H gradH)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hcoerc : Filter.Tendsto H (Filter.cocompact (N → ℝ)) Filter.atTop)
    (hV : Function.Injective V.mulVec)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std R_mean R_std : Matrix (Fin r) (Fin r) ℝ) :
    IsStateDepPH
        (gmgPodNnPhiJ Φ a hin hout J_mean J_std) (gmgPodNnPhiR Φ a hin hout R_mean R_std)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      (∀ x_r, stateDepPHOutput (V.pinv * B) (linGmgGradH gradH V) x_r =
        gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) x_r) := by
  obtain ⟨hbdd, hOut⟩ :=
    gmgPodNnRom_isBoundedBelowStateDepPH hPH hBV Φ a hin hout J_mean J_std R_mean R_std
  rw [isBoundedBelowStateDepPH_iff] at hbdd
  have hHeq : linGmgHamiltonian H V = H ∘ (fun z ↦ V *ᵥ z) := funext (linGmgHamiltonian_apply H V)
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr fun x ↦ ((isStateDepPH_iff.mp hPH).2.2.1 x).continuousAt
  have hHr_cont : Continuous (linGmgHamiltonian H V) := by
    rw [hHeq]; exact hH_cont.comp (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨z_e, hz_min⟩ := hHr_cont.exists_forall_le
    (by rw [hHeq]; exact hcoerc.comp (tendsto_cocompact_mulVec_of_inj hV))
  exact ⟨isStateDepPH_iff.mpr ⟨hbdd.1, hbdd.2.1, hbdd.2.2.1,
    hasMinimumCondition_iff.mpr ⟨z_e, gradH_eq_zero_of_forall_le (hbdd.2.2.1 z_e) hz_min,
      hz_min⟩⟩, hOut⟩
/-- Instantaneous power balance and Willems' passivity inequality for `GMG-POD-NN-ROM`. -/
theorem gmgPodNnRom_dissipation_inequality {x_r : ℝ → Fin r → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hPH : IsStateDepPH J R H gradH)
    (hBV : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hgrad_cont : Continuous gradH) (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std R_mean R_std : Matrix (Fin r) (Fin r) ℝ)
    (htraj : IsStateDepPHTrajectoryOn
      (gmgPodNnPhiJ Φ a hin hout J_mean J_std) (gmgPodNnPhiR Φ a hin hout R_mean R_std)
      (V.pinv * B) (linGmgGradH gradH V) x_r u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun τ ↦ linGmgHamiltonian H V (x_r τ))
        (gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) (x_r t) ⬝ᵥ u t -
          linGmgGradH gradH V (x_r t) ⬝ᵥ
            (gmgPodNnPhiR Φ a hin hout R_mean R_std (x_r t)) *ᵥ
              linGmgGradH gradH V (x_r t)) t) ∧
    linGmgHamiltonian H V (x_r t₁) - linGmgHamiltonian H V (x_r t₀) ≤
      ∫ t in t₀..t₁, gmgReducedOutput B gradH (fun z ↦ V *ᵥ z) (x_r t) ⬝ᵥ u t := by
  obtain ⟨hbdd, hOut⟩ :=
    gmgPodNnRom_isBoundedBelowStateDepPH hPH hBV Φ a hin hout J_mean J_std R_mean R_std
  have hbdd_iff := isBoundedBelowStateDepPH_iff.mp hbdd
  have hx_cont : ContinuousOn x_r (Set.Icc t₀ t₁) := fun t ht' ↦
    ((isStateDepPHTrajectoryOn_iff.mp htraj) t ht').continuousAt.continuousWithinAt
  have hVcont : Continuous (fun z : Fin r → ℝ ↦ V *ᵥ z) :=
    continuous_const.matrix_mulVec continuous_id
  have hgr_cont : Continuous (linGmgGradH gradH V) := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply, ← linGmgGradH_def] using
      (Dynamics.mulVecCLM Vᵀ).continuous.comp (hgrad_cont.comp hVcont)
  have hRg_cont : Continuous
      (fun z ↦ (gmgPodNnPhiR Φ a hin hout R_mean R_std z) *ᵥ linGmgGradH gradH V z) :=
    (continuous_gmgPodNnPhiJ_and_PhiR Φ ha hin hout J_mean J_std R_mean R_std).2.matrix_mulVec
      hgr_cont
  refine ⟨fun t ht' ↦ ?_, ?_⟩
  · have hd := hasDerivAt_H_along_stateDepPHTrajectory hbdd_iff.1 hbdd_iff.2.2.1 htraj ht'
    rwa [hOut (x_r t)] at hd
  · have hineq := stateDepPH_dissipation_inequality_of_continuous ht hbdd htraj
      (hgr_cont.comp_continuousOn hx_cont) (hRg_cont.comp_continuousOn hx_cont) hu
    rwa [integral_congr fun t _ ↦ by rw [hOut (x_r t)]] at hineq
end OnlineROMCoerciveAndPassivity
/-- Pointwise nonsingularity `IsNonsingularStateDepPH` of `GMG-POD-NN-ROM`. -/
theorem gmgPodNnRom_isNonsingularStateDepPH {r : ℕ}
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r * r)
    (J_mean J_std : Matrix (Fin r) (Fin r) ℝ)
    {R_mean : Matrix (Fin r) (Fin r) ℝ} (hmean : R_mean.IsLowerTriangular)
    (R_std : Matrix (Fin r) (Fin r) ℝ)
    (hdiag : ∀ x_r i, tildeThetaR R_mean R_std (thetaR (annThetaJR Φ a hin hout)) x_r i i ≠ 0) :
    IsNonsingularStateDepPH
      (gmgPodNnPhiJ Φ a hin hout J_mean J_std) (gmgPodNnPhiR Φ a hin hout R_mean R_std) :=
  isNonsingularStateDepPH_iff.mpr fun x_r ↦
    phiJ_sub_phiR_det_ne_zero_of_isLowerTriangular _
      (isLowerTriangular_tildeThetaR hmean R_std (isLowerTriangular_thetaR _ x_r)) (hdiag x_r)

/-! #### Concrete $n = 2$ ($N = 4$) Nonlinear Mass-Spring-Damper Pipeline Witness -/
private abbrev msdFin4Equiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
private def msdPermMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if msdFin4Equiv i = j then 1 else 0
private lemma msdPermMat_mulVec (x : Fin 4 → ℝ) : msdPermMat *ᵥ x = x ∘ msdFin4Equiv := by
  ext i; simp [msdPermMat, Matrix.mulVec, dotProduct]
private lemma msdPermMat_transpose_mulVec (w : Fin 2 ⊕ Fin 2 → ℝ) :
    msdPermMatᵀ *ᵥ w = w ∘ msdFin4Equiv.symm := by
  ext j
  have hsum : (∑ i : Fin 2 ⊕ Fin 2, (if msdFin4Equiv i = j then (1 : ℝ) else 0) * w i) =
      w (msdFin4Equiv.symm j) :=
    Finset.sum_eq_single (msdFin4Equiv.symm j)
      (fun i _ hi ↦ by
        simp [show msdFin4Equiv i ≠ j from fun h ↦ hi (msdFin4Equiv.injective (by simp [h]))])
      (fun ha ↦ absurd (Finset.mem_univ _) ha) |>.trans (by simp)
  simpa [msdPermMat, Matrix.mulVec, dotProduct] using hsum
private abbrev msdFin4J : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ ↦ (msdJ 2).submatrix msdFin4Equiv.symm msdFin4Equiv.symm
private abbrev msdFin4R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x ↦ (msdR (msdRelVelDamping 2 1 1) 1 (x ∘ msdFin4Equiv)).submatrix
    msdFin4Equiv.symm msdFin4Equiv.symm
private noncomputable abbrev msdFin4H : (Fin 4 → ℝ) → ℝ :=
  fun x ↦ msdHamiltonian (fun _ : Fin 2 ↦ 1) 1 1 (x ∘ msdFin4Equiv)
private abbrev msdFin4GradH : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  fun x ↦ msdGradH (fun _ : Fin 2 ↦ 1) 1 1 (x ∘ msdFin4Equiv) ∘ msdFin4Equiv.symm
private abbrev msdFin4PortB : Matrix (Fin 4) (Fin 1) ℝ :=
  (msdPortB 2).submatrix msdFin4Equiv.symm id
private abbrev msdFin4VPOD : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0], ![0]]
private abbrev msdFin4Basis : Matrix (Fin 4) (Fin 2) ℝ :=
  (podAugmentedBasis msdFin4PortB msdFin4VPOD).submatrix id (finSumFinEquiv (m := 1) (n := 1)).symm
private abbrev msdFin4Snapshots : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
private abbrev msdWitnessANN : NeuralNetwork.ANN :=
  ⟨2, 4, NeuralNetwork.ANNChain.cons ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩
    (.single ⟨Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]], ![1, -1, 0, 1]⟩)⟩
private lemma msdFin4PortB_eq : msdFin4PortB = Matrix.of ![![0], ![0], ![1], ![0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [msdFin4PortB, show msdFin4Equiv.symm 0 = Sum.inl 0 from rfl,
      show msdFin4Equiv.symm 1 = Sum.inl 1 from rfl,
      show msdFin4Equiv.symm 2 = Sum.inr 0 from rfl,
      show msdFin4Equiv.symm 3 = Sum.inr 1 from rfl, msdPortB_inl, msdPortB_inr]
private lemma msdFin4Basis_eq : msdFin4Basis = Matrix.of ![![0, 1], ![0, 0], ![1, 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [msdFin4Basis, show (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 from rfl,
      show (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 from rfl,
      podAugmentedBasis_apply_inl, podAugmentedBasis_apply_inr, msdFin4PortB_eq, msdFin4VPOD]
private lemma msdFin4Basis_quad (M : Matrix (Fin 4) (Fin 4) ℝ) :
    msdFin4Basisᵀ * M * msdFin4Basis = Matrix.of ![![M 2 2, M 2 0], ![M 0 2, M 0 0]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [msdFin4Basis_eq, Matrix.mul_apply, Fin.sum_univ_four]
private lemma msdFin4_inv_J_sub_R (x : Fin 4 → ℝ) :
    (msdFin4J x - msdFin4R x)⁻¹ =
      ((msdJ 2 - msdR (msdRelVelDamping 2 1 1) 1 (x ∘ msdFin4Equiv))⁻¹).submatrix
        msdFin4Equiv.symm msdFin4Equiv.symm := by
  set A := msdJ 2 - msdR (msdRelVelDamping 2 1 1) 1 (x ∘ msdFin4Equiv)
  have hunit : IsUnit A.det := by rw [msd_det_J_sub_R]; exact isUnit_one
  change (A.submatrix msdFin4Equiv.symm msdFin4Equiv.symm)⁻¹ = _
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv A A⁻¹ msdFin4Equiv.symm msdFin4Equiv.symm msdFin4Equiv.symm,
    Matrix.mul_nonsing_inv A hunit]
  ext i j; simp [Matrix.one_apply]
private lemma msdFin4_pencil_eq (z : Fin 2 → ℝ) :
    msdFin4Basisᵀ * ((msdFin4J (msdFin4Basis *ᵥ z) - msdFin4R (msdFin4Basis *ᵥ z))⁻¹)ᵀ *
        msdFin4Basis = Matrix.of ![![0, -1], ![1, -(1 + z 0 ^ 2)]] := by
  rw [msdFin4Basis_quad, msdFin4_inv_J_sub_R, msd_inv_J_sub_R]
  set y : Fin 2 ⊕ Fin 2 → ℝ := (msdFin4Basis *ᵥ z) ∘ msdFin4Equiv
  have hv0 : y (Sum.inr 0) = z 0 := by
    change (msdFin4Basis *ᵥ z) 2 = z 0
    simp [msdFin4Basis_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : y (Sum.inr 1) = 0 := by
    change (msdFin4Basis *ᵥ z) 3 = 0
    simp [msdFin4Basis_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he0 : msdFin4Equiv.symm 0 = Sum.inl 0 := rfl
  have he2 : msdFin4Equiv.symm 2 = Sum.inr 0 := rfl
  ext a b; fin_cases a <;> fin_cases b
  · simp [he2]
  · simp [he0, he2]
  · simp [he0, he2]
  · simp only [Fin.mk_one, Fin.isValue, transpose_apply, submatrix_apply, he0, fromBlocks_apply₁₁,
      Matrix.neg_apply, msdR22_apply, ↓reduceIte, Fin.val_zero, zero_add, Nat.one_lt_ofNat,
      lt_self_iff_false, ↓reduceDIte, (by decide : ¬ (0 : ℕ) + 1 = 2), add_zero, Matrix.of_apply,
      Matrix.cons_val_one]
    rw [msdRelVelDamping_of_lt 1 1 y 0 (by decide : (0 : Fin 2).val + 1 < 2)]
    change -(1 + 1 * (y (Sum.inr 1) - y (Sum.inr 0)) ^ 2) = -(1 + z 0 ^ 2); rw [hv0, hv1]; ring
private lemma msdFin4_reducedR_eq (z : Fin 2 → ℝ) :
    linGmgReducedR msdFin4J msdFin4R msdFin4Basis z =
      Matrix.of ![![1 + z 0 ^ 2, 0], ![0, 0]] := by
  have hNS : (msdFin4J (msdFin4Basis *ᵥ z) - msdFin4R (msdFin4Basis *ᵥ z)).det ≠ 0 := by
    change ((msdJ 2 - msdR (msdRelVelDamping 2 1 1) 1
      ((msdFin4Basis *ᵥ z) ∘ msdFin4Equiv)).submatrix
      msdFin4Equiv.symm msdFin4Equiv.symm).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self, msd_det_J_sub_R]; exact one_ne_zero
  have hG : IsLinGmgNonsingularAt msdFin4J msdFin4R msdFin4Basis z := by
    rw [isLinGmgNonsingularAt_iff, msdFin4_pencil_eq z]; norm_num [Matrix.det_fin_two]
  have hsub := linGmg_reduced_sub_eq_inv_pencil hNS hG
  have hpenT : msdFin4Basisᵀ *
      (msdFin4J (msdFin4Basis *ᵥ z) - msdFin4R (msdFin4Basis *ᵥ z))⁻¹ * msdFin4Basis =
      (Matrix.of ![![0, -1], ![1, -(1 + z 0 ^ 2)]])ᵀ := by
    rw [← msdFin4_pencil_eq z]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hinv : ((Matrix.of ![![0, -1], ![1, -(1 + z 0 ^ 2)]])ᵀ)⁻¹ =
      Matrix.of ![![-(1 + z 0 ^ 2), -1], ![1, 0]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hpenT, hinv] at hsub
  have hJskew : (linGmgReducedJ msdFin4J msdFin4R msdFin4Basis z)ᵀ =
      -linGmgReducedJ msdFin4J msdFin4R msdFin4Basis z := by
    rw [linGmgReducedJ_def]; refine Dynamics.congruence_skewSymm ?_ _
    dsimp only [msdFin4J]; rw [transpose_submatrix, msdJ_skewSymm]; ext; rfl
  have hRsym : (linGmgReducedR msdFin4J msdFin4R msdFin4Basis z).IsSymm := by
    have hpsd : (linGmgReducedR msdFin4J msdFin4R msdFin4Basis z).PosSemidef := by
      rw [linGmgReducedR_def]; refine Dynamics.congruence_posSemidef ?_ _
      exact (msdR_posSemidef
        (fun i _ ↦ msdRelVelDamping_nonneg zero_le_one zero_le_one _ i) zero_le_one).submatrix _
    rw [Matrix.IsSymm]
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian
  set Jr := linGmgReducedJ msdFin4J msdFin4R msdFin4Basis z
  set Rr := linGmgReducedR msdFin4J msdFin4R msdFin4Basis z
  have hRr_eq : Rr = (-1 / 2 : ℝ) • ((Jr - Rr) + (Jr - Rr)ᵀ) := by
    rw [transpose_sub, hJskew, hRsym.eq]; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]; ring
  have htrans : (Matrix.of ![![-(1 + z 0 ^ 2), -1], ![1, 0]])ᵀ =
      Matrix.of ![![-(1 + z 0 ^ 2), 1], ![-1, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hRr_eq, hsub, htrans]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
private lemma msdWitness_tildeThetaR_diag (z : Fin 2 → ℝ) :
    tildeThetaR (r := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1)
        (thetaR (annThetaJR (r := 2) msdWitnessANN reluAct rfl rfl)) z 0 0 = 1 + max 0 (z 0) ∧
      tildeThetaR (r := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1)
        (thetaR (annThetaJR (r := 2) msdWitnessANN reluAct rfl rfl)) z 1 1 = 1 := by
  have hfp0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have hfp1 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := rfl
  refine ⟨?_, ?_⟩
  · simp only [tildeThetaR_apply, Matrix.zero_apply, Matrix.of_apply, Pi.one_apply, one_mul,
      zero_add, thetaR_apply, le_refl, ↓reduceIte, annThetaJR_apply,
      NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, hfp0]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, NeuralNetwork.multidimAct_apply,
      reluAct_apply, add_comm]
  · simp only [tildeThetaR_apply, Matrix.zero_apply, Matrix.of_apply, Pi.one_apply, one_mul,
      zero_add, thetaR_apply, le_refl, ↓reduceIte, annThetaJR_apply,
      NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, hfp1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Joint intended-domain non-vacuity theorem instantiating Sections 1--4 simultaneously on the
$n = 2$ ($N = 4$, $m = 1$, $k = 1$, $r = 2$) nonlinear mass-spring-damper benchmark. -/
theorem msd_gmg_pod_nn_joint_nonvacuity :
    let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    let J : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ (msdJ 2).submatrix e.symm e.symm
    let R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x ↦ (msdR (msdRelVelDamping 2 1 1) 1 (x ∘ e)).submatrix e.symm e.symm
    let H : (Fin 4 → ℝ) → ℝ := fun x ↦ msdHamiltonian (fun _ : Fin 2 ↦ 1) 1 1 (x ∘ e)
    let gradH : (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun x ↦ msdGradH (fun _ : Fin 2 ↦ 1) 1 1 (x ∘ e) ∘ e.symm
    let B : Matrix (Fin 4) (Fin 1) ℝ := (msdPortB 2).submatrix e.symm id
    let V_POD : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0], ![0]]
    let V : Matrix (Fin 4) (Fin 2) ℝ :=
      (podAugmentedBasis B V_POD).submatrix id (finSumFinEquiv (m := 1) (n := 1)).symm
    let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
    (IsStateDepPH J R H gradH ∧ IsNonsingularStateDepPH J R ∧
      (∃ x₁ x₂, R x₁ ≠ R x₂) ∧ (∃ x y, gradH (x + y) ≠ gradH x + gradH y)) ∧
    (V_POD ∈ stiefelSet 4 1 ∧ Bᵀ * V_POD = 0 ∧
      IsMinOn (podBasisObjective B X) (stiefelSet 4 1) V_POD ∧
      Function.Injective V.mulVec ∧ LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin) ∧
    (IsLinGmgNonsingular J R V ∧ ∀ z, (Vᵀ * ((J (V *ᵥ z) - R (V *ᵥ z))⁻¹)ᵀ * V).det = 1) ∧
    ((∃ z₁ z₂, linGmgReducedR J R V z₁ ≠ linGmgReducedR J R V z₂) ∧
      (∀ z, (linGmgReducedR J R V z).det = 0) ∧
      (∀ (z : Fin 2 → ℝ) (hR : (linGmgReducedR J R V z).PosSemidef) (i : Fin 2),
        0 < regCholeskyFactor hR choleskyRegEps_pos i i)) ∧
    (IsStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V)
        (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
      IsNonsingularStateDepPH (linGmgReducedJ J R V) (linGmgReducedR J R V) ∧
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2 * 2),
        Φ.length = 2 ∧ Φ.HasPosDims ∧
        IsStateDepPH (gmgPodNnPhiJ Φ reluAct hin hout 0 (Matrix.of 1))
          (gmgPodNnPhiR Φ reluAct hin hout 0 (Matrix.of 1))
          (linGmgHamiltonian H V) (linGmgGradH gradH V) ∧
        IsNonsingularStateDepPH (gmgPodNnPhiJ Φ reluAct hin hout 0 (Matrix.of 1))
          (gmgPodNnPhiR Φ reluAct hin hout 0 (Matrix.of 1)) ∧
        (∃ z₁ z₂, gmgPodNnPhiR Φ reluAct hin hout 0 (Matrix.of 1) z₁ ≠
          gmgPodNnPhiR Φ reluAct hin hout 0 (Matrix.of 1) z₂)) := by
  dsimp only
  have h0_grad : msdFin4GradH 0 = 0 := by
    have h0 : ((0 : Fin 4 → ℝ) ∘ msdFin4Equiv) = 0 := rfl; simp [msdFin4GradH, h0]
  have h0_min : ∀ x, msdFin4H 0 ≤ msdFin4H x := fun x ↦ by
    have h0 : msdFin4H 0 = 0 := msdHamiltonian_zero _ 1 1
    rw [h0]; exact msdHamiltonian_nonneg (fun _ ↦ zero_le_one) zero_le_one zero_le_one _
  have hFOM_PH : IsStateDepPH msdFin4J msdFin4R msdFin4H msdFin4GradH := by
    rw [isStateDepPH_iff, hasMinimumCondition_iff]
    refine ⟨fun _ ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ⟨0, h0_grad, h0_min⟩⟩
    · dsimp only [msdFin4J]; rw [transpose_submatrix, msdJ_skewSymm]; ext; rfl
    · exact (msdR_posSemidef
        (fun i _ ↦ msdRelVelDamping_nonneg zero_le_one zero_le_one _ i) zero_le_one).submatrix _
    · have hH_eq : msdFin4H = fun y ↦ msdHamiltonian (fun _ : Fin 2 ↦ 1) 1 1 (msdPermMat *ᵥ y) := by
        ext y; simp [msdFin4H, msdPermMat_mulVec]
      have hg_eq : msdFin4GradH x =
          msdPermMatᵀ *ᵥ msdGradH (fun _ : Fin 2 ↦ 1) 1 1 (msdPermMat *ᵥ x) := by
        rw [msdPermMat_mulVec, msdPermMat_transpose_mulVec]
      rw [hH_eq, hg_eq]
      exact Dynamics.hasFDerivAt_comp_mulVec msdPermMat x
        (hasFDerivAt_msdHamiltonian (fun _ : Fin 2 ↦ 1) 1 1 (msdPermMat *ᵥ x))
  have hFOM_NS : IsNonsingularStateDepPH msdFin4J msdFin4R :=
    isNonsingularStateDepPH_iff.mpr fun x ↦ by
      change ((msdJ 2 - msdR (msdRelVelDamping 2 1 1) 1 (x ∘ msdFin4Equiv)).submatrix
        msdFin4Equiv.symm msdFin4Equiv.symm).det ≠ 0
      rw [Matrix.det_submatrix_equiv_self, msd_det_J_sub_R]; exact one_ne_zero
  have hVPOD_st : msdFin4VPOD ∈ stiefelSet 4 1 := by
    rw [mem_stiefelSet_iff]; ext i j; fin_cases i; fin_cases j
    norm_num [msdFin4VPOD, Matrix.mul_apply, Fin.sum_univ_four]
  have horth : msdFin4PortBᵀ * msdFin4VPOD = 0 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [msdFin4PortB_eq, msdFin4VPOD, Matrix.mul_apply, Fin.sum_univ_four]
  have hBV : LinearMap.range msdFin4PortB.mulVecLin ≤ LinearMap.range msdFin4Basis.mulVecLin := by
    refine (range_mulVecLin_le_iff_exists_mul msdFin4PortB msdFin4Basis).mpr
      ⟨Matrix.of ![![1], ![0]], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [msdFin4Basis_eq, msdFin4PortB_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hG_det : ∀ z, (msdFin4Basisᵀ *
      ((msdFin4J (msdFin4Basis *ᵥ z) - msdFin4R (msdFin4Basis *ᵥ z))⁻¹)ᵀ *
      msdFin4Basis).det = 1 := fun z ↦ by rw [msdFin4_pencil_eq z]; norm_num [Matrix.det_fin_two]
  have hG : IsLinGmgNonsingular msdFin4J msdFin4R msdFin4Basis :=
    isLinGmgNonsingular_iff.mpr fun z ↦ by rw [hG_det z]; exact one_ne_zero
  have h0_range : (0 : Fin 4 → ℝ) ∈ LinearMap.range msdFin4Basis.mulVecLin := ⟨0, by simp⟩
  obtain ⟨hGMG_PH, hGMG_NS⟩ :=
    linGmg_isStateDepPH_of_mem_range hFOM_PH hFOM_NS hG h0_grad h0_min h0_range
  have hi0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) = 0 := rfl
  have hi1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) = 1 := rfl
  have hr0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0) = 2 := rfl
  have hr1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1) = 3 := rfl
  refine ⟨⟨hFOM_PH, hFOM_NS, ?_, ?_⟩,
    ⟨hVPOD_st, horth, ?_, mulVec_injective_of_isLinGmgNonsingular hG, hBV⟩,
    ⟨hG, hG_det⟩,
    ⟨?_, ?_, fun z hRz i ↦ regCholeskyFactor_diag_pos hRz choleskyRegEps_pos i⟩,
    ⟨hGMG_PH, hGMG_NS, msdWitnessANN, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨0, ![0, 0, 1, 0], fun hEq ↦ ?_⟩
    have h22 := congrFun (congrFun hEq 2) 2
    have hlt : (0 : Fin 2).val + 1 < 2 := by decide
    have hd_zero : msdRelVelDamping 2 1 1 ((0 : Fin 4 → ℝ) ∘ msdFin4Equiv) 0 = 1 := by
      rw [msdRelVelDamping_of_lt 1 1 _ 0 hlt]; norm_num
    have hd_one : msdRelVelDamping 2 1 1 (![(0 : ℝ), 0, 1, 0] ∘ msdFin4Equiv) 0 = 2 := by
      rw [msdRelVelDamping_of_lt 1 1 _ 0 hlt]
      change 1 + 1 * ((![(0 : ℝ), 0, 1, 0] (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1))) -
        (![(0 : ℝ), 0, 1, 0] (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0)))) ^ 2 = 2
      rw [hr0, hr1]; norm_num
    simp only [submatrix_apply, show msdFin4Equiv.symm 2 = Sum.inr 0 from rfl, msdR_def,
      fromBlocks_apply₂₂, msdR22_apply, ↓reduceIte, hlt] at h22
    rw [hd_zero, hd_one] at h22; norm_num at h22
  · refine ⟨![1, 0, 0, 0], ![1, 0, 0, 0], fun hlin ↦ ?_⟩
    have h0 := congrFun hlin 0
    dsimp only [Function.comp_apply, Pi.add_apply] at h0
    rw [show msdFin4Equiv.symm 0 = Sum.inl 0 from rfl, msdGradH_inl, msdGradH_inl] at h0
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Nat.one_lt_ofNat,
      (by decide : ¬ (0 : ℕ) + 1 = 2), ↓reduceIte, zero_sub, add_zero, Function.comp_apply,
      Pi.add_apply, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hi0, hi1] at h0
    norm_num at h0
  · rw [isMinOn_iff]; intro A _
    have hinjB : Function.Injective msdFin4PortB.mulVec := fun u v huv ↦ by
      ext j; fin_cases j
      simpa [msdFin4PortB_eq, Matrix.mulVec, dotProduct] using congrFun huv 2
    have hBX : msdFin4PortBᵀ * msdFin4Snapshots = 0 := by
      ext i j; fin_cases i; fin_cases j <;>
        norm_num [msdFin4PortB_eq, msdFin4Snapshots, Matrix.mul_apply, Fin.sum_univ_four]
    have hdefl : podDeflatedSnapshots msdFin4PortB msdFin4Snapshots = msdFin4Snapshots := by
      rw [podDeflatedSnapshots_def, Matrix.pinv_eq_of_mulVec_injective hinjB,
        conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, Matrix.mul_assoc, hBX,
        Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    have hproj0 : (1 - msdFin4VPOD * msdFin4VPODᵀ) * msdFin4Snapshots = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> norm_num [msdFin4VPOD, msdFin4Snapshots]
    open scoped Matrix.Norms.Frobenius in
    rw [podBasisObjective_def, hdefl, hproj0, norm_zero, podBasisObjective_def]
    exact norm_nonneg _
  · refine ⟨0, ![1, 0], fun hEq ↦ ?_⟩
    rw [msdFin4_reducedR_eq 0, msdFin4_reducedR_eq ![1, 0]] at hEq
    have h00 := congrFun (congrFun hEq 0) 0; norm_num at h00
  · intro z; rw [msdFin4_reducedR_eq z]; norm_num [Matrix.det_fin_two]
  · simp [msdWitnessANN]
  · exact (gmgPodNnRom_isStateDepPH_of_mem_range (r := 2) hFOM_PH hBV h0_min h0_range
      msdWitnessANN reluAct rfl rfl 0 (Matrix.of 1) 0 (Matrix.of 1)).1
  · refine gmgPodNnRom_isNonsingularStateDepPH (r := 2) msdWitnessANN reluAct rfl rfl
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1) (fun _ _ _ ↦ rfl) (Matrix.of 1) fun z i ↦ ?_
    fin_cases i
    · change tildeThetaR (r := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1)
        (thetaR (annThetaJR (r := 2) msdWitnessANN reluAct rfl rfl)) z 0 0 ≠ 0
      rw [(msdWitness_tildeThetaR_diag z).1]; linarith [le_max_left (0 : ℝ) (z 0)]
    · change tildeThetaR (r := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1)
        (thetaR (annThetaJR (r := 2) msdWitnessANN reluAct rfl rfl)) z 1 1 ≠ 0
      rw [(msdWitness_tildeThetaR_diag z).2]; exact one_ne_zero
  · refine ⟨0, ![1, 0], fun hEq ↦ ?_⟩
    have h00 := congrFun (congrFun hEq 0) 0
    have h_entry : ∀ z : Fin 2 → ℝ,
        gmgPodNnPhiR (r := 2) msdWitnessANN reluAct rfl rfl
          (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1) z 0 0 =
          (1 + max 0 (z 0)) ^ 2 := fun z ↦ by
      rw [gmgPodNnPhiR_def, tildePhiR_def, phiR_apply, Fin.sum_univ_two]
      have h01 : tildeThetaR (r := Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1)
          (thetaR (annThetaJR (r := 2) msdWitnessANN reluAct rfl rfl)) z 0 1 = 0 := by
        simp [tildeThetaR_apply, thetaR_apply]
      rw [(msdWitness_tildeThetaR_diag z).1, h01]; ring
    change gmgPodNnPhiR (r := 2) msdWitnessANN reluAct rfl rfl
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1) 0 0 0 =
      gmgPodNnPhiR (r := 2) msdWitnessANN reluAct rfl rfl
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of 1) ![1, 0] 0 0 at h00
    rw [h_entry 0, h_entry ![1, 0]] at h00; norm_num at h00
end EndToEndAndMSDNonVacuity
end Papers.arxiv_2608_30788
