module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26149.ConditionBound
public import Papers.arxiv_2603_26149.GraphUNet

/-!
# Generalized Spectral Subspace-Distance Bound and SP-LPMA GUNet Bridge

Formalization under standard Lean axioms of Section 3.1 (subdomain node features and graph-level
readout) and Section 3.2, Theorem `\label{bound}` (generalized spectral subspace-distance
two-level Schwarz condition-number bound and end-to-end SP-LPMA GUNet preconditioning bound) of
Yucheng Liu, Tak Shing Au Yeung, Eric T. Chung, and Simon See, *"Graph-Based Meshfree Multi-scale
Coarse Space Approximation for Two-Level Schwarz Methods"* (`arXiv:2603.26149v1`), together with a
concrete non-degenerate intended-domain witness on a 1D TPFA Darcy system with depth-1 SP-LPMA
GUNet predictors.

## Main declarations

- **Subspace-distance two-level Schwarz condition-number bounds**: `approxCoarseTau`,
  `approxCoarseTau_def`, `spectralCond_twoLevelSchwarz_approx_coarse_le`,
  `spectralCond_twoLevelSchwarzInv_approx_coarse_le`,
  `spectralCond_twoLevelSchwarz_approx_coarse_canonical_M_le`,
  `spectralCond_twoLevelSchwarz_exact_coarse_le`.
- **Subdomain node features and SP-LPMA GUNet two-level Schwarz bridge**:
  `subdomainNodeFeatures`, `subdomainNodeFeatures_def`, `subdomainNodeFeatures_col0`,
  `subdomainNodeFeatures_col1`, `subdomainNodeFeatures_col2`,
  `subdomainNodeFeatures_of_mem_part`, `subdomainNodeFeatures_of_mem_halo`,
  `isWeightedOrthonormalBasis_of_posDef_gram`, `subdomainGUNetReadout`,
  `subdomainGUNetReadout_def`, `subdomainGUNetCoarseSubspace`,
  `subdomainGUNetCoarseSubspace_def`, `one_lt_spLpmaGUNetEval_of_level`,
  `spectralCond_twoLevelSchwarz_spLpmaGUNet_le`,
  `spectralCond_twoLevelSchwarzInv_spLpmaGUNet_le`.
- **Joint intended-domain non-vacuity witness**: `localFinset_darcy1DFin4_zero_card`,
  `localFinset_darcy1DFin4_one_card`, `localDim_darcy1DFin4`, `darcy1DEquiv0`, `darcy1DEquiv1`,
  `darcy1DEquiv`, `darcy1DEnc`, `darcy1DDec`, `darcy1DGUNetParams`,
  `one_le_rank_correctedLocalMatrix_darcy1DFin4`,
  `twoLevelSchwarz_spLpmaGUNet_intended_domain_witness`.

## Source correspondence

- `main.tex`, Section 3.1 (lines 389–400 and 497–502):
  `subdomainNodeFeatures`, `subdomainGUNetReadout`, `subdomainGUNetCoarseSubspace`, and
  `one_lt_spLpmaGUNetEval_of_level`.
- `main.tex`, Section 3.2, Theorem `\label{bound}` (lines 622–695):
  `approxCoarseTau`, `spectralCond_twoLevelSchwarz_approx_coarse_le`,
  `spectralCond_twoLevelSchwarzInv_approx_coarse_le`,
  `spectralCond_twoLevelSchwarz_approx_coarse_canonical_M_le`,
  `spectralCond_twoLevelSchwarz_exact_coarse_le`,
  `spectralCond_twoLevelSchwarz_spLpmaGUNet_le`, and
  `spectralCond_twoLevelSchwarzInv_spLpmaGUNet_le`.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2603_26149

private lemma isSymm_sqrt_bridge {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    (by classical exact (CFC.sqrt A).IsSymm) := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm

/-! ### 1. Main Subspace-Distance Condition Number Bound -/

section SubspaceDistanceConditionBound

/-- Effective local approximation parameter
$\tau_{\mathrm{eff},i} = 2\tau_i + 4 M_i\,\mathrm{dist}_{\tilde{A}_i}(\widehat{X}_i, X_i)^2$. -/
noncomputable def approxCoarseTau {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) {part : ι → Finset V} (hpart : IsVertexPartition part)
    (δ nc : ℕ) (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    (Xhat : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)) (M : ι → ℝ) (i : ι) : ℝ :=
  let hDAD := posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i
  2 * localGenEigenvalue hDAD.posSemidef (correctedLocalMatrix A part δ i)
      ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩ +
    4 * M i *
      weightedSubspaceDist (correctedLocalMatrix A part δ i) (Xhat i)
        (exactLocalMultiscaleSpace hDAD nc (hnc i)) ^ 2

/-- Definitional expansion of `approxCoarseTau`. -/
theorem approxCoarseTau_def {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) {part : ι → Finset V} (hpart : IsVertexPartition part)
    (δ nc : ℕ) (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    (Xhat : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)) (M : ι → ℝ) (i : ι) :
    approxCoarseTau hA hpart δ nc hnc1 hnc Xhat M i =
      let hDAD := posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i
      2 * localGenEigenvalue hDAD.posSemidef (correctedLocalMatrix A part δ i)
          ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩ +
        4 * M i *
          weightedSubspaceDist (correctedLocalMatrix A part δ i) (Xhat i)
            (exactLocalMultiscaleSpace hDAD nc (hnc i)) ^ 2 := rfl

/-- **Main subspace-distance two-level Schwarz condition-number bound** (subspace-intrinsic form).
-/
theorem spectralCond_twoLevelSchwarz_approx_coarse_le {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    {Xhat : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)}
    (hXhat : ∀ i, ∃ That : Matrix ↥(localFinset A part δ i) (Fin nc) ℝ,
      IsWeightedOrthonormalBasis (correctedLocalMatrix A part δ i) (Xhat i) That)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ⊔ Xhat i)
    {M : ι → ℝ} (hM_pos : ∀ i, 0 < M i)
    (hM : ∀ i, ∀ w ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix A part δ i) w) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty
        (approxCoarseTau hA hpart δ nc hnc1 hnc Xhat M)) := by
  classical
  let V_loc := localFinset A part δ
  let hDAD := fun i ↦
    posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i
  let B := fun i ↦ pouDiag V_loc i * localMatrix A (V_loc i) * pouDiag V_loc i
  let Atilde := fun i ↦ correctedLocalMatrix A part δ i
  have hAt_psd : ∀ i, (Atilde i).PosSemidef := fun i ↦ posSemidef_correctedLocalMatrix hA_dd hδ i
  have hK_eq : ∀ i, nullComplement (B i) (Atilde i) = LinearMap.ker (Atilde i).mulVecLin :=
    fun i ↦ nullComplement_eq_ker_of_posDef (hDAD i) (Atilde i)
  let That' : ∀ i, Matrix ↥(V_loc i) (Fin nc) ℝ := fun i ↦
    euclidSubspaceProjMat (LinearMap.range (Atilde i).mulVecLin) * (hXhat i).choose
  let X := fun i ↦ exactLocalMultiscaleSpace (hDAD i) nc (hnc i)
  have hproj_props := fun i ↦
    rangeProj_mul_isWeightedOrthonormalBasis_and_dist_eq (hAt_psd i) (hXhat i).choose_spec (X i)
  have hXhat'_le : ∀ i,
      LinearMap.range (That' i).mulVecLin ≤ LinearMap.range (Atilde i).mulVecLin :=
    fun i ↦ (hproj_props i).1
  have hThat' : ∀ i, IsWeightedOrthonormalBasis (Atilde i) (LinearMap.range (That' i).mulVecLin)
      (That' i) := fun i ↦ (hproj_props i).2.1
  have hZ' : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement (B i) (Atilde i) ⊔ LinearMap.range (That' i).mulVecLin :=
    fun i ↦ (hZ i).trans (by rw [hK_eq i]; exact (hproj_props i).2.2.1)
  have hτ_eff_pos : ∀ i, 0 < approxCoarseTau hA hpart δ nc hnc1 hnc Xhat M i := fun i ↦ by
    rw [approxCoarseTau_def]
    have h1 := (qNormSq_sub_qOrthProj_localGenEigenbasis_le (hDAD i) (hAt_psd i) hnc1 (hnc i)).1
    have h2 : 0 ≤ 4 * M i * weightedSubspaceDist (Atilde i) (Xhat i) (X i) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hM_pos i).le) (sq_nonneg _)
    have h1' : 0 < 2 * localGenEigenvalue (hDAD i).posSemidef (Atilde i)
        ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩ := mul_pos (by norm_num) h1
    linarith
  refine spectralCond_twoLevelSchwarz_le_of_splitCoarseProj hA_dd hA hpart hδ hXhat'_le
    (fun i ↦ (hThat' i).1) (fun _ ↦ le_rfl) (fun i ↦ le_of_eq (hK_eq i)) hτ_eff_pos hZ'
    fun i v hv ↦ ?_
  have hexact :=
    (qNormSq_sub_qOrthProj_localGenEigenbasis_le (hDAD i) (hAt_psd i) hnc1 (hnc i)).2 v hv
  have hpert := qNormSq_sub_qOrthProj_perturbed_le (hDAD i).posSemidef (hAt_psd i)
    (isWeightedOrthonormalBasis_localGenEigenbasis (hDAD i) (hAt_psd i) nc (hnc i))
    (hThat' i) (exactLocalMultiscaleSpace_le_range (hDAD i) (hAt_psd i) nc (hnc i))
    (hXhat'_le i) (hM_pos i).le (hM i) hexact
  have hdist_sym : weightedSubspaceDist (Atilde i) (X i) (LinearMap.range (That' i).mulVecLin) =
      weightedSubspaceDist (Atilde i) (Xhat i) (X i) := by
    rw [weightedSubspaceDist_comm, ← (hproj_props i).2.2.2]
  rw [approxCoarseTau_def]
  change Matrix.qNormSq (B i) (v - Matrix.qOrthProj (Atilde i) (That' i) *ᵥ v) ≤
    (2 * localGenEigenvalue (hDAD i).posSemidef (Atilde i)
        ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩ +
      4 * M i * weightedSubspaceDist (Atilde i) (Xhat i) (X i) ^ 2) *
      Matrix.qNormSq (Atilde i) v
  rw [← hdist_sym]; exact hpert

/-- **Main subspace-distance two-level Schwarz condition-number bound on `twoLevelSchwarzInv`**
under `Function.Injective R_0ᵀ.mulVec`. -/
theorem spectralCond_twoLevelSchwarzInv_approx_coarse_le {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    [∀ i, DecidableEq (p i)] {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    {Xhat : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)}
    (hXhat : ∀ i, ∃ That : Matrix ↥(localFinset A part δ i) (Fin nc) ℝ,
      IsWeightedOrthonormalBasis (correctedLocalMatrix A part δ i) (Xhat i) That)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ⊔ Xhat i)
    {M : ι → ℝ} (hM_pos : ∀ i, 0 < M i)
    (hM : ∀ i, ∀ w ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix A part δ i) w)
    (hR₀ : Function.Injective
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)ᵀ.mulVec) :
    TwoLevelSchwarzInvBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty
        (approxCoarseTau hA hpart δ nc hnc1 hnc Xhat M)) :=
  twoLevelSchwarzInv_cond_of_pinv (fun i ↦ restrictMat (localFinset A part δ i)) _ hA hR₀ _ _
    (spectralCond_twoLevelSchwarz_approx_coarse_le hA_dd hA hpart hδ hnc1 hnc hXhat hZ hM_pos hM)

/-- **Parameter-free canonical-$M_i$ specialization** using the largest local generalized
eigenvalue on each subdomain. -/
theorem spectralCond_twoLevelSchwarz_approx_coarse_canonical_M_le {ι V : Type*} [Fintype ι]
    [Fintype V] [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    {Xhat : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)}
    (hXhat : ∀ i, ∃ That : Matrix ↥(localFinset A part δ i) (Fin nc) ℝ,
      IsWeightedOrthonormalBasis (correctedLocalMatrix A part δ i) (Xhat i) That)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ⊔ Xhat i) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty
        (approxCoarseTau hA hpart δ nc hnc1 hnc Xhat fun i ↦
          localGenEigenvalue
            (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA
              (hpart.exists_mem_localFinset A δ) i).posSemidef
            (correctedLocalMatrix A part δ i)
            ⟨0, Nat.lt_of_lt_of_le (hnc1.trans (hnc i))
              (correctedLocalMatrix A part δ i).rank_le_card_width⟩)) := by
  let M : ι → ℝ := fun i ↦
    localGenEigenvalue
      (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA
        (hpart.exists_mem_localFinset A δ) i).posSemidef
      (correctedLocalMatrix A part δ i)
      ⟨0, Nat.lt_of_lt_of_le (hnc1.trans (hnc i))
        (correctedLocalMatrix A part δ i).rank_le_card_width⟩
  have hM_pos : ∀ i, 0 < M i := fun i ↦
    localGenEigenvalue_pos_of_lt_rank
      (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i)
      (posSemidef_correctedLocalMatrix hA_dd hδ i) (hnc1.trans (hnc i))
  have hM_bound : ∀ i, ∀ w ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix A part δ i) w := fun i w hw ↦ by
    have : Nonempty ↥(localFinset A part δ i) := Fintype.card_pos_iff.mp
      (Nat.lt_of_lt_of_le (hnc1.trans (hnc i))
        (correctedLocalMatrix A part δ i).rank_le_card_width)
    exact qNormSq_le_localGenEigenvalue_zero_mul
      (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA
        (hpart.exists_mem_localFinset A δ) i).posSemidef
      (posSemidef_correctedLocalMatrix hA_dd hδ i) hw
  exact spectralCond_twoLevelSchwarz_approx_coarse_le hA_dd hA hpart hδ hnc1 hnc hXhat hZ
    hM_pos hM_bound

/-- **Exact multiscale coarse space specialization** where `weightedSubspaceDist = 0`. -/
theorem spectralCond_twoLevelSchwarz_exact_coarse_le {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i,
      let hDAD := posDef_pouDiag_mul_localMatrix_mul_pouDiag hA
        (hpart.exists_mem_localFinset A δ) i
      LinearMap.range (Z i).mulVecLin =
        nullComplement
            (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
              pouDiag (localFinset A part δ) i)
            (correctedLocalMatrix A part δ i) ⊔
          exactLocalMultiscaleSpace hDAD nc (hnc i)) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty fun i ↦
        2 * localGenEigenvalue
          (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA
            (hpart.exists_mem_localFinset A δ) i).posSemidef
          (correctedLocalMatrix A part δ i) ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩) := by
  let hDAD := fun i ↦
    posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i
  let X := fun i ↦ exactLocalMultiscaleSpace (hDAD i) nc (hnc i)
  have hX_basis : ∀ i, ∃ T : Matrix ↥(localFinset A part δ i) (Fin nc) ℝ,
      IsWeightedOrthonormalBasis (correctedLocalMatrix A part δ i) (X i) T := fun i ↦
    ⟨localGenEigenbasis (hDAD i) nc (hnc i),
      isWeightedOrthonormalBasis_localGenEigenbasis (hDAD i)
        (posSemidef_correctedLocalMatrix hA_dd hδ i) nc (hnc i)⟩
  have hres := spectralCond_twoLevelSchwarz_approx_coarse_canonical_M_le hA_dd hA hpart hδ hnc1 hnc
    hX_basis hZ
  have htau_eq : ∀ M : ι → ℝ, approxCoarseTau hA hpart δ nc hnc1 hnc X M = fun i ↦
      2 * localGenEigenvalue (hDAD i).posSemidef (correctedLocalMatrix A part δ i)
        ⟨nc - 1, pred_lt_card_localFinset hnc1 (hnc i)⟩ := fun M ↦ funext fun i ↦ by
    rw [approxCoarseTau_def]
    simp only [X, weightedSubspaceDist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
  simpa only [htau_eq] using hres

end SubspaceDistanceConditionBound

/-! ### 2. Subdomain Node Features and SP-LPMA GUNet Two-Level Schwarz Bridge -/

section SubdomainGUNetBridge

/-- Three-channel subdomain node feature matrix $Z_i \in \mathbb{R}^{V_i^\delta \times 3}$:
column `0` is the boundary/halo indicator, column `1` is the partition-of-unity multiplicity $d_v$,
and column `2` is the boundary row-sum correction $s_v$. -/
noncomputable def subdomainNodeFeatures {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Matrix ↥(localFinset A part δ i) (Fin 3) ℝ :=
  Matrix.of fun u c ↦ match c with
    | 0 => if u.1 ∈ haloFinset A part δ i then 1 else 0
    | 1 => (coverMult (localFinset A part δ) u.1 : ℝ)
    | 2 => boundaryRowSumVec A part δ i u

/-- Definitional expansion of `subdomainNodeFeatures`. -/
theorem subdomainNodeFeatures_def {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    subdomainNodeFeatures A part δ i = Matrix.of fun u c ↦ match c with
      | 0 => if u.1 ∈ haloFinset A part δ i then 1 else 0
      | 1 => (coverMult (localFinset A part δ) u.1 : ℝ)
      | 2 => boundaryRowSumVec A part δ i u := rfl
/-- Boundary/halo indicator channel (`col 0`) of `subdomainNodeFeatures`. -/
@[simp, grind =] theorem subdomainNodeFeatures_col0 {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (u : ↥(localFinset A part δ i)) :
    subdomainNodeFeatures A part δ i u 0 = if u.1 ∈ haloFinset A part δ i then 1 else 0 := rfl
/-- Partition-of-unity multiplicity channel (`col 1`) of `subdomainNodeFeatures`. -/
@[simp, grind =] theorem subdomainNodeFeatures_col1 {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (u : ↥(localFinset A part δ i)) :
    subdomainNodeFeatures A part δ i u 1 = (coverMult (localFinset A part δ) u.1 : ℝ) := rfl
/-- Boundary row-sum correction channel (`col 2`) of `subdomainNodeFeatures`. -/
@[simp, grind =] theorem subdomainNodeFeatures_col2 {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (u : ↥(localFinset A part δ i)) :
    subdomainNodeFeatures A part δ i u 2 = boundaryRowSumVec A part δ i u := rfl

/-- On interior nodes `u.1 ∈ part i`, both the halo indicator and boundary row-sum channels of
`subdomainNodeFeatures` vanish. -/
theorem subdomainNodeFeatures_of_mem_part {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) {u : ↥(localFinset A part δ i)}
    (hu : u.1 ∈ part i) :
    subdomainNodeFeatures A part δ i u 0 = 0 ∧
      subdomainNodeFeatures A part δ i u 1 = (coverMult (localFinset A part δ) u.1 : ℝ) ∧
      subdomainNodeFeatures A part δ i u 2 = 0 := by
  have hnot : u.1 ∉ haloFinset A part δ i :=
    Finset.disjoint_left.mp (disjoint_part_haloFinset A part δ i) hu
  refine ⟨by simp [hnot], rfl, ?_⟩
  rw [subdomainNodeFeatures_col2, boundaryRowSumVec_def, ite_eq_right hnot]

/-- On halo nodes `u.1 ∈ haloFinset A part δ i`, `subdomainNodeFeatures` records halo indicator `1`,
vertex multiplicity $d_u$, and exterior absolute row sum $\sum_{l \in V_{c,i}^\delta} |A_{u,l}|$. -/
theorem subdomainNodeFeatures_of_mem_halo {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) {u : ↥(localFinset A part δ i)}
    (hu : u.1 ∈ haloFinset A part δ i) :
    subdomainNodeFeatures A part δ i u 0 = 1 ∧
      subdomainNodeFeatures A part δ i u 1 = (coverMult (localFinset A part δ) u.1 : ℝ) ∧
      subdomainNodeFeatures A part δ i u 2 = ∑ l ∈ complFinset A part δ i, |A u.1 l| :=
  ⟨by simp [hu], rfl, by rw [subdomainNodeFeatures_col2, boundaryRowSumVec_def, ite_eq_left hu]⟩

/-- **Gram orthonormalization in the $\tilde{A}$-seminorm**: whenever `G := Yᵀ * Atilde * Y` is
positive definite, `Y * (CFC.sqrt G)⁻¹` is an `Atilde`-orthonormal basis of
`LinearMap.range Y.mulVecLin`. -/
theorem isWeightedOrthonormalBasis_of_posDef_gram {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] {Atilde : Matrix n n ℝ} {Y : Matrix n p ℝ} (hG : (Yᵀ * Atilde * Y).PosDef) :
    let G := Yᵀ * Atilde * Y
    let S := CFC.sqrt G
    IsWeightedOrthonormalBasis Atilde (LinearMap.range Y.mulVecLin) (Y * S⁻¹) := by
  intro G S
  have hS_tr : Sᵀ = S := (isSymm_sqrt_bridge G).eq
  have hS_det : IsUnit S.det :=
    (isUnit_iff_isUnit_det _).mp (hG.isStrictlyPositive.isUnit_cfcSqrt G)
  have hSS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_tr]
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have horth : Matrix.IsQOrthonormal Atilde (Y * S⁻¹) := by
    rw [Matrix.isQOrthonormal_def]
    calc (Y * S⁻¹)ᵀ * Atilde * (Y * S⁻¹)
        = S⁻¹ * G * S⁻¹ := by
            dsimp only [G]; rw [Matrix.transpose_mul, hSinv_tr]; simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_S, hSS_inv, Matrix.mul_one]
  have hrange : LinearMap.range (Y * S⁻¹).mulVecLin = LinearMap.range Y.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨S⁻¹ *ᵥ c, by rwa [Matrix.mulVec_mulVec]⟩,
      fun ⟨c, hc⟩ ↦ ⟨S *ᵥ c, by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Y S⁻¹ S, hS_inv_S, Matrix.mul_one, hc]⟩⟩
  exact ⟨horth, hrange⟩

/-- Local SP-LPMA GUNet predicted basis matrix on subdomain `i`. -/
noncomputable def subdomainGUNetReadout {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {d₀ nc : ℕ} (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (e_i : Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_i : ℕ} (params_i : SPLPMAGUNetParams L_i (localDim A part δ i) d₀ nc) :
    Matrix ↥(localFinset A part δ i) (Fin nc) ℝ :=
  (spLpmaGUNetEval ((localMatrix A (localFinset A part δ i)).submatrix e_i e_i)
    (fun k ↦ (coverMult (localFinset A part δ) (e_i k).1 : ℝ))
    ((subdomainNodeFeatures A part δ i).submatrix e_i id) params_i).submatrix e_i.symm id
/-- Definitional expansion of `subdomainGUNetReadout`. -/
theorem subdomainGUNetReadout_def {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {d₀ nc : ℕ} (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (e_i : Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_i : ℕ} (params_i : SPLPMAGUNetParams L_i (localDim A part δ i) d₀ nc) :
    subdomainGUNetReadout A part δ i e_i params_i =
      (spLpmaGUNetEval ((localMatrix A (localFinset A part δ i)).submatrix e_i e_i)
        (fun k ↦ (coverMult (localFinset A part δ) (e_i k).1 : ℝ))
        ((subdomainNodeFeatures A part δ i).submatrix e_i id) params_i).submatrix
        e_i.symm id := rfl

/-- Local multiscale coarse subspace $\widehat{X}_i = \mathrm{Im}(\mathrm{subdomainGUNetReadout})$
predicted by SP-LPMA GUNet on `↥(localFinset A part δ i) → ℝ`. -/
noncomputable def subdomainGUNetCoarseSubspace {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {d₀ nc : ℕ} (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (e_i : Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_i : ℕ} (params_i : SPLPMAGUNetParams L_i (localDim A part δ i) d₀ nc) :
    Submodule ℝ (↥(localFinset A part δ i) → ℝ) :=
  LinearMap.range (subdomainGUNetReadout A part δ i e_i params_i).mulVecLin
/-- Definitional expansion of `subdomainGUNetCoarseSubspace`. -/
theorem subdomainGUNetCoarseSubspace_def {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {d₀ nc : ℕ} (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (e_i : Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_i : ℕ} (params_i : SPLPMAGUNetParams L_i (localDim A part δ i) d₀ nc) :
    subdomainGUNetCoarseSubspace A part δ i e_i params_i =
      LinearMap.range (subdomainGUNetReadout A part δ i e_i params_i).mulVecLin := rfl

/-- On any SP-LPMA GUNet with depth `L + 1`, `d₀ = 2`, `nc = 1`, `wOut = ![![1], ![1]]`, and
`bOut = ![3]`, every node readout entry is strictly greater than `1`. -/
theorem one_lt_spLpmaGUNetEval_of_level {L n k nHeadEnc dHeadEnc nHeadDec dHeadDec : ℕ}
    (hk : k ≤ n) (hd0 : nHeadDec * dHeadDec = 2)
    (enc : EncoderLevelParams (Fin 2) nHeadEnc dHeadEnc)
    (sub : GraphUNetArch L k (nHeadEnc * dHeadEnc))
    (dec : DecoderLevelParams (nHeadEnc * dHeadEnc) nHeadDec dHeadDec)
    (preproc : PreprocParams (Fin 2)) (α β : ℝ) (steps : ℕ)
    (A_loc : Matrix (Fin n) (Fin n) ℝ) (d_loc : Fin n → ℝ)
    (Z_loc : Matrix (Fin n) (Fin 3) ℝ) (i : Fin n) :
    let params : SPLPMAGUNetParams (L + 1) n 2 1 :=
      { preproc := preproc, α := α, β := β, steps := steps
        unet := hd0 ▸ GraphUNetArch.level hk (hd0.symm ▸ enc) sub dec
        wOut := Matrix.of ![![1], ![1]], bOut := ![3] }
    1 < spLpmaGUNetEval A_loc d_loc Z_loc params i 0 := by
  intro params
  let S := normalizedGraphAdj d_loc A_loc
  let H₀ := featureInit Z_loc params.preproc.wPre params.preproc.bPre
  let H_in := spectralLowPassFrontend S H₀ params.α params.β params.steps
  have hgen : ∀ (d : ℕ) (hd : nHeadDec * dHeadDec = d)
      (enc' : EncoderLevelParams (Fin d) nHeadEnc dHeadEnc) (H : Matrix (Fin n) (Fin d) ℝ)
      (c : Fin d), -1 < graphUNetEval (hd ▸ GraphUNetArch.level hk (hd.symm ▸ enc') sub dec)
        A_loc H i c := by
    rintro d rfl enc' H c; exact neg_one_lt_graphUNetEval_level hk enc' sub dec A_loc H i c
  have h0 := hgen 2 hd0 enc H_in 0; have h1 := hgen 2 hd0 enc H_in 1
  have hout : spLpmaGUNetEval A_loc d_loc Z_loc params i 0 =
      graphUNetEval params.unet A_loc H_in i 0 +
        graphUNetEval params.unet A_loc H_in i 1 + 3 := by
    rw [spLpmaGUNetEval_def, linearReadout_apply]
    change (graphUNetEval params.unet A_loc H_in * params.wOut) i 0 + params.bOut 0 = _
    simp [params, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- **End-to-end SP-LPMA GUNet two-level additive Schwarz condition-number theorem**
(subspace-intrinsic `TwoLevelSchwarzBound` form). -/
theorem spectralCond_twoLevelSchwarz_spLpmaGUNet_le {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {d₀ nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    (e_loc : ∀ i, Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_loc : ι → ℕ} (params : ∀ i, SPLPMAGUNetParams (L_loc i) (localDim A part δ i) d₀ nc)
    (hGram : ∀ i,
      ((subdomainGUNetReadout A part δ i (e_loc i) (params i))ᵀ *
          correctedLocalMatrix A part δ i *
          subdomainGUNetReadout A part δ i (e_loc i) (params i)).PosDef)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ⊔
        subdomainGUNetCoarseSubspace A part δ i (e_loc i) (params i))
    {M : ι → ℝ} (hM_pos : ∀ i, 0 < M i)
    (hM : ∀ i, ∀ w ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix A part δ i) w) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty
        (approxCoarseTau hA hpart δ nc hnc1 hnc
          (fun i ↦ subdomainGUNetCoarseSubspace A part δ i (e_loc i) (params i)) M)) := by
  have hXhat : ∀ i, ∃ That : Matrix ↥(localFinset A part δ i) (Fin nc) ℝ,
      IsWeightedOrthonormalBasis (correctedLocalMatrix A part δ i)
        (subdomainGUNetCoarseSubspace A part δ i (e_loc i) (params i)) That := fun i ↦
    ⟨_, isWeightedOrthonormalBasis_of_posDef_gram (hGram i)⟩
  exact spectralCond_twoLevelSchwarz_approx_coarse_le hA_dd hA hpart hδ hnc1 hnc hXhat hZ hM_pos hM

/-- **End-to-end SP-LPMA GUNet two-level additive Schwarz condition-number theorem** on
`twoLevelSchwarzInv` under `Function.Injective R_0ᵀ.mulVec`. -/
theorem spectralCond_twoLevelSchwarzInv_spLpmaGUNet_le {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    [∀ i, DecidableEq (p i)] {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {d₀ nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : ∀ i, nc ≤ (correctedLocalMatrix A part δ i).rank)
    (e_loc : ∀ i, Fin (localDim A part δ i) ≃ ↥(localFinset A part δ i))
    {L_loc : ι → ℕ} (params : ∀ i, SPLPMAGUNetParams (L_loc i) (localDim A part δ i) d₀ nc)
    (hGram : ∀ i,
      ((subdomainGUNetReadout A part δ i (e_loc i) (params i))ᵀ *
          correctedLocalMatrix A part δ i *
          subdomainGUNetReadout A part δ i (e_loc i) (params i)).PosDef)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ⊔
        subdomainGUNetCoarseSubspace A part δ i (e_loc i) (params i))
    {M : ι → ℝ} (hM_pos : ∀ i, 0 < M i)
    (hM : ∀ i, ∀ w ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix A part δ i) w)
    (hR₀ : Function.Injective
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)ᵀ.mulVec) :
    TwoLevelSchwarzInvBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ)
      (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty
        (approxCoarseTau hA hpart δ nc hnc1 hnc
          (fun i ↦ subdomainGUNetCoarseSubspace A part δ i (e_loc i) (params i)) M)) :=
  twoLevelSchwarzInv_cond_of_pinv (fun i ↦ restrictMat (localFinset A part δ i)) _ hA hR₀ _ _
    (spectralCond_twoLevelSchwarz_spLpmaGUNet_le hA_dd hA hpart hδ hnc1 hnc e_loc params hGram hZ
      hM_pos hM)

end SubdomainGUNetBridge

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness (1D TPFA Darcy + Depth-1 SP-LPMA GUNet) -/

section DarcyWitness

private lemma darcy1DFin4_apply (i j : Fin 4) :
    darcy1DFin4 i j =
      (Matrix.of ![![2, -1, 0, 0], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![0, 0, -1, 2]]) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Cardinality of the first `1`-overlap subdomain `{0, 1, 2}` of `darcy1DFin4`. -/
theorem localFinset_darcy1DFin4_zero_card : (localFinset darcy1DFin4 darcy1DPart 1 0).card = 3 := by
  rw [localFinset_darcy1DFin4_zero]; decide
/-- Cardinality of the second `1`-overlap subdomain `{1, 2, 3}` of `darcy1DFin4`. -/
theorem localFinset_darcy1DFin4_one_card : (localFinset darcy1DFin4 darcy1DPart 1 1).card = 3 := by
  rw [localFinset_darcy1DFin4_one]; decide
/-- Both `1`-overlap subdomains of `darcy1DFin4` under `darcy1DPart` have dimension `3`. -/
theorem localDim_darcy1DFin4 (i : Fin 2) : localDim darcy1DFin4 darcy1DPart 1 i = 3 := by
  rw [localDim_def]; fin_cases i <;>
    [exact localFinset_darcy1DFin4_zero_card; exact localFinset_darcy1DFin4_one_card]

/-- Canonical order-preserving bijection `Fin 3 ≃ {0, 1, 2}` for subdomain `0` of `darcy1DFin4`. -/
noncomputable def darcy1DEquiv0 : Fin 3 ≃ ↥(localFinset darcy1DFin4 darcy1DPart 1 0) where
  toFun k := ⟨⟨k.1, by omega⟩, by rw [localFinset_darcy1DFin4_zero]; fin_cases k <;> decide⟩
  invFun x := ⟨x.1.1, by
    have hx : x.1 ∈ ({0, 1, 2} : Finset (Fin 4)) := localFinset_darcy1DFin4_zero ▸ x.2
    rcases x with ⟨⟨n, hn⟩, _⟩; change n < 3; by_contra! hge
    exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)))
      ((Fin.ext (show n = 3 by omega) : (⟨n, hn⟩ : Fin 4) = 3) ▸ hx)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Canonical order-preserving bijection `Fin 3 ≃ {1, 2, 3}` for subdomain `1` of `darcy1DFin4`. -/
noncomputable def darcy1DEquiv1 : Fin 3 ≃ ↥(localFinset darcy1DFin4 darcy1DPart 1 1) where
  toFun k := ⟨⟨k.1 + 1, by omega⟩, by rw [localFinset_darcy1DFin4_one]; fin_cases k <;> decide⟩
  invFun x := ⟨x.1.1 - 1, by
    have hx : x.1 ∈ ({1, 2, 3} : Finset (Fin 4)) := localFinset_darcy1DFin4_one ▸ x.2
    rcases x with ⟨⟨n, hn⟩, _⟩
    have : n ≠ 0 := fun h0 ↦ (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))
      ((Fin.ext (by simp [h0]) : (⟨n, hn⟩ : Fin 4) = 0) ▸ hx)
    change n - 1 < 3; omega⟩
  left_inv _ := by ext; simp
  right_inv x := by
    have hx : x.1 ∈ ({1, 2, 3} : Finset (Fin 4)) := localFinset_darcy1DFin4_one ▸ x.2
    rcases x with ⟨⟨n, hn⟩, _⟩
    have : n ≠ 0 := fun h0 ↦ (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))
      ((Fin.ext (by simp [h0]) : (⟨n, hn⟩ : Fin 4) = 0) ▸ hx)
    ext; simp only; omega

/-- Canonical enumeration of the overlapping subdomains of `darcy1DFin4` under `darcy1DPart`. -/
noncomputable def darcy1DEquiv : (i : Fin 2) →
    Fin (localDim darcy1DFin4 darcy1DPart 1 i) ≃ ↥(localFinset darcy1DFin4 darcy1DPart 1 i)
  | 0 => (finCongr (localDim_darcy1DFin4 0)).trans darcy1DEquiv0
  | 1 => (finCongr (localDim_darcy1DFin4 1)).trans darcy1DEquiv1

/-- Two-head encoder level parameters used by `darcy1DGUNetParams`. -/
noncomputable def darcy1DEnc : EncoderLevelParams (Fin 2) 2 1 where
  wPool := ![1, -1]
  heads h := { weight := if h.val = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
               attnVec := ![1], γPos := 1, γNeg := 1 }

/-- Two-head decoder level parameters used by `darcy1DGUNetParams`. -/
noncomputable def darcy1DDec : DecoderLevelParams 2 2 1 where
  wSkip := Matrix.fromRows 1 1; wGate := 1; bGate := ![0, 0]
  heads h := { weight := if h.val = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
               attnVec := ![1], γPos := 1, γNeg := 1 }

/-- Concrete depth-1 SP-LPMA GUNet parameter configuration on the subdomains of `darcy1DFin4`. -/
noncomputable def darcy1DGUNetParams (i : Fin 2) :
    SPLPMAGUNetParams 1 (localDim darcy1DFin4 darcy1DPart 1 i) 2 1 :=
  { preproc := witnessParams.preproc, α := witnessParams.α, β := witnessParams.β
    steps := witnessParams.steps
    unet := GraphUNetArch.level (L := 0) (n := localDim darcy1DFin4 darcy1DPart 1 i) (k := 2)
      (nHeadEnc := 2) (dHeadEnc := 1) (nHeadDec := 2) (dHeadDec := 1)
      (by rw [localDim_darcy1DFin4 i]; decide) darcy1DEnc
      (GraphUNetArch.bottleneck { wFc := 1, bFc := ![1, 0] }) darcy1DDec
    wOut := Matrix.of ![![1], ![1]], bOut := ![3] }

private lemma submatrix_correctedLocalMatrix_darcy1DFin4_zero :
    (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 0).submatrix darcy1DEquiv0 darcy1DEquiv0 =
      Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  have hcomp : complFinset darcy1DFin4 darcy1DPart 1 0 = {3} := by
    rw [complFinset_def, localFinset_darcy1DFin4_zero]; decide
  ext u w; rw [Matrix.submatrix_apply]; by_cases huw : u = w
  · subst huw; rw [correctedLocalMatrix_apply_self,
      boundaryRowSumVec_eq_sum_of_one_le (by decide : 1 ≤ 1), hcomp, Finset.sum_singleton,
      darcy1DFin4_apply, darcy1DFin4_apply]
    fin_cases u <;> simp [darcy1DEquiv0]; norm_num
  · rw [correctedLocalMatrix_apply_of_ne _ _ _ _ (darcy1DEquiv0.injective.ne huw),
      darcy1DFin4_apply]
    fin_cases u <;> fin_cases w <;> first | exact absurd rfl huw | simp [darcy1DEquiv0]

private lemma submatrix_correctedLocalMatrix_darcy1DFin4_one :
    (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 1).submatrix darcy1DEquiv1 darcy1DEquiv1 =
      Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 2]] := by
  have hcomp : complFinset darcy1DFin4 darcy1DPart 1 1 = {0} := by
    rw [complFinset_def, localFinset_darcy1DFin4_one]; decide
  ext u w; rw [Matrix.submatrix_apply]; by_cases huw : u = w
  · subst huw; rw [correctedLocalMatrix_apply_self,
      boundaryRowSumVec_eq_sum_of_one_le (by decide : 1 ≤ 1), hcomp, Finset.sum_singleton,
      darcy1DFin4_apply, darcy1DFin4_apply]
    fin_cases u <;> simp [darcy1DEquiv1]; norm_num
  · rw [correctedLocalMatrix_apply_of_ne _ _ _ _ (darcy1DEquiv1.injective.ne huw),
      darcy1DFin4_apply]
    fin_cases u <;> fin_cases w <;> first | exact absurd rfl huw | simp [darcy1DEquiv1]

private lemma posDef_of_submatrix_fin3 {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hMs : M.IsSymm) (e : Fin 3 ≃ n) {K : Matrix (Fin 3) (Fin 3) ℝ}
    (hsub : M.submatrix e e = K) (hK : K.PosDef) : M.PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMs)
    fun y hy ↦ ?_
  let z : Fin 3 → ℝ := fun k ↦ y (e k)
  have hne : z ≠ 0 := fun h0 ↦ hy (by ext u; obtain ⟨k, rfl⟩ := e.surjective u; exact congrFun h0 k)
  have hcongr : star y ⬝ᵥ (M *ᵥ y) = star z ⬝ᵥ (K *ᵥ z) := by
    rw [star_trivial, star_trivial, ← hsub]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, z]
    rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
  rw [hcongr]; exact hK.dotProduct_mulVec_pos hne

private lemma fin3_eq_zero_of_sq_sum {a b c : ℝ}
    (h : a ^ 2 + (a - b) ^ 2 + (b - c) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := sq_nonneg a; have := sq_nonneg (a - b); have := sq_nonneg (b - c)
  have ha : a = 0 := by nlinarith
  have hb : b = 0 := by nlinarith
  exact ⟨ha, hb, by nlinarith⟩

private lemma posDef_correctedLocalMatrix_darcy1DFin4 (i : Fin 2) :
    (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i).PosDef := by
  have hMs := isSymm_correctedLocalMatrix isSymmDiagDominant_darcy1DFin4.1 darcy1DPart 1 i
  have hHerm : ∀ K : Matrix (Fin 3) (Fin 3) ℝ, (∀ a b, K a b = K b a) → K.IsHermitian :=
    fun K h ↦ by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; exact fun a b ↦ h b a
  fin_cases i
  · refine posDef_of_submatrix_fin3 hMs darcy1DEquiv0
      submatrix_correctedLocalMatrix_darcy1DFin4_zero (Matrix.PosDef.of_dotProduct_mulVec_pos
        (hHerm _ fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num) fun z hz ↦ ?_)
    have hq : star z ⬝ᵥ (Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 1]] *ᵥ z) =
        z 0 ^ 2 + (z 0 - z 1) ^ 2 + (z 1 - z 2) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hq]; refine lt_of_le_of_ne (by positivity) fun h0 ↦ hz ?_
    obtain ⟨h0, h1, h2⟩ := fin3_eq_zero_of_sq_sum h0.symm; ext k; fin_cases k <;> assumption
  · refine posDef_of_submatrix_fin3 hMs darcy1DEquiv1
      submatrix_correctedLocalMatrix_darcy1DFin4_one (Matrix.PosDef.of_dotProduct_mulVec_pos
        (hHerm _ fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num) fun z hz ↦ ?_)
    have hq : star z ⬝ᵥ (Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 2]] *ᵥ z) =
        z 2 ^ 2 + (z 2 - z 1) ^ 2 + (z 1 - z 0) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hq]; refine lt_of_le_of_ne (by positivity) fun h0 ↦ hz ?_
    obtain ⟨h2, h1, h0⟩ := fin3_eq_zero_of_sq_sum h0.symm; ext k; fin_cases k <;> assumption

/-- Each boundary-corrected local operator of `darcy1DFin4` has rank at least `1`. -/
theorem one_le_rank_correctedLocalMatrix_darcy1DFin4 (i : Fin 2) :
    1 ≤ (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i).rank := by
  rw [Matrix.rank_of_isUnit _ (posDef_correctedLocalMatrix_darcy1DFin4 i).isUnit, Fintype.card_coe]
  change 1 ≤ localDim darcy1DFin4 darcy1DPart 1 i; rw [localDim_darcy1DFin4 i]; decide

private lemma one_lt_darcy1D_readout (i : Fin 2)
    (u : ↥(localFinset darcy1DFin4 darcy1DPart 1 i)) :
    1 < subdomainGUNetReadout darcy1DFin4 darcy1DPart 1 i (darcy1DEquiv i)
      (darcy1DGUNetParams i) u 0 := by
  have hk2 : 2 ≤ localDim darcy1DFin4 darcy1DPart 1 i := by rw [localDim_darcy1DFin4 i]; decide
  exact one_lt_spLpmaGUNetEval_of_level hk2 rfl darcy1DEnc
    (GraphUNetArch.bottleneck { wFc := 1, bFc := ![1, 0] }) darcy1DDec
    witnessParams.preproc witnessParams.α witnessParams.β witnessParams.steps
    ((localMatrix darcy1DFin4 (localFinset darcy1DFin4 darcy1DPart 1 i)).submatrix
      (darcy1DEquiv i) (darcy1DEquiv i))
    (fun k ↦ (coverMult (localFinset darcy1DFin4 darcy1DPart 1) ((darcy1DEquiv i) k).1 : ℝ))
    ((subdomainNodeFeatures darcy1DFin4 darcy1DPart 1 i).submatrix (darcy1DEquiv i) id)
    ((darcy1DEquiv i).symm u)

/-- **Joint intended-domain non-vacuity witness** on the 4-cell 1D TPFA Darcy system `darcy1DFin4`
with `darcy1DPart`, $\delta = 1$, $n_c = 1$, and depth-1 SP-LPMA GUNet predictors. -/
theorem twoLevelSchwarz_spLpmaGUNet_intended_domain_witness :
    let V_loc := localFinset darcy1DFin4 darcy1DPart 1
    let R := fun i ↦ restrictMat (V_loc i)
    let Z := fun i ↦
      subdomainGUNetReadout darcy1DFin4 darcy1DPart 1 i (darcy1DEquiv i) (darcy1DGUNetParams i)
    let R_0 := coarseRestriction R (pouDiag V_loc) Z
    let hcov := isVertexPartition_darcy1DPart.exists_mem_localFinset darcy1DFin4 1
    let hDAD := fun i ↦ posDef_pouDiag_mul_localMatrix_mul_pouDiag posDef_darcy1DFin4 hcov i
    let hnc := one_le_rank_correctedLocalMatrix_darcy1DFin4
    let M : Fin 2 → ℝ := fun i ↦
      localGenEigenvalue (hDAD i).posSemidef (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i)
        ⟨0, Nat.lt_of_lt_of_le (hnc i)
          (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i).rank_le_card_width⟩
    (∀ i u, 1 < Z i u 0) ∧ (twoLevelSchwarzInv R R_0 darcy1DFin4).PosDef ∧
    TwoLevelSchwarzInvBound R R_0 darcy1DFin4 V_loc
      (twoLevelC0Sq darcy1DFin4 V_loc isVertexPartition_darcy1DPart.univ_nonempty
        (approxCoarseTau posDef_darcy1DFin4 isVertexPartition_darcy1DPart 1 1 le_rfl hnc
          (fun i ↦ subdomainGUNetCoarseSubspace darcy1DFin4 darcy1DPart 1 i (darcy1DEquiv i)
            (darcy1DGUNetParams i)) M)) := by
  classical
  intro V_loc R Z R_0 hcov hDAD hnc M
  have hAt_pd := posDef_correctedLocalMatrix_darcy1DFin4
  have hpos_card : ∀ i, 0 < Fintype.card ↥(V_loc i) := fun i ↦
    Nat.lt_of_lt_of_le (hnc i) (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i).rank_le_card_width
  have hZ_gt : ∀ i u, 1 < Z i u 0 := one_lt_darcy1D_readout
  have hZ_inj : ∀ i, Function.Injective (Z i).mulVec := fun i c₁ c₂ hc ↦ by
    obtain ⟨u₀⟩ : Nonempty ↥(V_loc i) := Fintype.card_pos_iff.mp (hpos_card i)
    have hrow := congrFun hc u₀; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hrow
    ext k; fin_cases k; exact mul_left_cancel₀ (lt_trans zero_lt_one (hZ_gt i u₀)).ne' hrow
  have hGram : ∀ i, ((Z i)ᵀ * correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i * Z i).PosDef :=
    fun i ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hAt_pd i).conjTranspose_mul_mul_same (hZ_inj i)
  have hZ_range : ∀ i, LinearMap.range (Z i).mulVecLin =
      nullComplement (pouDiag V_loc i * localMatrix darcy1DFin4 (V_loc i) * pouDiag V_loc i)
          (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i) ⊔
        subdomainGUNetCoarseSubspace darcy1DFin4 darcy1DPart 1 i (darcy1DEquiv i)
          (darcy1DGUNetParams i) := fun i ↦ by
    rw [nullComplement_eq_ker_of_posDef (hDAD i), ker_mulVecLin_of_posDef (hAt_pd i), bot_sup_eq]
    rfl
  have hR₀_inj : Function.Injective R_0ᵀ.mulVec := by
    intro c₁ c₂ hc
    have hsum : R_0ᵀ *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    rw [transpose_coarseRestriction_mulVec] at hsum
    have hv0 := congrFun hsum 0; have hv3 := congrFun hsum 3
    have h00 : (0 : Fin 4) ∈ V_loc 0 := by
      dsimp only [V_loc]; rw [localFinset_darcy1DFin4_zero]; decide
    have h01 : (0 : Fin 4) ∉ V_loc 1 := by
      dsimp only [V_loc]; rw [localFinset_darcy1DFin4_one]; decide
    have h30 : (3 : Fin 4) ∉ V_loc 0 := by
      dsimp only [V_loc]; rw [localFinset_darcy1DFin4_zero]; decide
    have h31 : (3 : Fin 4) ∈ V_loc 1 := by
      dsimp only [V_loc]; rw [localFinset_darcy1DFin4_one]; decide
    rw [Fin.sum_univ_two, Pi.add_apply, transpose_restrictMat_mulVec,
      transpose_restrictMat_mulVec] at hv0 hv3
    simp_rw [pouDiag_mulVec] at hv0 hv3
    simp only [h00, h01, h30, h31, ↓reduceDIte, add_zero, zero_add,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hv0 hv3
    have hc0 : (c₁ - c₂) ⟨0, 0⟩ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left
      (inv_pos.mpr (coverMult_cast_pos hcov 0)).ne')).resolve_left
      (lt_trans zero_lt_one (hZ_gt 0 ⟨0, h00⟩)).ne'
    have hc1 : (c₁ - c₂) ⟨1, 0⟩ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hv3).resolve_left
      (inv_pos.mpr (coverMult_cast_pos hcov 3)).ne')).resolve_left
      (lt_trans zero_lt_one (hZ_gt 1 ⟨3, h31⟩)).ne'
    ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> [exact sub_eq_zero.mp hc0; exact sub_eq_zero.mp hc1]
  have hM_pos : ∀ i, 0 < M i :=
    fun i ↦ localGenEigenvalue_pos_of_lt_rank (hDAD i) (hAt_pd i).posSemidef (hnc i)
  have hM_bound : ∀ i,
      ∀ w ∈ LinearMap.range (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i).mulVecLin,
      Matrix.qNormSq (pouDiag V_loc i * localMatrix darcy1DFin4 (V_loc i) * pouDiag V_loc i) w ≤
        M i * Matrix.qNormSq (correctedLocalMatrix darcy1DFin4 darcy1DPart 1 i) w := fun i w hw ↦ by
    have : Nonempty ↥(V_loc i) := Fintype.card_pos_iff.mp (hpos_card i)
    exact qNormSq_le_localGenEigenvalue_zero_mul (hDAD i).posSemidef (hAt_pd i).posSemidef hw
  exact ⟨hZ_gt, posDef_twoLevelSchwarzInv_restrictMat hcov hR₀_inj posDef_darcy1DFin4,
    spectralCond_twoLevelSchwarzInv_spLpmaGUNet_le isSymmDiagDominant_darcy1DFin4
      posDef_darcy1DFin4 isVertexPartition_darcy1DPart (by decide : 1 ≤ 1) le_rfl hnc
      darcy1DEquiv darcy1DGUNetParams hGram hZ_range hM_pos hM_bound hR₀_inj⟩

end DarcyWitness

end Papers.arxiv_2603_26149
