module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Ranjan Bhuia, "Nearly invariant
   subspaces and weighted dual truncated Toeplitz operators", arXiv:2608.03334,
   https://arxiv.org/abs/2608.03334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03334.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Block Matrix Representations, Defect Identities, and Zero Products for Weighted DTTOs

This module formalizes Section 3.4 and Section 4 of Sudip Ranjan Bhuia,
*Nearly invariant subspaces and weighted dual truncated Toeplitz operators* (`arXiv:2608.03334`).

## Main results

* `Papers.arxiv_2608_03334.inner_weightedCompression`: the sesquilinear form of
  $A_\varphi^{\mathcal{M}}$.
* `Papers.arxiv_2608_03334.ambientDecomp`, `Papers.arxiv_2608_03334.prop_block_matrix`:
  Proposition 3.13, the $2 \times 2$ block matrix of $M_\varphi$ with respect to
  $L^2(\mathbb{T}) = \mathcal{M} \oplus \mathcal{M}^\perp$.
* `Papers.arxiv_2608_03334.block_relation_one`, `Papers.arxiv_2608_03334.block_relation_two`,
  `Papers.arxiv_2608_03334.block_relation_three`,
  `Papers.arxiv_2608_03334.block_relation_four`: Theorem 3.14, the four multiplicative block
  identities.
* `Papers.arxiv_2608_03334.complementDecomp`, `Papers.arxiv_2608_03334.thm_N_Hminus_block`:
  Theorem 3.16, the $2 \times 2$ block matrix of $D_\varphi^{\mathcal{M}}$ with respect to
  $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$.
* `Papers.arxiv_2608_03334.weighted_semicommutator`: Proposition 4.2, the weighted
  semicommutator identity
  $D_{\varphi\psi}^{\mathcal{M}} - D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} =
  H_\varphi^{\mathcal{M}} (H_{\bar\psi}^{\mathcal{M}})^*$.
* `Papers.arxiv_2608_03334.weightedDTTO_defect_right`,
  `Papers.arxiv_2608_03334.weightedDTTO_defect_left`,
  `Papers.arxiv_2608_03334.weightedDTTO_defect_unimodular`: Theorem 4.3 and Corollary 4.4, the
  defect identities for $D_\varphi^{\mathcal{M}}$ and unimodular symbols.
* `Papers.arxiv_2608_03334.tendsto_norm_hankel_hardyShift_pow`: Lemma 4.5, strong convergence
  $H_\alpha S^n \to 0$.
* `Papers.arxiv_2608_03334.classicalDTTO_semicommutator`,
  `Papers.arxiv_2608_03334.classical_zero_product_of_mul_eq_zero`,
  `Papers.arxiv_2608_03334.classicalDTTO_comp_eq_zero_iff`,
  `Papers.arxiv_2608_03334.weightedDTTO_comp_eq_zero_iff`: the classical Ding–Sang zero-product
  theorem and Theorem 4.6, $D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} = 0 \iff \varphi = 0 \lor
  \psi = 0$.
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

/-! ### Section 3.4: Sesquilinear Form and Block Matrix Representations -/

/-- Sesquilinear form representation for $A_\varphi^{\mathcal{M}}$ (Section 3.4, lines 1264–1272):
$\langle A_\varphi^{\mathcal{M}} k, l \rangle = \int_{\mathbb{T}} \varphi |h|^2 k \bar{l}\,dm$. -/
theorem inner_weightedCompression {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) (k l : K) :
    ⟪l, weightedCompression hmul φ k⟫_ℂ =
      ∫ t, φ t * ((‖(h : L2T) t‖ ^ 2 : ℝ) : ℂ) * (k.1 : L2T) t *
        starRingEnd ℂ ((l.1 : L2T) t) ∂haarT := by
  rw [weightedCompression_apply, ContinuousLinearMap.adjoint_inner_right,
    hittIsometryCLM_apply, hittIsometryCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hittIsometry_ae hmul l, hittIsometry_ae hmul k,
    Lp.multiplicationOperator_ae φ (hittIsometry hmul k : L2T)] with t htl htk htm
  rw [RCLike.inner_apply, htm, htk, htl, map_mul]
  have hh : (h : L2T) t * starRingEnd ℂ ((h : L2T) t) = ((‖(h : L2T) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.mul_conj]
    push_cast
    rfl
  calc
    φ t * ((h : L2T) t * (k.1 : L2T) t) *
        (starRingEnd ℂ ((h : L2T) t) * starRingEnd ℂ ((l.1 : L2T) t))
      = φ t * ((h : L2T) t * starRingEnd ℂ ((h : L2T) t)) * (k.1 : L2T) t *
          starRingEnd ℂ ((l.1 : L2T) t) := by ring
    _ = φ t * ((‖(h : L2T) t‖ ^ 2 : ℝ) : ℂ) * (k.1 : L2T) t *
          starRingEnd ℂ ((l.1 : L2T) t) := by rw [hh]

/-- The canonical unitary decomposition
$\mathcal{M}_{\mathrm{amb}} \oplus_2 \mathcal{M}_{\mathrm{amb}}^\perp \simeqₗᵢ[ℂ] L^2(\mathbb{T})$
sending $(x, y) \mapsto x + y$. -/
noncomputable def ambientDecomp (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] :
    WithLp 2 (↥(ambientSubspace M) × ↥(ambientSubspace M)ᗮ) ≃ₗᵢ[ℂ] L2T :=
  (ambientSubspace M).orthogonalDecomposition.symm

/-- Forward application formula for `ambientDecomp`. -/
@[simp]
theorem ambientDecomp_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (x : ↥(ambientSubspace M)) (y : ↥(ambientSubspace M)ᗮ) :
    ambientDecomp M (WithLp.toLp 2 (x, y)) = (x : L2T) + (y : L2T) := by
  simp [ambientDecomp, Submodule.orthogonalDecomposition_symm_apply]

/-- Inverse application formula for `ambientDecomp`. -/
@[simp]
theorem ambientDecomp_symm_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (f : L2T) :
    (ambientDecomp M).symm f =
      WithLp.toLp 2 ((ambientSubspace M).orthogonalProjectionOnto f,
        (ambientSubspace M)ᗮ.orthogonalProjectionOnto f) := by
  simp [ambientDecomp]

private lemma linearIsometryEquiv_adjoint_eq_symm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) :
    ContinuousLinearMap.adjoint e.toContinuousLinearEquiv.toContinuousLinearMap =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪e x, y⟫_ℂ = ⟪x, e.symm y⟫_ℂ
  simpa using (e.inner_map_map x (e.symm y))

/-- Top-left corner compression identity:
$P_{\mathcal{M}} M_\varphi|_{\mathcal{M}} = V_{\mathrm{amb}} A_\varphi^{\mathcal{M}}
V_{\mathrm{amb}}^*$. -/
theorem corner_topLeft_compression {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    (ambientSubspace M).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M).subtypeL =
      (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        weightedCompression hmul φ ∘L
        (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.subtypeL_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(w : L2T), Lp.multiplicationOperator φ (x : L2T)⟫_ℂ =
    ⟪w, hittAmbientUnitary hmul
      (weightedCompression hmul φ ((hittAmbientUnitary hmul).symm x))⟫_ℂ
  rw [← (hittAmbientUnitary hmul).symm.inner_map_map w _,
    LinearIsometryEquiv.symm_apply_apply, weightedCompression_apply,
    ContinuousLinearMap.adjoint_inner_right, hittIsometryCLM_apply, hittIsometryCLM_apply,
    ← coe_hittAmbientUnitary hmul ((hittAmbientUnitary hmul).symm w),
    ← coe_hittAmbientUnitary hmul ((hittAmbientUnitary hmul).symm x),
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Bottom-left corner compression identity:
$P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}} = B_\varphi^{\mathcal{M}}$. -/
theorem corner_bottomLeft_compression (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M).subtypeL =
      weightedBigHankel M φ := by
  rw [weightedBigHankel_def]

/-- Top-right corner compression identity:
$P_{\mathcal{M}} M_\varphi|_{\mathcal{M}^\perp} = (B_{\bar\varphi}^{\mathcal{M}})^*$. -/
theorem corner_topRight_compression (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    (ambientSubspace M).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M)ᗮ.subtypeL =
      ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) := by
  rw [adjoint_weightedBigHankel M (star φ), star_star]

/-- Bottom-right corner compression identity:
$P_{\mathcal{M}^\perp} M_\varphi|_{\mathcal{M}^\perp} = D_\varphi^{\mathcal{M}}$. -/
theorem corner_bottomRight_compression (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (ambientSubspace M)ᗮ.subtypeL =
      weightedDTTO M φ := by
  rw [weightedDTTO_def]

/-- Proposition 3.13 (`prop:block_matrix`): $2 \times 2$ block matrix representation of
$M_\varphi$ with respect to $L^2(\mathbb{T}) = \mathcal{M} \oplus \mathcal{M}^\perp$. -/
theorem prop_block_matrix {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT)
    (x : ↥(ambientSubspace M)) (y : ↥(ambientSubspace M)ᗮ) :
    (ambientDecomp M).symm
        (Lp.multiplicationOperator φ (ambientDecomp M (WithLp.toLp 2 (x, y)))) =
      WithLp.toLp 2
        (hittAmbientUnitary hmul
            (weightedCompression hmul φ ((hittAmbientUnitary hmul).symm x)) +
          ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) y,
         weightedBigHankel M φ x + weightedDTTO M φ y) := by
  rw [ambientDecomp_apply, map_add, ambientDecomp_symm_apply]
  have h1 : (ambientSubspace M).orthogonalProjectionOnto (Lp.multiplicationOperator φ (x : L2T)) =
      hittAmbientUnitary hmul (weightedCompression hmul φ ((hittAmbientUnitary hmul).symm x)) := by
    have hc := congrArg (fun T : ↥(ambientSubspace M) →L[ℂ] ↥(ambientSubspace M) ↦ T x)
      (corner_topLeft_compression hmul φ)
    simpa [ContinuousLinearMap.comp_apply] using hc
  have h2 : (ambientSubspace M).orthogonalProjectionOnto (Lp.multiplicationOperator φ (y : L2T)) =
      ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) y := by
    have hc := congrArg (fun T : ↥(ambientSubspace M)ᗮ →L[ℂ] ↥(ambientSubspace M) ↦ T y)
      (corner_topRight_compression M φ)
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hc
    exact hc
  have h3 :
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto (Lp.multiplicationOperator φ (x : L2T)) =
        weightedBigHankel M φ x := by
    rw [weightedBigHankel_apply]
  have h4 :
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto (Lp.multiplicationOperator φ (y : L2T)) =
        weightedDTTO M φ y := by
    rw [weightedDTTO_apply]
  simp only [map_add, h1, h2, h3, h4]

private lemma starProjection_add_orthogonal_eq_id (S : Submodule ℂ L2T) [CompleteSpace S] :
    S.subtypeL ∘L S.orthogonalProjectionOnto + Sᗮ.subtypeL ∘L Sᗮ.orthogonalProjectionOnto =
      ContinuousLinearMap.id ℂ L2T := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ← Submodule.starProjection_apply, ContinuousLinearMap.id_apply]
  exact Submodule.starProjection_add_starProjection_orthogonal f

private lemma compression_mul_split (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ ψ : LinfT) :
    Lp.multiplicationOperator (E := ℂ) (φ * ψ) =
      Lp.multiplicationOperator φ ∘L
          ((ambientSubspace M).subtypeL ∘L (ambientSubspace M).orthogonalProjectionOnto) ∘L
          Lp.multiplicationOperator ψ +
        Lp.multiplicationOperator φ ∘L
          ((ambientSubspace M)ᗮ.subtypeL ∘L (ambientSubspace M)ᗮ.orthogonalProjectionOnto) ∘L
          Lp.multiplicationOperator ψ := by
  rw [← Lp.multiplicationOperator_comp_multiplicationOperator]
  calc
    Lp.multiplicationOperator (E := ℂ) φ ∘L Lp.multiplicationOperator ψ
      = Lp.multiplicationOperator φ ∘L ContinuousLinearMap.id ℂ L2T ∘L
          Lp.multiplicationOperator ψ := by
        rw [ContinuousLinearMap.id_comp]
    _ = Lp.multiplicationOperator φ ∘L
          ((ambientSubspace M).subtypeL ∘L (ambientSubspace M).orthogonalProjectionOnto +
            (ambientSubspace M)ᗮ.subtypeL ∘L (ambientSubspace M)ᗮ.orthogonalProjectionOnto) ∘L
          Lp.multiplicationOperator ψ := by
        rw [starProjection_add_orthogonal_eq_id (ambientSubspace M)]
    _ = _ := by
        simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_assoc]

private lemma compression_mul_split_corner {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] (φ ψ : LinfT)
    (P₁ : L2T →L[ℂ] E₁) (P₂ : E₂ →L[ℂ] L2T) :
    P₁ ∘L Lp.multiplicationOperator (φ * ψ) ∘L P₂ -
        (P₁ ∘L Lp.multiplicationOperator φ ∘L (ambientSubspace M).subtypeL) ∘L
          ((ambientSubspace M).orthogonalProjectionOnto ∘L
            Lp.multiplicationOperator ψ ∘L P₂) =
      (P₁ ∘L Lp.multiplicationOperator φ ∘L (ambientSubspace M)ᗮ.subtypeL) ∘L
        ((ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L
          Lp.multiplicationOperator ψ ∘L P₂) := by
  have hsplit := congrArg (fun T : L2T →L[ℂ] L2T ↦ P₁ ∘L T ∘L P₂)
    (compression_mul_split M φ ψ)
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc] at hsplit
  rw [add_comm] at hsplit
  exact sub_eq_iff_eq_add.mpr (by simpa [ContinuousLinearMap.comp_assoc] using hsplit)

/-- Theorem 3.14(1) (`thm:block_relations`), ambient model-space form:
$V_{\mathrm{amb}} A_{\varphi\psi}^{\mathcal{M}} V_{\mathrm{amb}}^{-1} -
(V_{\mathrm{amb}} A_\varphi^{\mathcal{M}} V_{\mathrm{amb}}^{-1})
(V_{\mathrm{amb}} A_\psi^{\mathcal{M}} V_{\mathrm{amb}}^{-1}) =
(B_{\bar\varphi}^{\mathcal{M}})^* B_\psi^{\mathcal{M}}$. -/
theorem block_relation_one_ambient {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ ψ : LinfT) :
    ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        weightedCompression hmul (φ * ψ) ∘L
        (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) -
      ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        weightedCompression hmul φ ∘L
        (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        weightedCompression hmul ψ ∘L
        (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) ∘L weightedBigHankel M ψ := by
  rw [← corner_topLeft_compression hmul (φ * ψ), ← corner_topLeft_compression hmul φ,
    ← corner_topLeft_compression hmul ψ, ← corner_topRight_compression M φ,
    ← corner_bottomLeft_compression M ψ]
  exact compression_mul_split_corner M φ ψ _ _

/-- Theorem 3.14(1) (`thm:block_relations`), on $K$:
$A_{\varphi\psi}^{\mathcal{M}} - A_\varphi^{\mathcal{M}} A_\psi^{\mathcal{M}} =
V_{\mathrm{amb}}^{-1} (B_{\bar\varphi}^{\mathcal{M}})^* B_\psi^{\mathcal{M}} V_{\mathrm{amb}}$. -/
theorem block_relation_one {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ ψ : LinfT) :
    weightedCompression hmul (φ * ψ) -
        weightedCompression hmul φ ∘L weightedCompression hmul ψ =
      (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) ∘L
        weightedBigHankel M ψ ∘L
        (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap := by
  let V := (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap
  let Vinv := (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Vinv ∘L V = ContinuousLinearMap.id ℂ K := by
    ext k; simp [V, Vinv]
  have h1 := congrArg (fun T ↦ Vinv ∘L T ∘L V) (block_relation_one_ambient hmul φ ψ)
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc] at h1
  have hA1 : Vinv ∘L V ∘L weightedCompression hmul (φ * ψ) ∘L Vinv ∘L V =
      weightedCompression hmul (φ * ψ) := by
    calc
      Vinv ∘L V ∘L weightedCompression hmul (φ * ψ) ∘L Vinv ∘L V
        = (Vinv ∘L V) ∘L weightedCompression hmul (φ * ψ) ∘L (Vinv ∘L V) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = weightedCompression hmul (φ * ψ) := by
          rw [hL, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hA2 :
      Vinv ∘L V ∘L weightedCompression hmul φ ∘L Vinv ∘L
          (V ∘L weightedCompression hmul ψ ∘L Vinv) ∘L V =
        weightedCompression hmul φ ∘L weightedCompression hmul ψ := by
    calc
      Vinv ∘L V ∘L weightedCompression hmul φ ∘L Vinv ∘L
          (V ∘L weightedCompression hmul ψ ∘L Vinv) ∘L V
        = (Vinv ∘L V) ∘L weightedCompression hmul φ ∘L (Vinv ∘L V) ∘L
            weightedCompression hmul ψ ∘L (Vinv ∘L V) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = weightedCompression hmul φ ∘L weightedCompression hmul ψ := by
          rw [hL, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.id_comp]
  change Vinv ∘L (V ∘L weightedCompression hmul (φ * ψ) ∘L Vinv) ∘L V -
      Vinv ∘L ((V ∘L weightedCompression hmul φ ∘L Vinv) ∘L
        (V ∘L weightedCompression hmul ψ ∘L Vinv)) ∘L V = _ at h1
  simp only [ContinuousLinearMap.comp_assoc] at h1
  rw [show Vinv ∘L V ∘L weightedCompression hmul (φ * ψ) ∘L Vinv ∘L V =
      weightedCompression hmul (φ * ψ) from hA1,
    show Vinv ∘L V ∘L weightedCompression hmul φ ∘L Vinv ∘L V ∘L weightedCompression hmul ψ ∘L
      Vinv ∘L V = weightedCompression hmul φ ∘L weightedCompression hmul ψ by
      simpa [ContinuousLinearMap.comp_assoc] using hA2] at h1
  exact h1

/-- Theorem 3.14(2) (`thm:block_relations`):
$D_{\varphi\psi}^{\mathcal{M}} - D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} =
B_\varphi^{\mathcal{M}} (B_{\bar\psi}^{\mathcal{M}})^*$. -/
theorem block_relation_two (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ ψ : LinfT) :
    weightedDTTO M (φ * ψ) - weightedDTTO M φ ∘L weightedDTTO M ψ =
      weightedBigHankel M φ ∘L ContinuousLinearMap.adjoint (weightedBigHankel M (star ψ)) := by
  rw [← corner_bottomRight_compression M (φ * ψ), ← corner_bottomRight_compression M φ,
    ← corner_bottomRight_compression M ψ, ← corner_bottomLeft_compression M φ,
    ← corner_topRight_compression M ψ]
  have hsplit := congrArg
    (fun T : L2T →L[ℂ] L2T ↦
      (ambientSubspace M)ᗮ.orthogonalProjectionOnto ∘L T ∘L (ambientSubspace M)ᗮ.subtypeL)
    (compression_mul_split M φ ψ)
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc] at hsplit
  exact sub_eq_iff_eq_add.mpr (by simpa [ContinuousLinearMap.comp_assoc] using hsplit)

/-- Theorem 3.14(3) (`thm:block_relations`):
$B_{\varphi\psi}^{\mathcal{M}} - B_\varphi^{\mathcal{M}}
(V_{\mathrm{amb}} A_\psi^{\mathcal{M}} V_{\mathrm{amb}}^{-1}) =
D_\varphi^{\mathcal{M}} B_\psi^{\mathcal{M}}$. -/
theorem block_relation_three {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ ψ : LinfT) :
    weightedBigHankel M (φ * ψ) -
        weightedBigHankel M φ ∘L
          ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
            weightedCompression hmul ψ ∘L
            (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      weightedDTTO M φ ∘L weightedBigHankel M ψ := by
  rw [← corner_bottomLeft_compression M (φ * ψ), ← corner_bottomLeft_compression M φ,
    ← corner_topLeft_compression hmul ψ, ← corner_bottomRight_compression M φ,
    ← corner_bottomLeft_compression M ψ]
  exact compression_mul_split_corner M φ ψ _ _

/-- Theorem 3.14(4) (`thm:block_relations`):
$(B_{\overline{\varphi\psi}}^{\mathcal{M}})^* -
(V_{\mathrm{amb}} A_\varphi^{\mathcal{M}} V_{\mathrm{amb}}^{-1})
(B_{\bar\psi}^{\mathcal{M}})^* =
(B_{\bar\varphi}^{\mathcal{M}})^* D_\psi^{\mathcal{M}}$. -/
theorem block_relation_four {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ ψ : LinfT) :
    ContinuousLinearMap.adjoint (weightedBigHankel M (star (φ * ψ))) -
        ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          weightedCompression hmul φ ∘L
          (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
          ContinuousLinearMap.adjoint (weightedBigHankel M (star ψ)) =
      ContinuousLinearMap.adjoint (weightedBigHankel M (star φ)) ∘L weightedDTTO M ψ := by
  rw [← corner_topRight_compression M (φ * ψ), ← corner_topLeft_compression hmul φ,
    ← corner_topRight_compression M ψ, ← corner_topRight_compression M φ,
    ← corner_bottomRight_compression M ψ]
  exact compression_mul_split_corner M φ ψ _ _

/-! ### Theorem 3.16: Block Matrix of $D_\varphi^{\mathcal{M}}$ on $\mathcal{N} \oplus H^2_-$ -/

private lemma complement_sum_mem (M : Submodule ℂ TauCeti.HardySpace)
    (fPos : ↥(analyticDefectSpace M)) (fNeg : ↥TauCeti.hardySubmoduleᗮ) :
    ((fPos : TauCeti.HardySpace) : L2T) + (fNeg : L2T) ∈ (ambientSubspace M)ᗮ := by
  rw [ambientSubspace_orthogonal_eq_sup M]
  exact Submodule.add_mem_sup ⟨fPos.1, fPos.2, rfl⟩ fNeg.2

private lemma complement_norm_sq (M : Submodule ℂ TauCeti.HardySpace)
    (p : WithLp 2 (↥(analyticDefectSpace M) × ↥TauCeti.hardySubmoduleᗮ)) :
    ‖((p.fst : TauCeti.HardySpace) : L2T) + (p.snd : L2T)‖ = ‖p‖ := by
  have horth : ⟪((p.fst : TauCeti.HardySpace) : L2T), (p.snd : L2T)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp p.snd.2 _ p.fst.1.property
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simpa [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- The unitary decomposition
$\mathcal{N} \oplus_2 H^2_- \simeqₗᵢ[ℂ] \mathcal{M}_{\mathrm{amb}}^\perp$ sending
$(f_+, f_-) \mapsto f_+ + f_-$. -/
noncomputable def complementDecomp (M : Submodule ℂ TauCeti.HardySpace) :
    WithLp 2 (↥(analyticDefectSpace M) × ↥TauCeti.hardySubmoduleᗮ) ≃ₗᵢ[ℂ]
      ↥(ambientSubspace M)ᗮ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun p ↦
            ⟨((p.fst : TauCeti.HardySpace) : L2T) + (p.snd : L2T),
              complement_sum_mem M p.fst p.snd⟩
          map_add' := fun p q ↦ by
            apply Subtype.ext
            simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add]
            abel
          map_smul' := fun c p ↦ by
            apply Subtype.ext
            simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, RingHom.id_apply,
              smul_add] }
      norm_map' := fun p ↦ complement_norm_sq M p }
    (fun f ↦ by
      have hmem : (f : L2T) ∈ ambientSubspace (analyticDefectSpace M) ⊔ TauCeti.hardySubmoduleᗮ :=
        (ambientSubspace_orthogonal_eq_sup M) ▸ f.2
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, ⟨g, hgN, rfl⟩, v, hv, huv⟩
      refine ⟨WithLp.toLp 2 (⟨g, hgN⟩, ⟨v, hv⟩), Subtype.ext ?_⟩
      exact huv)

/-- Forward ambient coercion for `complementDecomp`. -/
@[simp]
theorem coe_complementDecomp_apply (M : Submodule ℂ TauCeti.HardySpace)
    (fPos : ↥(analyticDefectSpace M)) (fNeg : ↥TauCeti.hardySubmoduleᗮ) :
    ((complementDecomp M (WithLp.toLp 2 (fPos, fNeg)) : ↥(ambientSubspace M)ᗮ) : L2T) =
      ((fPos : TauCeti.HardySpace) : L2T) + (fNeg : L2T) := by
  rfl

private lemma hardy_sub_analyticDefect_starProjection_mem
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] (g : TauCeti.HardySpace) :
    g - (analyticDefectSpace M).starProjection g ∈ M := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := M) g
  change M.starProjection g + (analyticDefectSpace M).starProjection g = g at hsum
  have hm : M.starProjection g = g - (analyticDefectSpace M).starProjection g :=
    eq_sub_of_add_eq hsum
  rw [← hm]
  exact Submodule.starProjection_apply_mem M g

/-- Theorem 3.16 (`thm:N_Hminus_block`): $2 \times 2$ block matrix representation of
$D_\varphi^{\mathcal{M}}$ with respect to $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$. -/
theorem thm_N_Hminus_block (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] (φ : LinfT)
    (fPos : ↥(analyticDefectSpace M)) (fNeg : ↥TauCeti.hardySubmoduleᗮ) :
    (complementDecomp M).symm
        (weightedDTTO M φ (complementDecomp M (WithLp.toLp 2 (fPos, fNeg)))) =
      WithLp.toLp 2
        (defectCompression M φ fPos +
            (analyticDefectSpace M).orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (TauCeti.hankel (star φ)) fNeg),
         TauCeti.hankel φ (fPos : TauCeti.HardySpace) + dualToeplitz φ fNeg) := by
  refine (complementDecomp M).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  have hL : ((complementDecomp M (WithLp.toLp 2 (fPos, fNeg)) : ↥(ambientSubspace M)ᗮ) : L2T) =
      ((fPos : TauCeti.HardySpace) : L2T) + (fNeg : L2T) :=
    coe_complementDecomp_apply M fPos fNeg
  rw [coe_complementDecomp_apply, coe_weightedDTTO_apply]
  simp_rw [hL]
  let w : L2T := Lp.multiplicationOperator φ (((fPos : TauCeti.HardySpace) : L2T) + (fNeg : L2T))
  let a : ↥(analyticDefectSpace M) :=
    defectCompression M φ fPos +
      (analyticDefectSpace M).orthogonalProjectionOnto
        (ContinuousLinearMap.adjoint (TauCeti.hankel (star φ)) fNeg)
  let b : ↥TauCeti.hardySubmoduleᗮ :=
    TauCeti.hankel φ (fPos : TauCeti.HardySpace) + dualToeplitz φ fNeg
  change (ambientSubspace M)ᗮ.starProjection w = ((a : TauCeti.HardySpace) : L2T) + (b : L2T)
  have hmem : ((a : TauCeti.HardySpace) : L2T) + (b : L2T) ∈ (ambientSubspace M)ᗮ :=
    complement_sum_mem M a b
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun v hv ↦ ?_
  have hw_split : w = ((TauCeti.hardySubmodule.orthogonalProjectionOnto w :
      TauCeti.HardySpace) : L2T) + (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto w : L2T) :=
    (Submodule.starProjection_add_starProjection_orthogonal w).symm
  have hb_eq : (b : L2T) = (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto w : L2T) := by
    have hw_add : w = Lp.multiplicationOperator φ ((fPos : TauCeti.HardySpace) : L2T) +
        Lp.multiplicationOperator φ (fNeg : L2T) := map_add _ _ _
    change ((TauCeti.hankel φ (fPos : TauCeti.HardySpace) + dualToeplitz φ fNeg :
        ↥TauCeti.hardySubmoduleᗮ) : L2T) = _
    simp_rw [Submodule.coe_add, TauCeti.hankel_apply, dualToeplitz_apply, hw_add, map_add,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [Submodule.coe_add]
  have ha_hardy : (a : TauCeti.HardySpace) =
      (analyticDefectSpace M).starProjection
        (TauCeti.hardySubmodule.orthogonalProjectionOnto w) := by
    have hproj_eq : TauCeti.toeplitz φ (fPos : TauCeti.HardySpace) +
        ContinuousLinearMap.adjoint (TauCeti.hankel (star φ)) fNeg =
        TauCeti.hardySubmodule.orthogonalProjectionOnto w := by
      have hw_add : w = Lp.multiplicationOperator φ ((fPos : TauCeti.HardySpace) : L2T) +
          Lp.multiplicationOperator φ (fNeg : L2T) := map_add _ _ _
      rw [hw_add]
      simp_rw [map_add, TauCeti.toeplitz_apply, TauCeti.adjoint_hankel, star_star,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hadd :
        (analyticDefectSpace M).orthogonalProjectionOnto
            (TauCeti.toeplitz φ (fPos : TauCeti.HardySpace)) +
          (analyticDefectSpace M).orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (TauCeti.hankel (star φ)) fNeg) =
          (analyticDefectSpace M).orthogonalProjectionOnto
            (TauCeti.hardySubmodule.orthogonalProjectionOnto w) := by
      rw [← map_add, hproj_eq]
    change ((defectCompression M φ fPos +
        (analyticDefectSpace M).orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (TauCeti.hankel (star φ)) fNeg) :
        ↥(analyticDefectSpace M)) : TauCeti.HardySpace) = _
    simp_rw [defectCompression_apply, hadd, Submodule.starProjection_apply]
  have hsub_mem : w - (((a : TauCeti.HardySpace) : L2T) + (b : L2T)) ∈ ambientSubspace M := by
    have hsub : w - (((a : TauCeti.HardySpace) : L2T) + (b : L2T)) =
        ((TauCeti.hardySubmodule.orthogonalProjectionOnto w - (a : TauCeti.HardySpace) :
          TauCeti.HardySpace) : L2T) := by
      rw [Submodule.coe_sub, hb_eq]
      conv_lhs => lhs; rw [hw_split]
      abel
    rw [hsub, mem_ambientSubspace_iff]
    refine ⟨TauCeti.hardySubmodule.orthogonalProjectionOnto w - (a : TauCeti.HardySpace),
      ?_, rfl⟩
    simp_rw [ha_hardy]
    exact hardy_sub_analyticDefect_starProjection_mem M _
  exact hv _ hsub_mem

/-! ### Section 4: Weighted Semicommutator, Defect Identities, and Zero Products -/

/-- Proposition 4.2 (`prop:weighted-semicommutator`):
$D_{\varphi\psi}^{\mathcal{M}} - D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} =
H_\varphi^{\mathcal{M}} (H_{\bar\psi}^{\mathcal{M}})^*$. -/
theorem weighted_semicommutator {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ ψ : LinfT) :
    weightedDTTO M (φ * ψ) - weightedDTTO M φ ∘L weightedDTTO M ψ =
      weightedHankel hmul φ ∘L ContinuousLinearMap.adjoint (weightedHankel hmul (star ψ)) := by
  rw [block_relation_two M φ ψ, weightedHankel_eq_weightedBigHankel_comp hmul φ,
    weightedHankel_eq_weightedBigHankel_comp hmul (star ψ), ContinuousLinearMap.adjoint_comp,
    linearIsometryEquiv_adjoint_eq_symm (hittAmbientUnitary hmul)]
  have hV : (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ ↥(ambientSubspace M) := by
    ext x; simp
  calc
    weightedBigHankel M φ ∘L ContinuousLinearMap.adjoint (weightedBigHankel M (star ψ))
      = weightedBigHankel M φ ∘L
          ((hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
          ContinuousLinearMap.adjoint (weightedBigHankel M (star ψ)) := by
        rw [hV, ContinuousLinearMap.id_comp]
    _ = (weightedBigHankel M φ ∘L
          (hittAmbientUnitary hmul).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
          ((hittAmbientUnitary hmul).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            ContinuousLinearMap.adjoint (weightedBigHankel M (star ψ))) := by
        simp only [ContinuousLinearMap.comp_assoc]

/-- Theorem 4.3 (`thm:defect`), first defect identity:
$D_\varphi^{\mathcal{M}} (D_\varphi^{\mathcal{M}})^* =
D_{|\varphi|^2}^{\mathcal{M}} - H_\varphi^{\mathcal{M}} (H_\varphi^{\mathcal{M}})^*$. -/
theorem weightedDTTO_defect_right {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    weightedDTTO M φ ∘L ContinuousLinearMap.adjoint (weightedDTTO M φ) =
      weightedDTTO M (φ * star φ) -
        weightedHankel hmul φ ∘L ContinuousLinearMap.adjoint (weightedHankel hmul φ) := by
  have hsemi := weighted_semicommutator hmul φ (star φ)
  rw [star_star, ← adjoint_weightedDTTO M φ, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
    at hsemi
  exact hsemi.symm

/-- Theorem 4.3 (`thm:defect`), second defect identity:
$(D_\varphi^{\mathcal{M}})^* D_\varphi^{\mathcal{M}} =
D_{|\varphi|^2}^{\mathcal{M}} - H_{\bar\varphi}^{\mathcal{M}} (H_{\bar\varphi}^{\mathcal{M}})^*$. -/
theorem weightedDTTO_defect_left {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) (φ : LinfT) :
    ContinuousLinearMap.adjoint (weightedDTTO M φ) ∘L weightedDTTO M φ =
      weightedDTTO M (φ * star φ) -
        weightedHankel hmul (star φ) ∘L
          ContinuousLinearMap.adjoint (weightedHankel hmul (star φ)) := by
  have hsemi := weighted_semicommutator hmul (star φ) φ
  rw [mul_comm (star φ) φ, ← adjoint_weightedDTTO M φ, sub_eq_iff_eq_add, add_comm,
    ← sub_eq_iff_eq_add] at hsemi
  exact hsemi.symm

/-- Corollary 4.4: for a unimodular symbol $|\varphi| = 1$ a.e. on $\mathbb{T}$,
$D_{|\varphi|^2}^{\mathcal{M}} = I_{\mathcal{M}^\perp}$ and the defect operators reduce to
$H_\varphi^{\mathcal{M}} (H_\varphi^{\mathcal{M}})^*$ and
$H_{\bar\varphi}^{\mathcal{M}} (H_{\bar\varphi}^{\mathcal{M}})^*$. -/
theorem weightedDTTO_defect_unimodular {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) {φ : LinfT} (hφ : ∀ᵐ t ∂haarT, ‖φ t‖ = 1) :
    weightedDTTO M (φ * star φ) = ContinuousLinearMap.id ℂ ↥(ambientSubspace M)ᗮ ∧
      ContinuousLinearMap.id ℂ ↥(ambientSubspace M)ᗮ -
          weightedDTTO M φ ∘L ContinuousLinearMap.adjoint (weightedDTTO M φ) =
        weightedHankel hmul φ ∘L ContinuousLinearMap.adjoint (weightedHankel hmul φ) ∧
      ContinuousLinearMap.id ℂ ↥(ambientSubspace M)ᗮ -
          ContinuousLinearMap.adjoint (weightedDTTO M φ) ∘L weightedDTTO M φ =
        weightedHankel hmul (star φ) ∘L
          ContinuousLinearMap.adjoint (weightedHankel hmul (star φ)) := by
  have hmul_one : φ * star φ = (1 : LinfT) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_mul φ (star φ), Lp.coeFn_star φ,
      (Lp.coeFn_one : ((1 : LinfT) : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT] 1), hφ]
      with t htm hts ht1 ht_norm
    rw [htm, Pi.mul_apply, hts, Pi.star_apply, ht1, Pi.one_apply]
    change φ t * starRingEnd ℂ (φ t) = 1
    rw [RCLike.mul_conj, ht_norm]
    norm_num
  have hId : weightedDTTO M (φ * star φ) = ContinuousLinearMap.id ℂ ↥(ambientSubspace M)ᗮ := by
    rw [hmul_one, weightedDTTO_one]
  refine ⟨hId, ?_, ?_⟩
  · have hr := weightedDTTO_defect_right hmul φ
    rw [hId] at hr
    rw [hr]
    abel
  · have hl := weightedDTTO_defect_left hmul φ
    rw [hId] at hl
    rw [hl]
    abel

/-! ### Lemma 4.5 and Zero-Product Theorems -/

private lemma tendsto_tsum_add_nat_zero {b : ℕ → ℝ} (hb : Summable b) :
    Tendsto (fun N : ℕ ↦ ∑' m : ℕ, b (m + N)) atTop (𝓝 0) := by
  have htail : ∀ N : ℕ, ∑' m : ℕ, b (m + N) = (∑' k : ℕ, b k) - ∑ k ∈ Finset.range N, b k := by
    intro N
    have hN := (hasSum_nat_add_iff' N).mpr hb.hasSum
    exact hN.tsum_eq
  simp_rw [htail]
  simpa using hb.hasSum.tendsto_sum_nat.const_sub (∑' k : ℕ, b k)

/-- Lemma 4.5 (`lem:hankel-shift-vanishing`): strong convergence
$H_\alpha S^n \to 0$ on $H^2(\mathbb{T})$ for every $\alpha \in L^\infty(\mathbb{T})$. -/
theorem tendsto_norm_hankel_hardyShift_pow (α : LinfT) (f : TauCeti.HardySpace) :
    Tendsto (fun n : ℕ ↦ ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) f)‖) atTop (𝓝 0) := by
  have hbasis : ∀ j : ℕ,
      Tendsto (fun n : ℕ ↦ ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (TauCeti.hardyBasis j))‖)
        atTop (𝓝 0) := by
    intro j
    let y₀ := TauCeti.hankel α (TauCeti.hardyBasis 0)
    let b : ℕ → ℝ := fun k ↦ ‖TauCeti.negativeHardyBasis.repr y₀ k‖ ^ 2
    have hb : Summable b := by
      simpa only [b, ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (TauCeti.negativeHardyBasis.repr y₀)).summable (by norm_num)
    have hcoeff : ∀ k : ℕ,
        b k = ‖fourierCoeff (α : AddCircle (1 : ℝ) → ℂ) (-(k : ℤ) - 1)‖ ^ 2 := by
      intro k
      simp only [b, y₀, HilbertBasis.repr_apply_apply,
        TauCeti.inner_negativeHardyBasis_hankel_hardyBasis, Nat.cast_zero, sub_zero]
    have hnorm_sq : ∀ n : ℕ,
        ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (TauCeti.hardyBasis j))‖ ^ 2 =
          ∑' m : ℕ, b (m + (n + j)) := by
      intro n
      rw [TauCeti.hardyShift_pow_hardyBasis]
      have hparseval := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
        (TauCeti.negativeHardyBasis.repr (TauCeti.hankel α (TauCeti.hardyBasis (n + j))))
      rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hparseval
      rw [hparseval]
      congr 1
      ext m
      rw [Real.rpow_two, HilbertBasis.repr_apply_apply,
        TauCeti.inner_negativeHardyBasis_hankel_hardyBasis, hcoeff]
      rw [show (-(m : ℤ) - 1 - ((n + j : ℕ) : ℤ)) = -((m + (n + j) : ℕ) : ℤ) - 1 by
        push_cast; ring]
    have hsq_tendsto :
        Tendsto (fun n : ℕ ↦
            ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (TauCeti.hardyBasis j))‖ ^ 2)
          atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      exact (tendsto_tsum_add_nat_zero hb).comp (tendsto_add_atTop_nat j)
    have hsqrt := hsq_tendsto.sqrt
    simpa [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range TauCeti.hardyBasis),
      Tendsto (fun n : ℕ ↦ ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) p)‖) atTop (𝓝 0) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact hbasis j
    | zero =>
      simp
    | add x y _ _ hx hy =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hx.add hy)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      simp only [map_add]
      exact norm_add_le _ _
    | smul c x _ hx =>
      have hmul : Tendsto (fun n : ℕ ↦
          ‖c‖ * ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) x)‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := ‖c‖)).mul hx
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      simp only [map_smul, norm_smul]
      exact le_refl _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ‖α‖ + 1
  have hC : 0 < C := by positivity
  have hd : Dense (Submodule.span ℂ (Set.range TauCeti.hardyBasis) : Set TauCeti.HardySpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 TauCeti.hardyBasis.dense_span
  obtain ⟨p, hp, hfp⟩ := hd.exists_dist_lt f (by positivity : 0 < ε / (2 * C))
  rw [dist_eq_norm] at hfp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan p hp) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hp_lt : ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) p)‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have hSn_iso : ‖(TauCeti.hardyShift ^ n) (f - p)‖ = ‖f - p‖ := by
    rw [TauCeti.hardyShift_pow, ← Submodule.norm_coe,
      TauCeti.norm_toeplitz_fourierLp_natCast_apply n (f - p), Submodule.norm_coe]
  have hdiff_lt : ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (f - p))‖ < ε / 2 := by
    calc
      ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (f - p))‖
        ≤ ‖TauCeti.hankel α‖ * ‖(TauCeti.hardyShift ^ n) (f - p)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖α‖ * ‖f - p‖ := by
          rw [hSn_iso]
          gcongr
          exact TauCeti.norm_hankel_le α
      _ ≤ C * ‖f - p‖ := by
          gcongr
          linarith
      _ < C * (ε / (2 * C)) := by gcongr
      _ = ε / 2 := by field_simp
  have htri : ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) f)‖ ≤
      ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) (f - p))‖ +
        ‖TauCeti.hankel α ((TauCeti.hardyShift ^ n) p)‖ := by
    have hadd : (TauCeti.hardyShift ^ n) f =
        (TauCeti.hardyShift ^ n) (f - p) + (TauCeti.hardyShift ^ n) p := by
      rw [← map_add, sub_add_cancel]
    rw [hadd, map_add]
    exact norm_add_le _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

private lemma mem_ambientModelSpace_iff (u : LinfT) (f : L2T) :
    f ∈ ambientModelSpace u ↔
      ∃ g : TauCeti.HardySpace, g ∈ HardyModelSpace.hardyModelSpace u ∧ (g : L2T) = f :=
  mem_ambientSubspace_iff

private lemma starProjection_ambientModelSpace_mul (u ψ : LinfT)
    (f : ↥(ambientModelSpace u)ᗮ) :
    (ambientModelSpace u).starProjection (Lp.multiplicationOperator ψ (f : L2T)) =
      ((ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) f : TauCeti.HardySpace) :
        L2T) := by
  let k : HardyModelSpace.hardyModelSpace u :=
    ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) f
  have hk_mem : ((k : TauCeti.HardySpace) : L2T) ∈ ambientModelSpace u := ⟨k.1, k.2, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hk_mem fun v hv ↦ ?_
  rw [mem_ambientModelSpace_iff] at hv
  rcases hv with ⟨g, hg, rfl⟩
  let k' : HardyModelSpace.hardyModelSpace u := ⟨g, hg⟩
  have h1 : ∀ y : HardyModelSpace.hardyModelSpace u,
      ⟪(g : L2T), ((y : TauCeti.HardySpace) : L2T)⟫_ℂ = ⟪k', y⟫_ℂ := fun _ ↦ rfl
  have hinner : ⟪(g : L2T), Lp.multiplicationOperator ψ (f : L2T)⟫_ℂ =
      ⟪(g : L2T), ((k : TauCeti.HardySpace) : L2T)⟫_ℂ := by
    rw [h1 k]
    calc
      ⟪(g : L2T), Lp.multiplicationOperator ψ (f : L2T)⟫_ℂ
        = ⟪Lp.multiplicationOperator (star ψ) ((k' : TauCeti.HardySpace) : L2T),
            (f : L2T)⟫_ℂ := by
          rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪classicalBigHankel u (star ψ) k', f⟫_ℂ := by
          rw [classicalBigHankel_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      _ = ⟪k', k⟫_ℂ := by
          simp only [k, ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_conj_symm, inner_sub_right, hinner, sub_self, map_zero]

/-- Classical DTTO semicommutator identity (Ding–Sang):
$D_{\varphi\psi} - D_\varphi D_\psi = B_\varphi B_{\bar\psi}^*$. -/
theorem classicalDTTO_semicommutator (u φ ψ : LinfT) :
    classicalDTTO u (φ * ψ) - classicalDTTO u φ ∘L classicalDTTO u ψ =
      classicalBigHankel u φ ∘L ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hsplit : Lp.multiplicationOperator ψ (f : L2T) =
      ((ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) f : TauCeti.HardySpace) :
        L2T) +
      (ambientModelSpace u)ᗮ.starProjection (Lp.multiplicationOperator ψ (f : L2T)) := by
    have h := (Submodule.starProjection_add_starProjection_orthogonal
      (K := ambientModelSpace u) (Lp.multiplicationOperator ψ (f : L2T))).symm
    rwa [starProjection_ambientModelSpace_mul u ψ f] at h
  have h1 :
      (ambientModelSpace u)ᗮ.starProjection
          (Lp.multiplicationOperator φ (Lp.multiplicationOperator ψ (f : L2T))) =
        (ambientModelSpace u)ᗮ.starProjection
          (Lp.multiplicationOperator φ
            ((ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) f :
              TauCeti.HardySpace) : L2T)) +
        (ambientModelSpace u)ᗮ.starProjection
          (Lp.multiplicationOperator φ
            ((ambientModelSpace u)ᗮ.starProjection (Lp.multiplicationOperator ψ (f : L2T)))) := by
    conv_lhs => rw [hsplit]
    simp_rw [map_add]
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_sub]
  simp_rw [classicalDTTO_apply, classicalBigHankel_apply, ← Submodule.starProjection_apply,
    ← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply]
  simp_rw [h1, add_sub_cancel_right]

private lemma linft_smul_l2_ae (α : LinfT) (f : L2T) :
    (α • f : L2T) =ᵐ[haarT] fun t ↦ α t * f t := by
  rw [← Lp.multiplicationOperator_apply]
  exact Lp.multiplicationOperator_ae α f

private lemma smul_hardy_ne_zero_of_ne_zero {α : LinfT} {k : TauCeti.HardySpace}
    (hα : α ≠ 0) (hk : k ≠ 0) :
    α • (k : L2T) ≠ 0 := by
  intro h0
  have hae : (fun t ↦ α t * (k : L2T) t) =ᵐ[haarT] 0 := by
    filter_upwards [linft_smul_l2_ae α (k : L2T)] with t ht
    rw [← ht, h0]
    simp
  have hα0 : α = 0 := by
    refine Lp.ext ?_
    filter_upwards [hae, TauCeti.HardySpace.ae_ne_zero hk, Lp.coeFn_zero ℂ ∞ haarT]
      with t hmul hkt hz
    rw [hz, Pi.zero_apply]
    exact (mul_eq_zero.mp hmul).resolve_right hkt
  exact hα hα0

private lemma ae_ne_zero_of_smul_hardy_mem {α : LinfT} {k : TauCeti.HardySpace}
    (hα : α ≠ 0) (hk : k ≠ 0) (hmem : α • (k : L2T) ∈ TauCeti.hardySubmodule) :
    ∀ᵐ t ∂haarT, α t ≠ 0 := by
  let g : TauCeti.HardySpace := ⟨α • (k : L2T), hmem⟩
  have hg : g ≠ 0 := by
    intro hg0
    exact smul_hardy_ne_zero_of_ne_zero hα hk (congrArg Subtype.val hg0)
  filter_upwards [TauCeti.HardySpace.ae_ne_zero hg, linft_smul_l2_ae α (k : L2T)] with t hgt hmul
  intro hαt
  apply hgt
  change (α • (k : L2T)) t = 0
  rw [hmul, hαt, zero_mul]

private lemma mul_eq_zero_resolve_right {φ ψ : LinfT} (hmul : φ * ψ = 0)
    (hψ : ∀ᵐ t ∂haarT, ψ t ≠ 0) : φ = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul φ ψ, hψ, Lp.coeFn_zero ℂ ∞ haarT] with t htm hψt hz
  rw [hz, Pi.zero_apply]
  have hm : φ t * ψ t = 0 := by
    have ht : (φ * ψ) t = 0 := by rw [hmul]; simp
    simpa [htm, Pi.mul_apply] using ht
  exact (mul_eq_zero.mp hm).resolve_right hψt

private lemma bigHankel_apply_eq_zero_iff_mem_hardyModelSpace (u α : LinfT)
    (k : HardyModelSpace.hardyModelSpace u) :
    classicalBigHankel u α k = 0 ↔
      α • ((k : TauCeti.HardySpace) : L2T) ∈ ambientModelSpace u := by
  rw [classicalBigHankel_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    Submodule.orthogonal_orthogonal, Lp.multiplicationOperator_apply]

/-- Key boundary-uniqueness step for the classical Ding–Sang zero-product theorem:
if $K_u \ne \{0\}$, $\varphi \psi = 0$, and $B_\varphi B_{\bar\psi}^* = 0$, then
$\varphi = 0 \lor \psi = 0$. -/
theorem classical_zero_product_of_mul_eq_zero (u : LinfT)
    (hu_nc : HardyModelSpace.hardyModelSpace u ≠ ⊥) {φ ψ : LinfT} (hmul : φ * ψ = 0)
    (hB : classicalBigHankel u φ ∘L
      ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) = 0) :
    φ = 0 ∨ ψ = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hφ, hψ⟩
  by_cases hBψ : classicalBigHankel u (star ψ) = 0
  · obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu_nc
    have hzero : classicalBigHankel u (star ψ) ⟨k, hkK⟩ = 0 := by rw [hBψ, zero_apply]
    have hmem : star ψ • (k : L2T) ∈ ambientModelSpace u :=
      (bigHankel_apply_eq_zero_iff_mem_hardyModelSpace u (star ψ) ⟨k, hkK⟩).mp hzero
    have hmemH : star ψ • (k : L2T) ∈ TauCeti.hardySubmodule :=
      ambientSubspace_le_hardySubmodule _ hmem
    have hstarψ : star ψ ≠ 0 := fun h ↦ hψ (star_eq_zero.mp h)
    have hae_star : ∀ᵐ t ∂haarT, (star ψ) t ≠ 0 :=
      ae_ne_zero_of_smul_hardy_mem hstarψ hk0 hmemH
    have hae_ψ : ∀ᵐ t ∂haarT, ψ t ≠ 0 := by
      filter_upwards [hae_star, Lp.coeFn_star ψ] with t ht hts
      intro hψt
      apply ht
      rw [hts, Pi.star_apply, hψt, star_zero]
    exact hφ (mul_eq_zero_resolve_right hmul hae_ψ)
  · have hadj : ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) ≠ 0 := by
      intro h0
      apply hBψ
      have h00 := congrArg ContinuousLinearMap.adjoint h0
      simpa using h00
    obtain ⟨g, hg⟩ := not_forall.mp (mt ContinuousLinearMap.ext hadj)
    rw [zero_apply] at hg
    let k : HardyModelSpace.hardyModelSpace u :=
      ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) g
    have hk0 : (k : TauCeti.HardySpace) ≠ 0 := fun h ↦ hg (Subtype.ext h)
    have hzero : classicalBigHankel u φ k = 0 := by
      have h1 := congrArg (fun T ↦ T g) hB
      simpa [k] using h1
    have hmem : φ • ((k : TauCeti.HardySpace) : L2T) ∈ ambientModelSpace u :=
      (bigHankel_apply_eq_zero_iff_mem_hardyModelSpace u φ k).mp hzero
    have hmemH : φ • ((k : TauCeti.HardySpace) : L2T) ∈ TauCeti.hardySubmodule :=
      ambientSubspace_le_hardySubmodule _ hmem
    have hae_φ : ∀ᵐ t ∂haarT, φ t ≠ 0 :=
      ae_ne_zero_of_smul_hardy_mem hφ hk0 hmemH
    rw [mul_comm] at hmul
    exact hψ (mul_eq_zero_resolve_right hmul hae_φ)

private lemma coe_hardyFlip_symm_hardyShift_pow (n : ℕ) (f : TauCeti.HardySpace) :
    ((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) f) : ↥TauCeti.hardySubmoduleᗮ) : L2T) =
      fourierLp (T := 1) ∞ (-(n : ℤ)) •
        ((TauCeti.hardyFlip.symm f : ↥TauCeti.hardySubmoduleᗮ) : L2T) := by
  let Fsymm := TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L₁ : TauCeti.HardySpace →L[ℂ] L2T :=
    TauCeti.hardySubmoduleᗮ.subtypeL ∘L Fsymm ∘L (TauCeti.hardyShift ^ n)
  let L₂ : TauCeti.HardySpace →L[ℂ] L2T :=
    Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-(n : ℤ))) ∘L
      TauCeti.hardySubmoduleᗮ.subtypeL ∘L Fsymm
  have heq : L₁ = L₂ := by
    apply ContinuousLinearMap.ext_on (s := Set.range TauCeti.hardyBasis)
      (by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        TauCeti.hardyBasis.dense_span]; rfl)
    rintro _ ⟨j, rfl⟩
    simp only [L₁, L₂, Fsymm, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    change ((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) (TauCeti.hardyBasis j)) :
        ↥TauCeti.hardySubmoduleᗮ) : L2T) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-(n : ℤ)))
        ((TauCeti.hardyFlip.symm (TauCeti.hardyBasis j) : ↥TauCeti.hardySubmoduleᗮ) : L2T)
    rw [TauCeti.hardyShift_pow_hardyBasis, TauCeti.hardyFlip_symm_hardyBasis,
      TauCeti.hardyFlip_symm_hardyBasis, TauCeti.coe_negativeHardyBasis,
      TauCeti.coe_negativeHardyBasis, Lp.multiplicationOperator_apply,
      TauCeti.fourierLp_smul_fourierBasis]
    congr 2
    push_cast
    ring
  simpa [L₁, L₂, Fsymm, Lp.multiplicationOperator_apply] using congrArg (fun T ↦ T f) heq

private lemma tendsto_norm_hardyProjection_fourierLp_neg_smul (w : L2T) :
    Tendsto (fun n : ℕ ↦
        ‖TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-(n : ℤ)) • w)‖)
      atTop (𝓝 0) := by
  let g := TauCeti.hardySubmodule.orthogonalProjectionOnto w
  let b : ℕ → ℝ := fun m ↦ ‖TauCeti.hardyBasis.repr g m‖ ^ 2
  have hb : Summable b := by
    simpa only [b, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr g)).summable (by norm_num)
  have hcoeff : ∀ m : ℕ, b m = ‖fourierCoeff (w : AddCircle (1 : ℝ) → ℂ) (m : ℤ)‖ ^ 2 := by
    intro m
    simp only [b, g, TauCeti.hardyBasis_repr_orthogonalProjectionOnto]
  have hnorm_sq : ∀ n : ℕ,
      ‖TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-(n : ℤ)) • w)‖ ^ 2 =
        ∑' k : ℕ, b (k + n) := by
    intro n
    have hparseval := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (TauCeti.hardyBasis.repr
        (TauCeti.hardySubmodule.orthogonalProjectionOnto (fourierLp (T := 1) ∞ (-(n : ℤ)) • w)))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hparseval
    rw [Submodule.starProjection_apply, Submodule.norm_coe, hparseval]
    congr 1
    ext k
    rw [Real.rpow_two, TauCeti.hardyBasis_repr_orthogonalProjectionOnto,
      TauCeti.fourierCoeff_fourierLp_smul, hcoeff]
    rw [show (k : ℤ) - -(n : ℤ) = ((k + n : ℕ) : ℤ) by push_cast; ring]
  have hsq : Tendsto (fun n : ℕ ↦
      ‖TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-(n : ℤ)) • w)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    exact tendsto_tsum_add_nat_zero hb
  simpa [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma norm_starProjection_le_of_le {S T : Submodule ℂ L2T} [CompleteSpace S]
    [CompleteSpace T] (hST : S ≤ T) (w : L2T) :
    ‖S.starProjection w‖ ≤ ‖T.starProjection w‖ := by
  by_cases h0 : ‖S.starProjection w‖ = 0
  · rw [h0]; exact norm_nonneg _
  have hpos : 0 < ‖S.starProjection w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have horth1 : ⟪S.starProjection w, w - S.starProjection w⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S _).mp (Submodule.sub_starProjection_mem_orthogonal w)
      _ (Submodule.starProjection_apply_mem S w)
  have horth2 : ⟪S.starProjection w, w - T.starProjection w⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal T _).mp (Submodule.sub_starProjection_mem_orthogonal w)
      _ (hST (Submodule.starProjection_apply_mem S w))
  have hinner : ⟪S.starProjection w, S.starProjection w⟫_ℂ =
      ⟪S.starProjection w, T.starProjection w⟫_ℂ := by
    have hsub1 : ⟪S.starProjection w, w⟫_ℂ = ⟪S.starProjection w, S.starProjection w⟫_ℂ :=
      eq_of_sub_eq_zero (by simpa [inner_sub_right] using horth1)
    have hsub2 : ⟪S.starProjection w, w⟫_ℂ = ⟪S.starProjection w, T.starProjection w⟫_ℂ :=
      eq_of_sub_eq_zero (by simpa [inner_sub_right] using horth2)
    exact hsub1.symm.trans hsub2
  have hnorm_sq : ‖S.starProjection w‖ ^ 2 ≤ ‖S.starProjection w‖ * ‖T.starProjection w‖ := by
    calc
      ‖S.starProjection w‖ ^ 2 = ‖⟪S.starProjection w, S.starProjection w⟫_ℂ‖ := by
        simp [inner_self_eq_norm_sq_to_K]
      _ = ‖⟪S.starProjection w, T.starProjection w⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖S.starProjection w‖ * ‖T.starProjection w‖ := norm_inner_le_norm _ _
  rw [sq] at hnorm_sq
  exact le_of_mul_le_mul_left hnorm_sq hpos

private lemma inner_hardyShift_pow_toeplitz (η : LinfT) (n : ℕ) (x y : TauCeti.HardySpace) :
    ⟪(TauCeti.hardyShift ^ n) y, TauCeti.toeplitz η ((TauCeti.hardyShift ^ n) x)⟫_ℂ =
      ⟪y, TauCeti.toeplitz η x⟫_ℂ := by
  rw [TauCeti.inner_toeplitz_apply, TauCeti.inner_toeplitz_apply, TauCeti.hardyShift_pow,
    TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.coe_toeplitz_fourierLp_natCast_apply]
  have hcomm := congrArg (· (x : L2T))
    (Lp.commute_multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (n : ℤ)) η).eq
  simp only [mul_apply_eq_comp, Lp.multiplicationOperator_apply] at hcomm
  rw [← hcomm]
  simp only [← Lp.multiplicationOperator_apply]
  exact (LinearMap.norm_map_iff_inner_map_map
    (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (n : ℤ)))).mp
    (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      (TauCeti.ae_norm_fourierLp_eq_one (T := 1) ∞ (n : ℤ)))
    (y : L2T) (Lp.multiplicationOperator η (x : L2T))

private lemma hardyFlip_dualToeplitz_symm_apply (φ : LinfT) (x : TauCeti.HardySpace) :
    TauCeti.hardyFlip (dualToeplitz φ (TauCeti.hardyFlip.symm x)) =
      TauCeti.toeplitz (symbolFlip φ) x := by
  have hc := congrArg (fun T ↦ T x) (hardyFlip_conj_dualToeplitz φ)
  simpa [ContinuousLinearMap.comp_apply] using hc

private lemma inner_toeplitz_comp_toeplitz (a b : LinfT) (x y : TauCeti.HardySpace) :
    ⟪y, TauCeti.toeplitz a (TauCeti.toeplitz b x)⟫_ℂ +
        ⟪TauCeti.hankel (star a) y, TauCeti.hankel b x⟫_ℂ =
      ⟪y, TauCeti.toeplitz (a * b) x⟫_ℂ := by
  have hsemi := congrArg (fun T ↦ T x) (TauCeti.toeplitz_comp_sub_toeplitz a b)
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply] at hsemi
  rw [sub_eq_iff_eq_add, neg_add_eq_sub] at hsemi
  rw [hsemi, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, sub_add_cancel]

private lemma tendsto_inner_dualToeplitz_comp (M : Submodule ℂ TauCeti.HardySpace)
    [CompleteSpace M] {φ ψ : LinfT} (hcomp : weightedDTTO M φ ∘L weightedDTTO M ψ = 0)
    (x y : TauCeti.HardySpace) :
    Tendsto (fun n : ℕ ↦
        ⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
          (dualToeplitz φ ∘L dualToeplitz ψ)
            (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ)
      atTop (𝓝 0) := by
  let f : ↥TauCeti.hardySubmoduleᗮ := TauCeti.hardyFlip.symm x
  let g : ↥TauCeti.hardySubmoduleᗮ := TauCeti.hardyFlip.symm y
  have hcorner : ∀ n : ℕ,
      ⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
        (dualToeplitz φ ∘L dualToeplitz ψ)
          (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ =
        -⟪((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y) :
            ↥TauCeti.hardySubmoduleᗮ) : L2T),
          Lp.multiplicationOperator φ
            ((ambientSubspace (analyticDefectSpace M)).starProjection
              (Lp.multiplicationOperator ψ
                ((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x) :
                  ↥TauCeti.hardySubmoduleᗮ) : L2T)))⟫_ℂ := by
    intro n
    let fn : ↥TauCeti.hardySubmoduleᗮ := TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x)
    let gn : ↥TauCeti.hardySubmoduleᗮ := TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y)
    let fn' : ↥(ambientSubspace M)ᗮ :=
      ⟨(fn : L2T), hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M fn.2⟩
    let gn' : ↥(ambientSubspace M)ᗮ :=
      ⟨(gn : L2T), hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M gn.2⟩
    have h0 : ⟪gn', (weightedDTTO M φ ∘L weightedDTTO M ψ) fn'⟫_ℂ = 0 := by
      rw [hcomp, zero_apply, inner_zero_right]
    rw [ContinuousLinearMap.comp_apply, weightedDTTO_apply, weightedDTTO_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h0
    change ⟪(gn : L2T), Lp.multiplicationOperator φ
      ((ambientSubspace M)ᗮ.starProjection
        (Lp.multiplicationOperator ψ (fn : L2T)))⟫_ℂ = 0 at h0
    rw [starProjection_ambientSubspace_orthogonal_eq_add M, add_apply,
      map_add, inner_add_right] at h0
    have h2 : ⟪(gn : L2T), Lp.multiplicationOperator φ
        (TauCeti.hardySubmoduleᗮ.starProjection (Lp.multiplicationOperator ψ (fn : L2T)))⟫_ℂ =
        ⟪gn, (dualToeplitz φ ∘L dualToeplitz ψ) fn⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, dualToeplitz_apply, dualToeplitz_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rfl
    rw [h2] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hnorm_bound : ∀ n : ℕ,
      ‖⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
        (dualToeplitz φ ∘L dualToeplitz ψ)
          (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ‖ ≤
        (‖g‖ * ‖φ‖) *
          ‖TauCeti.hardySubmodule.starProjection
            (fourierLp (T := 1) ∞ (-(n : ℤ)) •
              Lp.multiplicationOperator ψ (f : L2T))‖ := by
    intro n
    rw [hcorner n, norm_neg]
    have hgn_norm : ‖((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y) :
        ↥TauCeti.hardySubmoduleᗮ) : L2T)‖ = ‖g‖ := by
      rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map,
        TauCeti.hardyShift_pow, ← Submodule.norm_coe,
        TauCeti.norm_toeplitz_fourierLp_natCast_apply, Submodule.norm_coe,
        ← TauCeti.hardyFlip.symm.norm_map]
    have hfn_coe : Lp.multiplicationOperator ψ
        ((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x) :
          ↥TauCeti.hardySubmoduleᗮ) : L2T) =
        fourierLp (T := 1) ∞ (-(n : ℤ)) • Lp.multiplicationOperator ψ (f : L2T) := by
      rw [coe_hardyFlip_symm_hardyShift_pow n x]
      have hcomm := congrArg (· (f : L2T))
        (Lp.commute_multiplicationOperator (E := ℂ) ψ (fourierLp (T := 1) ∞ (-(n : ℤ)))).eq
      simp only [mul_apply_eq_comp, Lp.multiplicationOperator_apply] at hcomm ⊢
      exact hcomm
    calc
      ‖⟪((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y) :
          ↥TauCeti.hardySubmoduleᗮ) : L2T), _⟫_ℂ‖
        ≤ ‖((TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y) :
            ↥TauCeti.hardySubmoduleᗮ) : L2T)‖ *
            ‖Lp.multiplicationOperator φ _‖ := norm_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖φ‖ * ‖(ambientSubspace (analyticDefectSpace M)).starProjection
            (Lp.multiplicationOperator ψ _)‖) := by
          rw [hgn_norm]
          gcongr
          exact Lp.norm_multiplicationOperator_apply_le _ _
      _ = (‖g‖ * ‖φ‖) * ‖(ambientSubspace (analyticDefectSpace M)).starProjection
            (fourierLp (T := 1) ∞ (-(n : ℤ)) •
              Lp.multiplicationOperator ψ (f : L2T))‖ := by
          rw [hfn_coe]; ring
      _ ≤ (‖g‖ * ‖φ‖) * ‖TauCeti.hardySubmodule.starProjection
            (fourierLp (T := 1) ∞ (-(n : ℤ)) •
              Lp.multiplicationOperator ψ (f : L2T))‖ := by
          gcongr
          exact norm_starProjection_le_of_le (ambientSubspace_le_hardySubmodule _) _
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ norm_nonneg _) hnorm_bound
  have ht := (tendsto_norm_hardyProjection_fourierLp_neg_smul
    (Lp.multiplicationOperator ψ (f : L2T))).const_mul (‖g‖ * ‖φ‖)
  rwa [mul_zero] at ht

private lemma mul_eq_zero_of_weightedDTTO_comp_eq_zero (M : Submodule ℂ TauCeti.HardySpace)
    [CompleteSpace M] {φ ψ : LinfT} (hcomp : weightedDTTO M φ ∘L weightedDTTO M ψ = 0) :
    φ * ψ = 0 := by
  have hT0 : TauCeti.toeplitz (symbolFlip (φ * ψ)) = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [zero_apply, inner_zero_right]
    have hconst : Tendsto (fun _ : ℕ ↦ ⟪y, TauCeti.toeplitz (symbolFlip (φ * ψ)) x⟫_ℂ)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦
          ⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
            (dualToeplitz φ ∘L dualToeplitz ψ)
              (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ +
            ⟪TauCeti.hankel (star (symbolFlip φ)) ((TauCeti.hardyShift ^ n) y),
              TauCeti.hankel (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)⟫_ℂ)
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ ↦
            ⟪TauCeti.hankel (star (symbolFlip φ)) ((TauCeti.hardyShift ^ n) y),
              TauCeti.hankel (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)⟫_ℂ)
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hb : ∀ n : ℕ,
              ‖⟪TauCeti.hankel (star (symbolFlip φ)) ((TauCeti.hardyShift ^ n) y),
                TauCeti.hankel (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)⟫_ℂ‖ ≤
                ‖TauCeti.hankel (star (symbolFlip φ)) ((TauCeti.hardyShift ^ n) y)‖ *
                  ‖TauCeti.hankel (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)‖ :=
            fun _ ↦ norm_inner_le_norm _ _
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun _ ↦ norm_nonneg _) hb
          have hprod := (tendsto_norm_hankel_hardyShift_pow (star (symbolFlip φ)) y).mul
            (tendsto_norm_hankel_hardyShift_pow (symbolFlip ψ) x)
          rwa [mul_zero] at hprod
        have hsum := (tendsto_inner_dualToeplitz_comp M hcomp x y).add h2
        rwa [add_zero] at hsum
      have heq_const : ∀ n : ℕ,
          ⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
            (dualToeplitz φ ∘L dualToeplitz ψ)
              (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ +
            ⟪TauCeti.hankel (star (symbolFlip φ)) ((TauCeti.hardyShift ^ n) y),
              TauCeti.hankel (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)⟫_ℂ =
          ⟪y, TauCeti.toeplitz (symbolFlip (φ * ψ)) x⟫_ℂ := by
        intro n
        have hflip :
            ⟪TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) y),
              (dualToeplitz φ ∘L dualToeplitz ψ)
                (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))⟫_ℂ =
            ⟪(TauCeti.hardyShift ^ n) y,
              TauCeti.toeplitz (symbolFlip φ)
                (TauCeti.toeplitz (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x))⟫_ℂ := by
          rw [← TauCeti.hardyFlip.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
            ContinuousLinearMap.comp_apply]
          congr 1
          calc
            TauCeti.hardyFlip (dualToeplitz φ (dualToeplitz ψ
                (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x))))
              = TauCeti.hardyFlip (dualToeplitz φ (TauCeti.hardyFlip.symm
                  (TauCeti.hardyFlip (dualToeplitz ψ
                    (TauCeti.hardyFlip.symm ((TauCeti.hardyShift ^ n) x)))))) := by
                rw [TauCeti.hardyFlip.symm_apply_apply]
            _ = TauCeti.toeplitz (symbolFlip φ)
                  (TauCeti.toeplitz (symbolFlip ψ) ((TauCeti.hardyShift ^ n) x)) := by
                rw [hardyFlip_dualToeplitz_symm_apply ψ, hardyFlip_dualToeplitz_symm_apply φ]
        rw [hflip, inner_toeplitz_comp_toeplitz, ← symbolFlip_mul φ ψ,
          inner_hardyShift_pow_toeplitz]
      exact hsub.congr heq_const
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  exact (symbolFlip_eq_zero_iff (φ * ψ)).mp
    (TauCeti.toeplitz_injective (hT0.trans (map_zero TauCeti.toeplitz).symm))

/-- Classical zero-product theorem of Ding and Sang (2018, Theorem 3.4):
for a nonconstant inner function $u$, $D_\varphi D_\psi = 0 \iff \varphi = 0 \lor \psi = 0$. -/
theorem classicalDTTO_comp_eq_zero_iff {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    (hu_nc : ¬ ∃ c : Circle, u = (c : ℂ) • 1) (φ ψ : LinfT) :
    classicalDTTO u φ ∘L classicalDTTO u ψ = 0 ↔ φ = 0 ∨ ψ = 0 := by
  have hzero : classicalDTTO u 0 = 0 := by
    ext f
    simp [classicalDTTO_apply, Lp.multiplicationOperator_zero]
  constructor
  · intro hcomp
    have hcoe : ∀ (α : LinfT) (g : ↥(ambientModelSpace u)ᗮ)
        (g' : ↥(ambientSubspace (HardyModelSpace.hardyModelSpace u))ᗮ),
        (g : L2T) = (g' : L2T) →
        (classicalDTTO u α g : L2T) =
          (weightedDTTO (HardyModelSpace.hardyModelSpace u) α g' : L2T) := by
      intro α g g' hg
      rw [classicalDTTO_apply, weightedDTTO_apply]
      change (ambientModelSpace u)ᗮ.starProjection (Lp.multiplicationOperator α (g : L2T)) =
        (ambientSubspace (HardyModelSpace.hardyModelSpace u))ᗮ.starProjection
          (Lp.multiplicationOperator α (g' : L2T))
      rw [hg]
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.starProjection_apply_mem _ _) fun v hv ↦ ?_
      rw [← inner_conj_symm]
      have hv' : v ∈ (ambientModelSpace u)ᗮ := hv
      have horth := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal
          (K := (ambientModelSpace u)ᗮ) (Lp.multiplicationOperator α (g' : L2T))) v hv'
      change starRingEnd ℂ ⟪v, Lp.multiplicationOperator α (g' : L2T) -
        (ambientModelSpace u)ᗮ.starProjection (Lp.multiplicationOperator α (g' : L2T))⟫_ℂ = 0
      rw [horth, map_zero]
    have hcomp' : weightedDTTO (HardyModelSpace.hardyModelSpace u) φ ∘L
        weightedDTTO (HardyModelSpace.hardyModelSpace u) ψ = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
      have h0 := congrArg (fun T ↦ (T ⟨(f : L2T), f.2⟩ : L2T)) hcomp
      rw [ContinuousLinearMap.comp_apply, zero_apply, Submodule.coe_zero] at h0
      rw [ContinuousLinearMap.comp_apply, zero_apply, Submodule.coe_zero]
      rw [← h0]
      exact (hcoe φ (classicalDTTO u ψ ⟨(f : L2T), f.2⟩)
        (weightedDTTO (HardyModelSpace.hardyModelSpace u) ψ f)
        (hcoe ψ ⟨(f : L2T), f.2⟩ f rfl)).symm
    have hmul : φ * ψ = 0 :=
      mul_eq_zero_of_weightedDTTO_comp_eq_zero (HardyModelSpace.hardyModelSpace u) hcomp'
    have hB : classicalBigHankel u φ ∘L
        ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) = 0 := by
      rw [← classicalDTTO_semicommutator u φ ψ, hmul, hcomp, sub_zero, hzero]
    have hu_ne_bot : HardyModelSpace.hardyModelSpace u ≠ ⊥ := by
      rwa [ne_eq, HardyModelSpace.hardyModelSpace_eq_bot_iff_exists_circle_smul_one hu]
    exact classical_zero_product_of_mul_eq_zero u hu_ne_bot hmul hB
  · rintro (rfl | rfl)
    · rw [hzero, ContinuousLinearMap.zero_comp]
    · rw [hzero, ContinuousLinearMap.comp_zero]

private lemma ker_weightedHankel_eq_ker_classicalBigHankel {u : LinfT}
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (α : LinfT)
    (k : HardyModelSpace.hardyModelSpace u) :
    weightedHankel hmul α k = 0 ↔ classicalBigHankel u α k = 0 := by
  rw [weightedHankel_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    Submodule.orthogonal_orthogonal, Lp.multiplicationOperator_apply,
    bigHankel_apply_eq_zero_iff_mem_hardyModelSpace]
  constructor
  · intro hmem
    rw [mem_ambientSubspace_iff] at hmem
    rw [mem_ambientModelSpace_iff]
    rcases hmem with ⟨m, hmM, hmm⟩
    obtain ⟨k', hk'K, hmk'⟩ := (isIsometricMultiplier_iff.mp hmul).2 m hmM
    refine ⟨k', hk'K, ?_⟩
    refine Lp.ext ?_
    filter_upwards [hmk', hittIsometry_ae hmul k,
      linft_smul_l2_ae α (hittIsometry hmul k : L2T),
      linft_smul_l2_ae α ((k : TauCeti.HardySpace) : L2T), TauCeti.HardySpace.ae_ne_zero hh]
      with t h1 h2 h3 h4 hht
    have heq : (h : L2T) t * (k' : L2T) t = (h : L2T) t * (α t * (k.1 : L2T) t) := by
      calc
        (h : L2T) t * (k' : L2T) t = (m : L2T) t := h1.symm
        _ = (α • (hittIsometry hmul k : L2T)) t := by rw [hmm, hittIsometryCLM_apply]
        _ = α t * (hittIsometry hmul k : L2T) t := h3
        _ = α t * ((h : L2T) t * (k.1 : L2T) t) := by rw [h2]
        _ = (h : L2T) t * (α t * (k.1 : L2T) t) := by ring
    have hc : (k' : L2T) t = α t * (k.1 : L2T) t := mul_left_cancel₀ hht heq
    rw [hc, h4]
  · intro hmem
    rw [mem_ambientModelSpace_iff] at hmem
    rw [mem_ambientSubspace_iff]
    rcases hmem with ⟨k', hk'K, hk'eq⟩
    obtain ⟨m, hmM, hmk', _⟩ := (isIsometricMultiplier_iff.mp hmul).1 k' hk'K
    refine ⟨m, hmM, ?_⟩
    refine Lp.ext ?_
    filter_upwards [hmk', hittIsometry_ae hmul k, linft_smul_l2_ae α (hittIsometry hmul k : L2T),
      linft_smul_l2_ae α ((k : TauCeti.HardySpace) : L2T)] with t h1 h2 h3 h4
    calc
      (m : L2T) t = (h : L2T) t * (k' : L2T) t := h1
      _ = (h : L2T) t * ((α • ((k : TauCeti.HardySpace) : L2T)) t) := by rw [hk'eq]
      _ = (h : L2T) t * (α t * (k.1 : L2T) t) := by rw [h4]
      _ = α t * ((h : L2T) t * (k.1 : L2T) t) := by ring
      _ = α t * (hittIsometry hmul k : L2T) t := by rw [h2]
      _ = (α • (hittIsometryCLM hmul k : L2T)) t := by
          rw [hittIsometryCLM_apply]
          exact h3.symm

private lemma comp_adjoint_eq_zero_of_ker_eq {E F₁ F₂ G₁ G₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    {S₁ : E →L[ℂ] F₁} {T₁ : E →L[ℂ] G₁} {S₂ : E →L[ℂ] F₂} {T₂ : E →L[ℂ] G₂}
    (hker₁ : ∀ x : E, S₁ x = 0 ↔ T₁ x = 0) (hker₂ : ∀ x : E, S₂ x = 0 ↔ T₂ x = 0)
    (hST : S₁ ∘L ContinuousLinearMap.adjoint S₂ = 0) :
    T₁ ∘L ContinuousLinearMap.adjoint T₂ = 0 := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, ← hker₁]
  set k : E := ContinuousLinearMap.adjoint T₂ g
  have hk_orth : k ∈ (LinearMap.ker (S₂ : E →ₗ[ℂ] F₂))ᗮ := by
    intro x hx
    have hxS : S₂ x = 0 := hx
    have hxT : T₂ x = 0 := (hker₂ x).mp hxS
    change ⟪x, ContinuousLinearMap.adjoint T₂ g⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, hxT, inner_zero_left]
  have hker_eq : (LinearMap.range (ContinuousLinearMap.adjoint S₂ : F₂ →ₗ[ℂ] E))ᗮ =
      LinearMap.ker (S₂ : E →ₗ[ℂ] F₂) := by
    ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
    constructor
    · intro h
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_zero_right]
      exact h y
    · intro h y
      rw [ContinuousLinearMap.adjoint_inner_left, h, inner_zero_right]
  have hk_cl :
      k ∈ (LinearMap.range (ContinuousLinearMap.adjoint S₂ : F₂ →ₗ[ℂ] E)).topologicalClosure := by
    rwa [← Submodule.orthogonal_orthogonal_eq_closure, hker_eq]
  have hsub : LinearMap.range (ContinuousLinearMap.adjoint S₂ : F₂ →ₗ[ℂ] E) ≤
      LinearMap.ker (S₁ : E →ₗ[ℂ] F₁) := by
    rintro _ ⟨y, rfl⟩
    exact congrArg (fun L ↦ L y) hST
  have hclosed : IsClosed (LinearMap.ker (S₁ : E →ₗ[ℂ] F₁) : Set E) :=
    isClosed_singleton.preimage S₁.continuous
  exact Submodule.topologicalClosure_minimal _ hsub hclosed hk_cl

private lemma hardyModelSpace_ne_bot_of_diskFunction_zero {u : LinfT}
    (hu : TauCeti.IsInnerMultiplier u)
    (hu0 : (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0) :
    HardyModelSpace.hardyModelSpace u ≠ ⊥ := by
  have hmem : TauCeti.hardyBasis 0 ∈ HardyModelSpace.hardyModelSpace u := by
    rw [HardyModelSpace.mem_hardyModelSpace_iff]
    intro g
    have h0 : (TauCeti.toeplitz u g).diskFunction 0 = 0 := by
      rw [TauCeti.diskFunction_toeplitz_apply hu.mem_hardyMultiplierAlgebra g (by norm_num),
        hu0, zero_mul]
    have hr : TauCeti.hardyBasis.repr (TauCeti.toeplitz u g) 0 = 0 := by
      rw [TauCeti.hardyBasis_repr, Nat.cast_zero, ← TauCeti.HardySpace.diskFunction_apply_zero]
      exact h0
    rw [HilbertBasis.repr_apply_apply] at hr
    rw [← inner_conj_symm, hr, map_zero]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact TauCeti.hardyBasis.orthonormal.ne_zero 0 hmem

/-- Theorem 4.6 (`thm:zero-product`): zero-product theorem for weighted DTTOs.
For a nonzero proper nearly $S^*$-invariant subspace $\mathcal{M} = h \mathcal{K}_u$
with $u$ inner satisfying $u(0) = 0$ and $h \neq 0$,
$D_\varphi^{\mathcal{M}} D_\psi^{\mathcal{M}} = 0 \iff \varphi = 0 \lor \psi = 0$. -/
theorem weightedDTTO_comp_eq_zero_iff {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    (hu0 : (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0)
    {h : TauCeti.HardySpace} (hh : h ≠ 0)
    {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (φ ψ : LinfT) :
    weightedDTTO M φ ∘L weightedDTTO M ψ = 0 ↔ φ = 0 ∨ ψ = 0 := by
  constructor
  · intro hcomp
    have hmul0 : φ * ψ = 0 := mul_eq_zero_of_weightedDTTO_comp_eq_zero M hcomp
    have hH : weightedHankel hmul φ ∘L ContinuousLinearMap.adjoint (weightedHankel hmul (star ψ)) =
        0 := by
      rw [← weighted_semicommutator hmul φ ψ, hmul0, hcomp, sub_zero, weightedDTTO_zero]
    have hB : classicalBigHankel u φ ∘L
        ContinuousLinearMap.adjoint (classicalBigHankel u (star ψ)) = 0 :=
      comp_adjoint_eq_zero_of_ker_eq
        (ker_weightedHankel_eq_ker_classicalBigHankel hh hmul φ)
        (ker_weightedHankel_eq_ker_classicalBigHankel hh hmul (star ψ))
        hH
    exact classical_zero_product_of_mul_eq_zero u
      (hardyModelSpace_ne_bot_of_diskFunction_zero hu hu0) hmul0 hB
  · rintro (rfl | rfl) <;> simp

end

end Papers.arxiv_2608_03334
