module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16041.TraceOrthMinimality

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# $\mathcal{B}$-Minimality Equivalences, Support Subspaces, and Normal Form

Six-way equivalence for $\mathcal{B}$-minimality of Hermitian matrices, support subspaces, and the
normal-form spectral decomposition of $\mathcal{B}$-minimal matrices from Section 2 of
*Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*
(`arXiv:2604.16041`) by Tamara Bottazzi and Alejandro Varela.

## Main declarations

- **Equivalence of $\mathcal{B}$-minimality, joint numerical range, moments, and modulus**:
  `isMinimal_tfae`, `isMinimal_iff_inter_subspaceMoment_nonempty`,
  `isMinimal_iff_inter_jointNumericalRangeDensity_ne_singleton_zero`,
  `isMinimal_iff_exists_densityMatrices_trace_eq`.
- **Support of orthogonal subspaces and minimal matrix decomposition**:
  `support_tfae`, `eq_norm_smul_projMatrix_sub_add_of_isMinimal`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Section 2:
- Theorem 2 (`\label{teo equiv JNR y minimal}`): `isMinimal_tfae` and its named equivalence
  corollaries (requiring the routine nondegeneracy hypothesis `A ≠ 0` so `±‖A‖` are distinct
  spectral endpoints).
- Corollary 1 (`\label{coro: equival def soporte}`): `support_tfae`.
- Remark following Corollary 1: `eq_norm_smul_projMatrix_sub_add_of_isMinimal`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### 0. Shared Private Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private lemma nonempty_of_matrix_ne_zero {ι : Type*} {A : Matrix ι ι ℂ}
    (hAne : A ≠ 0) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  exact hAne (Subsingleton.elim A 0)

private lemma nonempty_of_submodule_ne_bot {ι : Type*}
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} (hV : V ≠ ⊥) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  exact hV (Subsingleton.elim V ⊥)

private lemma isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  rfl

private lemma toEuclideanLin_one' {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((1 : Matrix ι ι ℂ).toEuclideanLin : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) =
      LinearMap.id := by
  ext x i
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
  rfl

private lemma starProjection_eq_zero_of_mem_orthogonal {ι : Type*} [Fintype ι]
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} {x : EuclideanSpace ℂ ι} (hx : x ∈ Vᗮ) :
    (V.starProjection x : EuclideanSpace ℂ ι) = 0 := by
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx,
    Submodule.coe_zero]

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma unit_smul_mem_submodule {ι : Type*} [Fintype ι]
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} {v : EuclideanSpace ℂ ι}
    (hv : v ∈ V) (hvne : v ≠ 0) :
    ((‖v‖ : ℂ)⁻¹ • v) ∈ V ∧ ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨V.smul_mem _ hv, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

private lemma re_inner_le_l2_opNorm_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    |(⟪v, M.toEuclideanLin v⟫_ℂ).re| ≤ ‖M‖ * ‖v‖ ^ 2 := by
  calc |(⟪v, M.toEuclideanLin v⟫_ℂ).re|
      ≤ ‖⟪v, M.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := by
        gcongr
        rw [← l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm v
    _ = ‖M‖ * ‖v‖ ^ 2 := by ring

end PrivateHelpers

/-! ### 1. Main Equivalence Theorem for $\mathcal{B}$-Minimality (Theorem 2) -/

section TheoremTwo

open scoped Matrix.Norms.L2Operator

private lemma eigenspace_ne_bot_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {r : ℝ} (hr : (r : ℂ) ∈ spectrum ℂ A) :
    Module.End.eigenspace A.toEuclideanLin (r : ℂ) ≠ ⊥ := by
  rw [hA.spectrum_eq_image_range] at hr
  obtain ⟨s, ⟨i, rfl⟩, hs_eq⟩ := hr
  have hsr : hA.eigenvalues i = r := Complex.ofReal_injective hs_eq
  rw [Submodule.ne_bot_iff]
  refine ⟨hA.eigenvectorBasis i, ?_, fun h0 ↦ ?_⟩
  · rw [Module.End.mem_eigenspace_iff, hA.toEuclideanLin_eigenvectorBasis i, hsr]; rfl
  · have hn := hA.eigenvectorBasis.norm_eq_one i; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma eigenspaces_ne_top_of_orthogonal {ι : Type*} [Fintype ι]
    {V W : Submodule ℂ (EuclideanSpace ℂ ι)} (hV : V ≠ ⊥) (hW : W ≠ ⊥) (hVW : V ⟂ W) :
    V ≠ ⊤ ∧ W ≠ ⊤ := by
  refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · rw [htop] at hVW
    obtain ⟨w, hw, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact hwne (inner_self_eq_zero.mp (hVW.inner_eq Submodule.mem_top hw))
  · rw [htop] at hVW
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    exact hvne (inner_self_eq_zero.mp (hVW.inner_eq hv Submodule.mem_top))

private lemma projMatrix_mul_eq_zero_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Submodule ℂ (EuclideanSpace ℂ ι)} (hVW : V ⟂ W) :
    projMatrix V * projMatrix W = 0 := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_projMatrix, toEuclideanLin_projMatrix, map_zero,
    LinearMap.zero_apply]
  exact starProjection_eq_zero_of_mem_orthogonal fun v hv ↦
    hVW.inner_eq hv (W.starProjection_apply_mem x)

private lemma sum_re_trace_mul_coordProjMap_eq' {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {B : Fin t → Matrix ι ι ℂ}
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) (hB : IsOrthonormalHermitianBasis ℬ B) (M : Matrix ι ι ℂ) :
    ∑ k, ((B k).trace).re * coordProjMap B M k = (M.trace).re := by
  have hone : (1 : Matrix ι ι ℂ) = ∑ k, (((B k).trace).re : ℂ) • B k := by
    simpa using eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hB h1 isHermitian_one
  have htr : M.trace = ∑ k, (((B k).trace).re : ℂ) • (M * B k).trace := by
    calc M.trace
        = (M * (1 : Matrix ι ι ℂ)).trace := by rw [Matrix.mul_one]
      _ = (M * ∑ k, (((B k).trace).re : ℂ) • B k).trace := by nth_rw 1 [hone]
      _ = ∑ k, (((B k).trace).re : ℂ) • (M * B k).trace := by
          rw [Matrix.mul_sum, trace_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, trace_smul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, ← Complex.real_smul, Complex.smul_re, coordProjMap_apply, smul_eq_mul]

private lemma projMatrix_mul_mul_projMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (projMatrix S * ρ * projMatrix S).PosSemidef := by
  rw [show projMatrix S * ρ * projMatrix S = (projMatrix S)ᴴ * ρ * projMatrix S by
    rw [(projMatrix_isHermitian S).eq]]
  exact hρ.conjTranspose_mul_mul_same (projMatrix S)

private lemma coordProjMap_proj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    coordProjMap (fun k ↦ projMatrix S * B k * projMatrix S) ρ =
      coordProjMap B (projMatrix S * ρ * projMatrix S) := by
  ext k; simp only [coordProjMap_apply]
  have htr : (ρ * (projMatrix S * B k * projMatrix S)).trace =
      (projMatrix S * ρ * projMatrix S * B k).trace := by
    rw [show ρ * (projMatrix S * B k * projMatrix S) = (ρ * projMatrix S * B k) * projMatrix S
        by simp [Matrix.mul_assoc], trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [htr]

private lemma trace_mul_hermitian_im_zero {ι : Type*} [Fintype ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((X * Y).trace).im = 0 := by
  have hconj : star (X * Y).trace = (X * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hY.eq, hX.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma eigenspace_mul_projMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℂ) :
    A * projMatrix (Module.End.eigenspace A.toEuclideanLin c) =
      c • projMatrix (Module.End.eigenspace A.toEuclideanLin c) := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_projMatrix]
  exact Module.End.mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem _ x)

private lemma zero_mem_jointNumericalRangeDensity_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} (hSne : S ≠ ⊥) (hStop : S ≠ ⊤)
    (B : Fin t → Matrix ι ι ℂ) :
    (0 : Fin t → ℝ) ∈
      jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S) := by
  have hpos : 0 < Module.finrank ℂ S := by
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSne
    exact Module.finrank_pos
  rw [jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment hpos hStop B]
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  obtain ⟨hu_mem, hu_norm⟩ := unit_smul_mem_submodule hv hvne
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, coordProjMap B (rankOneDensity ((‖v‖ : ℂ)⁻¹ • v)), ?_, by simp⟩
  rw [subspaceMoment_eq_image_subspaceDensityMatrices]
  exact ⟨rankOneDensity _, rankOneDensity_mem_subspaceDensityMatrices hu_mem hu_norm, rfl⟩

private lemma normalized_compression_mem_subspaceDensityMatrices
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (hproj : projMatrix S * σ = σ) {ε : ℝ} (hε : 0 < ε) (htr : (σ.trace).re = ε) :
    ((ε⁻¹ : ℝ) • σ) ∈ subspaceDensityMatrices S := by
  rw [mem_subspaceDensityMatrices_iff_projMatrix_mul, mem_densityMatrices_iff]
  refine ⟨⟨hσ.smul (inv_nonneg.mpr hε.le), ?_⟩, ?_⟩
  · have htrC : σ.trace = (ε : ℂ) := Complex.ext htr (RCLike.nonneg_iff.mp hσ.trace_nonneg).2
    rw [← IsScalarTower.algebraMap_smul ℂ ε⁻¹, Complex.coe_algebraMap, trace_smul, htrC,
      smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one]
  · rw [← IsScalarTower.algebraMap_smul ℂ ε⁻¹, Complex.coe_algebraMap, mul_smul_comm, hproj]

private lemma opNorm_le_one_of_isHermitian_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQh : Q.IsHermitian) (hQidem : Q * Q = Q) : ‖Q‖ ≤ 1 := by
  have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hQh.eq, hQidem]
  by_cases h0 : ‖Q‖ = 0
  · rw [h0]; exact zero_le_one
  · exact le_of_eq (mul_left_cancel₀ h0 (by rw [hsq, mul_one]))

private lemma isHermitian_decomposition_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hmax : maxEigenvalue A = ‖A‖) (hmin : minEigenvalue A = -‖A‖) :
    let Ppos := projMatrix (maxEigenspace A)
    let Pneg := projMatrix (minEigenspace A)
    let R := A - (‖A‖ : ℂ) • (Ppos - Pneg)
    R.IsHermitian ∧ ‖R‖ ≤ ‖A‖ ∧ R * (Ppos + Pneg) = 0 ∧
      LinearMap.range R.toEuclideanLin ≤ LinearMap.range (1 - Ppos - Pneg).toEuclideanLin := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hAne
  have horth : maxEigenspace A ⟂ minEigenspace A :=
    maxEigenspace_orthogonal_minEigenspace hA hAne (by linarith)
  let Ppos := projMatrix (maxEigenspace A)
  let Pneg := projMatrix (minEigenspace A)
  let R := A - (‖A‖ : ℂ) • (Ppos - Pneg)
  have hPpos_h : Ppos.IsHermitian := projMatrix_isHermitian _
  have hPneg_h : Pneg.IsHermitian := projMatrix_isHermitian _
  have hRh : R.IsHermitian := hA.sub (isHermitian_smul_real (hPpos_h.sub hPneg_h) ‖A‖)
  have hPpn : Ppos * Pneg = 0 := projMatrix_mul_eq_zero_of_orthogonal horth
  have hPnp : Pneg * Ppos = 0 := projMatrix_mul_eq_zero_of_orthogonal horth.symm
  have hAPpos : A * Ppos = (‖A‖ : ℂ) • Ppos := by
    have h := eigenspace_mul_projMatrix_eq A (maxEigenvalue A : ℂ)
    rwa [← maxEigenspace_def, hmax] at h
  have hAPneg : A * Pneg = (-(‖A‖ : ℂ)) • Pneg := by
    have h := eigenspace_mul_projMatrix_eq A (minEigenvalue A : ℂ)
    rwa [← minEigenspace_def, hmin, Complex.ofReal_neg] at h
  have hRPpos : R * Ppos = 0 := by
    dsimp only [R, Ppos, Pneg]
    rw [sub_mul, smul_mul_assoc, sub_mul, projMatrix_mul_self, hAPpos, hPnp, sub_zero, sub_self]
  have hRPneg : R * Pneg = 0 := by
    dsimp only [R, Ppos, Pneg]
    rw [sub_mul, smul_mul_assoc, sub_mul, projMatrix_mul_self, hAPneg, hPpn, zero_sub,
      smul_neg, neg_smul, sub_self]
  have hRsum : R * (Ppos + Pneg) = 0 := by rw [mul_add, hRPpos, hRPneg, add_zero]
  have hsumR : (Ppos + Pneg) * R = 0 := by
    have h := congrArg conjTranspose hRsum
    rwa [conjTranspose_mul, conjTranspose_add, hPpos_h.eq, hPneg_h.eq, hRh.eq,
      conjTranspose_zero] at h
  have hQmul : (1 - Ppos - Pneg) * R = R := by
    rw [sub_mul, sub_mul, one_mul, sub_sub, ← add_mul, hsumR, sub_zero]
  have hRrange : LinearMap.range R.toEuclideanLin ≤
      LinearMap.range (1 - Ppos - Pneg).toEuclideanLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨R.toEuclideanLin v, ?_⟩
    have heq := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin v) hQmul
    rwa [toEuclideanLin_mul_apply] at heq
  have hRQ : R * (1 - Ppos - Pneg) = R := by
    rw [mul_sub, mul_sub, mul_one, sub_sub, ← mul_add, hRsum, sub_zero]
  have hAQ : A * (1 - Ppos - Pneg) = R := by
    have hPQ : (Ppos - Pneg) * (1 - Ppos - Pneg) = 0 := by
      dsimp only [Ppos, Pneg]
      calc (projMatrix (maxEigenspace A) - projMatrix (minEigenspace A)) *
            (1 - projMatrix (maxEigenspace A) - projMatrix (minEigenspace A))
          = projMatrix (maxEigenspace A) -
              projMatrix (maxEigenspace A) * projMatrix (maxEigenspace A) -
              projMatrix (maxEigenspace A) * projMatrix (minEigenspace A) -
              projMatrix (minEigenspace A) +
              projMatrix (minEigenspace A) * projMatrix (maxEigenspace A) +
              projMatrix (minEigenspace A) * projMatrix (minEigenspace A) := by noncomm_ring
        _ = 0 := by rw [projMatrix_mul_self, projMatrix_mul_self, hPpn, hPnp]; simp
    calc A * (1 - Ppos - Pneg)
        = (R + (‖A‖ : ℂ) • (Ppos - Pneg)) * (1 - Ppos - Pneg) := by simp [R]
      _ = R * (1 - Ppos - Pneg) + (‖A‖ : ℂ) • ((Ppos - Pneg) * (1 - Ppos - Pneg)) := by
          rw [add_mul, smul_mul_assoc]
      _ = R := by rw [hRQ, hPQ, smul_zero, add_zero]
  have hQ_herm : (1 - Ppos - Pneg).IsHermitian := (isHermitian_one.sub hPpos_h).sub hPneg_h
  have hQ_idem : (1 - Ppos - Pneg) * (1 - Ppos - Pneg) = 1 - Ppos - Pneg := by
    dsimp only [Ppos, Pneg]
    calc (1 - projMatrix (maxEigenspace A) - projMatrix (minEigenspace A)) *
          (1 - projMatrix (maxEigenspace A) - projMatrix (minEigenspace A))
        = 1 - 2 • projMatrix (maxEigenspace A) - 2 • projMatrix (minEigenspace A) +
            projMatrix (maxEigenspace A) * projMatrix (maxEigenspace A) +
            projMatrix (maxEigenspace A) * projMatrix (minEigenspace A) +
            projMatrix (minEigenspace A) * projMatrix (maxEigenspace A) +
            projMatrix (minEigenspace A) * projMatrix (minEigenspace A) := by noncomm_ring
      _ = 1 - projMatrix (maxEigenspace A) - projMatrix (minEigenspace A) := by
          rw [projMatrix_mul_self, projMatrix_mul_self, hPpn, hPnp, two_smul, two_smul]; abel
  have hRnorm : ‖R‖ ≤ ‖A‖ := by
    rw [← hAQ]
    exact (l2_opNorm_mul A (1 - Ppos - Pneg)).trans
      (mul_le_of_le_one_right (norm_nonneg A)
        (opNorm_le_one_of_isHermitian_idempotent hQ_herm hQ_idem))
  exact ⟨hRh, hRnorm, hRsum, hRrange⟩

/-- **Theorem 2** (`\label{teo equiv JNR y minimal}`): six-way equivalence characterizing
`ℬ`-minimality of a nonzero Hermitian matrix `A` (with `±‖A‖ ∈ spectrum ℂ A` and `1 ∈ ℬ`) in
terms of compressed joint numerical ranges, density matrices on the extreme eigenspaces, subspace
moments, the trace-orthogonal modulus witness, and the residual spectral decomposition. -/
theorem isMinimal_tfae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hpos : (‖A‖ : ℂ) ∈ spectrum ℂ A) (hneg : (-(‖A‖ : ℂ)) ∈ spectrum ℂ A)
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) :
    List.TFAE
      [jointNumericalRangeDensity
          (fun k ↦ projMatrix (maxEigenspace A) * B k * projMatrix (maxEigenspace A)) ∩
          jointNumericalRangeDensity
          (fun k ↦ projMatrix (minEigenspace A) * B k * projMatrix (minEigenspace A)) ≠
          {(0 : Fin t → ℝ)},
       ∃ ρ_pos ∈ subspaceDensityMatrices (maxEigenspace A),
         ∃ ρ_neg ∈ subspaceDensityMatrices (minEigenspace A),
           ∀ k, (ρ_pos * B k).trace = (ρ_neg * B k).trace,
       (subspaceMoment (maxEigenspace A) B ∩ subspaceMoment (minEigenspace A) B).Nonempty,
       ∃ X : Matrix ι ι ℂ,
         X.IsHermitian ∧ X ∈ traceOrth ℬ ∧ X ≠ 0 ∧
           (projMatrix (maxEigenspace A) * X * projMatrix (maxEigenspace A)).PosSemidef ∧
           (-(projMatrix (minEigenspace A) * X * projMatrix (minEigenspace A))).PosSemidef ∧
           X = projMatrix (maxEigenspace A) * X * projMatrix (maxEigenspace A) +
             projMatrix (minEigenspace A) * X * projMatrix (minEigenspace A) ∧
           A * X = (‖A‖ : ℂ) • hermitianAbs X,
       ∃ R : Matrix ι ι ℂ,
         R.IsHermitian ∧
           LinearMap.range R.toEuclideanLin ≤
             LinearMap.range (1 - projMatrix (maxEigenspace A) -
               projMatrix (minEigenspace A)).toEuclideanLin ∧
           A = (‖A‖ : ℂ) • (projMatrix (maxEigenspace A) - projMatrix (minEigenspace A)) + R ∧
           (subspaceMoment (maxEigenspace A) B ∩ subspaceMoment (minEigenspace A) B).Nonempty,
       IsMinimal ℬ A] := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hAne
  have ⟨hmax, hmin_eq⟩ := (mem_spectrum_pos_and_neg_norm_iff_max_min hA hAne).mp ⟨hpos, hneg⟩
  have hEpos_ne : maxEigenspace A ≠ ⊥ := by
    rw [maxEigenspace_def, hmax]; exact eigenspace_ne_bot_of_mem_spectrum hA hpos
  have hEneg_ne : minEigenspace A ≠ ⊥ := by
    rw [minEigenspace_def, hmin_eq]
    exact eigenspace_ne_bot_of_mem_spectrum hA (Complex.ofReal_neg ‖A‖ ▸ hneg)
  have horth : maxEigenspace A ⟂ minEigenspace A :=
    maxEigenspace_orthogonal_minEigenspace hA hAne (by linarith)
  have ⟨hEpos_ne_top, hEneg_ne_top⟩ := eigenspaces_ne_top_of_orthogonal hEpos_ne hEneg_ne horth
  have hPpn : projMatrix (maxEigenspace A) * projMatrix (minEigenspace A) = 0 :=
    projMatrix_mul_eq_zero_of_orthogonal horth
  have hPnp : projMatrix (minEigenspace A) * projMatrix (maxEigenspace A) = 0 :=
    projMatrix_mul_eq_zero_of_orthogonal horth.symm
  tfae_have 2 ↔ 3 := by
    rw [subspaceMoment_eq_image_subspaceDensityMatrices,
      subspaceMoment_eq_image_subspaceDensityMatrices]
    constructor
    · rintro ⟨ρ_pos, hρpos, ρ_neg, hρneg, htr⟩
      refine ⟨coordProjMap B ρ_pos, ⟨ρ_pos, hρpos, rfl⟩, ⟨ρ_neg, hρneg, ?_⟩⟩
      ext k; rw [coordProjMap_apply, coordProjMap_apply, htr k]
    · rintro ⟨w, ⟨ρ_pos, hρpos, rfl⟩, ⟨ρ_neg, hρneg, hneg_eq⟩⟩
      refine ⟨ρ_pos, hρpos, ρ_neg, hρneg, fun k ↦ ?_⟩
      have hre : ((ρ_pos * B k).trace).re = ((ρ_neg * B k).trace).re := by
        simpa [coordProjMap_apply] using (congrFun hneg_eq k).symm
      have hρp := (mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρpos).1).1
      have hρn := (mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρneg).1).1
      exact Complex.ext hre
        ((trace_mul_hermitian_im_zero hρp.isHermitian (hB.isHermitian k)).trans
          (trace_mul_hermitian_im_zero hρn.isHermitian (hB.isHermitian k)).symm)
  tfae_have 1 → 2 := by
    intro hne
    have h0pos := zero_mem_jointNumericalRangeDensity_proj hEpos_ne hEpos_ne_top B
    have h0neg := zero_mem_jointNumericalRangeDensity_proj hEneg_ne hEneg_ne_top B
    have hex_ne : ∃ w ∈ jointNumericalRangeDensity
          (fun k ↦ projMatrix (maxEigenspace A) * B k * projMatrix (maxEigenspace A)) ∩
          jointNumericalRangeDensity
          (fun k ↦ projMatrix (minEigenspace A) * B k * projMatrix (minEigenspace A)),
        w ≠ 0 := by
      by_contra! hwall
      apply hne; ext w
      refine ⟨fun hw ↦ by simp [hwall w hw], fun hw ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hw]; exact ⟨h0pos, h0neg⟩
    obtain ⟨w, ⟨hw_pos, hw_neg⟩, hw_ne⟩ := hex_ne
    rw [mem_jointNumericalRangeDensity_iff] at hw_pos hw_neg
    obtain ⟨ρ, hρ, hρw⟩ := hw_pos
    obtain ⟨μ, hμ, hμw⟩ := hw_neg
    let σpos := projMatrix (maxEigenspace A) * ρ * projMatrix (maxEigenspace A)
    let σneg := projMatrix (minEigenspace A) * μ * projMatrix (minEigenspace A)
    have hσpos_w : coordProjMap B σpos = w := by
      ext k; rw [← hρw k, ← coordProjMap_proj_eq (maxEigenspace A) B ρ, coordProjMap_apply]
    have hσneg_w : coordProjMap B σneg = w := by
      ext k; rw [← hμw k, ← coordProjMap_proj_eq (minEigenspace A) B μ, coordProjMap_apply]
    have hσpos_psd := projMatrix_mul_mul_projMatrix_posSemidef (maxEigenspace A)
      (mem_densityMatrices_iff.mp hρ).1
    have hσneg_psd := projMatrix_mul_mul_projMatrix_posSemidef (minEigenspace A)
      (mem_densityMatrices_iff.mp hμ).1
    have htr_re_eq : (σpos.trace).re = (σneg.trace).re := by
      rw [← sum_re_trace_mul_coordProjMap_eq' h1 hB σpos,
        ← sum_re_trace_mul_coordProjMap_eq' h1 hB σneg, hσpos_w, hσneg_w]
    have hε_pos : 0 < (σpos.trace).re := by
      have hnn : 0 ≤ (σpos.trace).re := (RCLike.nonneg_iff.mp hσpos_psd.trace_nonneg).1
      rcases eq_or_lt_of_le hnn with h0 | hpos'
      · have hσ0 : σpos = 0 := hσpos_psd.trace_eq_zero_iff.mp
          (Complex.ext h0.symm (RCLike.nonneg_iff.mp hσpos_psd.trace_nonneg).2)
        exfalso; apply hw_ne; rw [← hσpos_w, hσ0]; ext k; simp [coordProjMap_apply]
      · exact hpos'
    have hσpos_proj : projMatrix (maxEigenspace A) * σpos = σpos := by
      simp only [σpos, ← Matrix.mul_assoc, projMatrix_mul_self]
    have hσneg_proj : projMatrix (minEigenspace A) * σneg = σneg := by
      simp only [σneg, ← Matrix.mul_assoc, projMatrix_mul_self]
    let ε := (σpos.trace).re
    have hρpos_mem := normalized_compression_mem_subspaceDensityMatrices (maxEigenspace A)
      hσpos_psd hσpos_proj hε_pos rfl
    have hρneg_mem := normalized_compression_mem_subspaceDensityMatrices (minEigenspace A)
      hσneg_psd hσneg_proj hε_pos htr_re_eq.symm
    refine ⟨(ε⁻¹ : ℝ) • σpos, hρpos_mem, (ε⁻¹ : ℝ) • σneg, hρneg_mem, fun k ↦ ?_⟩
    have hre : (((ε⁻¹ : ℝ) • σpos * B k).trace).re = (((ε⁻¹ : ℝ) • σneg * B k).trace).re := by
      simp_rw [← IsScalarTower.algebraMap_smul ℂ ε⁻¹, Complex.coe_algebraMap, smul_mul_assoc,
        trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re]
      rw [← coordProjMap_apply B σpos k, ← coordProjMap_apply B σneg k, hσpos_w, hσneg_w]
    have hρp := (mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρpos_mem).1).1
    have hρn := (mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρneg_mem).1).1
    exact Complex.ext hre
      ((trace_mul_hermitian_im_zero hρp.isHermitian (hB.isHermitian k)).trans
        (trace_mul_hermitian_im_zero hρn.isHermitian (hB.isHermitian k)).symm)
  tfae_have 2 → 1 := by
    rintro ⟨ρ_pos, hρpos, ρ_neg, hρneg, htr⟩ heq
    let w := coordProjMap B ρ_pos
    have hw_pos : w ∈ jointNumericalRangeDensity
        (fun k ↦ projMatrix (maxEigenspace A) * B k * projMatrix (maxEigenspace A)) := by
      rw [mem_jointNumericalRangeDensity_iff]
      refine ⟨ρ_pos, (mem_subspaceDensityMatrices_iff.mp hρpos).1, fun k ↦ ?_⟩
      have hproj := congrFun (coordProjMap_proj_eq (maxEigenspace A) B ρ_pos) k
      rw [coordProjMap_apply, projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hρpos]
        at hproj
      exact hproj
    have hw_neg : w ∈ jointNumericalRangeDensity
        (fun k ↦ projMatrix (minEigenspace A) * B k * projMatrix (minEigenspace A)) := by
      rw [mem_jointNumericalRangeDensity_iff]
      refine ⟨ρ_neg, (mem_subspaceDensityMatrices_iff.mp hρneg).1, fun k ↦ ?_⟩
      have hproj := congrFun (coordProjMap_proj_eq (minEigenspace A) B ρ_neg) k
      rw [coordProjMap_apply, coordProjMap_apply,
        projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hρneg] at hproj
      rw [hproj, show w k = ((ρ_pos * B k).trace).re from coordProjMap_apply B ρ_pos k]
      exact congrArg Complex.re (htr k).symm
    have hw_mom : w ∈ subspaceMoment (maxEigenspace A) B := by
      rw [subspaceMoment_eq_image_subspaceDensityMatrices]; exact ⟨ρ_pos, hρpos, rfl⟩
    have hw0 : w ∈ ({(0 : Fin t → ℝ)} : Set (Fin t → ℝ)) := heq ▸ ⟨hw_pos, hw_neg⟩
    rw [Set.mem_singleton_iff.mp hw0] at hw_mom
    exact zero_not_mem_subspaceMoment_of_one_mem h1 hB (maxEigenspace A) hw_mom
  tfae_have 2 → 4 := by
    rintro ⟨ρ_pos, hρpos, ρ_neg, hρneg, htr⟩
    let X := ρ_pos - ρ_neg
    have hρp := mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρpos).1
    have hρn := mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρneg).1
    have hPpos_ρpos := projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hρpos
    have hPneg_ρneg := projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hρneg
    have hPpos_ρneg : projMatrix (maxEigenspace A) * ρ_neg = 0 := by
      rw [← projMatrix_mul_of_mem_subspaceDensityMatrices hρneg, ← Matrix.mul_assoc, hPpn,
        Matrix.zero_mul]
    have hPneg_ρpos : projMatrix (minEigenspace A) * ρ_pos = 0 := by
      rw [← projMatrix_mul_of_mem_subspaceDensityMatrices hρpos, ← Matrix.mul_assoc, hPnp,
        Matrix.zero_mul]
    have hPX_pos : projMatrix (maxEigenspace A) * X * projMatrix (maxEigenspace A) = ρ_pos := by
      simp only [X, mul_sub, hPpos_ρneg, sub_zero, hPpos_ρpos]
    have hPX_neg : projMatrix (minEigenspace A) * X * projMatrix (minEigenspace A) = -ρ_neg := by
      simp only [X, mul_sub, hPneg_ρpos, zero_sub, neg_mul, hPneg_ρneg]
    have hρpos_ρneg : ρ_pos * ρ_neg = 0 := by
      rw [← mul_projMatrix_of_mem_subspaceDensityMatrices hρpos, Matrix.mul_assoc, hPpos_ρneg,
        Matrix.mul_zero]
    have hAX : A * X = (‖A‖ : ℂ) • hermitianAbs X := by
      have hA_pos : A * ρ_pos = (‖A‖ : ℂ) • ρ_pos := by
        rw [← projMatrix_mul_of_mem_subspaceDensityMatrices hρpos, ← Matrix.mul_assoc,
          show A * projMatrix (maxEigenspace A) = (‖A‖ : ℂ) • projMatrix (maxEigenspace A) by
            have h := eigenspace_mul_projMatrix_eq A (maxEigenvalue A : ℂ)
            rwa [← maxEigenspace_def, hmax] at h,
          smul_mul_assoc, projMatrix_mul_of_mem_subspaceDensityMatrices hρpos]
      have hA_neg : A * ρ_neg = (-(‖A‖ : ℂ)) • ρ_neg := by
        rw [← projMatrix_mul_of_mem_subspaceDensityMatrices hρneg, ← Matrix.mul_assoc,
          show A * projMatrix (minEigenspace A) = (-(‖A‖ : ℂ)) • projMatrix (minEigenspace A) by
            have h := eigenspace_mul_projMatrix_eq A (minEigenvalue A : ℂ)
            rwa [← minEigenspace_def, hmin_eq, Complex.ofReal_neg] at h,
          smul_mul_assoc, projMatrix_mul_of_mem_subspaceDensityMatrices hρneg]
      rw [hermitianAbs_sub_of_orthogonal_posSemidef hρp.1 hρn.1 hρpos_ρneg,
        show X = ρ_pos - ρ_neg from rfl, mul_sub, hA_pos, hA_neg, neg_smul, sub_neg_eq_add,
        smul_add]
    refine ⟨X, hρp.1.isHermitian.sub hρn.1.isHermitian, ?_, ?_, ?_, ?_, ?_, hAX⟩
    · rw [mem_traceOrth_iff_forall_trace_mul_eq_zero hB]
      intro k; rw [show X = ρ_pos - ρ_neg from rfl, sub_mul, trace_sub, htr k, sub_self]
    · intro hX0
      have h0 : ρ_pos = 0 := by rw [← hPX_pos, hX0, Matrix.mul_zero, Matrix.zero_mul]
      have htr1 := hρp.2; rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · rw [hPX_pos]; exact hρp.1
    · rw [hPX_neg, neg_neg]; exact hρn.1
    · rw [hPX_pos, hPX_neg]; rfl
  tfae_have 4 → 6 := by
    rintro ⟨X, hX, hXorth, hXne, _, _, _, hAX⟩
    exact (isMinimal_iff_exists_hermitian_traceOrth hA hAne).mpr ⟨X, hX, hXorth, hXne, hAX⟩
  tfae_have 6 → 2 := by
    intro hmin
    obtain ⟨ρ_pos, hρpos, ρ_neg, hρneg, htr⟩ :=
      exists_densityMatrices_eigenspace_of_isMinimal hA hAne h1 hmin
    exact ⟨ρ_pos, hρpos, ρ_neg, hρneg, fun k ↦ htr (B k) (hB.mem k)⟩
  tfae_have 3 → 5 := by
    intro hmom
    obtain ⟨hRh, _, _, hRrange⟩ := isHermitian_decomposition_residual hA hAne hmax hmin_eq
    exact ⟨_, hRh, hRrange, (add_sub_cancel _ _).symm, hmom⟩
  tfae_have 5 → 3 := by rintro ⟨_, _, _, _, hmom⟩; exact hmom
  tfae_finish

/-- Equivalence between `ℬ`-minimality and nonemptiness of `m_{E_+} ∩ m_{E_-}`
(from Theorem 2). -/
theorem isMinimal_iff_inter_subspaceMoment_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hpos : (‖A‖ : ℂ) ∈ spectrum ℂ A) (hneg : (-(‖A‖ : ℂ)) ∈ spectrum ℂ A)
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) :
    IsMinimal ℬ A ↔
      (subspaceMoment (maxEigenspace A) B ∩ subspaceMoment (minEigenspace A) B).Nonempty :=
  (isMinimal_tfae ℬ hA hAne hpos hneg h1 hB).out 6 3

/-- Equivalence between `ℬ`-minimality and the compressed joint numerical range intersection
not collapsing to `{0}` (from Theorem 2). -/
theorem isMinimal_iff_inter_jointNumericalRangeDensity_ne_singleton_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hpos : (‖A‖ : ℂ) ∈ spectrum ℂ A) (hneg : (-(‖A‖ : ℂ)) ∈ spectrum ℂ A)
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) :
    IsMinimal ℬ A ↔
      jointNumericalRangeDensity
          (fun k ↦ projMatrix (maxEigenspace A) * B k * projMatrix (maxEigenspace A)) ∩
          jointNumericalRangeDensity
          (fun k ↦ projMatrix (minEigenspace A) * B k * projMatrix (minEigenspace A)) ≠
          {(0 : Fin t → ℝ)} :=
  (isMinimal_tfae ℬ hA hAne hpos hneg h1 hB).out 6 1

/-- Equivalence between `ℬ`-minimality and the existence of matching density matrices supported
on `maxEigenspace A` and `minEigenspace A` (from Theorem 2). -/
theorem isMinimal_iff_exists_densityMatrices_trace_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hpos : (‖A‖ : ℂ) ∈ spectrum ℂ A) (hneg : (-(‖A‖ : ℂ)) ∈ spectrum ℂ A)
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) :
    IsMinimal ℬ A ↔
      ∃ ρ_pos ∈ subspaceDensityMatrices (maxEigenspace A),
        ∃ ρ_neg ∈ subspaceDensityMatrices (minEigenspace A),
          ∀ k, (ρ_pos * B k).trace = (ρ_neg * B k).trace :=
  (isMinimal_tfae ℬ hA hAne hpos hneg h1 hB).out 6 2

end TheoremTwo

/-! ### 2. Support of Orthogonal Subspaces and Minimal Decomposition (Corollary 1 & Remark) -/

section CorollaryOneAndRemark

open scoped Matrix.Norms.L2Operator

private lemma subspaceMoment_mono {ι : Type*} [Fintype ι] {t : ℕ}
    {U V : Submodule ℂ (EuclideanSpace ℂ ι)} (hUV : U ≤ V) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment U B ⊆ subspaceMoment V B := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices,
    subspaceMoment_eq_image_subspaceDensityMatrices]
  rintro w ⟨ρ, hρ, rfl⟩
  rw [mem_subspaceDensityMatrices_iff] at hρ
  exact ⟨ρ, mem_subspaceDensityMatrices_iff.mpr ⟨hρ.1, hρ.2.trans hUV⟩, rfl⟩

private lemma re_inner_eq_norm_sq_of_isHermitian_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hEh : E.IsHermitian) (hEidem : E * E = E) (x : EuclideanSpace ℂ ι) :
    (⟪x, E.toEuclideanLin x⟫_ℂ).re = ‖E.toEuclideanLin x‖ ^ 2 := by
  have h1 : ⟪E.toEuclideanLin x, E.toEuclideanLin x⟫_ℂ = ⟪x, E.toEuclideanLin x⟫_ℂ := by
    calc ⟪E.toEuclideanLin x, E.toEuclideanLin x⟫_ℂ
        = ⟪x, (Eᴴ * E).toEuclideanLin x⟫_ℂ := by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right]
      _ = ⟪x, E.toEuclideanLin x⟫_ℂ := by rw [hEh.eq, hEidem]
  rw [← h1, re_inner_self_eq_norm_sq]

private lemma minimal_model_spectral_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Submodule ℂ (EuclideanSpace ℂ ι)} (hV : V ≠ ⊥) (hW : W ≠ ⊥) (hVW : V ⟂ W)
    {lam : ℝ} (hlam : 0 < lam) {R : Matrix ι ι ℂ} (hRh : R.IsHermitian)
    (hRnorm : ‖R‖ ≤ lam) (hRmul : R * (projMatrix V + projMatrix W) = 0) :
    let M := (lam : ℂ) • (projMatrix V - projMatrix W) + R
    M.IsHermitian ∧ M ≠ 0 ∧ ‖M‖ = lam ∧
      (‖M‖ : ℂ) ∈ spectrum ℂ M ∧ (-(‖M‖ : ℂ)) ∈ spectrum ℂ M ∧
      V ≤ maxEigenspace M ∧ W ≤ minEigenspace M := by
  have : Nonempty ι := nonempty_of_submodule_ne_bot hV
  let M := (lam : ℂ) • (projMatrix V - projMatrix W) + R
  have hPV : (projMatrix V).IsHermitian := projMatrix_isHermitian V
  have hPW : (projMatrix W).IsHermitian := projMatrix_isHermitian W
  have hMh : M.IsHermitian := (isHermitian_smul_real (hPV.sub hPW) lam).add hRh
  have hPVW : projMatrix V * projMatrix W = 0 := projMatrix_mul_eq_zero_of_orthogonal hVW
  have hPWV : projMatrix W * projMatrix V = 0 := projMatrix_mul_eq_zero_of_orthogonal hVW.symm
  have hRPV : R * projMatrix V = 0 := by
    calc R * projMatrix V
        = (R * (projMatrix V + projMatrix W)) * projMatrix V := by
          rw [Matrix.mul_assoc, add_mul, projMatrix_mul_self, hPWV, add_zero]
      _ = 0 := by rw [hRmul, Matrix.zero_mul]
  have hRPW : R * projMatrix W = 0 := by
    calc R * projMatrix W
        = (R * (projMatrix V + projMatrix W)) * projMatrix W := by
          rw [Matrix.mul_assoc, add_mul, projMatrix_mul_self, hPVW, zero_add]
      _ = 0 := by rw [hRmul, Matrix.zero_mul]
  have hsumR : (projMatrix V + projMatrix W) * R = 0 := by
    have h := congrArg conjTranspose hRmul
    rwa [conjTranspose_mul, conjTranspose_add, hPV.eq, hPW.eq, hRh.eq, conjTranspose_zero] at h
  let Q := 1 - projMatrix V - projMatrix W
  have hQh : Q.IsHermitian := (isHermitian_one.sub hPV).sub hPW
  have hQidem : Q * Q = Q := by
    dsimp only [Q]
    calc (1 - projMatrix V - projMatrix W) * (1 - projMatrix V - projMatrix W)
        = 1 - 2 • projMatrix V - 2 • projMatrix W + projMatrix V * projMatrix V +
            projMatrix V * projMatrix W + projMatrix W * projMatrix V +
            projMatrix W * projMatrix W := by noncomm_ring
      _ = 1 - projMatrix V - projMatrix W := by
          rw [projMatrix_mul_self, projMatrix_mul_self, hPVW, hPWV, two_smul, two_smul]; abel
  have hQRQ : Q * R * Q = R := by
    have h1 : (1 - (projMatrix V + projMatrix W)) * R = R := by
      rw [sub_mul, one_mul, hsumR, sub_zero]
    have h2 : R * (1 - (projMatrix V + projMatrix W)) = R := by
      rw [mul_sub, mul_one, hRmul, sub_zero]
    calc Q * R * Q
        = ((1 - (projMatrix V + projMatrix W)) * R) * (1 - (projMatrix V + projMatrix W)) := by
          simp only [Q, sub_sub]
      _ = R := by rw [h1, h2]
  have hrayleigh : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → |(⟪x, M.toEuclideanLin x⟫_ℂ).re| ≤ lam := by
    intro x hx
    have hsplit : ‖(projMatrix V).toEuclideanLin x‖ ^ 2 +
        ‖(projMatrix W).toEuclideanLin x‖ ^ 2 + ‖Q.toEuclideanLin x‖ ^ 2 = 1 := by
      rw [← re_inner_eq_norm_sq_of_isHermitian_idempotent hPV (projMatrix_mul_self V) x,
        ← re_inner_eq_norm_sq_of_isHermitian_idempotent hPW (projMatrix_mul_self W) x,
        ← re_inner_eq_norm_sq_of_isHermitian_idempotent hQh hQidem x,
        ← Complex.add_re, ← Complex.add_re, ← inner_add_right, ← inner_add_right,
        ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add,
        show projMatrix V + projMatrix W + Q = 1 by dsimp only [Q]; abel,
        toEuclideanLin_one', LinearMap.id_apply, re_inner_self_eq_norm_sq, hx, one_pow]
    have hRinner : ⟪x, R.toEuclideanLin x⟫_ℂ =
        ⟪Q.toEuclideanLin x, R.toEuclideanLin (Q.toEuclideanLin x)⟫_ℂ := by
      conv_lhs => rw [← hQRQ]
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      nth_rw 1 [← hQh.eq]
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hRbound : |(⟪x, R.toEuclideanLin x⟫_ℂ).re| ≤ lam * ‖Q.toEuclideanLin x‖ ^ 2 := by
      rw [hRinner]
      exact (re_inner_le_l2_opNorm_mul_sq R (Q.toEuclideanLin x)).trans
        (mul_le_mul_of_nonneg_right hRnorm (sq_nonneg _))
    have hMre : (⟪x, M.toEuclideanLin x⟫_ℂ).re =
        lam * (‖(projMatrix V).toEuclideanLin x‖ ^ 2 - ‖(projMatrix W).toEuclideanLin x‖ ^ 2) +
          (⟪x, R.toEuclideanLin x⟫_ℂ).re := by
      rw [show M = (lam : ℂ) • (projMatrix V - projMatrix W) + R from rfl, map_add, map_smul,
        map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, inner_add_right,
        inner_smul_right, inner_sub_right, Complex.add_re, ← Complex.real_smul, Complex.smul_re,
        smul_eq_mul, Complex.sub_re,
        re_inner_eq_norm_sq_of_isHermitian_idempotent hPV (projMatrix_mul_self V) x,
        re_inner_eq_norm_sq_of_isHermitian_idempotent hPW (projMatrix_mul_self W) x]
    rw [hMre]
    calc |lam * (‖(projMatrix V).toEuclideanLin x‖ ^ 2 - ‖(projMatrix W).toEuclideanLin x‖ ^ 2) +
          (⟪x, R.toEuclideanLin x⟫_ℂ).re|
        ≤ |lam * (‖(projMatrix V).toEuclideanLin x‖ ^ 2 -
              ‖(projMatrix W).toEuclideanLin x‖ ^ 2)| +
            |(⟪x, R.toEuclideanLin x⟫_ℂ).re| := abs_add_le _ _
      _ ≤ lam * (‖(projMatrix V).toEuclideanLin x‖ ^ 2 + ‖(projMatrix W).toEuclideanLin x‖ ^ 2) +
            lam * ‖Q.toEuclideanLin x‖ ^ 2 := by
          gcongr; rw [abs_mul, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left
            (by rw [abs_le]; constructor <;> linarith [sq_nonneg ‖(projMatrix V).toEuclideanLin x‖,
              sq_nonneg ‖(projMatrix W).toEuclideanLin x‖]) hlam.le
      _ = lam := by rw [← mul_add, hsplit, mul_one]
  have hM_norm_le : ‖M‖ ≤ lam := by
    have hne : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp⟩⟩
    have hmax_le : maxEigenvalue M ≤ lam := by
      rw [maxEigenvalue_def]; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩; exact (abs_le.mp (hrayleigh v hv)).2
    have hneg_min_le : -minEigenvalue M ≤ lam := by
      rw [minEigenvalue_def, neg_le]; refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩; exact (abs_le.mp (hrayleigh v hv)).1
    rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hMh]; exact max_le hmax_le hneg_min_le
  have hMV_vec : ∀ v ∈ V, M.toEuclideanLin v = (lam : ℂ) • v := fun v hv ↦ by
    have hPv : (projMatrix V).toEuclideanLin v = v := by
      rw [toEuclideanLin_projMatrix]; exact V.starProjection_eq_self_iff.mpr hv
    have hPw : (projMatrix W).toEuclideanLin v = 0 := by
      rw [toEuclideanLin_projMatrix]
      exact starProjection_eq_zero_of_mem_orthogonal fun w hw ↦ hVW.symm.inner_eq hw hv
    have hRv : R.toEuclideanLin v = 0 := by
      have heq := congrArg (fun N : Matrix ι ι ℂ ↦ N.toEuclideanLin v) hRPV
      rw [toEuclideanLin_mul_apply, hPv, map_zero, LinearMap.zero_apply] at heq; exact heq
    rw [show M = (lam : ℂ) • (projMatrix V - projMatrix W) + R from rfl, map_add, map_smul,
      map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hPv, hPw, hRv,
      sub_zero, add_zero]
  have hMW_vec : ∀ w ∈ W, M.toEuclideanLin w = (-(lam : ℂ)) • w := fun w hw ↦ by
    have hPw : (projMatrix W).toEuclideanLin w = w := by
      rw [toEuclideanLin_projMatrix]; exact W.starProjection_eq_self_iff.mpr hw
    have hPv : (projMatrix V).toEuclideanLin w = 0 := by
      rw [toEuclideanLin_projMatrix]
      exact starProjection_eq_zero_of_mem_orthogonal fun v hv ↦ hVW.inner_eq hv hw
    have hRw : R.toEuclideanLin w = 0 := by
      have heq := congrArg (fun N : Matrix ι ι ℂ ↦ N.toEuclideanLin w) hRPW
      rw [toEuclideanLin_mul_apply, hPw, map_zero, LinearMap.zero_apply] at heq; exact heq
    rw [show M = (lam : ℂ) • (projMatrix V - projMatrix W) + R from rfl, map_add, map_smul,
      map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hPv, hPw, hRw,
      zero_sub, smul_neg, add_zero, neg_smul]
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨huV_mem, huV_norm⟩ := unit_smul_mem_submodule hv₀ hv₀_ne
  obtain ⟨huW_mem, huW_norm⟩ := unit_smul_mem_submodule hw₀ hw₀_ne
  let uV := (‖v₀‖ : ℂ)⁻¹ • v₀
  let uW := (‖w₀‖ : ℂ)⁻¹ • w₀
  have hMnorm : ‖M‖ = lam := le_antisymm hM_norm_le <| by
    have h := Matrix.toEuclideanCLM (𝕜 := ℂ) M |>.le_opNorm uV
    have hlin : (Matrix.toEuclideanCLM (𝕜 := ℂ) M) uV = M.toEuclideanLin uV := rfl
    rw [l2_opNorm_toEuclideanCLM, hlin, hMV_vec uV huV_mem,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le, huV_norm, mul_one] at h
    simpa using h
  have hMne : M ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hMnorm; linarith
  have hmaxM : maxEigenvalue M = ‖M‖ := le_antisymm
    (by rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hMh]; exact le_max_left _ _) <| by
      have hre : (⟪uV, M.toEuclideanLin uV⟫_ℂ).re = ‖M‖ := by
        rw [hMV_vec uV huV_mem, inner_smul_right, inner_self_eq_norm_sq_to_K, huV_norm]
        simp [hMnorm]
      exact hre ▸ le_maxEigenvalue_of_norm_eq_one M huV_norm
  have hminM : minEigenvalue M = -‖M‖ := le_antisymm
    (by
      have hre : (⟪uW, M.toEuclideanLin uW⟫_ℂ).re = -‖M‖ := by
        rw [hMW_vec uW huW_mem, inner_smul_right, inner_self_eq_norm_sq_to_K, huW_norm]
        simp [hMnorm]
      exact hre ▸ minEigenvalue_le_of_norm_eq_one M huW_norm)
    (by
      have h := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hMh
      have : -minEigenvalue M ≤ ‖M‖ := by rw [h]; exact le_max_right _ _
      linarith)
  have hspec := (mem_spectrum_pos_and_neg_norm_iff_max_min hMh hMne).mpr ⟨hmaxM, hminM⟩
  exact ⟨hMh, hMne, hMnorm, hspec.1, hspec.2,
    fun v hv ↦ by rw [mem_maxEigenspace_iff, hmaxM, hMnorm]; exact hMV_vec v hv,
    fun w hw ↦ by rw [mem_minEigenspace_iff, hminM, hMnorm, Complex.ofReal_neg]; exact hMW_vec w hw⟩

/-- **Corollary 1** (`\label{coro: equival def soporte}`): equivalent characterizations for a pair
of nontrivial orthogonal subspaces `(V, W)` to be a support for `ℬ`. -/
theorem support_tfae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ))
    {V W : Submodule ℂ (EuclideanSpace ℂ ι)} (hV : V ≠ ⊥) (hW : W ≠ ⊥) (hVW : V ⟂ W)
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) :
    List.TFAE
      [(subspaceMoment V B ∩ subspaceMoment W B).Nonempty,
       ∀ (lam : ℝ) (R : Matrix ι ι ℂ), 0 < lam → R.IsHermitian → ‖R‖ ≤ lam →
         R * (projMatrix V + projMatrix W) = 0 →
         IsMinimal ℬ ((lam : ℂ) • (projMatrix V - projMatrix W) + R),
       (coordProjMap B '' subspaceDensityMatrices V ∩
         coordProjMap B '' subspaceDensityMatrices W).Nonempty] := by
  tfae_have 1 ↔ 3 := by
    rw [subspaceMoment_eq_image_subspaceDensityMatrices,
      subspaceMoment_eq_image_subspaceDensityMatrices]
  tfae_have 1 → 2 := by
    intro hmom lam R hlam hRh hRnorm hRmul
    obtain ⟨hMh, hMne, _, hpos, hneg, hV_le, hW_le⟩ :=
      minimal_model_spectral_properties hV hW hVW hlam hRh hRnorm hRmul
    have hmom' : (subspaceMoment
          (maxEigenspace ((lam : ℂ) • (projMatrix V - projMatrix W) + R)) B ∩
        subspaceMoment
          (minEigenspace ((lam : ℂ) • (projMatrix V - projMatrix W) + R)) B).Nonempty :=
      hmom.mono (Set.inter_subset_inter (subspaceMoment_mono hV_le B) (subspaceMoment_mono hW_le B))
    exact (isMinimal_iff_inter_subspaceMoment_nonempty ℬ hMh hMne hpos hneg h1 hB).mpr hmom'
  tfae_have 2 → 1 := by
    intro hall
    let M : Matrix ι ι ℂ := ((1 : ℝ) : ℂ) • (projMatrix V - projMatrix W) + 0
    have hminM : IsMinimal ℬ M := hall 1 0 zero_lt_one isHermitian_zero (by simp) (by simp)
    obtain ⟨hMh, hMne, hMnorm, hpos, hneg, hV_le, hW_le⟩ :=
      minimal_model_spectral_properties hV hW hVW zero_lt_one isHermitian_zero (by simp) (by simp)
    change M.IsHermitian at hMh; change M ≠ 0 at hMne; change ‖M‖ = 1 at hMnorm
    change (‖M‖ : ℂ) ∈ spectrum ℂ M at hpos; change (-(‖M‖ : ℂ)) ∈ spectrum ℂ M at hneg
    change V ≤ maxEigenspace M at hV_le; change W ≤ minEigenspace M at hW_le
    have hspec_eq := (mem_spectrum_pos_and_neg_norm_iff_max_min hMh hMne).mp ⟨hpos, hneg⟩
    rw [hMnorm] at hspec_eq
    have hmax_le : maxEigenspace M ≤ V := by
      intro x hx
      rw [mem_maxEigenspace_iff, hspec_eq.1] at hx
      have hMx : M.toEuclideanLin x = x := by simpa using hx
      have hsub : M.toEuclideanLin x = (projMatrix V).toEuclideanLin x -
          (projMatrix W).toEuclideanLin x := by simp [M, map_sub, LinearMap.sub_apply]
      have hPW0 : (projMatrix W).toEuclideanLin x = 0 := by
        have hmul : projMatrix W * M = -projMatrix W := by
          simp only [M, Complex.ofReal_one, one_smul, add_zero, mul_sub,
            projMatrix_mul_eq_zero_of_orthogonal hVW.symm, projMatrix_mul_self, zero_sub]
        have heq := congrArg (fun N : Matrix ι ι ℂ ↦ N.toEuclideanLin x) hmul
        rw [toEuclideanLin_mul_apply, hMx, map_neg, LinearMap.neg_apply] at heq
        have : (2 : ℂ) • (projMatrix W).toEuclideanLin x = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hsub, hPW0, sub_zero] at hMx
      rw [← hMx, toEuclideanLin_projMatrix]; exact V.starProjection_apply_mem x
    have hmin_le : minEigenspace M ≤ W := by
      intro x hx
      rw [mem_minEigenspace_iff, hspec_eq.2] at hx
      have hMx : M.toEuclideanLin x = -x := by simpa using hx
      have hsub : M.toEuclideanLin x = (projMatrix V).toEuclideanLin x -
          (projMatrix W).toEuclideanLin x := by simp [M, map_sub, LinearMap.sub_apply]
      have hPV0 : (projMatrix V).toEuclideanLin x = 0 := by
        have hmul : projMatrix V * M = projMatrix V := by
          simp only [M, Complex.ofReal_one, one_smul, add_zero, mul_sub, projMatrix_mul_self,
            projMatrix_mul_eq_zero_of_orthogonal hVW, sub_zero]
        have heq := congrArg (fun N : Matrix ι ι ℂ ↦ N.toEuclideanLin x) hmul
        rw [toEuclideanLin_mul_apply, hMx, map_neg] at heq
        have : (2 : ℂ) • (projMatrix V).toEuclideanLin x = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hsub, hPV0, zero_sub, neg_inj] at hMx
      rw [← hMx, toEuclideanLin_projMatrix]; exact W.starProjection_apply_mem x
    have hV_eq : maxEigenspace M = V := le_antisymm hmax_le hV_le
    have hW_eq : minEigenspace M = W := le_antisymm hmin_le hW_le
    have hmom := (isMinimal_iff_inter_subspaceMoment_nonempty ℬ hMh hMne hpos hneg h1 hB).mp hminM
    rwa [hV_eq, hW_eq] at hmom
  tfae_finish

/-- **Remark (normal form of `ℬ`-minimal matrices)**: when `1 ∈ ℬ`, every nonzero `ℬ`-minimal
Hermitian matrix `A` decomposes as `‖A‖ • (P_+ - P_-) + R` with `R` Hermitian, `‖R‖ ≤ ‖A‖`,
`R * (P_+ + P_-) = 0`, and nontrivial orthogonal extreme eigenspaces `maxEigenspace A ⟂
minEigenspace A`. -/
theorem eq_norm_smul_projMatrix_sub_add_of_isMinimal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    (hmin : IsMinimal ℬ A) :
    let R := A - (‖A‖ : ℂ) • (projMatrix (maxEigenspace A) - projMatrix (minEigenspace A))
    R.IsHermitian ∧ ‖R‖ ≤ ‖A‖ ∧
      R * (projMatrix (maxEigenspace A) + projMatrix (minEigenspace A)) = 0 ∧
      A = (‖A‖ : ℂ) • (projMatrix (maxEigenspace A) - projMatrix (minEigenspace A)) + R ∧
      maxEigenspace A ≠ ⊥ ∧ minEigenspace A ≠ ⊥ ∧ maxEigenspace A ⟂ minEigenspace A := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hAne
  obtain ⟨hpos, hneg, hmax, hmin_eq⟩ :=
    mem_spectrum_pos_and_neg_norm_of_isMinimal hA hAne h1 hmin
  obtain ⟨hRh, hRnorm, hRmul, _⟩ :=
    isHermitian_decomposition_residual hA hAne hmax hmin_eq
  have hEpos_ne : maxEigenspace A ≠ ⊥ := by
    rw [maxEigenspace_def, hmax]; exact eigenspace_ne_bot_of_mem_spectrum hA hpos
  have hEneg_ne : minEigenspace A ≠ ⊥ := by
    rw [minEigenspace_def, hmin_eq]
    exact eigenspace_ne_bot_of_mem_spectrum hA (Complex.ofReal_neg ‖A‖ ▸ hneg)
  have horth : maxEigenspace A ⟂ minEigenspace A :=
    maxEigenspace_orthogonal_minEigenspace hA hAne (by linarith)
  exact ⟨hRh, hRnorm, hRmul, (add_sub_cancel _ _).symm, hEpos_ne, hEneg_ne, horth⟩

end CorollaryOneAndRemark

end Papers.arxiv_2604_16041

end
