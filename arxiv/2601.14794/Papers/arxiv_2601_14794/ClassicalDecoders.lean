module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, "RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation", arXiv:2601.14794 (v1), https://arxiv.org/abs/2601.14794. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Probability.Diffusion.DiffusionMaps
public import Mathlib.Analysis.Convex.StdSimplex
public import Papers.arxiv_2601_14794.Preliminaries

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Classical Numerical Decoders and Mass Conservation

Formalizes Section 3 and Appendices A–C of Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia
Russo, and Constantinos Siettos, *RANDSMAPs: Random-Feature/multi-Scale Neural Decoders with Mass
Preservation* (`arXiv:2601.14794v1`), in `namespace Papers.arxiv_2601_14794`:

1. **POD/SVD decoder (Appendix A)**: `centeringMatrix`, `centeredDataMatrix`, `podRecon`,
   `canonicalPodRecon`, `vecMul_onesVec_left_singular_eq_zero_of_lt_rank`, mass conservation for
   all `d ≤ M` (`isMassPreserving_podRecon`, `isMassPreserving_canonicalPodRecon`), out-of-sample
   `podOutOfSampleRecon` (`d ≤ (centeredDataMatrix X).rank`), and the `Fin 2` separation witness
   `not_vecMul_onesVec_fullSVD_rankX_fin_two`.
2. **`k`-NN decoder (Appendix B)**: `IsKNearestNeighbors` (`exists_isKNearestNeighbors`, `Fin 3`
   witnesses), `IsSimplexWeights` backed by `Convexity.StdSimplex ℝ (Fin K)`,
   `IsKnnOptimalWeights` (existence via `Convexity.StdSimplex.isEmbedding_toFun_comp_weights`),
   `knnReconstruct`, and exact mass conservation `isVecMassPreserving_knnReconstruct`.
3. **DDM/GH decoder (Section 3.3 & Appendix C)**: `gaussianKernelMatrix`,
   `gaussianCrossKernelMatrix`, re-exports from `PaperLib.Probability.Diffusion.DiffusionMaps`
   (`dmRowSums`, `dmAlphaKernel`, `dmTransitionMatrix`, `dmNormalizedSymmMatrix`,
   `IsPosEigendecomp`), `dmTransitionMatrix_mulVec_onesVec`, `dmTransitionMatrix_similar_symm`,
   `Fin 3` trace non-equality `not_trace_dmTransitionMatrix_eq_symm_zero_fin_three`, biorthonormal
   spectral decomposition `exists_biorthonormal_eigendecomp_dmTransitionMatrix`, DM coordinates
   `dmCoords`, unscaled coordinates `dmUnscaledCoords` and scaling
   `dmEigenScaleMatrix` (`Ξ_d`) with `y_i = Ξ_d *ᵥ z_i`, `z_i = Ξ_d⁻¹ *ᵥ y_i`, `Y = Ξ_d * Z`,
   `Z = Ξ_d⁻¹ * Y` (Remark C.1), truncated spectral projector
   `IsPosEigendecomp.mul_transpose_eq`, single-point and batch GH reconstruction
   (`ddmPointCoeffs`,
   `ddmPointReconstruct`, `ddmReconstruct`, `col_ddmReconstruct_eq_ddmPointReconstruct`), mass
   reduction `vecMul_onesVec_ddmReconstruct`, positive witness, and `Fin 2` non-conservation
   counterexample `exists_not_isMassPreserving_ddmReconstruct`.

## Source correspondence

- Section 3 (`template.tex`, lines 181–291): `ddmReconstruct`,
  `vecMul_onesVec_ddmReconstruct`, `exists_not_isMassPreserving_ddmReconstruct`.
- Appendix A (`template.tex`, lines 1206–1250): `centeringMatrix`, `centeredDataMatrix`,
  `podRecon`, `canonicalPodRecon`, `isMassPreserving_podRecon`, `podOutOfSampleRecon`,
  `isMassPreserving_podOutOfSampleRecon`, `not_vecMul_onesVec_fullSVD_rankX_fin_two`.
- Appendix B (`template.tex`, lines 1262–1305): `IsKNearestNeighbors`,
  `exists_isKNearestNeighbors`, `IsSimplexWeights`, `IsKnnOptimalWeights`, `knnReconstruct`,
  `isVecMassPreserving_knnReconstruct`.
- Appendix C (`template.tex`, lines 1318–1446, Remark C.1): `gaussianKernelMatrix`,
  `gaussianCrossKernelMatrix`, `dmRowSums`, `dmAlphaKernel`, `dmTransitionMatrix`,
  `dmNormalizedSymmMatrix`, `dmTransitionMatrix_similar_symm`, `dmTransitionMatrix_mulVec_onesVec`,
  `not_trace_dmTransitionMatrix_eq_symm_zero_fin_three`,
  `exists_biorthonormal_eigendecomp_dmTransitionMatrix`, `dmCoords`, `dmUnscaledCoords`,
  `dmEigenScaleMatrix`, `dmCoords_eq_eigenScaleMatrix_mulVec`,
  `dmUnscaledCoords_eq_eigenScaleMatrix_inv_mulVec`, `dmCoordMatrix_eq_eigenScaleMatrix_mul`,
  `dmUnscaledCoordMatrix_eq_eigenScaleMatrix_inv_mul`, `IsPosEigendecomp`,
  `IsPosEigendecomp.mul_transpose_eq`, `ddmPointCoeffs`, `ddmPointReconstruct`, `ddmReconstruct`,
  `col_ddmReconstruct_eq_ddmPointReconstruct`.

## Formalization notes

- Appendix A (`template.tex`, line 1233, `arXiv:2601.14794v1`): the proof of `\label{prop:POD}`
  writes `1_M^\top U_d = 0_d^\top` for `d = 1, \dots, r` where `r` is `\mathrm{rank}(X)` instead of
  `\mathrm{rank}(\tilde{X})`. On `X = I_2` (`Fin 2`), `1_2^\top U_2 \ne 0_2^\top`
  (`not_vecMul_onesVec_fullSVD_rankX_fin_two`), yet in-sample POD conservation still holds for all
  `d \le M` (`isMassPreserving_podRecon`) and out-of-sample conservation holds for all
  `d \le \mathrm{rank}(\tilde{X})` (`isMassPreserving_podOutOfSampleRecon`).
- Appendix C (`template.tex`, line 1344, `arXiv:2601.14794v1`): states that `T^{(a)}` is similar
  to `S = (D^{(1)})^{-1/2} K^{(1)} (D^{(1)})^{-1/2}`, omitting the `a`-superscripts on `D^{(1,a)}`
  and `K^{(1,a)}`. In general, `T^{(a)}` is similar to `S^{(a)}`
  (`dmTransitionMatrix_similar_symm`), and on `Fin 3` (`y = (0, 1, 2)`, `\epsilon_1 = 1`, `a = 1`),
  `\mathrm{tr}(T^{(1)}) \ne \mathrm{tr}(S^{(0)})`
  (`not_trace_dmTransitionMatrix_eq_symm_zero_fin_three`).
-/

public section

namespace Papers.arxiv_2601_14794

open Matrix
open scoped Matrix

/-! ## Section 1: POD/SVD Decoder and Mass Conservation (Appendix A) -/

section PodDecoder

/-- The `N × N` column-centering matrix `H = I_N - (1 / N) 1_N 1_Nᵀ`. -/
@[expose] noncomputable def centeringMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (1 / (N : ℝ)) • vecMulVec (onesVec N) (onesVec N)

/-- Definitional formula for `Papers.arxiv_2601_14794.centeringMatrix`. -/
theorem centeringMatrix_def (N : ℕ) :
    centeringMatrix N = 1 - (1 / (N : ℝ)) • vecMulVec (onesVec N) (onesVec N) := rfl

@[simp, grind =] theorem centeringMatrix_apply (N : ℕ) (i j : Fin N) :
    centeringMatrix N i j = (if i = j then 1 else 0) - 1 / (N : ℝ) := by
  simp [centeringMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The centering matrix `centeringMatrix N` is symmetric. -/
theorem isSymm_centeringMatrix (N : ℕ) : (centeringMatrix N).IsSymm := by
  ext i j; simp [eq_comm]

/-- Left multiplication of `centeringMatrix N` by `onesVec N` vanishes whenever `0 < N`. -/
theorem vecMul_onesVec_centeringMatrix {N : ℕ} (hN : 0 < N) :
    vecMul (onesVec N) (centeringMatrix N) = 0 := by
  ext j; have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [vecMul, dotProduct, Finset.sum_sub_distrib, hNne]

/-- Right multiplication of `centeringMatrix N` by `onesVec N` vanishes whenever `0 < N`. -/
theorem centeringMatrix_mulVec_onesVec {N : ℕ} (hN : 0 < N) :
    centeringMatrix N *ᵥ onesVec N = 0 := by
  rw [← (isSymm_centeringMatrix N).eq, mulVec_transpose]
  exact vecMul_onesVec_centeringMatrix hN

/-- Left multiplication of `1 - centeringMatrix N` by `onesVec N` equals `onesVec N` when
`0 < N`. -/
theorem vecMul_onesVec_one_sub_centeringMatrix {N : ℕ} (hN : 0 < N) :
    vecMul (onesVec N) (1 - centeringMatrix N) = onesVec N := by
  rw [vecMul_sub, vecMul_one, vecMul_onesVec_centeringMatrix hN, sub_zero]

/-- `centeringMatrix N` is idempotent whenever `0 < N`. -/
theorem centeringMatrix_mul_self {N : ℕ} (hN : 0 < N) :
    centeringMatrix N * centeringMatrix N = centeringMatrix N := by
  ext i j; have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Matrix.mul_apply, Finset.sum_sub_distrib, mul_sub, sub_mul, hNne]

/-- The column-centered data matrix `X~ = X * H` associated with `X : Matrix (Fin M) (Fin N) ℝ`. -/
@[expose] noncomputable def centeredDataMatrix {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  X * centeringMatrix N

/-- Definitional formula for `Papers.arxiv_2601_14794.centeredDataMatrix`. -/
theorem centeredDataMatrix_def {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) :
    centeredDataMatrix X = X * centeringMatrix N := rfl

/-- Entrywise formula for `centeredDataMatrix` as column values minus row means. -/
theorem centeredDataMatrix_apply {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (i : Fin M) (j : Fin N) :
    centeredDataMatrix X i j = X i j - (∑ k : Fin N, X i k) / (N : ℝ) := by
  rw [centeredDataMatrix_def, Matrix.mul_apply]
  simp only [centeringMatrix_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, div_eq_mul_inv, one_mul]

/-- For a mass-preserving matrix `X` with `0 < N`, every column of `centeredDataMatrix X` sums to
zero (`1_Mᵀ X~ = 0_Nᵀ`). -/
theorem vecMul_onesVec_centeredDataMatrix_eq_zero {M N : ℕ}
    {X : Matrix (Fin M) (Fin N) ℝ} (hN : 0 < N) (hX : IsMassPreserving X) :
    vecMul (onesVec M) (centeredDataMatrix X) = 0 := by
  rw [centeredDataMatrix_def, ← vecMul_vecMul, hX.vecMul_onesVec,
    vecMul_onesVec_centeringMatrix hN]

/-- The in-sample POD/SVD reconstruction `X_hat = U_d * U_dᵀ * X~ + X * (1 - H)` from a left
singular-vector matrix `U_d : Matrix (Fin M) (Fin d) ℝ`. -/
@[expose] noncomputable def podRecon {M N d : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (U_d : Matrix (Fin M) (Fin d) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  U_d * U_dᵀ * centeredDataMatrix X + X * (1 - centeringMatrix N)

/-- Definitional formula for `Papers.arxiv_2601_14794.podRecon`. -/
theorem podRecon_def {M N d : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (U_d : Matrix (Fin M) (Fin d) ℝ) :
    podRecon X U_d = U_d * U_dᵀ * centeredDataMatrix X + X * (1 - centeringMatrix N) := rfl

/-- The canonical `d`-mode POD/SVD reconstruction of `X` using the leading `d` columns of
`canonicalFullSVD (centeredDataMatrix X)`. -/
@[expose] noncomputable def canonicalPodRecon {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) (d : ℕ)
    (hd : d ≤ M) : Matrix (Fin M) (Fin N) ℝ :=
  podRecon X ((canonicalFullSVD (centeredDataMatrix X)).U.submatrix id (Fin.castLE hd))

/-- Definitional formula for `Papers.arxiv_2601_14794.canonicalPodRecon`. -/
theorem canonicalPodRecon_def {M N : ℕ} (X : Matrix (Fin M) (Fin N) ℝ) (d : ℕ) (hd : d ≤ M) :
    canonicalPodRecon X d hd =
      podRecon X ((canonicalFullSVD (centeredDataMatrix X)).U.submatrix id (Fin.castLE hd)) := rfl

/-- Every left singular vector `u_k` of `centeredDataMatrix X` corresponding to a positive singular
value (`(k : ℕ) < (centeredDataMatrix X).rank`) is orthogonal to `onesVec M`. -/
theorem vecMul_onesVec_left_singular_eq_zero_of_lt_rank {M N : ℕ}
    {X : Matrix (Fin M) (Fin N) ℝ} (hN : 0 < N) (hX : IsMassPreserving X)
    {D : FullSVD M N} (hD : D.IsFullSVD (centeredDataMatrix X))
    (k : Fin M) (hk : (k : ℕ) < (centeredDataMatrix X).rank) :
    onesVec M ⬝ᵥ (fun i ↦ D.U i k) = 0 := by
  have hk_min : (k : ℕ) < min M N := lt_of_lt_of_le hk (le_min
    (by simpa only [Fintype.card_fin] using (centeredDataMatrix X).rank_le_card_height)
    (by simpa only [Fintype.card_fin] using (centeredDataMatrix X).rank_le_card_width))
  let kMin : Fin (min M N) := ⟨k.1, hk_min⟩
  have hThin : D.toThin.IsOrderedThinSVD (centeredDataMatrix X) := hD.toOrderedThinSVD
  have hs_pos : 0 < D.s kMin := by
    change 0 < D.toThin.s kMin; rwa [hThin.singularValues_pos_iff_lt_rank]
  have hmul : centeredDataMatrix X *ᵥ (fun j ↦ D.toThin.V j kMin) =
      D.s kMin • (fun i ↦ D.U i k) := by
    have hk_eq : Fin.castLE (min_le_left M N) kMin = k := Fin.ext rfl
    simpa only [FullSVD.toThin_U, FullSVD.toThin_s, Matrix.submatrix_apply, id_eq, hk_eq] using
      hThin.1.mulVec_col_V kMin
  have hdot : D.s kMin * (onesVec M ⬝ᵥ (fun i ↦ D.U i k)) = 0 := by
    calc D.s kMin * (onesVec M ⬝ᵥ (fun i ↦ D.U i k))
        = onesVec M ⬝ᵥ (D.s kMin • (fun i ↦ D.U i k)) := by rw [dotProduct_smul, smul_eq_mul]
      _ = onesVec M ⬝ᵥ (centeredDataMatrix X *ᵥ (fun j ↦ D.toThin.V j kMin)) := by rw [hmul]
      _ = vecMul (onesVec M) (centeredDataMatrix X) ⬝ᵥ (fun j ↦ D.toThin.V j kMin) := by
            rw [dotProduct_mulVec]
      _ = 0 := by rw [vecMul_onesVec_centeredDataMatrix_eq_zero hN hX, zero_dotProduct]
  exact (mul_eq_zero.mp hdot).resolve_left hs_pos.ne'

/-- When `d ≤ (centeredDataMatrix X).rank`, the first `d` left singular vectors `U_d` satisfy
`1_Mᵀ U_d = 0_dᵀ`. -/
theorem vecMul_onesVec_pod_basis_eq_zero {M N d : ℕ}
    {X : Matrix (Fin M) (Fin N) ℝ} (hN : 0 < N) (hX : IsMassPreserving X)
    {D : FullSVD M N} (hD : D.IsFullSVD (centeredDataMatrix X))
    (hd : d ≤ (centeredDataMatrix X).rank) :
    vecMul (onesVec M)
      (D.U.submatrix id (Fin.castLE (hd.trans (centeredDataMatrix X).rank_le_height))) = 0 := by
  ext k
  have hk : ((Fin.castLE (hd.trans (centeredDataMatrix X).rank_le_height) k : Fin M) : ℕ) <
      (centeredDataMatrix X).rank := lt_of_lt_of_le k.isLt hd
  simpa only [vecMul, Matrix.submatrix_apply, id_eq, Pi.zero_apply] using
    vecMul_onesVec_left_singular_eq_zero_of_lt_rank hN hX hD _ hk

/-- **Mass conservation of the POD/SVD decoder (in-sample, all `d ≤ M`).** For any mass-preserving
`X` with `0 < N`, any full SVD `D` of `centeredDataMatrix X`, and any truncation `d ≤ M`,
`podRecon X (D.U.submatrix id (Fin.castLE hd))` is mass-preserving. -/
theorem isMassPreserving_podRecon {M N d : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hN : 0 < N) (hX : IsMassPreserving X) {D : FullSVD M N}
    (hD : D.IsFullSVD (centeredDataMatrix X)) (hd : d ≤ M) :
    IsMassPreserving (podRecon X (D.U.submatrix id (Fin.castLE hd))) := by
  let U_d : Matrix (Fin M) (Fin d) ℝ := D.U.submatrix id (Fin.castLE hd)
  rw [isMassPreserving_def, podRecon_def, vecMul_add]
  have hsecond : vecMul (onesVec M) (X * (1 - centeringMatrix N)) = onesVec N := by
    rw [← vecMul_vecMul, hX.vecMul_onesVec, vecMul_onesVec_one_sub_centeringMatrix hN]
  have hfirst : vecMul (onesVec M) (U_d * U_dᵀ * centeredDataMatrix X) = 0 := by
    have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp hD.1
    have hUtX : D.Uᵀ * centeredDataMatrix X = D.sigmaMatrix * D.Vᵀ := by
      calc D.Uᵀ * centeredDataMatrix X
          = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by rw [hD.2.2.2.2, FullSVD.eval_def]
        _ = (D.Uᵀ * D.U) * (D.sigmaMatrix * D.Vᵀ) := by simp only [Matrix.mul_assoc]
        _ = D.sigmaMatrix * D.Vᵀ := by rw [hUgram, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← vecMul_vecMul]
    ext j; simp only [vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let kM : Fin M := Fin.castLE hd k
    by_cases hk : (kM : ℕ) < (centeredDataMatrix X).rank
    · have hleft : (∑ x : Fin M, onesVec M x * U_d x k) = 0 := by
        simpa only [U_d, Matrix.submatrix_apply, id_eq, dotProduct] using
          vecMul_onesVec_left_singular_eq_zero_of_lt_rank hN hX hD kM hk
      rw [hleft, zero_mul]
    · have hrow : ∀ l : Fin N, D.sigmaMatrix kM l = 0 := fun l ↦ by
        rw [FullSVD.sigmaMatrix_apply]; split_ifs with hkl
        · have hk_min : (kM : ℕ) < min M N := Nat.lt_min.mpr ⟨kM.2, hkl ▸ l.2⟩
          let kMin : Fin (min M N) := ⟨kM.1, hk_min⟩
          have hnotpos : ¬ 0 < D.s kMin := by
            change ¬ 0 < D.toThin.s kMin
            rwa [hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank]
          exact le_antisymm (le_of_not_gt hnotpos) (hD.2.2.1 kMin)
        · rfl
      have hright : (U_dᵀ * centeredDataMatrix X) k j = 0 := by
        calc (U_dᵀ * centeredDataMatrix X) k j
            = (D.Uᵀ * centeredDataMatrix X) kM j := by simp [U_d, Matrix.mul_apply, kM]
          _ = (D.sigmaMatrix * D.Vᵀ) kM j := congrFun (congrFun hUtX kM) j
          _ = 0 := by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by rw [hrow l,
            zero_mul]
      rw [hright, mul_zero]
  rw [hfirst, hsecond, zero_add]

/-- The canonical `d`-mode POD/SVD reconstruction `canonicalPodRecon X d hd` is mass-preserving
for every `d ≤ M` whenever `X` is mass-preserving and `0 < N`. -/
theorem isMassPreserving_canonicalPodRecon {M N d : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hN : 0 < N) (hX : IsMassPreserving X) (hd : d ≤ M) :
    IsMassPreserving (canonicalPodRecon X d hd) :=
  isMassPreserving_podRecon hN hX (isFullSVD_canonicalFullSVD (centeredDataMatrix X)) hd

/-- Out-of-sample POD/SVD reconstruction of `XStar : Matrix (Fin M) (Fin L) ℝ` onto a left
singular-vector matrix `U_d : Matrix (Fin M) (Fin d) ℝ`. -/
@[expose] noncomputable def podOutOfSampleRecon {M L d : ℕ} (XStar : Matrix (Fin M) (Fin L) ℝ)
    (U_d : Matrix (Fin M) (Fin d) ℝ) : Matrix (Fin M) (Fin L) ℝ :=
  (U_d * U_dᵀ) * (XStar * centeringMatrix L) + XStar * (1 - centeringMatrix L)

/-- Definitional formula for `Papers.arxiv_2601_14794.podOutOfSampleRecon`. -/
theorem podOutOfSampleRecon_def {M L d : ℕ} (XStar : Matrix (Fin M) (Fin L) ℝ)
    (U_d : Matrix (Fin M) (Fin d) ℝ) :
    podOutOfSampleRecon XStar U_d =
      (U_d * U_dᵀ) * (XStar * centeringMatrix L) + XStar * (1 - centeringMatrix L) := rfl

/-- Out-of-sample POD/SVD reconstruction preserves mass whenever `1_Mᵀ U_d = 0_dᵀ`, `0 < L`, and
`IsMassPreserving XStar`. -/
theorem isMassPreserving_podOutOfSampleRecon_of_vecMul_onesVec {M L d : ℕ}
    {XStar : Matrix (Fin M) (Fin L) ℝ} (hL : 0 < L) (hXStar : IsMassPreserving XStar)
    {U_d : Matrix (Fin M) (Fin d) ℝ} (hU : vecMul (onesVec M) U_d = 0) :
    IsMassPreserving (podOutOfSampleRecon XStar U_d) := by
  rw [isMassPreserving_def, podOutOfSampleRecon_def, vecMul_add]
  have hfirst : vecMul (onesVec M) ((U_d * U_dᵀ) * (XStar * centeringMatrix L)) = 0 := by
    simp only [← vecMul_vecMul, hU, zero_vecMul]
  have hsecond : vecMul (onesVec M) (XStar * (1 - centeringMatrix L)) = onesVec L := by
    rw [← vecMul_vecMul, hXStar.vecMul_onesVec, vecMul_onesVec_one_sub_centeringMatrix hL]
  rw [hfirst, hsecond, zero_add]

/-- **Mass conservation of out-of-sample POD/SVD decoding** for `d ≤ (centeredDataMatrix X).rank`
whenever both `X` and `XStar` are mass-preserving with `0 < N` and `0 < L`. -/
theorem isMassPreserving_podOutOfSampleRecon {M N L d : ℕ}
    {X : Matrix (Fin M) (Fin N) ℝ} {XStar : Matrix (Fin M) (Fin L) ℝ}
    (hN : 0 < N) (hL : 0 < L) (hX : IsMassPreserving X) (hXStar : IsMassPreserving XStar)
    {D : FullSVD M N} (hD : D.IsFullSVD (centeredDataMatrix X))
    (hd : d ≤ (centeredDataMatrix X).rank) :
    IsMassPreserving (podOutOfSampleRecon XStar
      (D.U.submatrix id
        (Fin.castLE (hd.trans (centeredDataMatrix X).rank_le_height)))) :=
  isMassPreserving_podOutOfSampleRecon_of_vecMul_onesVec hL hXStar
    (vecMul_onesVec_pod_basis_eq_zero hN hX hD hd)

/-- **Rank-threshold witness (`Fin 2`):** for `X = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `X` is
mass-preserving with `X.rank = 2` and `(centeredDataMatrix X).rank = 1`, yet for every full SVD
`D` of `centeredDataMatrix X`, taking `d = 2 = X.rank` yields `vecMul (onesVec 2) D.U ≠ 0`. -/
theorem not_vecMul_onesVec_fullSVD_rankX_fin_two :
    IsMassPreserving (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      (centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 ∧
      ∀ D : FullSVD 2 2,
        D.IsFullSVD (centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)) →
        vecMul (onesVec 2) D.U ≠ 0 := by
  refine ⟨isMassPreserving_one 2, by simp, ?_, ?_⟩
  · have hcent : centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        vecMulVec (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else -1 / 2)
          (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else -1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [centeredDataMatrix_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] <;> norm_num
    have hle : (centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank ≤ 1 := by
      rw [hcent]; exact rank_vecMulVec_le _ _
    have hpos : 0 < (centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank := by
      rw [Nat.pos_iff_ne_zero]; intro hr
      have hmem : centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 1 ∈
          LinearMap.range (centeredDataMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin :=
        ⟨Pi.single 0 1, rfl⟩
      rw [Submodule.finrank_eq_zero.mp hr, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
      simp [Matrix.mulVec_single, centeredDataMatrix_apply, Fin.sum_univ_two] at h0
      norm_num at h0
    omega
  · intro D hD hzero
    have hUU : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hD.1
    have hones : onesVec 2 = 0 := by
      calc onesVec 2 = vecMul (onesVec 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) := (vecMul_one _).symm
        _ = vecMul (onesVec 2) (D.U * D.Uᵀ) := by rw [hUU]
        _ = vecMul (vecMul (onesVec 2) D.U) D.Uᵀ := (vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hzero, zero_vecMul]
    have h0 := congrFun hones 0; simp at h0

end PodDecoder

/-! ## Section 2: k-NN Decoder with Convex Interpolation (Appendix B) -/

section KnnDecoder

/-- A `K`-element subset `S : Finset (Fin N)` of latent neighbors of `yStar` minimizing the sum
of Euclidean distances `∑ j ∈ T, ‖yStar - y j‖` among all `K`-element subsets `T`. -/
@[expose] def IsKNearestNeighbors {d N : ℕ} (K : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) : Prop :=
  S.card = K ∧ ∀ T : Finset (Fin N), T.card = K → ∑ j ∈ S, ‖yStar - y j‖ ≤ ∑ j ∈ T, ‖yStar - y j‖

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsKNearestNeighbors`. -/
theorem isKNearestNeighbors_def {d N : ℕ} (K : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) :
    IsKNearestNeighbors K y yStar S ↔
      S.card = K ∧
        ∀ T : Finset (Fin N), T.card = K → ∑ j ∈ S, ‖yStar - y j‖ ≤ ∑ j ∈ T, ‖yStar - y j‖ :=
  Iff.rfl

@[simp, grind =] theorem isKNearestNeighbors_iff {d N : ℕ} {K : ℕ}
    {y : Fin N → EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin N)} :
    IsKNearestNeighbors K y yStar S ↔
      S.card = K ∧
        ∀ T : Finset (Fin N), T.card = K → ∑ j ∈ S, ‖yStar - y j‖ ≤ ∑ j ∈ T, ‖yStar - y j‖ :=
  Iff.rfl

/-- Projects the cardinality `S.card = K` from `IsKNearestNeighbors`. -/
theorem IsKNearestNeighbors.card_eq {d N K : ℕ} {y : Fin N → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Finset (Fin N)}
    (hS : IsKNearestNeighbors K y yStar S) : S.card = K := hS.1

/-- Projects the distance-sum minimality property from `IsKNearestNeighbors`. -/
theorem IsKNearestNeighbors.sum_dist_le {d N K : ℕ} {y : Fin N → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Finset (Fin N)}
    (hS : IsKNearestNeighbors K y yStar S) {T : Finset (Fin N)} (hT : T.card = K) :
    ∑ j ∈ S, ‖yStar - y j‖ ≤ ∑ j ∈ T, ‖yStar - y j‖ := hS.2 T hT

/-- Whenever `K ≤ N`, a `K`-nearest-neighbor set exists for any latent points `y` and query
`yStar`. -/
theorem exists_isKNearestNeighbors {d N K : ℕ} (hKN : K ≤ N)
    (y : Fin N → EuclideanSpace ℝ (Fin d)) (yStar : EuclideanSpace ℝ (Fin d)) :
    ∃ S : Finset (Fin N), IsKNearestNeighbors K y yStar S := by
  let C : Finset (Finset (Fin N)) := Finset.univ.powersetCard K
  have hCne : C.Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa only [Finset.card_univ, Fintype.card_fin] using hKN
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image C (fun T ↦ ∑ j ∈ T, ‖yStar - y j‖) hCne
  rw [Finset.mem_powersetCard] at hSC
  exact ⟨S, hSC.2, fun T hT ↦ hSmin T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)⟩

/-- Positive non-vacuity witness for `IsKNearestNeighbors` on `Fin 3` with `K = 2`. -/
theorem exists_isKNearestNeighbors_fin_three :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![4]]
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    IsKNearestNeighbors 2 y yStar {0, 1} := by
  intro y yStar; refine ⟨by decide, fun T hT ↦ ?_⟩
  have hcases : T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} := by revert T hT; decide
  have hd0 : ‖yStar - y 0‖ = 0 := by simp [y, yStar]
  have hd1 : ‖yStar - y 1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [y, yStar]
  have hd2 : ‖yStar - y 2‖ = 4 := by rw [EuclideanSpace.norm_eq]; simp [y, yStar]
  rcases hcases with rfl | rfl | rfl <;> simp [hd0, hd1, hd2]

/-- Negative non-tautology witness for `IsKNearestNeighbors` on `Fin 3`: `{0, 2}` is not a
2-nearest-neighbor set of `0` among `{0, 1, 4}`. -/
theorem not_isKNearestNeighbors_fin_three :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![4]]
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    ¬ IsKNearestNeighbors 2 y yStar {0, 2} := by
  intro y yStar h; have hle := h.sum_dist_le (T := {0, 1}) (by decide)
  have hd0 : ‖yStar - y 0‖ = 0 := by simp [y, yStar]
  have hd1 : ‖yStar - y 1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [y, yStar]
  have hd2 : ‖yStar - y 2‖ = 4 := by rw [EuclideanSpace.norm_eq]; simp [y, yStar]
  simp [hd0, hd1, hd2] at hle

/-- Convex-combination (standard simplex) weights `α : Fin K → ℝ`, characterized as membership in
the weight vectors of Mathlib's `Convexity.StdSimplex ℝ (Fin K)`. -/
@[expose] def IsSimplexWeights {K : ℕ} (α : Fin K → ℝ) : Prop :=
  α ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights)

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsSimplexWeights` as
`α ∈ [0, 1]^K` with `∑ k, α k = 1`. -/
theorem isSimplexWeights_def {K : ℕ} (α : Fin K → ℝ) :
    IsSimplexWeights α ↔ (∀ k, 0 ≤ α k ∧ α k ≤ 1) ∧ ∑ k : Fin K, α k = 1 := by
  rw [IsSimplexWeights, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun k ↦ ⟨h0 k, h1 ▸ Finset.single_le_sum (fun j _ ↦ h0 j)
    (Finset.mem_univ k)⟩, h1⟩, fun ⟨h01, h1⟩ ↦ ⟨fun k ↦ (h01 k).1, h1⟩⟩

@[simp, grind =] theorem isSimplexWeights_iff {K : ℕ} {α : Fin K → ℝ} :
    IsSimplexWeights α ↔ (∀ k, 0 ≤ α k ∧ α k ≤ 1) ∧ ∑ k : Fin K, α k = 1 :=
  isSimplexWeights_def α

/-- Projects `0 ≤ α k` from `IsSimplexWeights`. -/
theorem IsSimplexWeights.nonneg {K : ℕ} {α : Fin K → ℝ} (hα : IsSimplexWeights α) (k : Fin K) :
    0 ≤ α k := ((isSimplexWeights_iff.mp hα).1 k).1

/-- Projects `α k ≤ 1` from `IsSimplexWeights`. -/
theorem IsSimplexWeights.le_one {K : ℕ} {α : Fin K → ℝ} (hα : IsSimplexWeights α) (k : Fin K) :
    α k ≤ 1 := ((isSimplexWeights_iff.mp hα).1 k).2

/-- Projects `∑ k, α k = 1` from `IsSimplexWeights`. -/
theorem IsSimplexWeights.sum_eq_one {K : ℕ} {α : Fin K → ℝ} (hα : IsSimplexWeights α) :
    ∑ k : Fin K, α k = 1 := (isSimplexWeights_iff.mp hα).2

/-- Uniform weights `1 / K` lie in the standard simplex whenever `0 < K`. -/
theorem isSimplexWeights_uniform {K : ℕ} (hK : 0 < K) :
    IsSimplexWeights (fun _ : Fin K ↦ (1 : ℝ) / K) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [isSimplexWeights_iff]
  refine ⟨fun _ ↦ ⟨div_nonneg zero_le_one hKpos.le, div_le_one_of_le₀ hKge hKpos.le⟩, ?_⟩
  simp [hKpos.ne']

/-- Optimal `k`-NN convex-interpolation weights `α : Fin K → ℝ` minimizing the latent encoding
discrepancy `‖yStar - Ψ (∑ k, β k • x (S k))‖` over all simplex weights `β`. -/
@[expose] def IsKnnOptimalWeights {d M N K : ℕ} (Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin M → ℝ) (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K → Fin N)
    (α : Fin K → ℝ) : Prop :=
  IsSimplexWeights α ∧
    ∀ β : Fin K → ℝ, IsSimplexWeights β →
      ‖yStar - Ψ (∑ k, α k • x (S k))‖ ≤ ‖yStar - Ψ (∑ k, β k • x (S k))‖

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsKnnOptimalWeights`. -/
theorem isKnnOptimalWeights_def {d M N K : ℕ} (Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → Fin M → ℝ) (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K → Fin N)
    (α : Fin K → ℝ) :
    IsKnnOptimalWeights Ψ x yStar S α ↔
      IsSimplexWeights α ∧
        ∀ β : Fin K → ℝ, IsSimplexWeights β →
          ‖yStar - Ψ (∑ k, α k • x (S k))‖ ≤ ‖yStar - Ψ (∑ k, β k • x (S k))‖ := Iff.rfl

@[simp, grind =] theorem isKnnOptimalWeights_iff {d M N K : ℕ}
    {Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d)} {x : Fin N → Fin M → ℝ}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Fin K → Fin N} {α : Fin K → ℝ} :
    IsKnnOptimalWeights Ψ x yStar S α ↔
      IsSimplexWeights α ∧
        ∀ β : Fin K → ℝ, IsSimplexWeights β →
          ‖yStar - Ψ (∑ k, α k • x (S k))‖ ≤ ‖yStar - Ψ (∑ k, β k • x (S k))‖ := Iff.rfl

/-- Projects `IsSimplexWeights α` from `IsKnnOptimalWeights`. -/
theorem IsKnnOptimalWeights.isSimplexWeights {d M N K : ℕ}
    {Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d)} {x : Fin N → Fin M → ℝ}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Fin K → Fin N} {α : Fin K → ℝ}
    (h : IsKnnOptimalWeights Ψ x yStar S α) : IsSimplexWeights α := h.1

/-- Projects optimality over simplex weights from `IsKnnOptimalWeights`. -/
theorem IsKnnOptimalWeights.le_of_isSimplexWeights {d M N K : ℕ}
    {Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d)} {x : Fin N → Fin M → ℝ}
    {yStar : EuclideanSpace ℝ (Fin d)} {S : Fin K → Fin N} {α : Fin K → ℝ}
    (h : IsKnnOptimalWeights Ψ x yStar S α) {β : Fin K → ℝ} (hβ : IsSimplexWeights β) :
    ‖yStar - Ψ (∑ k, α k • x (S k))‖ ≤ ‖yStar - Ψ (∑ k, β k • x (S k))‖ := h.2 β hβ

/-- Existence of optimal `k`-NN convex-interpolation weights whenever `0 < K` and the encoder
`Ψ` is continuous, by compactness of `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem exists_isKnnOptimalWeights {d M N K : ℕ} (hK : 0 < K)
    {Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d)} (hΨ : Continuous Ψ)
    (x : Fin N → Fin M → ℝ) (yStar : EuclideanSpace ℝ (Fin d)) (S : Fin K → Fin N) :
    ∃ α : Fin K → ℝ, IsKnnOptimalWeights Ψ x yStar S α := by
  let simpSet : Set (Fin K → ℝ) := {β | IsSimplexWeights β}
  have hcompact : IsCompact simpSet := by
    change IsCompact (Set.range fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights)
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous
  have hne : simpSet.Nonempty := ⟨_, isSimplexWeights_uniform hK⟩
  have hcont : ContinuousOn (fun β : Fin K → ℝ ↦ ‖yStar - Ψ (∑ k, β k • x (S k))‖) simpSet :=
    Continuous.continuousOn (continuous_norm.comp (continuous_const.sub (hΨ.comp (by fun_prop))))
  obtain ⟨α, hαmem, hαmin⟩ := hcompact.exists_isMinOn hne hcont
  exact ⟨α, hαmem, fun β hβ ↦ hαmin hβ⟩

/-- Concrete non-degenerate witness for `IsKnnOptimalWeights` on `Fin 2` with mass-preserving data
vectors. -/
theorem exists_isKnnOptimalWeights_fin_two :
    let Ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1) := fun v ↦ WithLp.toLp 2 ![v 0]
    let x : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ i, IsVecMassPreserving (x i)) ∧ IsKnnOptimalWeights Ψ x yStar id α := by
  intro Ψ x yStar α; refine ⟨fun i ↦ ?_, ?_, fun β _ ↦ ?_⟩
  · fin_cases i <;> simp [isVecMassPreserving_iff, x, Fin.sum_univ_two]
  · rw [isSimplexWeights_iff]; refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [α] <;> norm_num
    · simp [α, Fin.sum_univ_two]; norm_num
  · have hzero : Ψ (∑ k : Fin 2, α k • x (id k)) = yStar := by
      ext i; fin_cases i; simp [Ψ, α, x, yStar, Fin.sum_univ_two]
    rw [hzero, sub_self, norm_zero]; exact norm_nonneg _

/-- The `k`-NN decoder reconstruction `x^* = ∑ k, α k • x (S k)` as a linear combination of the
`K` selected ambient points. -/
@[expose] def knnReconstruct {M N K : ℕ} (x : Fin N → Fin M → ℝ) (S : Fin K → Fin N)
    (α : Fin K → ℝ) : Fin M → ℝ :=
  fun i ↦ ∑ k : Fin K, α k * x (S k) i

/-- Definitional formula for `Papers.arxiv_2601_14794.knnReconstruct`. -/
theorem knnReconstruct_def {M N K : ℕ} (x : Fin N → Fin M → ℝ) (S : Fin K → Fin N)
    (α : Fin K → ℝ) :
    knnReconstruct x S α = fun i ↦ ∑ k : Fin K, α k * x (S k) i := rfl

@[simp, grind =] theorem knnReconstruct_apply {M N K : ℕ} (x : Fin N → Fin M → ℝ)
    (S : Fin K → Fin N) (α : Fin K → ℝ) (i : Fin M) :
    knnReconstruct x S α i = ∑ k : Fin K, α k * x (S k) i := rfl

/-- Vector-sum form `knnReconstruct x S α = ∑ k, α k • x (S k)`. -/
theorem knnReconstruct_eq_sum_smul {M N K : ℕ} (x : Fin N → Fin M → ℝ) (S : Fin K → Fin N)
    (α : Fin K → ℝ) :
    knnReconstruct x S α = ∑ k : Fin K, α k • x (S k) := by
  ext i; simp [knnReconstruct_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Mass conservation of the `k`-NN decoder.** Whenever each data point `x i` is mass-preserving
and `∑ k, α k = 1`, the reconstructed field `knnReconstruct x S α` is mass-preserving. -/
theorem isVecMassPreserving_knnReconstruct {M N K : ℕ} {x : Fin N → Fin M → ℝ}
    (hx : ∀ i, IsVecMassPreserving (x i)) (S : Fin K → Fin N) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) :
    IsVecMassPreserving (knnReconstruct x S α) := by
  rw [isVecMassPreserving_iff]
  calc ∑ i : Fin M, knnReconstruct x S α i
      = ∑ i : Fin M, ∑ k : Fin K, α k * x (S k) i := rfl
    _ = ∑ k : Fin K, ∑ i : Fin M, α k * x (S k) i := Finset.sum_comm
    _ = ∑ k : Fin K, α k * (∑ i : Fin M, x (S k) i) := by simp_rw [← Finset.mul_sum]
    _ = ∑ k : Fin K, α k * 1 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [isVecMassPreserving_iff.mp (hx (S k))]
    _ = 1 := by simpa only [mul_one] using hα

/-- Mass conservation of `knnReconstruct` for simplex weights `IsSimplexWeights α`. -/
theorem isVecMassPreserving_knnReconstruct_of_isSimplexWeights {M N K : ℕ}
    {x : Fin N → Fin M → ℝ} (hx : ∀ i, IsVecMassPreserving (x i)) (S : Fin K → Fin N)
    {α : Fin K → ℝ} (hα : IsSimplexWeights α) :
    IsVecMassPreserving (knnReconstruct x S α) :=
  isVecMassPreserving_knnReconstruct hx S hα.sum_eq_one

/-- Mass conservation of `knnReconstruct` for optimal `k`-NN weights `IsKnnOptimalWeights`. -/
theorem isVecMassPreserving_knnReconstruct_of_isKnnOptimalWeights {d M N K : ℕ}
    {Ψ : (Fin M → ℝ) → EuclideanSpace ℝ (Fin d)} {x : Fin N → Fin M → ℝ}
    (hx : ∀ i, IsVecMassPreserving (x i)) {yStar : EuclideanSpace ℝ (Fin d)} {S : Fin K → Fin N}
    {α : Fin K → ℝ} (hα : IsKnnOptimalWeights Ψ x yStar S α) :
    IsVecMassPreserving (knnReconstruct x S α) :=
  isVecMassPreserving_knnReconstruct hx S hα.isSimplexWeights.sum_eq_one

end KnnDecoder

/-! ## Section 3: Double Diffusion Maps (DDM/GH) Decoder (Section 3.3 & Appendix C) -/

section DdmDecoder

/-- Cross Gaussian kernel matrix `K*_{lj} = exp (-‖zStar l - z j‖^2 / ε^2)` between out-of-sample
points `zStar : Fin L → EuclideanSpace ℝ (Fin m)` and training points `z`. -/
@[expose] noncomputable def gaussianCrossKernelMatrix {m L N : ℕ}
    (zStar : Fin L → EuclideanSpace ℝ (Fin m)) (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : Matrix (Fin L) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-‖zStar i - z j‖ ^ 2 / ε ^ 2)

/-- Definitional formula for `Papers.arxiv_2601_14794.gaussianCrossKernelMatrix`. -/
theorem gaussianCrossKernelMatrix_def {m L N : ℕ}
    (zStar : Fin L → EuclideanSpace ℝ (Fin m)) (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) :
    gaussianCrossKernelMatrix zStar z ε =
      Matrix.of fun i j ↦ Real.exp (-‖zStar i - z j‖ ^ 2 / ε ^ 2) := rfl

@[simp, grind =] theorem gaussianCrossKernelMatrix_apply {m L N : ℕ}
    (zStar : Fin L → EuclideanSpace ℝ (Fin m)) (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (i : Fin L) (j : Fin N) :
    gaussianCrossKernelMatrix zStar z ε i j = Real.exp (-‖zStar i - z j‖ ^ 2 / ε ^ 2) := rfl

/-- Every entry of `gaussianCrossKernelMatrix` is strictly positive. -/
theorem gaussianCrossKernelMatrix_pos {m L N : ℕ}
    (zStar : Fin L → EuclideanSpace ℝ (Fin m)) (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (i : Fin L) (j : Fin N) :
    0 < gaussianCrossKernelMatrix zStar z ε i j := Real.exp_pos _

/-- Every entry of `gaussianCrossKernelMatrix` is nonnegative. -/
theorem gaussianCrossKernelMatrix_nonneg {m L N : ℕ}
    (zStar : Fin L → EuclideanSpace ℝ (Fin m)) (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (i : Fin L) (j : Fin N) :
    0 ≤ gaussianCrossKernelMatrix zStar z ε i j :=
  (gaussianCrossKernelMatrix_pos zStar z ε i j).le

/-- Pairwise Gaussian kernel matrix `K_{ij} = exp (-‖z i - z j‖^2 / ε^2)`. -/
@[expose] noncomputable def gaussianKernelMatrix {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-‖z i - z j‖ ^ 2 / ε ^ 2)

/-- Definitional formula for `Papers.arxiv_2601_14794.gaussianKernelMatrix`. -/
theorem gaussianKernelMatrix_def {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    gaussianKernelMatrix z ε = Matrix.of fun i j ↦ Real.exp (-‖z i - z j‖ ^ 2 / ε ^ 2) := rfl

@[simp, grind =] theorem gaussianKernelMatrix_apply {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) (i j : Fin N) :
    gaussianKernelMatrix z ε i j = Real.exp (-‖z i - z j‖ ^ 2 / ε ^ 2) := rfl

/-- `gaussianKernelMatrix z ε` coincides with `gaussianCrossKernelMatrix z z ε`. -/
theorem gaussianKernelMatrix_eq_cross {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    gaussianKernelMatrix z ε = gaussianCrossKernelMatrix z z ε := rfl

/-- The Gaussian kernel matrix `gaussianKernelMatrix z ε` is symmetric. -/
theorem isSymm_gaussianKernelMatrix {m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    (gaussianKernelMatrix z ε).IsSymm := by
  ext i j; simp [norm_sub_rev]

/-- The Gaussian kernel matrix `gaussianKernelMatrix z ε` is Hermitian. -/
theorem isHermitian_gaussianKernelMatrix {m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : (gaussianKernelMatrix z ε).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_gaussianKernelMatrix z ε)

/-- Every entry of `gaussianKernelMatrix z ε` is strictly positive. -/
theorem gaussianKernelMatrix_pos {m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (i j : Fin N) : 0 < gaussianKernelMatrix z ε i j := Real.exp_pos _

/-- Every diagonal entry of `gaussianKernelMatrix z ε` equals `1`. -/
@[grind =] theorem gaussianKernelMatrix_diag {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε : ℝ) (i : Fin N) :
    gaussianKernelMatrix z ε i i = 1 := by simp

/-- Row sums `d_i = ∑ j, K_{ij}` forming the diagonal degree matrix `D = diag (dmRowSums K)`. -/
abbrev dmRowSums {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  Matrix.kernelRowSums K

/-- Definitional formula for `Papers.arxiv_2601_14794.dmRowSums`. -/
theorem dmRowSums_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    dmRowSums K = fun i ↦ ∑ j : Fin N, K i j :=
  Matrix.kernelRowSums_def K

@[simp, grind =] theorem dmRowSums_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    dmRowSums K i = ∑ j : Fin N, K i j :=
  Matrix.kernelRowSums_apply K i

/-- Every row sum of `gaussianKernelMatrix z ε` is strictly positive. -/
theorem dmRowSums_gaussianKernelMatrix_pos {m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (i : Fin N) : 0 < dmRowSums (gaussianKernelMatrix z ε) i :=
  Finset.sum_pos (fun j _ ↦ gaussianKernelMatrix_pos z ε i j) ⟨i, Finset.mem_univ i⟩

/-- The `a`-normalized Diffusion Maps kernel `K^{(1,a)} = D^{-a} * K * D^{-a}`. -/
noncomputable abbrev dmAlphaKernel {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.alphaNormalizedKernel K a

/-- Definitional formula for `Papers.arxiv_2601_14794.dmAlphaKernel`. -/
theorem dmAlphaKernel_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    dmAlphaKernel K a =
      Matrix.of fun i j ↦ K i j / ((dmRowSums K i) ^ a * (dmRowSums K j) ^ a) :=
  Matrix.alphaNormalizedKernel_def K a

@[simp, grind =] theorem dmAlphaKernel_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (i j : Fin N) :
    dmAlphaKernel K a i j = K i j / ((dmRowSums K i) ^ a * (dmRowSums K j) ^ a) :=
  Matrix.alphaNormalizedKernel_apply K a i j

/-- Diagonal-product form `K^{(1,a)} = D^{-a} K D^{-a}` when all row sums of `K` are
nonnegative. -/
theorem dmAlphaKernel_eq_diagonal_mul_of_nonneg {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (a : ℝ)
    (hnn : ∀ i, 0 ≤ dmRowSums K i) :
    dmAlphaKernel K a =
      diagonal (fun i ↦ (dmRowSums K i) ^ (-a)) * K *
        diagonal (fun j ↦ (dmRowSums K j) ^ (-a)) := by
  ext i j
  rw [dmAlphaKernel_apply]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Real.rpow_neg (hnn _), div_eq_mul_inv,
    mul_inv]
  ring

/-- At `a = 0`, `dmAlphaKernel K 0 = K`. -/
@[grind =] theorem dmAlphaKernel_zero {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    dmAlphaKernel K 0 = K :=
  Matrix.alphaNormalizedKernel_zero K

/-- If `K` is symmetric, then `dmAlphaKernel K a` is symmetric for every `a : ℝ`. -/
theorem isSymm_dmAlphaKernel {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm) (a : ℝ) :
    (dmAlphaKernel K a).IsSymm :=
  Matrix.isSymm_alphaNormalizedKernel hK a

/-- If `K` is positive semidefinite, then `dmAlphaKernel K a` is positive semidefinite. -/
theorem posSemidef_dmAlphaKernel {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    (a : ℝ) : (dmAlphaKernel K a).PosSemidef :=
  Matrix.posSemidef_alphaNormalizedKernel hK a

/-- If `K` has nonnegative entries and strictly positive row sums, then `dmAlphaKernel K a` has
strictly positive row sums for every `a : ℝ`. -/
theorem dmRowSums_dmAlphaKernel_pos {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i, 0 < dmRowSums K i) (a : ℝ) (i : Fin N) :
    0 < dmRowSums (dmAlphaKernel K a) i :=
  Matrix.kernelRowSums_alphaNormalizedKernel_pos hnn hpos a i

/-- The Markov `a`-normalized Diffusion Maps transition matrix
`T^{(a)} = (D^{(1,a)})^{-1} * K^{(1,a)}`. -/
noncomputable abbrev dmTransitionMatrix {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diffusionTransitionMatrix K a

/-- Definitional formula for `Papers.arxiv_2601_14794.dmTransitionMatrix`. -/
theorem dmTransitionMatrix_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    dmTransitionMatrix K a =
      diagonal (fun i ↦ (dmRowSums (dmAlphaKernel K a) i)⁻¹) * dmAlphaKernel K a := by
  ext i j
  rw [dmTransitionMatrix, dmAlphaKernel, dmRowSums, Matrix.diffusionTransitionMatrix_apply,
    Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]

@[grind =] theorem dmTransitionMatrix_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (i j : Fin N) :
    dmTransitionMatrix K a i j = (dmRowSums (dmAlphaKernel K a) i)⁻¹ * dmAlphaKernel K a i j := by
  have h := congrFun (congrFun (dmTransitionMatrix_def K a) i) j
  simpa only [Matrix.diagonal_mul] using h

/-- The Markov transition matrix `dmTransitionMatrix K a` has right eigenvector `onesVec N` with
eigenvalue `1` (`T^{(a)} *ᵥ 1_N = 1_N`) whenever all row sums of `dmAlphaKernel K a` are positive.
-/
theorem dmTransitionMatrix_mulVec_onesVec {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {a : ℝ}
    (hpos : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    dmTransitionMatrix K a *ᵥ onesVec N = onesVec N :=
  Matrix.diffusionTransitionMatrix_mulVec_one K a fun i ↦ (hpos i).ne'

/-- For any Gaussian kernel matrix `gaussianKernelMatrix z ε`, the Markov transition matrix
satisfies `T^{(a)} *ᵥ 1_N = 1_N` unconditionally. -/
theorem dmTransitionMatrix_gaussianKernelMatrix_mulVec_onesVec {m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) :
    dmTransitionMatrix (gaussianKernelMatrix z ε) a *ᵥ onesVec N = onesVec N :=
  dmTransitionMatrix_mulVec_onesVec
    (dmRowSums_dmAlphaKernel_pos (fun i j ↦ (gaussianKernelMatrix_pos z ε i j).le)
      (dmRowSums_gaussianKernelMatrix_pos z ε) a)

/-- The symmetric normalized matrix `S^{(a)} = (D^{(1,a)})^{-1/2} * K^{(1,a)} * (D^{(1,a)})^{-1/2}`
similar to `T^{(a)}`. -/
noncomputable abbrev dmNormalizedSymmMatrix {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diffusionNormalizedSymmMatrix K a

private theorem inv_sqrt_eq_rpow_neg_half (x : ℝ) : (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow]

/-- Definitional formula for `Papers.arxiv_2601_14794.dmNormalizedSymmMatrix`. -/
theorem dmNormalizedSymmMatrix_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    dmNormalizedSymmMatrix K a =
      diagonal (fun i ↦ (dmRowSums (dmAlphaKernel K a) i) ^ (-(1 / 2 : ℝ))) *
        dmAlphaKernel K a *
        diagonal (fun j ↦ (dmRowSums (dmAlphaKernel K a) j) ^ (-(1 / 2 : ℝ))) := by
  ext i j
  rw [dmNormalizedSymmMatrix, dmAlphaKernel, dmRowSums,
    Matrix.diffusionNormalizedSymmMatrix_apply]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv, mul_inv,
    inv_sqrt_eq_rpow_neg_half]
  ring

@[grind =] theorem dmNormalizedSymmMatrix_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (a : ℝ) (i j : Fin N) :
    dmNormalizedSymmMatrix K a i j =
      (dmRowSums (dmAlphaKernel K a) i) ^ (-(1 / 2 : ℝ)) *
        dmAlphaKernel K a i j *
        (dmRowSums (dmAlphaKernel K a) j) ^ (-(1 / 2 : ℝ)) := by
  have h := congrFun (congrFun (dmNormalizedSymmMatrix_def K a) i) j
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using h

/-- If `K` is symmetric, then `dmNormalizedSymmMatrix K a` is symmetric for every `a : ℝ`. -/
theorem isSymm_dmNormalizedSymmMatrix {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm)
    (a : ℝ) : (dmNormalizedSymmMatrix K a).IsSymm :=
  Matrix.isSymm_diffusionNormalizedSymmMatrix hK a

/-- If `K` is positive semidefinite, then `dmNormalizedSymmMatrix K a` is positive semidefinite. -/
theorem posSemidef_dmNormalizedSymmMatrix {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (a : ℝ) : (dmNormalizedSymmMatrix K a).PosSemidef :=
  Matrix.posSemidef_diffusionNormalizedSymmMatrix hK a

/-- **Exact similarity between `T^{(a)}` and `S^{(a)}`:** whenever all row sums of
`dmAlphaKernel K a` are positive, `(D^{(1,a)})^{1/2} * T^{(a)} * (D^{(1,a)})^{-1/2} = S^{(a)}`. -/
theorem dmTransitionMatrix_similar_symm {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {a : ℝ}
    (hpos : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    diagonal (fun i ↦ (dmRowSums (dmAlphaKernel K a) i) ^ (1 / 2 : ℝ)) *
      dmTransitionMatrix K a *
      diagonal (fun i ↦ (dmRowSums (dmAlphaKernel K a) i) ^ (-(1 / 2 : ℝ))) =
    dmNormalizedSymmMatrix K a := by
  have hsim := Matrix.diffusionTransitionMatrix_similar_symm K a hpos
  ext i j
  have hij := congrFun (congrFun hsim i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  rw [dmTransitionMatrix, dmNormalizedSymmMatrix, dmAlphaKernel, dmRowSums, hij]
  simp only [← Real.sqrt_eq_rpow, ← inv_sqrt_eq_rpow_neg_half]
  have h1 : Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i) *
      (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne'
  have h2 : Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j) *
      (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos j)).ne'
  calc Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i) *
        ((Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i))⁻¹ *
          Matrix.diffusionNormalizedSymmMatrix K a i j *
          Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j)) *
        (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j))⁻¹
      = (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i) *
          (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) i))⁻¹) *
          Matrix.diffusionNormalizedSymmMatrix K a i j *
          (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j) *
          (Real.sqrt (Matrix.kernelRowSums (Matrix.alphaNormalizedKernel K a) j))⁻¹) := by ring
    _ = Matrix.diffusionNormalizedSymmMatrix K a i j := by rw [h1, h2, one_mul, mul_one]

/-- Trace equality `(dmTransitionMatrix K a).trace = (dmNormalizedSymmMatrix K a).trace` when all
row sums of `dmAlphaKernel K a` are positive. -/
theorem trace_dmTransitionMatrix_eq_trace_dmNormalizedSymmMatrix {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} {a : ℝ}
    (hpos : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    (dmTransitionMatrix K a).trace = (dmNormalizedSymmMatrix K a).trace :=
  Matrix.trace_diffusionTransitionMatrix_eq_symm K a hpos

/-- **Trace separation witness (`Fin 3`):** on `y = (0, 1, 2) ⊂ ℝ^1` with `ε = 1` and `a = 1`,
`(dmTransitionMatrix K 1).trace ≠ (dmNormalizedSymmMatrix K 0).trace`, showing that `T^{(1)}` is
not similar to the `a = 0` symmetric matrix `(D^{(1)})^{-1/2} K^{(1)} (D^{(1)})^{-1/2}`. -/
theorem not_trace_dmTransitionMatrix_eq_symm_zero_fin_three :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
    let K : Matrix (Fin 3) (Fin 3) ℝ := gaussianKernelMatrix y 1
    (dmTransitionMatrix K 1).trace ≠ (dmNormalizedSymmMatrix K 0).trace := by
  intro y K htr
  set p : ℝ := Real.exp (-1)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsymm : K.IsSymm := isSymm_gaussianKernelMatrix y 1
  have hK01 : K 0 1 = p := by
    simp only [K, gaussianKernelMatrix_apply, y, p, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp
  have hK10 : K 1 0 = p := by rw [hsymm.apply 0 1, hK01]
  have hK12 : K 1 2 = p := by
    simp only [K, gaussianKernelMatrix_apply, y, p, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
  have hK21 : K 2 1 = p := by rw [hsymm.apply 1 2, hK12]
  have hK02 : K 0 2 = p ^ 4 := by
    have h4 : (Real.exp (-1)) ^ 4 = Real.exp (-4) := by rw [← Real.exp_nat_mul]; norm_num
    simp only [K, gaussianKernelMatrix_apply, y, p, h4, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
  have hK20 : K 2 0 = p ^ 4 := by rw [hsymm.apply 0 2, hK02]
  have hK00 : K 0 0 = 1 := gaussianKernelMatrix_diag y 1 0
  have hK11 : K 1 1 = 1 := gaussianKernelMatrix_diag y 1 1
  have hK22 : K 2 2 = 1 := gaussianKernelMatrix_diag y 1 2
  set d0 : ℝ := 1 + p + p ^ 4
  set d1 : ℝ := 1 + 2 * p
  have hd0_pos : 0 < d0 := by positivity
  have hd1_pos : 0 < d1 := by positivity
  have hr0 : dmRowSums K 0 = d0 := by rw [dmRowSums_apply, Fin.sum_univ_three, hK00, hK01, hK02]
  have hr1 : dmRowSums K 1 = d1 := by
    rw [dmRowSums_apply, Fin.sum_univ_three, hK10, hK11, hK12]; ring
  have hr2 : dmRowSums K 2 = d0 := by
    rw [dmRowSums_apply, Fin.sum_univ_three, hK20, hK21, hK22]; ring
  have hS0 : (dmNormalizedSymmMatrix K 0).trace = 2 / d0 + 1 / d1 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Fin.sum_univ_three]
    change dmNormalizedSymmMatrix K 0 0 0 + dmNormalizedSymmMatrix K 0 1 1 +
      dmNormalizedSymmMatrix K 0 2 2 = 2 / d0 + 1 / d1
    simp only [dmNormalizedSymmMatrix_apply, dmAlphaKernel_zero, hr0, hr1, hr2,
      hK00, hK11, hK22, mul_one]
    have hinv : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = 1 / x := fun x hx ↦ by
      rw [← Real.rpow_add hx]; norm_num; rw [Real.rpow_neg_one, ← one_div]
    rw [hinv d0 hd0_pos, hinv d1 hd1_pos]; ring
  set A : ℝ := (1 + p ^ 4) * d1 + p * d0
  set B : ℝ := 2 * p * d1 + d0
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hrow1_0 : dmRowSums (dmAlphaKernel K 1) 0 = A / (d0 ^ 2 * d1) := by
    rw [dmRowSums_apply, Fin.sum_univ_three, dmAlphaKernel_apply, dmAlphaKernel_apply,
      dmAlphaKernel_apply, hr0, hr1, hr2, hK00, hK01, hK02]
    simp_rw [Real.rpow_one]; field_simp [hd0_pos.ne', hd1_pos.ne']; simp only [A]; ring
  have hrow1_2 : dmRowSums (dmAlphaKernel K 1) 2 = A / (d0 ^ 2 * d1) := by
    rw [dmRowSums_apply, Fin.sum_univ_three, dmAlphaKernel_apply, dmAlphaKernel_apply,
      dmAlphaKernel_apply, hr0, hr1, hr2, hK20, hK21, hK22]
    simp_rw [Real.rpow_one]; field_simp [hd0_pos.ne', hd1_pos.ne']; simp only [A]; ring
  have hrow1_1 : dmRowSums (dmAlphaKernel K 1) 1 = B / (d0 * d1 ^ 2) := by
    rw [dmRowSums_apply, Fin.sum_univ_three, dmAlphaKernel_apply, dmAlphaKernel_apply,
      dmAlphaKernel_apply, hr0, hr1, hr2, hK10, hK11, hK12]
    simp_rw [Real.rpow_one]; field_simp [hd0_pos.ne', hd1_pos.ne']; simp only [B]; ring
  have hT1 : (dmTransitionMatrix K 1).trace = 2 * d1 / A + d0 / B := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Fin.sum_univ_three]
    change dmTransitionMatrix K 1 0 0 + dmTransitionMatrix K 1 1 1 +
      dmTransitionMatrix K 1 2 2 = 2 * d1 / A + d0 / B
    rw [dmTransitionMatrix_apply, dmTransitionMatrix_apply, dmTransitionMatrix_apply,
      hrow1_0, hrow1_1, hrow1_2, dmAlphaKernel_apply, dmAlphaKernel_apply, dmAlphaKernel_apply,
      hr0, hr1, hr2, hK00, hK11, hK22]
    simp_rw [Real.rpow_one]
    field_simp [hd0_pos.ne', hd1_pos.ne', hA_pos.ne', hB_pos.ne']; ring
  rw [hT1, hS0] at htr
  have hnum_zero : (2 * d1 / A + d0 / B) - (2 / d0 + 1 / d1) = 0 := sub_eq_zero.mpr htr
  have hnum_eq : ((2 * d1 / A + d0 / B) - (2 / d0 + 1 / d1)) * (d0 * d1 * A * B) =
      2 * p ^ 2 * (1 - p ^ 3) * (p * (2 * d1 ^ 2 - d0 ^ 2 - p ^ 3 * d0 * d1)) := by
    field_simp [hd0_pos.ne', hd1_pos.ne', hA_pos.ne', hB_pos.ne']
    simp only [A, B, d0, d1]; ring
  have hpos_num : 0 < 2 * p ^ 2 * (1 - p ^ 3) * (p * (2 * d1 ^ 2 - d0 ^ 2 - p ^ 3 * d0 * d1)) := by
    have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp_pos.le hp_lt (by norm_num)
    have hp4 : p ^ 4 < p := by nlinarith only [hp_pos, hp3]
    have hd0_lt_d1 : d0 < d1 := by change 1 + p + p ^ 4 < 1 + 2 * p; linarith only [hp4]
    have hd0sq : d0 ^ 2 < d1 ^ 2 := by nlinarith only [hd0_pos, hd0_lt_d1]
    have hcross : p ^ 3 * d0 * d1 < d1 ^ 2 := by nlinarith only [hd0_pos, hd1_pos, hp3, hd0_lt_d1]
    have hinner : 0 < 2 * d1 ^ 2 - d0 ^ 2 - p ^ 3 * d0 * d1 := by linarith only [hd0sq, hcross]
    positivity
  rw [hnum_zero, zero_mul] at hnum_eq
  exact hpos_num.ne' hnum_eq.symm

/-- Corollary of `not_trace_dmTransitionMatrix_eq_symm_zero_fin_three`: on the same `Fin 3`
Gaussian kernel, `dmTransitionMatrix K 1` is not similar to `dmNormalizedSymmMatrix K 0`. -/
theorem not_similar_dmTransitionMatrix_symm_zero_fin_three :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
    let K : Matrix (Fin 3) (Fin 3) ℝ := gaussianKernelMatrix y 1
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit P ∧ P * dmTransitionMatrix K 1 * P⁻¹ = dmNormalizedSymmMatrix K 0 := by
  intro y K ⟨P, hP, hsim⟩
  apply not_trace_dmTransitionMatrix_eq_symm_zero_fin_three
  change (dmTransitionMatrix K 1).trace = (dmNormalizedSymmMatrix K 0).trace
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc (dmTransitionMatrix K 1).trace
      = ((P⁻¹ * P) * dmTransitionMatrix K 1).trace := by
          rw [Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul]
    _ = (P * dmTransitionMatrix K 1 * P⁻¹).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (dmNormalizedSymmMatrix K 0).trace := by rw [hsim]

/-- Biorthonormal left-right spectral decomposition of the Markov transition matrix
`T^{(a)} = ∑ i, ξ_i v_i u_iᵀ` with `⟨u_i, v_j⟩ = δ_{ij}` (`template.tex`, lines 1346–1348). -/
theorem exists_biorthonormal_eigendecomp_dmTransitionMatrix {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm) (a : ℝ)
    (hd : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (dmTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, dmTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      dmTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i) :=
  Matrix.exists_biorthonormal_eigendecomp_diffusionTransitionMatrix hK a hd

/-- For a positive semidefinite kernel `K`, all eigenvalues in the biorthonormal spectral
decomposition of `T^{(a)}` are nonnegative. -/
theorem exists_biorthonormal_eigendecomp_dmTransitionMatrix_of_posSemidef {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) (a : ℝ)
    (hd : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (dmTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, dmTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      (dmTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i)) ∧
      (∀ i, 0 ≤ ξ i) :=
  Matrix.exists_biorthonormal_eigendecomp_diffusionTransitionMatrix_of_posSemidef hK a hd

/-- For a positive definite kernel `K`, all eigenvalues in the biorthonormal spectral
decomposition of `T^{(a)}` are strictly positive. -/
theorem exists_biorthonormal_eigendecomp_dmTransitionMatrix_of_posDef {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) (a : ℝ)
    (hd : ∀ i, 0 < dmRowSums (dmAlphaKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (dmTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, dmTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      (dmTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i)) ∧
      (∀ i, 0 < ξ i) :=
  Matrix.exists_biorthonormal_eigendecomp_diffusionTransitionMatrix_of_posDef hK a hd

/-- Diffusion Maps coordinates `y_i = (ξ_1 v_{1i}, …, ξ_d v_{di})ᵀ ∈ ℝ^d`
(`\label{eq:DMcoords}`, `template.tex`, lines 1350–1351). -/
@[expose] noncomputable def dmCoords {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ ξ k * v k i)

/-- Definitional formula for `Papers.arxiv_2601_14794.dmCoords`. -/
theorem dmCoords_def {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ) (i : Fin N) :
    dmCoords ξ v i = WithLp.toLp 2 (fun k : Fin d ↦ ξ k * v k i) := rfl

@[simp, grind =] theorem dmCoords_apply {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ)
    (i : Fin N) (k : Fin d) : dmCoords ξ v i k = ξ k * v k i := rfl

/-- Unscaled DM eigenvector coordinates `z_i = (v_{1i}, …, v_{di})ᵀ ∈ ℝ^d`
(Remark C.1, `template.tex`, lines 1439–1442). -/
@[expose] noncomputable def dmUnscaledCoords {N d : ℕ} (v : Fin d → Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ v k i)

/-- Definitional formula for `Papers.arxiv_2601_14794.dmUnscaledCoords`. -/
theorem dmUnscaledCoords_def {N d : ℕ} (v : Fin d → Fin N → ℝ) (i : Fin N) :
    dmUnscaledCoords v i = WithLp.toLp 2 (fun k : Fin d ↦ v k i) := rfl

@[simp, grind =] theorem dmUnscaledCoords_apply {N d : ℕ} (v : Fin d → Fin N → ℝ) (i : Fin N)
    (k : Fin d) : dmUnscaledCoords v i k = v k i := rfl

/-- Diagonal eigenvalue scaling matrix `Ξ_d = diag (ξ_1, …, ξ_d)` relating DM coordinates and
unscaled eigenvector coordinates (Remark C.1, `template.tex`, line 1443). -/
@[expose] def dmEigenScaleMatrix {d : ℕ} (ξ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := diagonal ξ

/-- Definitional formula for `Papers.arxiv_2601_14794.dmEigenScaleMatrix`. -/
theorem dmEigenScaleMatrix_def {d : ℕ} (ξ : Fin d → ℝ) : dmEigenScaleMatrix ξ = diagonal ξ := rfl

@[simp, grind =] theorem dmEigenScaleMatrix_apply {d : ℕ} (ξ : Fin d → ℝ) (k l : Fin d) :
    dmEigenScaleMatrix ξ k l = if k = l then ξ k else 0 := by
  simp [dmEigenScaleMatrix_def, diagonal_apply]

/-- DM embedding data matrix `Y = [y_1, …, y_N] ∈ ℝ^{d × N}` (`template.tex`, line 1357). -/
@[expose] noncomputable def dmCoordMatrix {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ) :
    Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun k i ↦ dmCoords ξ v i k

/-- Definitional formula for `Papers.arxiv_2601_14794.dmCoordMatrix`. -/
theorem dmCoordMatrix_def {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ) :
    dmCoordMatrix ξ v = Matrix.of fun k i ↦ dmCoords ξ v i k := rfl

@[simp, grind =] theorem dmCoordMatrix_apply {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ)
    (k : Fin d) (i : Fin N) : dmCoordMatrix ξ v k i = ξ k * v k i := rfl

/-- Unscaled DM eigenvector matrix `Z = [z_1, …, z_N] ∈ ℝ^{d × N}`
(Remark C.1, `template.tex`, line 1443). -/
@[expose] noncomputable def dmUnscaledCoordMatrix {N d : ℕ} (v : Fin d → Fin N → ℝ) :
    Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun k i ↦ dmUnscaledCoords v i k

/-- Definitional formula for `Papers.arxiv_2601_14794.dmUnscaledCoordMatrix`. -/
theorem dmUnscaledCoordMatrix_def {N d : ℕ} (v : Fin d → Fin N → ℝ) :
    dmUnscaledCoordMatrix v = Matrix.of fun k i ↦ dmUnscaledCoords v i k := rfl

@[simp, grind =] theorem dmUnscaledCoordMatrix_apply {N d : ℕ} (v : Fin d → Fin N → ℝ)
    (k : Fin d) (i : Fin N) : dmUnscaledCoordMatrix v k i = v k i := rfl

/-- Pointwise Remark C.1 scaling identity `y_i = Ξ_d *ᵥ z_i` (`template.tex`, line 1443). -/
theorem dmCoords_eq_eigenScaleMatrix_mulVec {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ)
    (i : Fin N) :
    (dmCoords ξ v i).ofLp = dmEigenScaleMatrix ξ *ᵥ (dmUnscaledCoords v i).ofLp := by
  ext k; rw [dmEigenScaleMatrix_def, Matrix.mulVec_diagonal]; rfl

/-- Inverse of `dmEigenScaleMatrix ξ` when every eigenvalue `ξ k` is nonzero. -/
theorem dmEigenScaleMatrix_inv {d : ℕ} {ξ : Fin d → ℝ} (hξ : ∀ k, ξ k ≠ 0) :
    (dmEigenScaleMatrix ξ)⁻¹ = diagonal (fun k ↦ (ξ k)⁻¹) := by
  rw [dmEigenScaleMatrix_def]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext k l; by_cases hkl : k = l
  · subst hkl; simp [mul_inv_cancel₀ (hξ k)]
  · simp [hkl]

/-- Pointwise Remark C.1 inverse scaling identity `z_i = Ξ_d⁻¹ *ᵥ y_i` whenever `∀ k, ξ k ≠ 0`
(`template.tex`, line 1443). -/
theorem dmUnscaledCoords_eq_eigenScaleMatrix_inv_mulVec {N d : ℕ} {ξ : Fin d → ℝ}
    (hξ : ∀ k, ξ k ≠ 0) (v : Fin d → Fin N → ℝ) (i : Fin N) :
    (dmUnscaledCoords v i).ofLp = (dmEigenScaleMatrix ξ)⁻¹ *ᵥ (dmCoords ξ v i).ofLp := by
  ext k; rw [dmEigenScaleMatrix_inv hξ, Matrix.mulVec_diagonal]
  change v k i = (ξ k)⁻¹ * (ξ k * v k i)
  rw [← mul_assoc, inv_mul_cancel₀ (hξ k), one_mul]

/-- Matrix Remark C.1 scaling identity `Y = Ξ_d * Z` (`template.tex`, line 1443). -/
theorem dmCoordMatrix_eq_eigenScaleMatrix_mul {N d : ℕ} (ξ : Fin d → ℝ) (v : Fin d → Fin N → ℝ) :
    dmCoordMatrix ξ v = dmEigenScaleMatrix ξ * dmUnscaledCoordMatrix v := by
  ext k i; rw [dmEigenScaleMatrix_def, Matrix.diagonal_mul]; rfl

/-- Matrix Remark C.1 inverse scaling identity `Z = Ξ_d⁻¹ * Y` whenever `∀ k, ξ k ≠ 0`
(`template.tex`, line 1443). -/
theorem dmUnscaledCoordMatrix_eq_eigenScaleMatrix_inv_mul {N d : ℕ} {ξ : Fin d → ℝ}
    (hξ : ∀ k, ξ k ≠ 0) (v : Fin d → Fin N → ℝ) :
    dmUnscaledCoordMatrix v = (dmEigenScaleMatrix ξ)⁻¹ * dmCoordMatrix ξ v := by
  ext k i; rw [dmEigenScaleMatrix_inv hξ, Matrix.diagonal_mul]
  change v k i = (ξ k)⁻¹ * (ξ k * v k i)
  rw [← mul_assoc, inv_mul_cancel₀ (hξ k), one_mul]

/-- Predicate asserting that `(V, lam)` is a positive truncated orthonormal eigendecomposition of
`K : Matrix (Fin N) (Fin N) ℝ` with `r` eigenmodes: `Vᵀ * V = 1`, `∀ i, 0 < lam i`, and
`K * V = V * diagonal lam`. -/
abbrev IsPosEigendecomp {N r : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) : Prop :=
  Matrix.IsPosEigendecomp K V lam

/-- Definitional unfolding of `Papers.arxiv_2601_14794.IsPosEigendecomp`. -/
theorem isPosEigendecomp_def {N r : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) :
    IsPosEigendecomp K V lam ↔ Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ K * V = V * diagonal lam := Iff.rfl

@[grind =] theorem isPosEigendecomp_iff {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} :
    IsPosEigendecomp K V lam ↔ Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ K * V = V * diagonal lam :=
  Matrix.IsPosEigendecomp_iff

/-- Projects `Vᵀ * V = 1` from `IsPosEigendecomp`. -/
theorem IsPosEigendecomp.left_orth {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} (h : IsPosEigendecomp K V lam) :
    Vᵀ * V = 1 := Matrix.IsPosEigendecomp.left_orth h

/-- Projects `∀ i, 0 < lam i` from `IsPosEigendecomp`. -/
theorem IsPosEigendecomp.pos_eigvals {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} (h : IsPosEigendecomp K V lam) (i : Fin r) :
    0 < lam i := Matrix.IsPosEigendecomp.pos_eigvals h i

/-- Projects `K * V = V * diagonal lam` from `IsPosEigendecomp`. -/
theorem IsPosEigendecomp.mul_eq {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} (h : IsPosEigendecomp K V lam) :
    K * V = V * diagonal lam := Matrix.IsPosEigendecomp.mul_eq h

/-- Restricting a positive eigendecomposition to the leading `r' ≤ r` columns preserves
`IsPosEigendecomp`. -/
theorem IsPosEigendecomp.submatrix {N r r' : ℕ} (hr : r' ≤ r) {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} (h : IsPosEigendecomp K V lam) :
    IsPosEigendecomp K (V.submatrix id (Fin.castLE hr)) (lam ∘ Fin.castLE hr) :=
  Matrix.IsPosEigendecomp.submatrix h (Fin.castLE_injective hr)

/-- **Truncated spectral projector identity (`\label{eq:proj_kernel}`, `template.tex`,
lines 1390–1393):** for a symmetric matrix `K` and `IsPosEigendecomp K V lam`,
`V * Vᵀ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K`. -/
theorem IsPosEigendecomp.mul_transpose_eq {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : IsPosEigendecomp K V lam) :
    V * Vᵀ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K :=
      Matrix.IsPosEigendecomp.mul_transpose_eq hK h

/-- Every real positive definite matrix `K : Matrix (Fin N) (Fin N) ℝ` admits a full positive
orthonormal eigendecomposition of dimension `N`. -/
theorem exists_isPosEigendecomp_of_posDef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) :
    ∃ (V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ), IsPosEigendecomp K V lam :=
  Matrix.exists_isPosEigendecomp_of_posDef hK

/-- Every real positive definite matrix `K : Matrix (Fin N) (Fin N) ℝ` admits a truncated positive
orthonormal eigendecomposition for every `r ≤ N`. -/
theorem exists_isPosEigendecomp_of_posDef_le {N r : ℕ} (hr : r ≤ N)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) :
    ∃ (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ), IsPosEigendecomp K V lam :=
  Matrix.exists_isPosEigendecomp_of_posDef_le hK hr

/-- Every real positive semidefinite matrix `K : Matrix (Fin N) (Fin N) ℝ` admits an exact
rank-`K.rank` positive orthonormal eigendecomposition `IsPosEigendecomp K V lam` reconstructing
`K = V * diagonal lam * Vᵀ`. -/
theorem exists_isPosEigendecomp_rank_of_posSemidef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) :
    ∃ (V : Matrix (Fin N) (Fin K.rank) ℝ) (lam : Fin K.rank → ℝ),
      IsPosEigendecomp K V lam ∧ K = V * diagonal lam * Vᵀ := by
  have hH : K.IsHermitian := hK.isHermitian
  let e : {i : Fin N // hH.eigenvalues i ≠ 0} ≃ Fin K.rank :=
    Fintype.equivFinOfCardEq hH.rank_eq_card_non_zero_eigs.symm
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let V₀ : Matrix (Fin N) (Fin K.rank) ℝ := fun i k ↦ U i (e.symm k).1
  let lam₀ : Fin K.rank → ℝ := fun k ↦ hH.eigenvalues (e.symm k).1
  have hUU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : K = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  have hVV : V₀ᵀ * V₀ = 1 := by
    ext a b
    have hab := congrFun (congrFun hUU (e.symm a).1) (e.symm b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hab ⊢
    by_cases hab_eq : a = b
    · subst hab_eq; simpa [V₀] using hab
    · have hne : (e.symm a).1 ≠ (e.symm b).1 := fun h ↦ hab_eq (e.symm.injective (Subtype.ext h))
      simpa [V₀, hne, hab_eq] using hab
  have hpos : ∀ k : Fin K.rank, 0 < lam₀ k := fun k ↦
    lt_of_le_of_ne (hK.eigenvalues_nonneg _) (Ne.symm (e.symm k).2)
  have hKeq : K = V₀ * diagonal lam₀ * V₀ᵀ := by
    ext i j
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    symm
    calc ∑ k : Fin K.rank, V₀ i k * lam₀ k * V₀ j k
        = ∑ q : {q : Fin N // hH.eigenvalues q ≠ 0},
            U i q.1 * hH.eigenvalues q.1 * U j q.1 :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      _ = ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ hH.eigenvalues q ≠ 0),
            U i q * hH.eigenvalues q * U j q :=
          (Finset.sum_subtype (Finset.univ.filter fun q : Fin N ↦ hH.eigenvalues q ≠ 0)
            (fun _ ↦ by simp) (fun q ↦ U i q * hH.eigenvalues q * U j q)).symm
      _ = ∑ q : Fin N, if hH.eigenvalues q ≠ 0 then U i q * hH.eigenvalues q * U j q else 0 :=
          Finset.sum_filter _ _
      _ = ∑ q : Fin N, U i q * hH.eigenvalues q * U j q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs with hq
          · rfl
          · simp [not_not.mp hq]
  have hKV : K * V₀ = V₀ * diagonal lam₀ := by
    simpa only [Matrix.mul_assoc, hVV, Matrix.mul_one] using congrArg (· * V₀) hKeq
  exact ⟨V₀, lam₀, ⟨hVV, hpos, hKV⟩, hKeq⟩

/-- Single-point Geometric Harmonics projection coefficients
`α = V_r * Λ_r⁻¹ * V_rᵀ *ᵥ kStar` (`\label{eq:2DM2}`, `template.tex`, lines 1412–1415). -/
@[expose] noncomputable def ddmPointCoeffs {N r : ℕ} (V_r : Matrix (Fin N) (Fin r) ℝ)
    (lam : Fin r → ℝ) (kStar : Fin N → ℝ) : Fin N → ℝ :=
  (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ) *ᵥ kStar

/-- Definitional formula for `Papers.arxiv_2601_14794.ddmPointCoeffs`. -/
theorem ddmPointCoeffs_def {N r : ℕ} (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ)
    (kStar : Fin N → ℝ) :
    ddmPointCoeffs V_r lam kStar = (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ) *ᵥ kStar := rfl

/-- Single-point DDM/GH reconstruction `\hat{x}^* = X *ᵥ α` (`\label{eq:2DM1}`,
`template.tex`, lines 1419–1422). -/
@[expose] noncomputable def ddmPointReconstruct {M N r : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (kStar : Fin N → ℝ) : Fin M → ℝ :=
  X *ᵥ ddmPointCoeffs V_r lam kStar

/-- Definitional formula for `Papers.arxiv_2601_14794.ddmPointReconstruct`. -/
theorem ddmPointReconstruct_def {M N r : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (kStar : Fin N → ℝ) :
    ddmPointReconstruct X V_r lam kStar = X *ᵥ ddmPointCoeffs V_r lam kStar := rfl

/-- Compact single-point DDM/GH formula `\hat{x}^* = (X V_r Λ_r⁻¹ V_rᵀ) *ᵥ k^*`
(`\label{eq:DoubleDMs}`, `template.tex`, lines 1424–1426). -/
theorem ddmPointReconstruct_eq {M N r : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (kStar : Fin N → ℝ) :
    ddmPointReconstruct X V_r lam kStar =
      (X * V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ) *ᵥ kStar := by
  rw [ddmPointReconstruct_def, ddmPointCoeffs_def, mulVec_mulVec]; simp only [Matrix.mul_assoc]

/-- Batch DDM/GH out-of-sample reconstruction `X_hat^* = X * V_r * Λ_r^{-1} * V_rᵀ * KStarᵀ`. -/
@[expose] noncomputable def ddmReconstruct {M N L r : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (KStar : Matrix (Fin L) (Fin N) ℝ) :
    Matrix (Fin M) (Fin L) ℝ :=
  X * V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.ddmReconstruct`. -/
theorem ddmReconstruct_def {M N L r : ℕ} (X : Matrix (Fin M) (Fin N) ℝ)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (KStar : Matrix (Fin L) (Fin N) ℝ) :
    ddmReconstruct X V_r lam KStar = X * V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ := rfl

/-- Column `l` of the batch DDM reconstruction `ddmReconstruct X V_r lam KStar` equals the
single-point reconstruction `ddmPointReconstruct X V_r lam (fun j ↦ KStar l j)`. -/
theorem col_ddmReconstruct_eq_ddmPointReconstruct {M N L r : ℕ}
    (X : Matrix (Fin M) (Fin N) ℝ) (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ)
    (KStar : Matrix (Fin L) (Fin N) ℝ) (l : Fin L) :
    (fun i ↦ ddmReconstruct X V_r lam KStar i l) =
      ddmPointReconstruct X V_r lam (fun j ↦ KStar l j) := by
  ext i; rw [ddmReconstruct_def, ddmPointReconstruct_eq, Matrix.mul_apply, Matrix.mulVec]; rfl

/-- When `X` is mass-preserving, left multiplication of `ddmReconstruct X V_r lam KStar` by
`onesVec M` simplifies to
`vecMul (onesVec N) (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ)`. -/
theorem vecMul_onesVec_ddmReconstruct {M N L r : ℕ} {X : Matrix (Fin M) (Fin N) ℝ}
    (hX : IsMassPreserving X) (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ)
    (KStar : Matrix (Fin L) (Fin N) ℝ) :
    vecMul (onesVec M) (ddmReconstruct X V_r lam KStar) =
      vecMul (onesVec N) (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ) := by
  rw [ddmReconstruct_def]
  have hassoc : X * V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ =
      X * (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ) := by simp only [Matrix.mul_assoc]
  rw [hassoc, ← vecMul_vecMul, hX.vecMul_onesVec]

/-- Whenever `X` is mass-preserving and the effective DDM weight matrix
`V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ` is also column-sum-to-one,
`ddmReconstruct X V_r lam KStar` preserves mass. -/
theorem isMassPreserving_ddmReconstruct_of_weights {M N L r : ℕ}
    {X : Matrix (Fin M) (Fin N) ℝ} (hX : IsMassPreserving X)
    (V_r : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) (KStar : Matrix (Fin L) (Fin N) ℝ)
    (hW : IsMassPreserving (V_r * diagonal (fun i ↦ (lam i)⁻¹) * V_rᵀ * KStarᵀ)) :
    IsMassPreserving (ddmReconstruct X V_r lam KStar) := by
  rw [isMassPreserving_def, vecMul_onesVec_ddmReconstruct hX, hW.vecMul_onesVec]

private noncomputable def fin2DdmX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 3 : ℝ), 1 / 4], ![(2 / 3 : ℝ), 3 / 4]]

private noncomputable def fin2DdmY : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]

private noncomputable def fin2DdmV : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sqrt 2 / 2; Matrix.of ![![s, s], ![s, -s]]

private noncomputable def fin2DdmLam : Fin 2 → ℝ := ![1 + Real.exp (-1), 1 - Real.exp (-1)]

private theorem fin2Ddm_setup :
    IsMassPreserving fin2DdmX ∧ Function.Injective fin2DdmY ∧
      IsPosEigendecomp (gaussianKernelMatrix fin2DdmY 1) fin2DdmV fin2DdmLam ∧
      vecMul (onesVec 2) (fin2DdmV * diagonal (fun i ↦ (fin2DdmLam i)⁻¹) * fin2DdmVᵀ) =
        ![(1 + Real.exp (-1))⁻¹, (1 + Real.exp (-1))⁻¹] := by
  set p : ℝ := Real.exp (-1)
  have hs2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hX : IsMassPreserving fin2DdmX := by
    rw [isMassPreserving_iff_col_sum]
    intro j; fin_cases j <;> simp [fin2DdmX, Fin.sum_univ_two] <;> norm_num
  have hy_inj : Function.Injective fin2DdmY := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [fin2DdmY] at hij ⊢
  have hK00 : gaussianKernelMatrix fin2DdmY 1 0 0 = 1 := gaussianKernelMatrix_diag fin2DdmY 1 0
  have hK11 : gaussianKernelMatrix fin2DdmY 1 1 1 = 1 := gaussianKernelMatrix_diag fin2DdmY 1 1
  have hK01 : gaussianKernelMatrix fin2DdmY 1 0 1 = p := by
    simp only [gaussianKernelMatrix_apply, fin2DdmY, p, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp
  have hK10 : gaussianKernelMatrix fin2DdmY 1 1 0 = p := by
    rw [(isSymm_gaussianKernelMatrix fin2DdmY 1).apply 0 1, hK01]
  have hVV : fin2DdmVᵀ * fin2DdmV = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin2DdmV, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith only [hs2]
  have hlam_pos : ∀ i, 0 < fin2DdmLam i := fun i ↦ by
    fin_cases i <;> dsimp [fin2DdmLam, p] <;> linarith only [hp_pos, hp_lt]
  have hKV : gaussianKernelMatrix fin2DdmY 1 * fin2DdmV = fin2DdmV * diagonal fin2DdmLam := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp <;> rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal]
    · rw [hK00, hK01]; simp [fin2DdmV, fin2DdmLam, p]; ring
    · rw [hK00, hK01]; simp [fin2DdmV, fin2DdmLam, p]; ring
    · rw [hK10, hK11]; simp [fin2DdmV, fin2DdmLam, p]; ring
    · rw [hK10, hK11]; simp [fin2DdmV, fin2DdmLam, p]; ring
  have hv1 : vecMul (onesVec 2) fin2DdmV = ![2 * (Real.sqrt 2 / 2), 0] := by
    ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, fin2DdmV]; ring
  have hv2 : vecMul ![2 * (Real.sqrt 2 / 2), 0] (diagonal fun i ↦ (fin2DdmLam i)⁻¹) =
      ![2 * (Real.sqrt 2 / 2) * (1 + p)⁻¹, 0] := by
    ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, fin2DdmLam, p]
  have hs_mul : 2 * (Real.sqrt 2 / 2) * (1 + p)⁻¹ * (Real.sqrt 2 / 2) = (1 + p)⁻¹ := by
    calc 2 * (Real.sqrt 2 / 2) * (1 + p)⁻¹ * (Real.sqrt 2 / 2)
        = 2 * (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) * (1 + p)⁻¹ := by ring
      _ = (1 + p)⁻¹ := by rw [hs2]; norm_num
  have hrow : vecMul (onesVec 2)
      (fin2DdmV * diagonal (fun i ↦ (fin2DdmLam i)⁻¹) * fin2DdmVᵀ) =
      ![(1 + p)⁻¹, (1 + p)⁻¹] := by
    rw [← vecMul_vecMul, ← vecMul_vecMul, hv1, hv2]; ext j
    fin_cases j <;>
      simp only [vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, fin2DdmV,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, Fin.isValue] <;>
      exact hs_mul
  exact ⟨hX, hy_inj, ⟨hVV, hlam_pos, hKV⟩, hrow⟩

/-- Positive non-vacuity witness for DDM mass conservation: on `M = N = r = 2, L = 1` with
non-trivial `X`, `y = ![0, 1]`, and the in-sample point `yStar = ![0]` (`k^* = (1, p)`), exact
interpolation recovers `1_2ᵀ ddmReconstruct = 1_1ᵀ`. -/
theorem exists_isMassPreserving_ddmReconstruct_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (yStar : Fin 1 → EuclideanSpace ℝ (Fin 1)) (V_r : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → ℝ),
      IsMassPreserving X ∧
        Function.Injective y ∧
        IsPosEigendecomp (gaussianKernelMatrix y 1) V_r lam ∧
        IsMassPreserving (ddmReconstruct X V_r lam (gaussianCrossKernelMatrix yStar y 1)) := by
  obtain ⟨hX, hy_inj, hEig, hrow⟩ := fin2Ddm_setup
  let yStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0]]
  refine ⟨fin2DdmX, fin2DdmY, yStar, fin2DdmV, fin2DdmLam, hX, hy_inj, hEig, ?_⟩
  refine isMassPreserving_ddmReconstruct_of_weights hX fin2DdmV fin2DdmLam _ ?_
  rw [isMassPreserving_iff_col_sum]; intro l; fin_cases l
  have hKS00 : gaussianCrossKernelMatrix yStar fin2DdmY 1 0 0 = 1 := by
    simp [gaussianCrossKernelMatrix_apply, yStar, fin2DdmY]
  have hKS01 : gaussianCrossKernelMatrix yStar fin2DdmY 1 0 1 = Real.exp (-1) := by
    simp only [gaussianCrossKernelMatrix_apply, yStar, fin2DdmY, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← dotProduct_onesVec_left]
  change vecMul (onesVec 2) (fin2DdmV * diagonal (fun i ↦ (fin2DdmLam i)⁻¹) * fin2DdmVᵀ *
    (gaussianCrossKernelMatrix yStar fin2DdmY 1)ᵀ) 0 = 1
  rw [← vecMul_vecMul, hrow]
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hKS00, hKS01,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hp1 : 1 + Real.exp (-1) ≠ 0 := by positivity
  field_simp [hp1]

/-- **Non-conservation of the DDM/GH decoder:** concrete counterexample on
`M = 2, N = 2, r = 2, L = 1` with a non-trivial mass-preserving training matrix `X`, distinct
training embeddings `y = ![0, 1]`, out-of-sample query `yStar = ![2]`, Gaussian kernels at `ε = 1`,
and an explicit positive orthonormal eigendecomposition `(V_r, lam)` of `gaussianKernelMatrix y 1`,
such that `ddmReconstruct X V_r lam KStar` fails `IsMassPreserving`. -/
theorem exists_not_isMassPreserving_ddmReconstruct :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (yStar : Fin 1 → EuclideanSpace ℝ (Fin 1)) (V_r : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → ℝ),
      IsMassPreserving X ∧
        Function.Injective y ∧
        (∀ i j, yStar i ≠ y j) ∧
        IsPosEigendecomp (gaussianKernelMatrix y 1) V_r lam ∧
        ¬ IsMassPreserving (ddmReconstruct X V_r lam (gaussianCrossKernelMatrix yStar y 1)) := by
  obtain ⟨hX, hy_inj, hEig, hrow⟩ := fin2Ddm_setup
  let yStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![2]]
  have hyStar_disj : ∀ i j, yStar i ≠ fin2DdmY j := by
    intro i j h; fin_cases i; fin_cases j <;>
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp [yStar, fin2DdmY] at h0
  refine ⟨fin2DdmX, fin2DdmY, yStar, fin2DdmV, fin2DdmLam, hX, hy_inj, hyStar_disj, hEig, ?_⟩
  intro hcons
  have hvec := congrFun
    ((vecMul_onesVec_ddmReconstruct hX fin2DdmV fin2DdmLam
      (gaussianCrossKernelMatrix yStar fin2DdmY 1)).symm.trans hcons.vecMul_onesVec) 0
  have hKS00 : gaussianCrossKernelMatrix yStar fin2DdmY 1 0 0 = Real.exp (-4) := by
    simp only [gaussianCrossKernelMatrix_apply, yStar, fin2DdmY, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
  have hKS01 : gaussianCrossKernelMatrix yStar fin2DdmY 1 0 1 = Real.exp (-1) := by
    simp only [gaussianCrossKernelMatrix_apply, yStar, fin2DdmY, one_pow, div_one]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
  rw [← vecMul_vecMul, hrow, onesVec_apply] at hvec
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hKS00, hKS01,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hvec
  have hp1 : 1 + Real.exp (-1) ≠ 0 := by positivity
  have hadd : (1 + Real.exp (-1))⁻¹ * Real.exp (-4) +
      (1 + Real.exp (-1))⁻¹ * Real.exp (-1) =
      (Real.exp (-4) + Real.exp (-1)) / (1 + Real.exp (-1)) := by ring
  rw [hadd, div_eq_one_iff_eq hp1] at hvec
  have hexp4 : Real.exp (-4) = 1 := by linarith only [hvec]
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-4 : ℝ) < 0)).ne hexp4

end DdmDecoder

end Papers.arxiv_2601_14794
