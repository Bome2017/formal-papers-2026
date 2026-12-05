module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2609_09255.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Positivity

/-!
# Local Energy Geometry, Leverage Scores, Inverse-Marginal Estimators, and Local Risk

Formalizes the Moore--Penrose energy geometry `K^{+/2} H K^{+/2}`, its Rayleigh-quotient
variational characterization on `1^⊥`, edge leverage scores `τ_e`, Foster's rank identity, the
inverse-marginal spanning-tree estimator `K̂_𝒟(T)`, unbiasedness, and the local risk `R_K(𝒟)` of
*CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs* (`arXiv:2609.09255v1`),
stated on the canonical spectral operator norm `Matrix.spectralNorm`.

## Main declarations

- `normalizedOp`, `normalizedOp_self_eq_hermitianRangeProj`, `isHermitian_normalizedOp`,
  `posSemidef_normalizedOp`: normalized operator `K^{+/2} H K^{+/2}` in the energy geometry of `K`.
- `dotProduct_mulVec_le_spectralNorm_normalizedOp`, `isLeast_spectralNorm_normalizedOp`,
  `spectralNorm_smul_vecMulVec_self`: variational Rayleigh-quotient characterization of
  `Matrix.spectralNorm (normalizedOp K H)` on `1^⊥` and closed-form rank-one spectral norm.
- `edgeLeverageScore`, `edgeLeverageScore_eq_wustEdgeProb`,
  `sum_edgeLeverageScore_eq_card_sub_one`, `spectralNorm_normalizedOp_rankOnePairSym2`: edge
  leverage scores, Burton--Pemantle WUST marginal identification, Foster sum `|V| - 1`, and
  normalized edge-contribution spectral norm.
- `invMarginalEstimator`, `treeMarginal`, `treeMarginal_wustTreeProb`,
  `expectation_invMarginalEstimator_eq_weightedLapMatrix`, `localRisk`,
  `localRisk_eq_sup_leverage_div`: inverse-marginal one-tree estimator, unbiasedness, and local
  risk `R_K(𝒟) = max_{e ∈ E_K} τ_e / p_e`.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{sec:preliminaries}`, `\label{eq:risk}` (`§2, L305–344`): `normalizedOp`,
  `normalizedOp_self_eq_hermitianRangeProj`, `dotProduct_mulVec_le_spectralNorm_normalizedOp`,
  `isLeast_spectralNorm_normalizedOp`, `spectralNorm_smul_vecMulVec_self`, `edgeLeverageScore`,
  `edgeLeverageScore_eq_wustEdgeProb`, `sum_edgeLeverageScore_eq_card_sub_one`,
  `spectralNorm_normalizedOp_rankOnePairSym2`, `invMarginalEstimator`, `treeMarginal`,
  `treeMarginal_wustTreeProb`, `expectation_invMarginalEstimator_eq_weightedLapMatrix`,
  `localRisk`, `localRisk_eq_sup_leverage_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped MatrixOrder BigOperators

section EnergyGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma dotProduct_symm_mulVec {M A : Matrix V V ℝ} (hMsym : Mᵀ = M) (v : V → ℝ) :
    (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((M * A * M) *ᵥ v) := by
  calc (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ v))
      = (A *ᵥ (M *ᵥ v)) ⬝ᵥ (M *ᵥ v) := dotProduct_comm _ _
    _ = ((A *ᵥ (M *ᵥ v)) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec _ M v
    _ = (Mᵀ *ᵥ (A *ᵥ (M *ᵥ v))) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ ((M * A * M) *ᵥ v) := by
        rw [hMsym, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Normalized operator `K^{+/2} H K^{+/2}` in the energy geometry of a symmetric PSD matrix `K`. -/
noncomputable def normalizedOp (K H : Matrix V V ℝ) : Matrix V V ℝ :=
  CFC.sqrt K.hermitianPseudoInverse * H * CFC.sqrt K.hermitianPseudoInverse

theorem normalizedOp_def (K H : Matrix V V ℝ) :
    normalizedOp K H =
      CFC.sqrt K.hermitianPseudoInverse * H * CFC.sqrt K.hermitianPseudoInverse := by
  rw [normalizedOp]

@[simp]
theorem normalizedOp_zero (K : Matrix V V ℝ) : normalizedOp K 0 = 0 := by
  simp [normalizedOp_def]

/-- Additivity of `normalizedOp K` in its second matrix argument. -/
theorem normalizedOp_add (K H₁ H₂ : Matrix V V ℝ) :
    normalizedOp K (H₁ + H₂) = normalizedOp K H₁ + normalizedOp K H₂ := by
  simp only [normalizedOp_def, Matrix.mul_add, Matrix.add_mul]

/-- Subtraction linearity of `normalizedOp K` in its second matrix argument. -/
theorem normalizedOp_sub (K H₁ H₂ : Matrix V V ℝ) :
    normalizedOp K (H₁ - H₂) = normalizedOp K H₁ - normalizedOp K H₂ := by
  simp only [normalizedOp_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar homogeneity of `normalizedOp K` in its second matrix argument. -/
theorem normalizedOp_smul (K : Matrix V V ℝ) (c : ℝ) (H : Matrix V V ℝ) :
    normalizedOp K (c • H) = c • normalizedOp K H := by
  simp only [normalizedOp_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Finite-sum linearity of `normalizedOp K` in its second matrix argument. -/
theorem normalizedOp_sum {ι : Type*} (K : Matrix V V ℝ) (s : Finset ι) (f : ι → Matrix V V ℝ) :
    normalizedOp K (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedOp K (f i) := by
  simp only [normalizedOp_def, Matrix.mul_sum, Matrix.sum_mul]

/-- Normalizing a positive-semidefinite matrix `K` in its own energy geometry yields its orthogonal
range projector `K.hermitianRangeProj`: `K^{+/2} K K^{+/2} = K * K⁺`. -/
theorem normalizedOp_self_eq_hermitianRangeProj {K : Matrix V V ℝ} (hK : K.PosSemidef) :
    normalizedOp K K = K.hermitianRangeProj := by
  let S := CFC.sqrt K.hermitianPseudoInverse
  have hPpsd : K.hermitianPseudoInverse.PosSemidef := Matrix.posSemidef_hermitianPseudoInverse hK
  have hSsq : S * S = K.hermitianPseudoInverse := CFC.sqrt_mul_sqrt_self _ hPpsd.nonneg
  have hcomm : Commute S K := by
    have hcP : Commute K.hermitianPseudoInverse K := (K.commute_hermitianPseudoInverse).symm
    change CFC.sqrt K.hermitianPseudoInverse * K = K * CFC.sqrt K.hermitianPseudoInverse
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hPpsd]
    exact (hcP.cfc_real Real.sqrt).eq
  rw [normalizedOp_def]
  change S * K * S = K.hermitianRangeProj
  rw [hcomm.eq, Matrix.mul_assoc, hSsq, Matrix.hermitianRangeProj_def]

/-- If `H` is Hermitian (symmetric), so is `normalizedOp K H`. -/
theorem isHermitian_normalizedOp (K : Matrix V V ℝ) {H : Matrix V V ℝ} (hH : H.IsHermitian) :
    (normalizedOp K H).IsHermitian := by
  have hS : (CFC.sqrt K.hermitianPseudoInverse).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)).isHermitian
  rw [normalizedOp_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hS.eq, hH.eq, Matrix.mul_assoc]

/-- If `H` is positive semidefinite, so is `normalizedOp K H`. -/
theorem posSemidef_normalizedOp (K : Matrix V V ℝ) {H : Matrix V V ℝ} (hH : H.PosSemidef) :
    (normalizedOp K H).PosSemidef := by
  let S := CFC.sqrt K.hermitianPseudoInverse
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)).isHermitian
  have heq : normalizedOp K H = Sᴴ * H * S := by
    rw [normalizedOp_def, hS.eq]
  rw [heq]
  exact hH.conjTranspose_mul_mul_same S

private lemma matrix_spectralNorm_eq_toEuclideanCLM (M : Matrix V V ℝ) :
    Matrix.spectralNorm M = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.l2_opNorm_toEuclideanCLM]

/-- Exact spectral norm of a symmetric nonnegative rank-one matrix `c • vecMulVec u u` (`c ≥ 0`):
`‖c • u uᵀ‖₂ = c * (u ⬝ᵥ u)`. -/
theorem spectralNorm_smul_vecMulVec_self {c : ℝ} (hc : 0 ≤ c) (u : V → ℝ) :
    Matrix.spectralNorm (c • Matrix.vecMulVec u u) = c * (u ⬝ᵥ u) := by
  let T := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (c • Matrix.vecMulVec u u)
  let uE : EuclideanSpace ℝ V := WithLp.toLp 2 u
  have hu_sq : ‖uE‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [uE, dotProduct, sq]
  have hT_apply : ∀ x : EuclideanSpace ℝ V, T x = (c * inner ℝ uE x) • uE := fun x ↦ by
    ext i
    simp only [T, Matrix.toEuclideanCLM_apply_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, PiLp.smul_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    change ∑ j : V, c * (u i * u j) * x.ofLp j = (c * ∑ j : V, x.ofLp j * u j) * u i
    rw [mul_comm (c * _), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [matrix_spectralNorm_eq_toEuclideanCLM]
  change ‖T‖ = c * (u ⬝ᵥ u)
  rw [← hu_sq]
  refine ContinuousLinearMap.opNorm_eq_of_bounds (mul_nonneg hc (sq_nonneg _))
    (fun x ↦ ?_) (fun B hB hbound ↦ ?_)
  · rw [hT_apply x, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    calc c * |inner ℝ uE x| * ‖uE‖
        ≤ c * (‖uE‖ * ‖x‖) * ‖uE‖ := by
          gcongr
          exact abs_real_inner_le_norm uE x
      _ = c * ‖uE‖ ^ 2 * ‖x‖ := by ring
  · by_cases hu0 : ‖uE‖ = 0
    · simp [hu0, hB]
    · have h := hbound uE
      rw [hT_apply uE, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hc (sq_nonneg _))] at h
      have hpos : 0 < ‖uE‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      exact le_of_mul_le_mul_right h hpos

private lemma cfc_sqrt_mul_cfc_sqrt_pseudoInverse {K : Matrix V V ℝ} (hK : K.PosSemidef) :
    CFC.sqrt K * CFC.sqrt K.hermitianPseudoInverse = K.hermitianRangeProj := by
  let R := CFC.sqrt K
  let S := CFC.sqrt K.hermitianPseudoInverse
  let P := K.hermitianRangeProj
  have hPpsd : P.PosSemidef := by
    have hfac : P = Pᴴ * (1 : Matrix V V ℝ) * P := by
      rw [(Matrix.isHermitian_hermitianRangeProj K).eq, Matrix.mul_one,
        Matrix.hermitianRangeProj_mul_self K]
    rw [hfac]
    exact Matrix.PosSemidef.one.conjTranspose_mul_mul_same P
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hKinv_psd : K.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hK
  have hSpsd : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)
  have hcKP : Commute K K.hermitianPseudoInverse := K.commute_hermitianPseudoInverse
  have hcRP : Commute R K.hermitianPseudoInverse := by
    change CFC.sqrt K * K.hermitianPseudoInverse = K.hermitianPseudoInverse * CFC.sqrt K
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hK]
    exact (hcKP.cfc_real Real.sqrt).eq
  have hcSR : Commute S R := by
    change CFC.sqrt K.hermitianPseudoInverse * R = R * CFC.sqrt K.hermitianPseudoInverse
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hKinv_psd]
    exact (hcRP.symm.cfc_real Real.sqrt).eq
  let T := CFC.sqrt R
  have hTherm : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hcTS : Commute T S := by
    change CFC.sqrt R * S = S * CFC.sqrt R
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hRpsd]
    exact (hcSR.symm.cfc_real Real.sqrt).eq
  have hTT : T * T = R := CFC.sqrt_mul_sqrt_self R hRpsd.nonneg
  have hRS_psd : (R * S).PosSemidef := by
    have hfac : R * S = Tᴴ * S * T := by
      calc R * S = (T * T) * S := by rw [← hTT]
        _ = T * (T * S) := by rw [Matrix.mul_assoc]
        _ = T * (S * T) := by rw [hcTS.eq]
        _ = Tᴴ * S * T := by rw [hTherm.eq, Matrix.mul_assoc]
    rw [hfac]
    exact hSpsd.conjTranspose_mul_mul_same T
  have hRS_sq : (R * S) * (R * S) = P := by
    have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
    have hSS : S * S = K.hermitianPseudoInverse :=
      CFC.sqrt_mul_sqrt_self K.hermitianPseudoInverse hKinv_psd.nonneg
    dsimp only [P]
    calc (R * S) * (R * S)
        = R * (S * R) * S := by simp only [Matrix.mul_assoc]
      _ = (R * R) * (S * S) := by rw [hcSR.eq]; simp only [Matrix.mul_assoc]
      _ = K.hermitianRangeProj := by rw [hRR, hSS, Matrix.hermitianRangeProj_def]
  have hP0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr hPpsd
  have hRS0 : 0 ≤ R * S := Matrix.nonneg_iff_posSemidef.mpr hRS_psd
  have h1 : CFC.sqrt P = P := (CFC.sqrt_eq_iff P P hP0 hP0).mpr
    (Matrix.hermitianRangeProj_mul_self K)
  have h2 : CFC.sqrt P = R * S := (CFC.sqrt_eq_iff P (R * S) hP0 hRS0).mpr hRS_sq
  exact h2.symm.trans h1

/-- Energy-geometry quadratic-form bound: when `K` is positive semidefinite and `H` is supported on
`range(K)` (`Π_K H Π_K = H`), every vector `x : V → ℝ` satisfies
`x ⬝ᵥ (H *ᵥ x) ≤ spectralNorm (normalizedOp K H) * (x ⬝ᵥ (K *ᵥ x))`. -/
theorem dotProduct_mulVec_le_spectralNorm_normalizedOp {K H : Matrix V V ℝ}
    (hK : K.PosSemidef) (hsupp : K.hermitianRangeProj * H * K.hermitianRangeProj = H)
    (x : V → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ Matrix.spectralNorm (normalizedOp K H) * (x ⬝ᵥ (K *ᵥ x)) := by
  let R := CFC.sqrt K
  let S := CFC.sqrt K.hermitianPseudoInverse
  let A := normalizedOp K H
  have hRherm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hRsym : Rᵀ = R := by simpa [Matrix.IsHermitian] using hRherm.eq
  have hSherm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)).isHermitian
  have hSsym : Sᵀ = S := by simpa [Matrix.IsHermitian] using hSherm.eq
  have hRS : R * S = K.hermitianRangeProj := cfc_sqrt_mul_cfc_sqrt_pseudoInverse hK
  have hSR : S * R = K.hermitianRangeProj := by
    have ht := congrArg Matrix.transpose hRS
    rw [Matrix.transpose_mul, hSsym, hRsym] at ht
    have hPsym : K.hermitianRangeProjᵀ = K.hermitianRangeProj := by
      simpa [Matrix.IsHermitian] using (Matrix.isHermitian_hermitianRangeProj K).eq
    exact ht.trans hPsym
  have hRAR : R * A * R = H := by
    dsimp only [A]
    rw [normalizedOp_def]
    calc R * (S * H * S) * R
        = (R * S) * H * (S * R) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hRS, hSR, hsupp]
  let y := R *ᵥ x
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hy_sq : ‖yE‖ ^ 2 = x ⬝ᵥ (K *ᵥ x) := by
    have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : (∑ i : V, ‖yE i‖ ^ 2) = y ⬝ᵥ y := by simp [yE, dotProduct, sq]
    have h1RR : R * (1 : Matrix V V ℝ) * R = K := by rw [Matrix.mul_one, hRR]
    have hdot := dotProduct_symm_mulVec (A := 1) hRsym x
    rw [Matrix.one_mulVec, h1RR] at hdot
    exact hnorm.trans hdot
  have hxH : x ⬝ᵥ (H *ᵥ x) = inner ℝ yE (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE) := by
    have hinner : inner ℝ yE (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE) = y ⬝ᵥ (A *ᵥ y) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hinner, ← hRAR]
    exact (dotProduct_symm_mulVec (A := A) hRsym x).symm
  rw [hxH, ← hy_sq, matrix_spectralNorm_eq_toEuclideanCLM]
  calc inner ℝ yE (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE)
      ≤ |inner ℝ yE (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE)| := le_abs_self _
    _ ≤ ‖yE‖ * ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖yE‖ * (‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A‖ * ‖yE‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A‖ * ‖yE‖ ^ 2 := by ring

private lemma spectralNorm_le_of_posSemidef_quad_le {A : Matrix V V ℝ} (hA : A.PosSemidef)
    {B : ℝ} (hB0 : 0 ≤ B) (hquad : ∀ u : V → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ B * (u ⬝ᵥ u)) :
    Matrix.spectralNorm A ≤ B := by
  let R := CFC.sqrt A
  have hRherm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hRsym : Rᵀ = R := by simpa [Matrix.IsHermitian] using hRherm.eq
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hAu_eq : ∀ u : V → ℝ, (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := fun u ↦ by
    have hdot := dotProduct_symm_mulVec (A := 1) hRsym u
    rwa [Matrix.one_mulVec, Matrix.mul_one, hRR] at hdot
  rw [matrix_spectralNorm_eq_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun yE ↦ ?_
  let y : V → ℝ := yE.ofLp
  let z : V → ℝ := A *ᵥ y
  have hy_norm : y ⬝ᵥ y = ‖yE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
  have hz_norm : z ⬝ᵥ z = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [z, y, Matrix.mulVec, dotProduct, sq]
  have hzz_eq : z ⬝ᵥ z = (R *ᵥ z) ⬝ᵥ (R *ᵥ y) := by
    calc z ⬝ᵥ z = z ⬝ᵥ (A *ᵥ y) := rfl
      _ = z ⬝ᵥ ((R * R) *ᵥ y) := by rw [hRR]
      _ = (z ᵥ* R) ⬝ᵥ (R *ᵥ y) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = (R *ᵥ z) ⬝ᵥ (R *ᵥ y) := by rw [← Matrix.mulVec_transpose, hRsym]
  have hcs : (z ⬝ᵥ z) ^ 2 ≤ (z ⬝ᵥ (A *ᵥ z)) * (y ⬝ᵥ (A *ᵥ y)) := by
    rw [← hAu_eq z, ← hAu_eq y, hzz_eq]
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R *ᵥ z) (R *ᵥ y)
  have hzz_nn : 0 ≤ z ⬝ᵥ z := by rw [hz_norm]; exact sq_nonneg _
  have hyy_nn : 0 ≤ y ⬝ᵥ y := by rw [hy_norm]; exact sq_nonneg _
  have hsq_le : z ⬝ᵥ z ≤ B ^ 2 * (y ⬝ᵥ y) := by
    by_cases hz0 : z ⬝ᵥ z = 0
    · rw [hz0]; exact mul_nonneg (sq_nonneg B) hyy_nn
    · have hz_pos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hzz_nn (Ne.symm hz0)
      have hAy_nn : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
        rw [← hAu_eq y]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hmul : (z ⬝ᵥ z) * (z ⬝ᵥ z) ≤ (z ⬝ᵥ z) * (B ^ 2 * (y ⬝ᵥ y)) := by
        calc (z ⬝ᵥ z) * (z ⬝ᵥ z)
            = (z ⬝ᵥ z) ^ 2 := (sq _).symm
          _ ≤ (z ⬝ᵥ (A *ᵥ z)) * (y ⬝ᵥ (A *ᵥ y)) := hcs
          _ ≤ (B * (z ⬝ᵥ z)) * (B * (y ⬝ᵥ y)) :=
              mul_le_mul (hquad z) (hquad y) hAy_nn (mul_nonneg hB0 hzz_nn)
          _ = (z ⬝ᵥ z) * (B ^ 2 * (y ⬝ᵥ y)) := by ring
      exact le_of_mul_le_mul_left hmul hz_pos
  rw [hz_norm, hy_norm] at hsq_le
  have hsq' : ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ *
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ ≤ (B * ‖yE‖) * (B * ‖yE‖) := by
    calc ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ *
          ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖
        = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A yE‖ ^ 2 := (sq _).symm
      _ ≤ B ^ 2 * ‖yE‖ ^ 2 := hsq_le
      _ = (B * ‖yE‖) * (B * ‖yE‖) := by ring
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hB0 (norm_nonneg _)) hsq'

/-- Variational Rayleigh-quotient characterization of `‖K^{+/2} H K^{+/2}‖`: on a connected weighted
graph `(G, w)` with `w > 0` and `K = G.weightedLapMatrix w`, for every positive-semidefinite matrix
`H` annihilating the all-ones vector (`H *ᵥ 1 = 0`), `Matrix.spectralNorm (normalizedOp K H)` is the
least `B ≥ 0` bounding `xᵀ H x ≤ B * (xᵀ K x)` over all vectors `x ⊥ 1` (`∑ v, x v = 0`). -/
theorem isLeast_spectralNorm_normalizedOp {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {H : Matrix V V ℝ}
    (hH : H.PosSemidef) (hH_const : H *ᵥ Function.const V 1 = 0) :
    let K := G.weightedLapMatrix w
    IsLeast {B : ℝ | 0 ≤ B ∧ ∀ x : V → ℝ, ∑ v : V, x v = 0 → x ⬝ᵥ (H *ᵥ x) ≤ B * (x ⬝ᵥ (K *ᵥ x))}
      (Matrix.spectralNorm (normalizedOp K H)) := by
  intro K
  have : Nonempty V := hG.nonempty
  let N := G.resistorNetworkOfWeight w
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hconnN : N.Connected := (connected_resistorNetworkOfWeight_iff G hw).mpr hG
  have hKN : K = N.laplacianMatrix :=
    (laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw0).symm
  have hKpsd : K.PosSemidef := hKN ▸ N.posSemidef_laplacianMatrix
  let P := K.hermitianRangeProj
  have hP_eq : P = 1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
    have h := N.hermitianRangeProj_laplacianMatrix_add_allOnes hconnN
    rw [← hKN] at h
    exact eq_sub_of_add_eq h
  have hHJ : H * allOnesMatrix V = 0 := by
    ext i j
    have hi := congrFun hH_const i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, allOnesMatrix_apply] using hi
  have hHsym : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.isHermitian.eq
  have hJH : allOnesMatrix V * H = 0 := by
    have ht := congrArg Matrix.transpose hHJ
    have hJsym : (allOnesMatrix V)ᵀ = allOnesMatrix V := by ext i j; simp [allOnesMatrix_apply]
    rw [Matrix.transpose_mul, hJsym, hHsym, Matrix.transpose_zero] at ht
    exact ht
  have hPH : P * H = H := by
    rw [hP_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJH, smul_zero, sub_zero]
  have hHP : H * P = H := by
    rw [hP_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hHJ, smul_zero, sub_zero]
  have hsupp : P * H * P = H := by rw [hPH, hHP]
  refine ⟨⟨Matrix.spectralNorm_nonneg _,
    fun x _ ↦ dotProduct_mulVec_le_spectralNorm_normalizedOp hKpsd hsupp x⟩, ?_⟩
  rintro B ⟨hB0, hB⟩
  refine spectralNorm_le_of_posSemidef_quad_le (posSemidef_normalizedOp K hH) hB0 fun u ↦ ?_
  let S := CFC.sqrt K.hermitianPseudoInverse
  have hSsym : Sᵀ = S := by
    simpa [Matrix.IsHermitian] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K.hermitianPseudoInverse)).isHermitian.eq
  have hPsym : Pᵀ = P := by
    simpa [Matrix.IsHermitian] using (Matrix.isHermitian_hermitianRangeProj K).eq
  let x := P *ᵥ (S *ᵥ u)
  have hx_zero : ∑ v : V, x v = 0 := by
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [x]
    rw [hP_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, allOnesMatrix_mulVec, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring
  have hxH : x ⬝ᵥ (H *ᵥ x) = u ⬝ᵥ (normalizedOp K H *ᵥ u) := by
    dsimp only [x]
    rw [dotProduct_symm_mulVec hPsym (S *ᵥ u), hsupp, dotProduct_symm_mulVec hSsym u,
      ← normalizedOp_def]
  have hPKP : P * K * P = K := by
    rw [Matrix.hermitianRangeProj_mul_eq hKpsd.isHermitian,
      Matrix.mul_hermitianRangeProj_eq hKpsd.isHermitian]
  have hxK : x ⬝ᵥ (K *ᵥ x) = u ⬝ᵥ (P *ᵥ u) := by
    dsimp only [x]
    rw [dotProduct_symm_mulVec hPsym (S *ᵥ u), hPKP, dotProduct_symm_mulVec hSsym u,
      ← normalizedOp_def, normalizedOp_self_eq_hermitianRangeProj hKpsd]
  have huP_le : u ⬝ᵥ (P *ᵥ u) ≤ u ⬝ᵥ u := by
    rw [hP_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hJu : u ⬝ᵥ (allOnesMatrix V *ᵥ u) = (∑ v : V, u v) ^ 2 := by
      simp only [dotProduct, allOnesMatrix_mulVec, sq, Finset.sum_mul]
    rw [hJu]
    have hnn : 0 ≤ (Fintype.card V : ℝ)⁻¹ * (∑ v : V, u v) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith
  calc u ⬝ᵥ (normalizedOp K H *ᵥ u)
      = x ⬝ᵥ (H *ᵥ x) := hxH.symm
    _ ≤ B * (x ⬝ᵥ (K *ᵥ x)) := hB x hx_zero
    _ = B * (u ⬝ᵥ (P *ᵥ u)) := by rw [hxK]
    _ ≤ B * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_left huP_le hB0

/-- Leverage score `τ_e = w_e * b_eᵀ K⁺ b_e` of an unordered edge `e : Sym2 V` in `(G, w)`. -/
noncomputable def edgeLeverageScore (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  @ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable _)
    (w e * (G.resistorNetworkOfWeight w).mpEffectiveResistanceSym2 e) 0

theorem edgeLeverageScore_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    edgeLeverageScore G w e =
      @ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable _)
        (w e * (G.resistorNetworkOfWeight w).mpEffectiveResistanceSym2 e) 0 := by
  rw [edgeLeverageScore]

/-- Evaluation of `edgeLeverageScore G w s(u, v)` on an edge `G.Adj u v`. -/
theorem edgeLeverageScore_of_adj {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (huv : G.Adj u v) :
    edgeLeverageScore G w s(u, v) =
      w s(u, v) * (G.resistorNetworkOfWeight w).mpEffectiveResistance u v := by
  rw [edgeLeverageScore_def]
  have he : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
  simp only [he, ↓reduceIte, ResistorNetwork.mpEffectiveResistanceSym2_mk]

/-- By the Burton--Pemantle / Kirchhoff--Foster theorem, on a connected graph with positive edge
weights, `edgeLeverageScore G w e = G.wustEdgeProb w e` for every edge `e ∈ G.edgeSet`. -/
theorem edgeLeverageScore_eq_wustEdgeProb {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeLeverageScore G w e = G.wustEdgeProb w e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    rw [edgeLeverageScore_of_adj w huv, wustEdgeProb_eq_mul_mpEffectiveResistance hG hw huv]

/-- Foster's rank identity for leverage scores: `∑_{e ∈ E(G)} τ_e = |V| - 1` on any connected
weighted graph with positive edge weights. -/
theorem sum_edgeLeverageScore_eq_card_sub_one {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    ∑ e ∈ G.edgeFinset, edgeLeverageScore G w e = (Fintype.card V : ℝ) - 1 := by
  let N := G.resistorNetworkOfWeight w
  have hconnN : N.Connected := (connected_resistorNetworkOfWeight_iff G hw).mpr hG
  have : Nonempty V := hG.nonempty
  have hfoster := N.foster_sum_sym2_eq_rank
  rw [N.rank_laplacianMatrix_of_connected hconnN, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one] at hfoster
  rw [← hfoster]
  rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    rw [edgeLeverageScore_def]
    simp only [he', ↓reduceIte]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he'
      change w s(u, v) * N.mpEffectiveResistance u v =
        N.conductance u v * N.mpEffectiveResistance u v
      rw [resistorNetworkOfWeight_conductance_of_adj huv, max_eq_right (hw _ he').le]
  · intro e _ he
    have he' : e ∉ G.edgeSet := fun h ↦ he (G.mem_edgeFinset.mpr h)
    induction e using Sym2.ind with
    | _ u v =>
      have hnadj : ¬ G.Adj u v := fun h ↦ he' (G.mem_edgeSet.mpr h)
      change N.conductance u v * N.mpEffectiveResistance u v = 0
      rw [resistorNetworkOfWeight_conductance_of_not_adj w hnadj, zero_mul]

/-- The spectral norm of an edge's normalized contribution `K^{+/2} (c • b_e b_eᵀ) K^{+/2}`
(`c ≥ 0`) equals `c * b_eᵀ K⁺ b_e`. -/
theorem spectralNorm_normalizedOp_rankOnePairSym2 {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {c : ℝ} (hc : 0 ≤ c) (u v : V) :
    Matrix.spectralNorm (normalizedOp (G.weightedLapMatrix w) (c • rankOnePair u v)) =
      c * (G.resistorNetworkOfWeight w).mpEffectiveResistance u v := by
  let N := G.resistorNetworkOfWeight w
  have hL : G.weightedLapMatrix w = N.laplacianMatrix :=
    (laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw).symm
  rw [hL]
  let S := CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse
  have hPpsd : N.laplacianMatrix.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix
  have hSherm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hSsym : Sᵀ = S := by simpa [Matrix.IsHermitian] using hSherm
  have hSsq : S * S = N.laplacianMatrix.hermitianPseudoInverse :=
    CFC.sqrt_mul_sqrt_self _ hPpsd.nonneg
  let b := unitDemand u v
  have hnorm_eq : normalizedOp N.laplacianMatrix (c • rankOnePair u v) =
      c • Matrix.vecMulVec (S *ᵥ b) (S *ᵥ b) := by
    rw [normalizedOp_smul, normalizedOp_def, rankOnePair_eq_vecMulVec_unitDemand]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    have hprod : (∑ l : V, S i l * b l) * (∑ k : V, S j k * b k) =
        ∑ k : V, (∑ l : V, S i l * (b l * b k)) * S k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hSjk : S k j = S j k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSsym j) k
      rw [hSjk]; ring
    exact hprod.symm
  rw [hnorm_eq, spectralNorm_smul_vecMulVec_self hc]
  congr 1
  calc (S *ᵥ b) ⬝ᵥ (S *ᵥ b)
      = ((S *ᵥ b) ᵥ* S) ⬝ᵥ b := Matrix.dotProduct_mulVec (S *ᵥ b) S b
    _ = (Sᵀ *ᵥ (S *ᵥ b)) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
    _ = b ⬝ᵥ ((S * S) *ᵥ b) := by rw [dotProduct_comm, hSsym, Matrix.mulVec_mulVec]
    _ = N.mpEffectiveResistance u v := by
        rw [hSsq, ResistorNetwork.mpEffectiveResistance_def]

omit [Fintype V] in
/-- Inverse-marginal spanning-tree Laplacian estimator
`K̂_𝒟(T) = ∑_{e ∈ E(T)} (w_e / p_e) b_e b_eᵀ`. -/
noncomputable def invMarginalEstimator (G : SimpleGraph V) [Fintype G.edgeSet]
    (w p : Sym2 V → ℝ) (T : SimpleGraph V) : Matrix V V ℝ :=
  ∑ e ∈ G.edgeFinset,
    (@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (w e / p e) 0) • rankOnePairSym2 e

omit [Fintype V] in
theorem invMarginalEstimator_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (w p : Sym2 V → ℝ) (T : SimpleGraph V) :
    invMarginalEstimator G w p T =
      ∑ e ∈ G.edgeFinset,
        (@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (w e / p e) 0) • rankOnePairSym2 e := by
  rw [invMarginalEstimator]

omit [DecidableEq V] in
/-- Edge-inclusion marginal `p_e = ∑_{T ∈ G.spanningTrees, e ∈ T} μ(T)` of a spanning-tree weight
function `μ : SimpleGraph V → ℝ`. -/
noncomputable def treeMarginal (G : SimpleGraph V) (μ : SimpleGraph V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ T ∈ G.spanningTrees, @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (μ T) 0

omit [DecidableEq V] in
theorem treeMarginal_def (G : SimpleGraph V) (μ : SimpleGraph V → ℝ) (e : Sym2 V) :
    treeMarginal G μ e =
      ∑ T ∈ G.spanningTrees, @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (μ T) 0 := by
  rw [treeMarginal]

omit [DecidableEq V] in
/-- Edge marginals of `wustTreeProb G w` coincide with `G.wustEdgeProb w`. -/
theorem treeMarginal_wustTreeProb (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    treeMarginal G (wustTreeProb G w) e = G.wustEdgeProb w e := by
  rw [treeMarginal_def, SimpleGraph.wustEdgeProb_def]
  have hcongr :
      (∑ T ∈ G.spanningTrees,
          @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (wustTreeProb G w T) 0) =
        ∑ T ∈ G.spanningTrees,
          (@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
            G.spanningTreePartitionFun w := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [wustTreeProb_def]
    simp only [hT, ↓reduceIte]
    by_cases he : e ∈ T.edgeSet
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte, zero_div]
  rw [hcongr, ← Finset.sum_div]

/-- Unbiasedness of the inverse-marginal spanning-tree estimator: whenever `0 < treeMarginal G μ e`
for all `e ∈ G.edgeSet`, `∑_{T ∈ G.spanningTrees} μ(T) • K̂_μ(T) = G.weightedLapMatrix w`. -/
theorem expectation_invMarginalEstimator_eq_weightedLapMatrix (G : SimpleGraph V)
    [Fintype G.edgeSet] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (μ : SimpleGraph V → ℝ)
    (hp_pos : ∀ e ∈ G.edgeSet, 0 < treeMarginal G μ e) :
    (∑ T ∈ G.spanningTrees, μ T • invMarginalEstimator G w (treeMarginal G μ) T) =
      G.weightedLapMatrix w := by
  simp_rw [invMarginalEstimator_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ G.edgeFinset,
      (∑ T ∈ G.spanningTrees,
          μ T • ((@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _)
            (w e / treeMarginal G μ e) 0) • rankOnePairSym2 e)) =
        w e • rankOnePairSym2 e := fun e he ↦ by
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    have hp : (treeMarginal G μ e) ≠ 0 := (hp_pos e he').ne'
    have hpull : (∑ T ∈ G.spanningTrees,
          μ T • ((@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _)
            (w e / treeMarginal G μ e) 0) • rankOnePairSym2 e)) =
        (∑ T ∈ G.spanningTrees,
          (@ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (μ T) 0) *
            (w e / treeMarginal G μ e)) • rankOnePairSym2 e := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [smul_smul]
      congr 1
      by_cases h : e ∈ T.edgeSet <;> simp [h]
    rw [hpull, ← Finset.sum_mul, ← treeMarginal_def, mul_div_cancel₀ _ hp]
  rw [Finset.sum_congr rfl hterm,
    ← laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw,
    ResistorNetwork.laplacianMatrix_eq_sum_sym2]
  rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    congr 1
    induction e using Sym2.ind with
    | _ u v =>
      change w s(u, v) = (G.resistorNetworkOfWeight w).conductance u v
      rw [resistorNetworkOfWeight_conductance_of_adj (G.mem_edgeSet.mp he'),
        max_eq_right (hw _ he')]
  · intro e _ he
    have he' : e ∉ G.edgeSet := fun h ↦ he (G.mem_edgeFinset.mpr h)
    induction e using Sym2.ind with
    | _ u v =>
      have hnadj : ¬ G.Adj u v := fun h ↦ he' (G.mem_edgeSet.mpr h)
      have h0 : (G.resistorNetworkOfWeight w).conductanceSym2 s(u, v) = 0 :=
        resistorNetworkOfWeight_conductance_of_not_adj w hnadj
      rw [h0, zero_smul]

/-- Operator-norm local risk `R_K(𝒟)`: maximum over `e ∈ E(G)` of the spectral norm
`‖K^{+/2} ((w_e / p_e) b_e b_eᵀ) K^{+/2}‖₂` (`0` if `E(G)` is empty). -/
noncomputable def localRisk (G : SimpleGraph V) [Fintype G.edgeSet] (w p : Sym2 V → ℝ) : ℝ :=
  if hE : G.edgeFinset.Nonempty then
    G.edgeFinset.sup' hE fun e ↦
      Matrix.spectralNorm (normalizedOp (G.weightedLapMatrix w) ((w e / p e) • rankOnePairSym2 e))
  else 0

theorem localRisk_def (G : SimpleGraph V) [Fintype G.edgeSet] (w p : Sym2 V → ℝ) :
    localRisk G w p =
      if hE : G.edgeFinset.Nonempty then
        G.edgeFinset.sup' hE fun e ↦
          Matrix.spectralNorm
            (normalizedOp (G.weightedLapMatrix w) ((w e / p e) • rankOnePairSym2 e))
      else 0 := by
  rw [localRisk]

/-- Because each normalized edge contribution is symmetric rank-one, `localRisk G w p` equals
`max_{e ∈ E(G)} τ_e / p_e`. -/
theorem localRisk_eq_sup_leverage_div {G : SimpleGraph V} [Fintype G.edgeSet]
    (hE : G.edgeFinset.Nonempty) {w p : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hp : ∀ e ∈ G.edgeSet, 0 < p e) :
    localRisk G w p = G.edgeFinset.sup' hE (fun e ↦ edgeLeverageScore G w e / p e) := by
  rw [localRisk_def]
  simp only [hE, ↓reduceDIte]
  refine Finset.sup'_congr hE rfl fun e he ↦ ?_
  have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  have hc : 0 ≤ w e / p e := div_nonneg (hw e he') (hp e he').le
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he'
    change Matrix.spectralNorm (normalizedOp (G.weightedLapMatrix w) ((w s(u, v) / p s(u, v)) •
        rankOnePair u v)) = edgeLeverageScore G w s(u, v) / p s(u, v)
    rw [spectralNorm_normalizedOp_rankOnePairSym2 hw hc u v, edgeLeverageScore_of_adj w huv,
      div_mul_eq_mul_div]

end EnergyGeometry

end Papers.arxiv_2609_09255

end
