module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12069.StateSpaceModel

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Star.Real
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Topology.Instances.Matrix

/-!
# Optimal Input Law, Maximal DARE Solutions, and Schur-Complement Tightness

This module formalizes Section II-B (Footnote 1), Section III (Theorem 1), and Section IV-A–C
(Lemmas 1–4 and closed-loop spectral radius bound) of *Feedback Capacity of Stationary Gaussian
Channels: An Optimal Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag, `arXiv:2609.12069v1`)
under standard Lean axioms:

1. **Maximal filtering DARE solution and closed-loop spectral radius bound**:
   - Maximal positive-semidefinite DARE solution predicate `IsMaximalFilteringDARE`, existence
     `exists_isMaximalFilteringDARE` via monotone Riccati value iteration from the Stein upper
     bound $\sum_{k=0}^\infty F^k G U G^\top (F^\top)^k$, and the closed-loop spectral radius
     bound $\rho(F - K_p H) \le 1$ (`forall_mem_spectrum_norm_le_one_of_isMaximalFilteringDARE`,
     `spectralRadius_le_one_of_isMaximalFilteringDARE`).
2. **Lyapunov perturbation matrix and non-white positivity (Lemma 3)**:
   - Unique positive-semidefinite solution `lyapunovXi` to $\Xi = F \Xi F^\top + K_p K_p^\top$
     (`lyapunovXi_posSemidef`, `lyapunovXi_isSymm`, `lyapunovXi_eq`, `eq_lyapunovXi_of_eq`) and
     strict positivity $H \Xi H^\top > 0$ under non-white observer dynamics
     (`quad_lyapunovXi_pos`).
3. **Decision-matrix perturbation and kernel invariance (Lemma 4)**:
   - Block perturbation `perturbDeltaQ` and its affine actions on `decisionMatrix`, `psiY`, and
     `riccatiLMI` (`decisionMatrix_add_perturbDeltaQ`, `psiY_add_perturbDeltaQ`,
     `riccatiLMI_add_perturbDeltaQ`).
   - Kernel characterization `ker_decisionMatrix_iff` via completion of squares and invariance
     `lyapunovXi_mulVec_eq_zero_of_mulVec_eq_zero` when $\mathrm{Schur}(Q) > 0$ and
     $\mathrm{Schur}(\mathcal{L}(Q)) = 0$.
4. **Schur-complement tightness, maximal Riccati LMI solution, and optimal input law (Lemmas 1–2
   and Theorem 1)**:
   - Lemma 1 (`schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero`): every optimizer with
     $\mathrm{Schur}(\mathcal{L}(Q)) = 0$ satisfies $\mathrm{Schur}(Q) = 0$.
   - Lemma 2 (`exists_maximal_schurLMI_eq_zero`): existence of a maximal increment $Z_+ \succeq 0$
     achieving $\mathrm{Schur}(\mathcal{L}(Q_{\widehat{\Sigma} + Z_+})) = 0$.
   - Theorem 1 (`schurQ_mono_of_posSemidef_sub`, `feedbackIndepVar_eq_zero_of_isOptimalPair`,
     `stationaryInputLaw_eq_of_isOptimalPair`): every optimal pair $(\Gamma, \widehat{\Sigma})$
     satisfies $M = P - \Gamma \widehat{\Sigma}^\dagger \Gamma^\top = 0$, eliminating the
     feedback-independent Gaussian component in the stationary input law.

## Main declarations

- `Papers.arxiv_2609_12069.IsMaximalFilteringDARE`,
  `Papers.arxiv_2609_12069.exists_isMaximalFilteringDARE`,
  `Papers.arxiv_2609_12069.forall_mem_spectrum_norm_le_one_of_isMaximalFilteringDARE`,
  `Papers.arxiv_2609_12069.spectralRadius_le_one_of_isMaximalFilteringDARE`.
- `Papers.arxiv_2609_12069.lyapunovXi`, `Papers.arxiv_2609_12069.lyapunovXi_posSemidef`,
  `Papers.arxiv_2609_12069.lyapunovXi_isSymm`, `Papers.arxiv_2609_12069.lyapunovXi_eq`,
  `Papers.arxiv_2609_12069.eq_lyapunovXi_of_eq`, `Papers.arxiv_2609_12069.quad_lyapunovXi_pos`.
- `Papers.arxiv_2609_12069.perturbDeltaQ`,
  `Papers.arxiv_2609_12069.decisionMatrix_add_perturbDeltaQ`,
  `Papers.arxiv_2609_12069.psiY_add_perturbDeltaQ`,
  `Papers.arxiv_2609_12069.riccatiLMI_add_perturbDeltaQ`,
  `Papers.arxiv_2609_12069.ker_decisionMatrix_iff`,
  `Papers.arxiv_2609_12069.lyapunovXi_mulVec_eq_zero_of_mulVec_eq_zero`.
- `Papers.arxiv_2609_12069.schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero`,
  `Papers.arxiv_2609_12069.exists_maximal_schurLMI_eq_zero`,
  `Papers.arxiv_2609_12069.schurQ_mono_of_posSemidef_sub`,
  `Papers.arxiv_2609_12069.feedbackIndepVar_eq_zero_of_isOptimalPair`,
  `Papers.arxiv_2609_12069.stationaryInputLaw_eq_of_isOptimalPair`.

## Source correspondence

- Section II-B Footnote 1 & Section IV-C (`\eqref{eq:implant_unreachable}`):
  `IsMaximalFilteringDARE`, `exists_isMaximalFilteringDARE`,
  `forall_mem_spectrum_norm_le_one_of_isMaximalFilteringDARE`,
  `spectralRadius_le_one_of_isMaximalFilteringDARE`.
- Section IV-B Lemma 3: `lyapunovXi`, `lyapunovXi_posSemidef`,
  `lyapunovXi_isSymm`, `lyapunovXi_eq`, `eq_lyapunovXi_of_eq`, `quad_lyapunovXi_pos`.
- Section IV-B Lemma 4: `perturbDeltaQ`,
  `decisionMatrix_add_perturbDeltaQ`, `psiY_add_perturbDeltaQ`, `riccatiLMI_add_perturbDeltaQ`,
  `ker_decisionMatrix_iff`, `lyapunovXi_mulVec_eq_zero_of_mulVec_eq_zero`.
- Section IV-A Lemma 1:
  `schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero`.
- Section IV-A Lemma 2: `exists_maximal_schurLMI_eq_zero`.
- Section III Theorem 1: `schurQ_mono_of_posSemidef_sub`,
  `feedbackIndepVar_eq_zero_of_isOptimalPair`, `stationaryInputLaw_eq_of_isOptimalPair`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped InnerProductSpace Topology Matrix MatrixOrder

namespace Papers.arxiv_2609_12069

/-! ### Private matrix positivity, continuity, and generalized Riccati helpers -/

private lemma posSemidef_mul_transpose_self {m n : Type*} [Fintype n] [Finite m]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (M * S * Mᵀ).PosSemidef := by
  have h := hS.conjTranspose_mul_mul_same Mᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

private lemma mul_posSemidef_transpose_apply_nonneg {n : Type*} [Fintype n]
    (M : Matrix (Fin 1) n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    0 ≤ (M * S * Mᵀ) 0 0 :=
  (posSemidef_mul_transpose_self M hS).diag_nonneg

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private noncomputable def generalizedRiccatiOp {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (B₀ : Matrix (Fin d) (Fin 1) ℝ) (Ψ₀ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let ΨZ := (H * Z * Hᵀ) 0 0 + Ψ₀
  let KZ := ΨZ⁻¹ • (F * Z * Hᵀ + B₀)
  F * Z * Fᵀ + A₀ - ΨZ • (KZ * KZᵀ)

private lemma generalizedRiccatiOp_eq_riccatiStep {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (B₀ : Matrix (Fin d) (Fin 1) ℝ) {Ψ₀ : ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hΨ₀ : Ψ₀ ≠ 0) (hΨZ : (H * Z * Hᵀ) 0 0 + Ψ₀ ≠ 0) (hZ : Z.IsSymm) :
    generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z =
      Matrix.riccatiStep (F - Ψ₀⁻¹ • (B₀ * H))ᵀ Hᵀ
        (A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ)) (RMat Ψ₀) Z := by
  set S : ℝ := (H * Z * Hᵀ) 0 0
  set ΨZ : ℝ := S + Ψ₀
  set Kraw : Matrix (Fin d) (Fin 1) ℝ := F * Z * Hᵀ
  have hHZH : H * Z * Hᵀ = RMat S := eq_RMat (H * Z * Hᵀ)
  have hHKraw : (F * Z * Hᵀ)ᵀ = H * Z * Fᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hZ.eq, Matrix.mul_assoc]
  have hHess : lqrControlHessian Hᵀ (RMat Ψ₀) Z = RMat ΨZ := by
    rw [lqrControlHessian_def, transpose_transpose, hHZH, ← RMat_add, add_comm Ψ₀ S]
  have hAt : ((F - Ψ₀⁻¹ • (B₀ * H))ᵀ)ᵀ = F - Ψ₀⁻¹ • (B₀ * H) := by simp
  have hA : (F - Ψ₀⁻¹ • (B₀ * H))ᵀ = Fᵀ - Ψ₀⁻¹ • (Hᵀ * B₀ᵀ) := by
    rw [transpose_sub, transpose_smul, transpose_mul]
  have hAtSB : ((F - Ψ₀⁻¹ • (B₀ * H))ᵀ)ᵀ * Z * Hᵀ = Kraw - (Ψ₀⁻¹ * S) • B₀ := by
    rw [hAt, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    have h1 : B₀ * H * Z * Hᵀ = S • B₀ := by
      calc B₀ * H * Z * Hᵀ = B₀ * (H * Z * Hᵀ) := by simp only [Matrix.mul_assoc]
        _ = B₀ * RMat S := by rw [hHZH]
        _ = S • B₀ := mul_RMat B₀ S
    rw [h1, smul_smul]
  have hBSA : (Hᵀ)ᵀ * Z * (F - Ψ₀⁻¹ • (B₀ * H))ᵀ = Krawᵀ - (Ψ₀⁻¹ * S) • B₀ᵀ := by
    have htr := congrArg Matrix.transpose hAtSB
    simpa only [transpose_mul, transpose_sub, transpose_smul, transpose_transpose, hZ.eq,
      Matrix.mul_assoc] using htr
  have hAtSA : ((F - Ψ₀⁻¹ • (B₀ * H))ᵀ)ᵀ * Z * (F - Ψ₀⁻¹ • (B₀ * H))ᵀ =
      F * Z * Fᵀ - Ψ₀⁻¹ • (Kraw * B₀ᵀ + B₀ * Krawᵀ) + (Ψ₀⁻¹ * Ψ₀⁻¹ * S) • (B₀ * B₀ᵀ) := by
    rw [hAt, hA, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
    have h1 : F * Z * (Hᵀ * B₀ᵀ) = Kraw * B₀ᵀ := by simp [Kraw, Matrix.mul_assoc]
    have h2 : B₀ * H * Z * Fᵀ = B₀ * Krawᵀ := by rw [hHKraw]; simp [Matrix.mul_assoc]
    have h3 : Ψ₀⁻¹ • (Ψ₀⁻¹ • (B₀ * H * Z) * (Hᵀ * B₀ᵀ)) = (Ψ₀⁻¹ * Ψ₀⁻¹ * S) • (B₀ * B₀ᵀ) := by
      rw [Matrix.smul_mul, smul_smul]
      calc (Ψ₀⁻¹ * Ψ₀⁻¹) • (B₀ * H * Z * (Hᵀ * B₀ᵀ))
          = (Ψ₀⁻¹ * Ψ₀⁻¹) • (B₀ * (H * Z * Hᵀ) * B₀ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (Ψ₀⁻¹ * Ψ₀⁻¹) • (B₀ * RMat S * B₀ᵀ) := by rw [hHZH]
        _ = (Ψ₀⁻¹ * Ψ₀⁻¹) • ((S • B₀) * B₀ᵀ) := by rw [mul_RMat]
        _ = (Ψ₀⁻¹ * Ψ₀⁻¹ * S) • (B₀ * B₀ᵀ) := by rw [Matrix.smul_mul, smul_smul]
    rw [h1, h2, h3]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hgain_term :
      ΨZ • ((ΨZ⁻¹ • (Kraw + B₀)) * (ΨZ⁻¹ • (Kraw + B₀))ᵀ) =
        ΨZ⁻¹ • (Kraw * Krawᵀ) + ΨZ⁻¹ • (Kraw * B₀ᵀ + B₀ * Krawᵀ) + ΨZ⁻¹ • (B₀ * B₀ᵀ) := by
    rw [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hΨZ]; ring
  have hricc_term :
      ((F - Ψ₀⁻¹ • (B₀ * H))ᵀ)ᵀ * Z * Hᵀ * (lqrControlHessian Hᵀ (RMat Ψ₀) Z)⁻¹ *
          ((Hᵀ)ᵀ * Z * (F - Ψ₀⁻¹ • (B₀ * H))ᵀ) =
        ΨZ⁻¹ • (Kraw * Krawᵀ) - (ΨZ⁻¹ * (Ψ₀⁻¹ * S)) • (Kraw * B₀ᵀ + B₀ * Krawᵀ) +
          (ΨZ⁻¹ * ((Ψ₀⁻¹ * S) * (Ψ₀⁻¹ * S))) • (B₀ * B₀ᵀ) := by
    rw [hHess, RMat_inv, hAtSB, hBSA, mul_RMat, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  dsimp only [generalizedRiccatiOp]
  rw [riccatiStep_def, hAtSA, hgain_term, hricc_term]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hΨ₀, hΨZ]; ring

private lemma tendsto_riccatiStep_of_tendsto {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ riccatiStep A B Q R (P k)) atTop (𝓝 (riccatiStep A B Q R Pstar)) := by
  have hSinv : ContinuousAt (fun M ↦ (lqrControlHessian B R M)⁻¹) Pstar := by
    simp only [lqrControlHessian_def]
    exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).continuousAt.matrix_inv (posDef_lqrControlHessian B hR hPstar).det_pos.ne'
  have hg : Continuous fun p : Matrix n n ℝ × Matrix m m ℝ ↦
      Q + Aᵀ * p.1 * A - Aᵀ * p.1 * B * p.2 * (Bᵀ * p.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub
      ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
          continuous_const))
  simpa only [Function.comp_def, riccatiStep_def] using
    (hg.tendsto (Pstar, (lqrControlHessian B R Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))

private lemma exists_maximal_generalizedRiccatiOp {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {A₀ : Matrix (Fin d) (Fin d) ℝ} {B₀ : Matrix (Fin d) (Fin 1) ℝ} {Ψ₀ : ℝ}
    (hF : F.IsSchurStable) (hΨ₀ : 0 < Ψ₀) (hA₀ : A₀.PosSemidef)
    (hQ₀ : (A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ)).PosSemidef) :
    ∃ Z_plus : Matrix (Fin d) (Fin d) ℝ,
      Z_plus.PosSemidef ∧
      generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z_plus = Z_plus ∧
      ∀ Z : Matrix (Fin d) (Fin d) ℝ,
        Z.PosSemidef → (generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z - Z).PosSemidef →
          (Z_plus - Z).PosSemidef := by
  let A_ric : Matrix (Fin d) (Fin d) ℝ := (F - Ψ₀⁻¹ • (B₀ * H))ᵀ
  let B_ric : Matrix (Fin d) (Fin 1) ℝ := Hᵀ
  let Q_ric : Matrix (Fin d) (Fin d) ℝ := A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ)
  let R_ric : Matrix (Fin 1) (Fin 1) ℝ := RMat Ψ₀
  have hR_posDef : R_ric.PosDef := posDef_RMat_iff.mpr hΨ₀
  have hΨZ_pos : ∀ {Z : Matrix (Fin d) (Fin d) ℝ}, Z.PosSemidef → 0 < (H * Z * Hᵀ) 0 0 + Ψ₀ :=
    fun hZ ↦ by linarith [mul_posSemidef_transpose_apply_nonneg H hZ]
  have hop_eq : ∀ {Z : Matrix (Fin d) (Fin d) ℝ}, Z.PosSemidef →
      generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z = Matrix.riccatiStep A_ric B_ric Q_ric R_ric Z :=
    fun hZ ↦ generalizedRiccatiOp_eq_riccatiStep F H A₀ B₀ hΨ₀.ne'
      (hΨZ_pos hZ).ne' hZ.isHermitian.isSymm
  obtain ⟨M, hM_eq⟩ : ∃ M, M = Matrix.steinSeries Fᵀ A₀ := ⟨_, rfl⟩
  have hM_psd : M.PosSemidef := hM_eq ▸ hF.transpose.posSemidef_steinSeries hA₀
  have hM_stein : M - F * M * Fᵀ = A₀ := by
    have hs := hF.transpose.steinLinearMap_steinSeries A₀
    rw [← hM_eq, steinLinearMap_apply, transpose_transpose] at hs
    exact hs
  have hM_ub : ∀ {Z : Matrix (Fin d) (Fin d) ℝ},
      Z.PosSemidef → (generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z - Z).PosSemidef →
        (M - Z).PosSemidef := by
    intro Z hZ hsub
    set ΨZ := (H * Z * Hᵀ) 0 0 + Ψ₀
    set KZ := ΨZ⁻¹ • (F * Z * Hᵀ + B₀)
    have hdiff_eq : A₀ - (Z - F * Z * Fᵀ) =
        (generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z - Z) + ΨZ • (KZ * KZᵀ) := by
      dsimp only [generalizedRiccatiOp, ΨZ, KZ]; abel
    have hD_psd : (A₀ - (Z - F * Z * Fᵀ)).PosSemidef := by
      rw [hdiff_eq]
      have hK_psd : (KZ * KZᵀ).PosSemidef := by
        simpa only [Matrix.mul_one] using posSemidef_mul_transpose_self KZ PosDef.one.posSemidef
      exact hsub.add (hK_psd.smul (hΨZ_pos hZ).le)
    have hstein : steinLinearMap Fᵀ (M - Z) = A₀ - (Z - F * Z * Fᵀ) := by
      rw [steinLinearMap_apply, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, ← hM_stein]
      abel
    rw [hF.transpose.eq_steinSeries_of_steinLinearMap_eq hstein]
    exact hF.transpose.posSemidef_steinSeries hD_psd
  let P : ℕ → Matrix (Fin d) (Fin d) ℝ := Matrix.riccatiIter A_ric B_ric Q_ric R_ric M
  have hP_psd : ∀ k : ℕ, (P k).PosSemidef :=
    posSemidef_riccatiIter A_ric B_ric hQ₀ hR_posDef hM_psd
  have hP01 : (P 0 - P 1).PosSemidef := by
    dsimp only [P]
    rw [riccatiIter_succ, riccatiIter_zero, ← hop_eq hM_psd]
    set ΨM : ℝ := (H * M * Hᵀ) 0 0 + Ψ₀
    set KM : Matrix (Fin d) (Fin 1) ℝ := ΨM⁻¹ • (F * M * Hᵀ + B₀)
    have hstepM : generalizedRiccatiOp F H A₀ B₀ Ψ₀ M = F * M * Fᵀ + A₀ - ΨM • (KM * KMᵀ) := rfl
    have heq : M - generalizedRiccatiOp F H A₀ B₀ Ψ₀ M = ΨM • (KM * KMᵀ) := by
      rw [hstepM, ← hM_stein]; abel
    rw [heq]
    have hKM_psd : (KM * KMᵀ).PosSemidef := by
      simpa only [Matrix.mul_one] using posSemidef_mul_transpose_self KM PosDef.one.posSemidef
    exact hKM_psd.smul (hΨZ_pos hM_psd).le
  have hP_anti : ∀ k : ℕ, (P k - P (k + 1)).PosSemidef := by
    intro k; induction k with
    | zero => exact hP01
    | succ k ih =>
      dsimp only [P]
      rw [riccatiIter_succ, riccatiIter_succ]
      exact posSemidef_riccatiStep_sub_riccatiStep A_ric B_ric hQ₀ hR_posDef (hP_psd (k + 1)) ih
  let S : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ M - P k
  have hS_mono : ∀ k : ℕ, (S (k + 1) - S k).PosSemidef := fun k ↦ by
    have heq : S (k + 1) - S k = P k - P (k + 1) := by dsimp only [S]; abel
    rw [heq]; exact hP_anti k
  have hS_bdd : ∀ k : ℕ, (M - S k).PosSemidef := fun k ↦ by
    have heq : M - S k = P k := by dsimp only [S]; abel
    rw [heq]; exact hP_psd k
  let Z_plus : Matrix (Fin d) (Fin d) ℝ := M - Matrix.loewnerLim S
  have hS_lim : Tendsto S atTop (𝓝 (Matrix.loewnerLim S)) := tendsto_loewnerLim hS_mono hS_bdd
  have hP_lim : Tendsto P atTop (𝓝 Z_plus) := by
    simpa only [P, S, Z_plus, sub_sub_cancel] using (tendsto_const_nhds (x := M)).sub hS_lim
  have hZp_psd : Z_plus.PosSemidef := posSemidef_sub_loewnerLim hS_mono hS_bdd
  have hZp_ricc : Matrix.riccatiStep A_ric B_ric Q_ric R_ric Z_plus = Z_plus :=
    tendsto_nhds_unique (tendsto_riccatiStep_of_tendsto hR_posDef hZp_psd hP_lim)
      (hP_lim.comp (tendsto_add_atTop_nat 1))
  refine ⟨Z_plus, hZp_psd, ?_, ?_⟩
  · rw [hop_eq hZp_psd, hZp_ricc]
  · intro Z hZ hsub
    have hZ_ricc : (Matrix.riccatiStep A_ric B_ric Q_ric R_ric Z - Z).PosSemidef := by
      rwa [← hop_eq hZ]
    have hPZ : ∀ k : ℕ, (P k - Z).PosSemidef := by
      intro k; induction k with
      | zero => exact hM_ub hZ hsub
      | succ k ih =>
        dsimp only [P]
        rw [riccatiIter_succ]
        have hstep := posSemidef_riccatiStep_sub_riccatiStep A_ric B_ric hQ₀ hR_posDef hZ ih
        have heq : Matrix.riccatiStep A_ric B_ric Q_ric R_ric (P k) - Z =
            (Matrix.riccatiStep A_ric B_ric Q_ric R_ric (P k) -
              Matrix.riccatiStep A_ric B_ric Q_ric R_ric Z) +
            (Matrix.riccatiStep A_ric B_ric Q_ric R_ric Z - Z) := by abel
        rw [heq]
        exact hstep.add hZ_ricc
    have hlim_sub : Tendsto (fun k ↦ P k - Z) atTop (𝓝 (Z_plus - Z)) :=
      hP_lim.sub tendsto_const_nhds
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim_sub (Eventually.of_forall hPZ)

/-! ### Section II-B & IV-C: Maximal filtering DARE solution and spectral radius bound -/

/-- Predicate stating that $\Sigma \succeq 0$ is the maximal positive-semidefinite solution to the
filtering discrete algebraic Riccati equation: $\Sigma$ solves `IsFilteringDARE` and
$\Sigma - \Sigma' \succeq 0$ for every other positive-semidefinite solution $\Sigma'$. -/
def IsMaximalFilteringDARE {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsFilteringDARE F G H U L R «Σ» ∧
    ∀ «Σ'» : Matrix (Fin d) (Fin d) ℝ, IsFilteringDARE F G H U L R «Σ'» → («Σ» - «Σ'»).PosSemidef

/-- Definitional formula for `IsMaximalFilteringDARE`. -/
theorem isMaximalFilteringDARE_def {d q : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (U : Matrix (Fin q) (Fin q) ℝ) (L : Matrix (Fin q) (Fin 1) ℝ) (R : ℝ)
    («Σ» : Matrix (Fin d) (Fin d) ℝ) :
    IsMaximalFilteringDARE F G H U L R «Σ» =
      (IsFilteringDARE F G H U L R «Σ» ∧
        ∀ «Σ'» : Matrix (Fin d) (Fin d) ℝ,
          IsFilteringDARE F G H U L R «Σ'» → («Σ» - «Σ'»).PosSemidef) := rfl

/-- Characterization of `IsMaximalFilteringDARE`. -/
@[simp, grind =]
theorem isMaximalFilteringDARE_iff {d q : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {U : Matrix (Fin q) (Fin q) ℝ} {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ}
    {«Σ» : Matrix (Fin d) (Fin d) ℝ} :
    IsMaximalFilteringDARE F G H U L R «Σ» ↔
      IsFilteringDARE F G H U L R «Σ» ∧
        ∀ «Σ'» : Matrix (Fin d) (Fin d) ℝ,
          IsFilteringDARE F G H U L R «Σ'» → («Σ» - «Σ'»).PosSemidef := Iff.rfl

/-- Existence of a maximal positive-semidefinite solution to the filtering discrete algebraic
Riccati equation whenever $F$ is Schur stable, the joint disturbance covariance is positive
semidefinite, and $R > 0$. -/
theorem exists_isMaximalFilteringDARE {d q : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {U : Matrix (Fin q) (Fin q) ℝ} {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R).PosSemidef) (hR : 0 < R) :
    ∃ «Σ» : Matrix (Fin d) (Fin d) ℝ, IsMaximalFilteringDARE F G H U L R «Σ» := by
  have hU_psd : U.PosSemidef := by
    simpa only [noiseCovMatrix_def, toBlocks_fromBlocks₁₁] using hcov.toBlocks₁₁
  have hA₀ : (G * U * Gᵀ).PosSemidef := posSemidef_mul_transpose_self G hU_psd
  have hU_schur : (U - R⁻¹ • (L * Lᵀ)).PosSemidef := by
    have h1 := (posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hcov).2.2
    rwa [hermitianPseudoInverse_RMat_of_pos hR, mul_RMat, Matrix.smul_mul] at h1
  have hQ₀ : (G * U * Gᵀ - R⁻¹ • ((G * L) * (G * L)ᵀ)).PosSemidef := by
    have heq : G * U * Gᵀ - R⁻¹ • ((G * L) * (G * L)ᵀ) = G * (U - R⁻¹ • (L * Lᵀ)) * Gᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]; exact posSemidef_mul_transpose_self G hU_schur
  obtain ⟨Sigma, hSigma_psd, hSigma_fp, hSigma_max⟩ :=
    exists_maximal_generalizedRiccatiOp (H := H) (B₀ := G * L) hF hR hA₀ hQ₀
  have hstep_eq : ∀ {S : Matrix (Fin d) (Fin d) ℝ},
      filteringRiccatiStep F G H U L R S =
        generalizedRiccatiOp F H (G * U * Gᵀ) (G * L) R S := fun {_} ↦ by
    simp [filteringRiccatiStep_def, generalizedRiccatiOp, kalmanPsi_def, kalmanGainP_def]
  refine ⟨Sigma, ⟨hSigma_psd, ?_⟩, fun Sigma' ⟨hSigma'_psd, hSigma'_dare⟩ ↦ ?_⟩
  · rw [hstep_eq]; exact hSigma_fp
  · refine hSigma_max Sigma' hSigma'_psd ?_
    rw [← hstep_eq, hSigma'_dare, sub_self]
    exact PosSemidef.zero

/-- Every complex eigenvalue $\mu$ of the closed-loop filtering matrix $F - K_p H$ associated with
a maximal positive-semidefinite filtering DARE solution satisfies $|\mu| \le 1$. -/
theorem forall_mem_spectrum_norm_le_one_of_isMaximalFilteringDARE {d q : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d) (Fin q) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {U : Matrix (Fin q) (Fin q) ℝ}
    {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ} {«Σ» : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R).PosSemidef) (hR : 0 < R)
    (hmax : IsMaximalFilteringDARE F G H U L R «Σ»)
    {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((F - kalmanGainP F G H L R «Σ» * H).map Complex.ofRealHom)) :
    ‖μ‖ ≤ 1 := by
  by_contra! hgt
  obtain ⟨⟨hSigma_psd, hSigma_dare⟩, hSigma_dom⟩ := hmax
  set Kp := kalmanGainP F G H L R «Σ»
  set F₀ := F - Kp * H
  set Ψ := kalmanPsi H R «Σ»
  have hΨ_pos : 0 < Ψ := kalmanPsi_pos H hSigma_psd hR
  -- Obtain a nonzero right eigenvector `v` of `F₀` for eigenvalue `μ`
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hF₀v⟩ := hμ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  -- Form rank-1/2 real PSD perturbation `Δ = Re(v v*)` and rank-1 vector `u = Re(μ (H v)* v)`
  let Δ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (v i * star (v j)).re
  let hv : ℂ := ∑ k : Fin d, (H 0 k : ℂ) * v k
  let s : ℝ := Complex.normSq hv
  let u : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ (μ * star hv * v i).re
  have hs_nonneg : 0 ≤ s := Complex.normSq_nonneg hv
  have hΔ_symm : Δ.IsSymm := by
    ext i j
    simp only [Δ, transpose_apply, Matrix.of_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hΔ_quad : ∀ x : Fin d → ℝ,
      x ⬝ᵥ (Δ *ᵥ x) = Complex.normSq (∑ i : Fin d, (x i : ℂ) * v i) := by
    intro x
    let z : ℂ := ∑ i : Fin d, (x i : ℂ) * v i
    have hzz : z * star z = ∑ i : Fin d, ∑ j : Fin d,
        ((x i * x j : ℝ) : ℂ) * (v i * star (v j)) := by
      simp only [z, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hre := congrArg Complex.re hzz
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.re_sum,
      Complex.re_ofReal_mul] at hre
    have hquad_sum : x ⬝ᵥ (Δ *ᵥ x) =
        ∑ i : Fin d, ∑ j : Fin d, x i * x j * (v i * star (v j)).re := by
      simp only [dotProduct, mulVec, Δ, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad_sum]; exact hre.symm
  have hΔ_psd : Δ.PosSemidef :=
    posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg hΔ_symm fun x ↦ by
      rw [hΔ_quad]; exact Complex.normSq_nonneg _
  have hΔ_i₀ : 0 < Δ i₀ i₀ := by
    change 0 < (v i₀ * star (v i₀)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hi₀
  have hFv : ∀ i : Fin d, ∑ k : Fin d, (F i k : ℂ) * v k = μ * v i + hv * (Kp i 0 : ℂ) := by
    intro i
    have h1 : ∑ k : Fin d, ((F i k - Kp i 0 * H 0 k : ℝ) : ℂ) * v k = μ * v i := by
      simpa [F₀, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_one] using congrFun hF₀v i
    have h2 : (∑ k : Fin d, (F i k : ℂ) * v k) - hv * (Kp i 0 : ℂ) = μ * v i := by
      rw [← h1]
      simp only [hv, Complex.ofReal_sub, Complex.ofReal_mul, Finset.sum_mul, sub_mul,
        Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact sub_eq_iff_eq_add.mp h2
  have hHΔH : (H * Δ * Hᵀ) 0 0 = s := by
    have h1 : (fun k ↦ H 0 k) ⬝ᵥ (Δ *ᵥ (fun k ↦ H 0 k)) = s := by rw [hΔ_quad]
    rw [← h1]
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hFΔH : F * Δ * Hᵀ = u + s • Kp := by
    ext i j
    rw [Fin.eq_zero j]
    have hprod : (∑ k : Fin d, (F i k : ℂ) * v k) * star hv =
        ∑ k : Fin d, ∑ l : Fin d, ((F i k * H 0 l : ℝ) : ℂ) * (v k * star (v l)) := by
      simp only [hv, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hFv i] at hprod
    have hre := congrArg Complex.re hprod
    have hre_lhs : ((μ * v i + hv * (Kp i 0 : ℂ)) * star hv).re = (u + s • Kp) i 0 := by
      rw [add_mul, mul_comm hv (Kp i 0 : ℂ), mul_assoc (Kp i 0 : ℂ), Complex.star_def,
        Complex.mul_conj, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hs_eq : (Complex.normSq hv : ℝ) = s := rfl
      rw [hs_eq]
      simp only [u, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hre_rhs :
        (∑ k : Fin d, ∑ l : Fin d, ((F i k * H 0 l : ℝ) : ℂ) * (v k * star (v l))).re =
          (F * Δ * Hᵀ) i 0 := by
      simp only [Matrix.mul_apply, transpose_apply, Δ, Matrix.of_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hre_lhs, hre_rhs] at hre
    exact hre.symm
  have hFΔF : F * Δ * Fᵀ = (‖μ‖ ^ 2) • Δ + u * Kpᵀ + Kp * uᵀ + s • (Kp * Kpᵀ) := by
    ext i j
    have hprod : (∑ k : Fin d, (F i k : ℂ) * v k) * star (∑ l : Fin d, (F j l : ℂ) * v l) =
        ∑ k : Fin d, ∑ l : Fin d, ((F i k * F j l : ℝ) : ℂ) * (v k * star (v l)) := by
      simp only [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hFv i, hFv j] at hprod
    have hre := congrArg Complex.re hprod
    have hexp : (μ * v i + hv * (Kp i 0 : ℂ)) * star (μ * v j + hv * (Kp j 0 : ℂ)) =
        (μ * star μ) * (v i * star (v j)) +
          (Kp j 0 : ℂ) * (μ * star hv * v i) +
          (Kp i 0 : ℂ) * (star μ * hv * star (v j)) +
          (((Kp i 0 * Kp j 0 : ℝ) : ℂ) * (hv * star hv)) := by
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have h3_re : (star μ * hv * star (v j)).re = (μ * star hv * v j).re := by
      have hconj : star μ * hv * star (v j) = star (μ * star hv * v j) := by
        simp only [star_mul, star_star]; ring
      rw [hconj, Complex.star_def, Complex.conj_re]
    have hre_lhs :
        ((μ * v i + hv * (Kp i 0 : ℂ)) * star (μ * v j + hv * (Kp j 0 : ℂ))).re =
          ((‖μ‖ ^ 2) • Δ + u * Kpᵀ + Kp * uᵀ + s • (Kp * Kpᵀ)) i j := by
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, h3_re, Complex.star_def,
        Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
      have hs_eq : (Complex.normSq hv : ℝ) = s := rfl
      rw [hs_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
        Fin.sum_univ_one, Δ, u, Matrix.of_apply, smul_eq_mul, Complex.star_def,
        Complex.ofReal_re]
      ring
    have hre_rhs :
        (∑ k : Fin d, ∑ l : Fin d, ((F i k * F j l : ℝ) : ℂ) * (v k * star (v l))).re =
          (F * Δ * Fᵀ) i j := by
      simp only [Matrix.mul_apply, transpose_apply, Δ, Matrix.of_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hre_lhs, hre_rhs] at hre
    exact hre.symm
  -- Choose `α > 0` small enough that `filteringRiccatiStep ... (Σ + α • Δ) - (Σ + α • Δ) ≥ 0`
  let C_den : ℝ := ‖μ‖ ^ 2 * s + 1
  have hC_pos : 0 < C_den := by dsimp [C_den]; positivity
  let α : ℝ := Ψ * (‖μ‖ ^ 2 - 1) / C_den
  have hα_pos : 0 < α := div_pos (mul_pos hΨ_pos (by nlinarith [norm_nonneg μ])) hC_pos
  have hα_bound : α * (‖μ‖ ^ 2 * s) ≤ Ψ * (‖μ‖ ^ 2 - 1) := by
    have h1 : α * C_den = Ψ * (‖μ‖ ^ 2 - 1) := div_mul_cancel₀ _ hC_pos.ne'
    have h2 : ‖μ‖ ^ 2 * s ≤ C_den := by dsimp [C_den]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hα_pos.le]
  let Sigma0 : Matrix (Fin d) (Fin d) ℝ := «Σ» + α • Δ
  have hSigma0_psd : Sigma0.PosSemidef := hSigma_psd.add (hΔ_psd.smul hα_pos.le)
  have hΨ₀_eq : kalmanPsi H R Sigma0 = Ψ + α * s := by
    dsimp only [Sigma0]
    rw [kalmanPsi_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hHΔH]
    simp only [Ψ, kalmanPsi_def]; ring
  have hΨ₀_pos : 0 < Ψ + α * s := by positivity
  have hKp₀_eq : kalmanGainP F G H L R Sigma0 = Kp + (α * (Ψ + α * s)⁻¹) • u := by
    rw [kalmanGainP_def, hΨ₀_eq]
    have hnum : F * Sigma0 * Hᵀ + G * L = (Ψ + α * s) • Kp + α • u := by
      have hbase : F * «Σ» * Hᵀ + G * L = Ψ • Kp := by
        dsimp only [Kp, Ψ]
        rw [kalmanGainP_def, smul_smul, mul_inv_cancel₀ hΨ_pos.ne', one_smul]
      calc F * Sigma0 * Hᵀ + G * L
          = (F * «Σ» * Hᵀ + G * L) + α • (F * Δ * Hᵀ) := by
              dsimp only [Sigma0]
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; abel
        _ = Ψ • Kp + α • (u + s • Kp) := by rw [hbase, hFΔH]
        _ = (Ψ + α * s) • Kp + α • u := by rw [smul_add, smul_smul, add_smul]; abel
    rw [hnum, smul_add, smul_smul, inv_mul_cancel₀ hΨ₀_pos.ne', one_smul, smul_smul,
      mul_comm (Ψ + α * s)⁻¹ α]
  have hricc_diff : filteringRiccatiStep F G H U L R Sigma0 - Sigma0 =
      (α * (‖μ‖ ^ 2 - 1)) • Δ - (α ^ 2 * (Ψ + α * s)⁻¹) • (u * uᵀ) := by
    rw [filteringRiccatiStep_def, hΨ₀_eq, hKp₀_eq]
    have h1 : F * Sigma0 * Fᵀ + G * U * Gᵀ - Sigma0 =
        Ψ • (Kp * Kpᵀ) + (α * (‖μ‖ ^ 2 - 1)) • Δ + α • (u * Kpᵀ + Kp * uᵀ) +
          (α * s) • (Kp * Kpᵀ) := by
      dsimp only [Sigma0]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hFΔF]
      have hbase : F * «Σ» * Fᵀ + G * U * Gᵀ - «Σ» = Ψ • (Kp * Kpᵀ) := by
        have hd := congrArg (· - «Σ») hSigma_dare
        rw [filteringRiccatiStep_def, sub_self] at hd
        calc F * «Σ» * Fᵀ + G * U * Gᵀ - «Σ»
            = (F * «Σ» * Fᵀ + G * U * Gᵀ - Ψ • (Kp * Kpᵀ) - «Σ») + Ψ • (Kp * Kpᵀ) := by abel
          _ = 0 + Ψ • (Kp * Kpᵀ) := by rw [hd]
          _ = Ψ • (Kp * Kpᵀ) := zero_add _
      ext i j
      have hbij := congrFun (congrFun hbase i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hbij ⊢
      linarith
    have h2 : (Ψ + α * s) • ((Kp + (α * (Ψ + α * s)⁻¹) • u) *
        (Kp + (α * (Ψ + α * s)⁻¹) • u)ᵀ) =
        Ψ • (Kp * Kpᵀ) + (α * s) • (Kp * Kpᵀ) + α • (u * Kpᵀ + Kp * uᵀ) +
          (α ^ 2 * (Ψ + α * s)⁻¹) • (u * uᵀ) := by
      rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hΨ₀_pos.ne']; ring
    ext i j
    have h1ij := congrFun (congrFun h1 i) j
    have h2ij := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1ij h2ij ⊢
    linarith
  have hricc_ge : (filteringRiccatiStep F G H U L R Sigma0 - Sigma0).PosSemidef := by
    have hsymm_diff : (filteringRiccatiStep F G H U L R Sigma0 - Sigma0).IsSymm := by
      rw [hricc_diff]
      refine (hΔ_symm.smul _).sub ?_
      rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose]
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg hsymm_diff fun x ↦ ?_
    rw [hricc_diff, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    let xz : ℂ := ∑ i : Fin d, (x i : ℂ) * v i
    have hu_quad : x ⬝ᵥ ((u * uᵀ) *ᵥ x) ≤ ‖μ‖ ^ 2 * s * (x ⬝ᵥ (Δ *ᵥ x)) := by
      have hux : x ⬝ᵥ ((u * uᵀ) *ᵥ x) = (∑ i : Fin d, x i * u i 0) ^ 2 := by
        simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, dotProduct, mulVec,
          Finset.mul_sum, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hre_ux : ∑ i : Fin d, x i * u i 0 = (μ * star hv * xz).re := by
        have hprod : μ * star hv * xz =
            ∑ i : Fin d, ((x i : ℝ) : ℂ) * (μ * star hv * v i) := by
          simp only [xz, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hre := congrArg Complex.re hprod
        simp only [Complex.re_sum, Complex.re_ofReal_mul] at hre
        simpa [u] using hre.symm
      rw [hux, hre_ux, hΔ_quad]
      have hre_le : (μ * star hv * xz).re ^ 2 ≤ Complex.normSq (μ * star hv * xz) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (μ * star hv * xz).im]
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
        Complex.normSq_eq_norm_sq] at hre_le
      exact hre_le
    have hq_nn : 0 ≤ x ⬝ᵥ (Δ *ᵥ x) := by simpa using hΔ_psd.dotProduct_mulVec_nonneg x
    have hstep1 : (α ^ 2 * (Ψ + α * s)⁻¹) * (x ⬝ᵥ ((u * uᵀ) *ᵥ x)) ≤
        (α * (‖μ‖ ^ 2 - 1)) * (x ⬝ᵥ (Δ *ᵥ x)) := by
      calc (α ^ 2 * (Ψ + α * s)⁻¹) * (x ⬝ᵥ ((u * uᵀ) *ᵥ x))
          ≤ (α ^ 2 * (Ψ + α * s)⁻¹) * (‖μ‖ ^ 2 * s * (x ⬝ᵥ (Δ *ᵥ x))) :=
            mul_le_mul_of_nonneg_left hu_quad (by positivity)
        _ = (Ψ + α * s)⁻¹ * ((α * (‖μ‖ ^ 2 * s)) * (α * (x ⬝ᵥ (Δ *ᵥ x)))) := by ring
        _ ≤ (Ψ + α * s)⁻¹ * ((Ψ * (‖μ‖ ^ 2 - 1)) * (α * (x ⬝ᵥ (Δ *ᵥ x)))) := by
            gcongr
        _ = (Ψ * (Ψ + α * s)⁻¹) * ((α * (‖μ‖ ^ 2 - 1)) * (x ⬝ᵥ (Δ *ᵥ x))) := by ring
        _ ≤ 1 * ((α * (‖μ‖ ^ 2 - 1)) * (x ⬝ᵥ (Δ *ᵥ x))) := by
            have hΨ_le1 : Ψ * (Ψ + α * s)⁻¹ ≤ 1 := by
              rw [mul_inv_le_iff₀ hΨ₀_pos]; linarith [mul_nonneg hα_pos.le hs_nonneg]
            have hrem_nn : 0 ≤ (α * (‖μ‖ ^ 2 - 1)) * (x ⬝ᵥ (Δ *ᵥ x)) := by
              have : 0 ≤ ‖μ‖ ^ 2 - 1 := by nlinarith [norm_nonneg μ]
              positivity
            gcongr
        _ = (α * (‖μ‖ ^ 2 - 1)) * (x ⬝ᵥ (Δ *ᵥ x)) := one_mul _
    linarith
  -- Iterate `riccatiStep` upward from `Sigma0` to a DARE solution dominating `Sigma0`
  have hU_psd : U.PosSemidef := by
    simpa only [noiseCovMatrix_def, toBlocks_fromBlocks₁₁] using hcov.toBlocks₁₁
  have hU_schur : (U - R⁻¹ • (L * Lᵀ)).PosSemidef := by
    have h1 := (posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hcov).2.2
    rwa [hermitianPseudoInverse_RMat_of_pos hR, mul_RMat, Matrix.smul_mul] at h1
  let A_ric : Matrix (Fin d) (Fin d) ℝ := (F - R⁻¹ • (G * L * H))ᵀ
  let B_ric : Matrix (Fin d) (Fin 1) ℝ := Hᵀ
  let Q_ric : Matrix (Fin d) (Fin d) ℝ := G * (U - R⁻¹ • (L * Lᵀ)) * Gᵀ
  let R_ric : Matrix (Fin 1) (Fin 1) ℝ := RMat R
  have hR_posDef : R_ric.PosDef := posDef_RMat_iff.mpr hR
  have hQ_psd : Q_ric.PosSemidef := posSemidef_mul_transpose_self G hU_schur
  have hQ_eq : Q_ric = G * U * Gᵀ - R⁻¹ • ((G * L) * (G * L)ᵀ) := by
    dsimp only [Q_ric]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hstep_eq : ∀ {S : Matrix (Fin d) (Fin d) ℝ}, S.PosSemidef →
      filteringRiccatiStep F G H U L R S = Matrix.riccatiStep A_ric B_ric Q_ric R_ric S := by
    intro S hS
    have h1 : filteringRiccatiStep F G H U L R S =
        generalizedRiccatiOp F H (G * U * Gᵀ) (G * L) R S := by
      simp [filteringRiccatiStep_def, generalizedRiccatiOp, kalmanPsi_def, kalmanGainP_def]
    rw [h1, hQ_eq]
    exact generalizedRiccatiOp_eq_riccatiStep F H (G * U * Gᵀ) (G * L) hR.ne'
      (kalmanPsi_pos H hS hR).ne' hS.isHermitian.isSymm
  let P_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := Matrix.riccatiIter A_ric B_ric Q_ric R_ric Sigma0
  have hP_psd : ∀ k : ℕ, (P_seq k).PosSemidef :=
    posSemidef_riccatiIter A_ric B_ric hQ_psd hR_posDef hSigma0_psd
  have hP_mono : ∀ k : ℕ, (P_seq (k + 1) - P_seq k).PosSemidef := by
    intro k; induction k with
    | zero =>
      dsimp only [P_seq]
      rw [riccatiIter_succ, riccatiIter_zero, ← hstep_eq hSigma0_psd]
      exact hricc_ge
    | succ k ih =>
      dsimp only [P_seq]
      rw [riccatiIter_succ, riccatiIter_succ]
      exact posSemidef_riccatiStep_sub_riccatiStep A_ric B_ric hQ_psd hR_posDef (hP_psd k) ih
  let M_up : Matrix (Fin d) (Fin d) ℝ := Matrix.steinSeries Fᵀ (G * U * Gᵀ + Sigma0)
  have hM_up_psd : M_up.PosSemidef :=
    hF.transpose.posSemidef_steinSeries ((posSemidef_mul_transpose_self G hU_psd).add hSigma0_psd)
  have hM_up_stein : M_up = F * M_up * Fᵀ + G * U * Gᵀ + Sigma0 := by
    have hs := hF.transpose.steinLinearMap_steinSeries (G * U * Gᵀ + Sigma0)
    rw [steinLinearMap_apply, transpose_transpose] at hs
    have h1 : M_up - F * M_up * Fᵀ = G * U * Gᵀ + Sigma0 := hs
    calc M_up = (M_up - F * M_up * Fᵀ) + F * M_up * Fᵀ := by abel
      _ = G * U * Gᵀ + Sigma0 + F * M_up * Fᵀ := by rw [h1]
      _ = F * M_up * Fᵀ + G * U * Gᵀ + Sigma0 := by abel
  have hM_up_ub : ∀ k : ℕ, (M_up - P_seq k).PosSemidef := by
    intro k; induction k with
    | zero =>
      have hs : steinLinearMap Fᵀ (M_up - Sigma0) = G * U * Gᵀ + F * Sigma0 * Fᵀ := by
        rw [steinLinearMap_apply, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
        nth_rw 1 [hM_up_stein]
        abel
      dsimp only [P_seq]
      rw [riccatiIter_zero, hF.transpose.eq_steinSeries_of_steinLinearMap_eq hs]
      exact hF.transpose.posSemidef_steinSeries
        ((posSemidef_mul_transpose_self G hU_psd).add (posSemidef_mul_transpose_self F hSigma0_psd))
    | succ k ih =>
      have hPk_ricc : P_seq (k + 1) = filteringRiccatiStep F G H U L R (P_seq k) := by
        dsimp only [P_seq]
        rw [riccatiIter_succ, ← hstep_eq (hP_psd k)]
      have hle_lyap : (F * P_seq k * Fᵀ + G * U * Gᵀ - P_seq (k + 1)).PosSemidef := by
        rw [hPk_ricc, filteringRiccatiStep_def, sub_sub_self]
        have hK_psd :
            (kalmanGainP F G H L R (P_seq k) *
              (kalmanGainP F G H L R (P_seq k))ᵀ).PosSemidef := by
          simpa only [Matrix.mul_one] using
            posSemidef_mul_transpose_self (kalmanGainP F G H L R (P_seq k)) PosDef.one.posSemidef
        exact hK_psd.smul (kalmanPsi_pos H (hP_psd k) hR).le
      have hF_ih : (F * (M_up - P_seq k) * Fᵀ).PosSemidef := posSemidef_mul_transpose_self F ih
      have hcomb : M_up - P_seq (k + 1) =
          Sigma0 + F * (M_up - P_seq k) * Fᵀ +
            (F * P_seq k * Fᵀ + G * U * Gᵀ - P_seq (k + 1)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        nth_rw 1 [hM_up_stein]
        abel
      rw [hcomb]
      exact (hSigma0_psd.add hF_ih).add hle_lyap
  let Sigma_lim : Matrix (Fin d) (Fin d) ℝ := Matrix.loewnerLim P_seq
  have hlim_tendsto : Tendsto P_seq atTop (𝓝 Sigma_lim) := tendsto_loewnerLim hP_mono hM_up_ub
  have hlim_psd : Sigma_lim.PosSemidef := posSemidef_loewnerLim hSigma0_psd hP_mono hM_up_ub
  have hlim_dare : IsFilteringDARE F G H U L R Sigma_lim := by
    refine ⟨hlim_psd, ?_⟩
    rw [hstep_eq hlim_psd]
    exact tendsto_nhds_unique (tendsto_riccatiStep_of_tendsto hR_posDef hlim_psd hlim_tendsto)
      (hlim_tendsto.comp (tendsto_add_atTop_nat 1))
  have hlim_ge_Sigma0 : (Sigma_lim - Sigma0).PosSemidef :=
    posSemidef_loewnerLim_sub hP_mono hM_up_ub 0
  have hSigma_ge_lim : («Σ» - Sigma_lim).PosSemidef := hSigma_dom Sigma_lim hlim_dare
  have hneg_αΔ : (-(α • Δ)).PosSemidef := by
    have heq : -(α • Δ) = («Σ» - Sigma_lim) + (Sigma_lim - Sigma0) := by dsimp only [Sigma0]; abel
    rw [heq]; exact hSigma_ge_lim.add hlim_ge_Sigma0
  have hdiag_le : 0 ≤ (-(α • Δ)) i₀ i₀ := hneg_αΔ.diag_nonneg
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hdiag_le
  nlinarith

/-- The complex spectral radius of the closed-loop filtering matrix $F - K_p H$ associated with
a maximal positive-semidefinite filtering DARE solution is at most $1$. -/
theorem spectralRadius_le_one_of_isMaximalFilteringDARE {d q : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d) (Fin q) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {U : Matrix (Fin q) (Fin q) ℝ}
    {L : Matrix (Fin q) (Fin 1) ℝ} {R : ℝ} {«Σ» : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R).PosSemidef) (hR : 0 < R)
    (hmax : IsMaximalFilteringDARE F G H U L R «Σ») :
    spectralRadius ℂ ((F - kalmanGainP F G H L R «Σ» * H).map Complex.ofRealHom) ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  have hle := forall_mem_spectrum_norm_le_one_of_isMaximalFilteringDARE hF hcov hR hmax hμ
  exact_mod_cast hle

/-! ### Section IV-B: Lyapunov perturbation matrix and Lemma 3 (`quad_lyapunovXi_pos`) -/

/-- Unique positive-semidefinite solution $\Xi = \sum_{k=0}^\infty F^k K_p K_p^\top (F^\top)^k$
to the discrete Lyapunov equation $\Xi = F \Xi F^\top + K_p K_p^\top$. -/
noncomputable def lyapunovXi {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.steinSeries Fᵀ (Kp * Kpᵀ)

/-- Definitional formula for `lyapunovXi`. -/
theorem lyapunovXi_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ) :
    lyapunovXi F Kp = Matrix.steinSeries Fᵀ (Kp * Kpᵀ) := rfl

/-- When $F$ is Schur stable, `lyapunovXi F Kp` is positive semidefinite. -/
theorem lyapunovXi_posSemidef {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (hF : F.IsSchurStable) :
    (lyapunovXi F Kp).PosSemidef :=
  hF.transpose.posSemidef_steinSeries
    (by simpa only [Matrix.mul_one] using posSemidef_mul_transpose_self Kp PosDef.one.posSemidef)

/-- When $F$ is Schur stable, `lyapunovXi F Kp` is symmetric. -/
theorem lyapunovXi_isSymm {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (hF : F.IsSchurStable) :
    (lyapunovXi F Kp).IsSymm :=
  (lyapunovXi_posSemidef Kp hF).isHermitian.isSymm

/-- Discrete-time Lyapunov equation $\Xi = F \Xi F^\top + K_p K_p^\top$ satisfied by
`lyapunovXi F Kp` whenever $F$ is Schur stable. -/
theorem lyapunovXi_eq {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (hF : F.IsSchurStable) :
    lyapunovXi F Kp = F * lyapunovXi F Kp * Fᵀ + Kp * Kpᵀ := by
  have hs := hF.transpose.steinLinearMap_steinSeries (Kp * Kpᵀ)
  rw [steinLinearMap_apply, transpose_transpose] at hs
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hs

/-- Uniqueness of the discrete-time Lyapunov equation $\Xi = F \Xi F^\top + K_p K_p^\top$ under
Schur stability of $F$. -/
theorem eq_lyapunovXi_of_eq {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hΞ : Ξ = F * Ξ * Fᵀ + Kp * Kpᵀ) :
    Ξ = lyapunovXi F Kp := by
  rw [add_comm] at hΞ
  exact hF.transpose.eq_steinSeries_of_steinLinearMap_eq (by
    rw [steinLinearMap_apply, transpose_transpose]; exact sub_eq_of_eq_add hΞ)

/-- If $F$ is Schur stable and $(F, H, K_p)$ is non-white, then $(H \Xi H^\top)_{0,0} > 0$. -/
theorem quad_lyapunovXi_pos {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {H : Matrix (Fin 1) (Fin d) ℝ} {Kp : Matrix (Fin d) (Fin 1) ℝ}
    (hF : F.IsSchurStable) (hnw : IsNonWhiteObserver F H Kp) :
    0 < (H * lyapunovXi F Kp * Hᵀ) 0 0 := by
  let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (H * M * Hᵀ) 0 0
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have hsum : HasSum (fun k : ℕ ↦ ((H * (F ^ k) * Kp) 0 0) ^ 2)
      ((H * lyapunovXi F Kp * Hᵀ) 0 0) := by
    have hs := (hF.transpose.hasSum_steinSeries (Kp * Kpᵀ)).map φ hcont
    refine hs.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, transpose_transpose,
      ← transpose_pow]
    have hmat : H * ((F ^ k) * (Kp * Kpᵀ) * (F ^ k)ᵀ) * Hᵀ =
        (H * (F ^ k) * Kp) * (H * (F ^ k) * Kp)ᵀ := by
      rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmat]
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, sq]
  obtain ⟨k₀, hk₀⟩ := exists_markovParam_ne_zero_of_isNonWhiteObserver hF hnw
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun k ↦ sq_nonneg _) k₀ (sq_pos_of_ne_zero hk₀)

/-! ### Section IV-B: Decision-matrix perturbation and Lemma 4 (`ker_decisionMatrix_iff`) -/

/-- Block perturbation $\Delta Q = \begin{pmatrix} 0 & H \Xi \\ \Xi H^\top & -\Xi \end{pmatrix}$
used to perturb feasible decision matrices $Q_\varepsilon = Q + \varepsilon \Delta Q$. -/
def perturbDeltaQ {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ξ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 (H * Ξ) (Ξ * Hᵀ) (-Ξ)

/-- Definitional formula for `perturbDeltaQ`. -/
theorem perturbDeltaQ_def {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ) (Ξ : Matrix (Fin d) (Fin d) ℝ) :
    perturbDeltaQ H Ξ = Matrix.fromBlocks 0 (H * Ξ) (Ξ * Hᵀ) (-Ξ) := rfl

/-- Adding $\varepsilon \Delta Q$ shifts $\Gamma \mapsto \Gamma + \varepsilon H \Xi$ and
$\widehat{\Sigma} \mapsto \widehat{\Sigma} - \varepsilon \Xi$ while leaving $p$ unchanged. -/
theorem decisionMatrix_add_perturbDeltaQ {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ)
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ.IsSymm) (p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    decisionMatrix p Γ Sigmahat + ε • perturbDeltaQ H Ξ =
      decisionMatrix p (Γ + ε • (H * Ξ)) (Sigmahat - ε • Ξ) := by
  rw [decisionMatrix_def, perturbDeltaQ_def, decisionMatrix_def, fromBlocks_smul, fromBlocks_add,
    transpose_add, transpose_smul, transpose_mul, hΞ.eq, sub_eq_add_neg, smul_neg]
  simp only [smul_zero, add_zero]

/-- Output innovation variance along the perturbed decision matrix $Q_\varepsilon$:
$\Psi_Y(Q_\varepsilon) = \Psi_Y(Q) + \varepsilon (H \Xi H^\top)_{0,0}$. -/
theorem psiY_add_perturbDeltaQ {d : ℕ} (H : Matrix (Fin 1) (Fin d) ℝ)
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ.IsSymm) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    psiY H Ψ p (Γ + ε • (H * Ξ)) (Sigmahat - ε • Ξ) =
      psiY H Ψ p Γ Sigmahat + ε * (H * Ξ * Hᵀ) 0 0 := by
  have htr : (H * Ξ)ᵀ = Ξ * Hᵀ := by rw [transpose_mul, hΞ.eq]
  rw [psiY_def, psiY_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.smul_mul, transpose_add, transpose_smul, htr, Matrix.mul_add,
    Matrix.mul_smul, ← Matrix.mul_assoc H Ξ Hᵀ]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Affine expansion of the Riccati LMI along the perturbation $Q_\varepsilon$:
$\mathcal{L}(Q_\varepsilon) = \mathcal{L}(Q) + \varepsilon \mathrm{diag}(\Xi - F \Xi F^\top,
(H \Xi H^\top)_{0,0})$. -/
theorem riccatiLMI_add_perturbDeltaQ {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (H : Matrix (Fin 1) (Fin d) ℝ) (Kp : Matrix (Fin d) (Fin 1) ℝ)
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ.IsSymm) (Ψ p : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    riccatiLMI F H Kp Ψ p (Γ + ε • (H * Ξ)) (Sigmahat - ε • Ξ) =
      riccatiLMI F H Kp Ψ p Γ Sigmahat +
        ε • Matrix.fromBlocks (Ξ - F * Ξ * Fᵀ) 0 0 (RMat ((H * Ξ * Hᵀ) 0 0)) := by
  have htr : (H * Ξ)ᵀ = Ξ * Hᵀ := by rw [transpose_mul, hΞ.eq]
  rw [riccatiLMI_def, riccatiLMI_def, psiY_add_perturbDeltaQ H hΞ, fromBlocks_smul, fromBlocks_add]
  congr 1
  · ext i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    rw [transpose_add, transpose_smul, htr]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_zero, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, ← Matrix.mul_assoc]
    ring
  · ext i j
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_zero, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring

private lemma decisionMatrix_quad_completion {d : ℕ} {p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ} (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef)
    (a : ℝ) (v : Fin d → ℝ) :
    let u : Fin 1 ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ a) v
    let g : Fin d → ℝ := fun j ↦ Γ 0 j
    let w : Fin d → ℝ := v + a • (Sigmahat.hermitianPseudoInverse *ᵥ g)
    u ⬝ᵥ (decisionMatrix p Γ Sigmahat *ᵥ u) =
      schurQ p Γ Sigmahat * a ^ 2 + w ⬝ᵥ (Sigmahat *ᵥ w) := by
  intro u g w
  obtain ⟨hSigma, _, _⟩ := posSemidef_decisionMatrix_iff.mp hQ
  have hSigma_symm : Sigmahat.IsSymm := hSigma.isHermitian.isSymm
  have hp_symm : Sigmahat.hermitianPseudoInverse.IsSymm :=
    (isHermitian_hermitianPseudoInverse Sigmahat).isSymm
  have habs : Γ * Sigmahat * Sigmahat.hermitianPseudoInverse = Γ :=
    mul_hermitianPseudoInverse_eq_of_posSemidef_decisionMatrix hQ
  have habs_vec : Sigmahat *ᵥ (Sigmahat.hermitianPseudoInverse *ᵥ g) = g := by
    have htr := congrArg Matrix.transpose habs
    rw [transpose_mul, transpose_mul, hSigma_symm.eq, hp_symm.eq, ← Matrix.mul_assoc,
      (commute_hermitianPseudoInverse Sigmahat).symm.eq, Matrix.mul_assoc] at htr
    ext i
    simpa [g, mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun htr i) 0
  have hschur_dot : (Γ * Sigmahat.hermitianPseudoInverse * Γᵀ) 0 0 =
      g ⬝ᵥ (Sigmahat.hermitianPseudoInverse *ᵥ g) := by
    simp only [g, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hu_expand : u ⬝ᵥ (decisionMatrix p Γ Sigmahat *ᵥ u) =
      p * a ^ 2 + 2 * a * (v ⬝ᵥ g) + v ⬝ᵥ (Sigmahat *ᵥ v) := by
    dsimp only [u]
    rw [decisionMatrix_def, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h1 : (fun _ : Fin 1 ↦ a) ⬝ᵥ (RMat p *ᵥ (fun _ ↦ a) + Γ *ᵥ v) =
        p * a ^ 2 + a * (v ⬝ᵥ g) := by
      simp [g, dotProduct, mulVec, mul_comm]; ring
    have h2 : v ⬝ᵥ (Γᵀ *ᵥ (fun _ ↦ a) + Sigmahat *ᵥ v) =
        a * (v ⬝ᵥ g) + v ⬝ᵥ (Sigmahat *ᵥ v) := by
      rw [dotProduct_add, dotProduct_mulVec, vecMul_transpose]
      simp [g, dotProduct, mulVec, mul_comm]
    rw [h1, h2]; ring
  have hw_expand : w ⬝ᵥ (Sigmahat *ᵥ w) =
      v ⬝ᵥ (Sigmahat *ᵥ v) + 2 * a * (v ⬝ᵥ g) +
        a ^ 2 * (g ⬝ᵥ (Sigmahat.hermitianPseudoInverse *ᵥ g)) := by
    dsimp only [w]
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, habs_vec,
      hSigma_symm.dotProduct_mulVec_comm (x := Sigmahat.hermitianPseudoInverse *ᵥ g) (y := v),
      habs_vec, dotProduct_comm (Sigmahat.hermitianPseudoInverse *ᵥ g) g]
    ring
  rw [hu_expand, hw_expand, schurQ_def, hschur_dot]
  ring

/-- If $Q = \begin{pmatrix} p & \Gamma \\ \Gamma^\top & \widehat{\Sigma} \end{pmatrix} \succeq 0$
and $\mathrm{Schur}(Q) > 0$, then $Q \binom{a}{v} = 0$ if and only if $a = 0$ and
$\widehat{\Sigma} v = 0$. -/
theorem ker_decisionMatrix_iff {d : ℕ} {p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef) (hschurQ : 0 < schurQ p Γ Sigmahat)
    (a : ℝ) (v : Fin d → ℝ) :
    decisionMatrix p Γ Sigmahat *ᵥ Sum.elim (fun _ ↦ a) v = 0 ↔ a = 0 ∧ Sigmahat *ᵥ v = 0 := by
  obtain ⟨hSigma, _, _⟩ := posSemidef_decisionMatrix_iff.mp hQ
  refine ⟨fun h0 ↦ ?_, fun ⟨ha, hv⟩ ↦ ?_⟩
  · have hquad := decisionMatrix_quad_completion hQ a v
    dsimp only at hquad
    rw [h0, dotProduct_zero] at hquad
    set w := v + a • (Sigmahat.hermitianPseudoInverse *ᵥ fun j ↦ Γ 0 j)
    have hw_nn : 0 ≤ w ⬝ᵥ (Sigmahat *ᵥ w) := by simpa using hSigma.dotProduct_mulVec_nonneg w
    have ha_sq : a ^ 2 = 0 := by nlinarith
    have ha0 : a = 0 := sq_eq_zero_iff.mp ha_sq
    have hw0 : w = v := by simp [w, ha0]
    rw [ha0, hw0] at hquad
    have hv_dot : v ⬝ᵥ (Sigmahat *ᵥ v) = 0 := by linarith
    exact ⟨ha0, hSigma.dotProduct_mulVec_zero_iff.mp (by simpa using hv_dot)⟩
  · subst ha
    have habs : Γ * Sigmahat.hermitianPseudoInverse * Sigmahat = Γ := by
      have h1 := mul_hermitianPseudoInverse_eq_of_posSemidef_decisionMatrix hQ
      rwa [Matrix.mul_assoc, (commute_hermitianPseudoInverse Sigmahat).eq,
        ← Matrix.mul_assoc] at h1
    have hΓv : Γ *ᵥ v = 0 := by
      rw [← habs, ← mulVec_mulVec, hv, mulVec_zero]
    rw [decisionMatrix_def, fromBlocks_mulVec]
    ext i
    rcases i with i | i
    · rw [Fin.eq_zero i]; simp [hΓv, mulVec]
    · simp [hv, mulVec]

/-- If $F$ is Schur stable, $\Psi > 0$, $Q \succeq 0$, $\mathrm{Schur}(Q) > 0$, and
$\mathrm{Schur}(\mathcal{L}(Q)) = 0$, then $Q \binom{a}{v} = 0$ implies $a = 0$ and $\Xi v = 0$. -/
theorem lyapunovXi_mulVec_eq_zero_of_mulVec_eq_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hΨ : 0 < Ψ)
    (hQ : (decisionMatrix p Γ Sigmahat).PosSemidef) (hschurQ : 0 < schurQ p Γ Sigmahat)
    (hschurLMI : schurLMI F H Kp Ψ p Γ Sigmahat = 0)
    {a : ℝ} {v : Fin d → ℝ}
    (hu : decisionMatrix p Γ Sigmahat *ᵥ Sum.elim (fun _ ↦ a) v = 0) :
    a = 0 ∧ lyapunovXi F Kp *ᵥ v = 0 := by
  obtain ⟨ha0, hv_ker⟩ := (ker_decisionMatrix_iff hQ hschurQ a v).mp hu
  refine ⟨ha0, ?_⟩
  set ΨY : ℝ := psiY H Ψ p Γ Sigmahat
  set KY : Matrix (Fin d) (Fin 1) ℝ := gainY F H Kp Ψ p Γ Sigmahat
  have hΨY_pos : 0 < ΨY := psiY_pos H hQ hΨ
  -- Factor `riccatiLMI = ΨY • (lmiMatrixC KY * (lmiMatrixC KY)ᵀ)` from `schurLMI = 0`
  have hLMI_fac : riccatiLMI F H Kp Ψ p Γ Sigmahat =
      ΨY • (lmiMatrixC KY * (lmiMatrixC KY)ᵀ) := by
    have h11 : F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat = ΨY • (KY * KYᵀ) := by
      have hs := congrArg (· + ΨY • (KY * KYᵀ)) hschurLMI
      rw [schurLMI_def, sub_add_cancel, zero_add] at hs
      exact hs
    have h12 : F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp = ΨY • KY := by
      dsimp only [KY, ΨY]
      rw [gainY_def, smul_smul, mul_inv_cancel₀ hΨY_pos.ne', one_smul]
    have h21 : Γ * Fᵀ + H * Sigmahat * Fᵀ + Ψ • Kpᵀ = ΨY • KYᵀ := by
      have hSigma_symm : Sigmahat.IsSymm :=
        (posSemidef_decisionMatrix_iff.mp hQ).1.isHermitian.isSymm
      have htr := congrArg Matrix.transpose h12
      simpa only [transpose_add, transpose_mul, transpose_transpose, hSigma_symm.eq,
        transpose_smul, Matrix.mul_assoc] using htr
    rw [riccatiLMI_def, h11, h12, h21, lmiMatrixC_def, transpose_fromRows, fromRows_mul_fromCols,
      fromBlocks_smul, transpose_one, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [ΨY]
  -- Show `w ∈ ker(Sigmahat) → Kpᵀ *ᵥ w = 0 ∧ Fᵀ *ᵥ w ∈ ker(Sigmahat)`
  have hstep : ∀ w : Fin d → ℝ, Sigmahat *ᵥ w = 0 →
      Kpᵀ *ᵥ w = 0 ∧ Sigmahat *ᵥ (Fᵀ *ᵥ w) = 0 := by
    intro w hw
    let lam : ℝ := -((KYᵀ *ᵥ w) 0)
    let z : Fin d ⊕ Fin 1 → ℝ := Sum.elim w (fun _ ↦ lam)
    have hCTz : (lmiMatrixC KY)ᵀ *ᵥ z = 0 := by
      rw [lmiMatrixC_def, transpose_fromRows]
      ext idx; rw [Fin.eq_zero idx]
      simp [z, lam, mulVec, dotProduct]
    have hLMIz : z ⬝ᵥ (riccatiLMI F H Kp Ψ p Γ Sigmahat *ᵥ z) = 0 := by
      rw [hLMI_fac, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, hCTz, mulVec_zero,
        dotProduct_zero, smul_zero]
    have hBz : (lmiMatrixB (d := d))ᵀ *ᵥ z = Sum.elim (fun _ ↦ 0) w := by
      rw [lmiMatrixB_def, fromBlocks_transpose, fromBlocks_mulVec]
      ext idx; rcases idx with idx | idx <;> simp [z]
    have hQBz : (decisionMatrix p Γ Sigmahat) *ᵥ ((lmiMatrixB (d := d))ᵀ *ᵥ z) = 0 := by
      rw [hBz]
      exact (ker_decisionMatrix_iff hQ hschurQ 0 w).mpr ⟨rfl, hw⟩
    have hquad_tr : ∀ {m n : Type} [Fintype m] [Fintype n]
        (M : Matrix m n ℝ) (S : Matrix n n ℝ) (v : m → ℝ),
        v ⬝ᵥ ((M * S * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v)) := by
      intro m n _ _ M S v
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec v M (S *ᵥ (Mᵀ *ᵥ v)), ← mulVec_transpose]
    rw [riccatiLMI_eq_lmiMatrices, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub,
      hquad_tr (lmiMatrixA F H), hquad_tr (lmiMatrixB (d := d)),
      smul_mulVec, dotProduct_smul] at hLMIz
    nth_rw 1 [← Matrix.mul_one (lmiMatrixC Kp)] at hLMIz
    rw [hquad_tr (lmiMatrixC Kp), Matrix.one_mulVec, hQBz, dotProduct_zero, sub_zero,
      smul_eq_mul] at hLMIz
    set yA := (lmiMatrixA F H)ᵀ *ᵥ z
    set yC := (lmiMatrixC Kp)ᵀ *ᵥ z
    have hyA_nn : 0 ≤ yA ⬝ᵥ (decisionMatrix p Γ Sigmahat *ᵥ yA) := by
      simpa using hQ.dotProduct_mulVec_nonneg yA
    have hyC_nn : 0 ≤ yC ⬝ᵥ yC := dotProduct_self_star_nonneg yC
    have hyA_zero : decisionMatrix p Γ Sigmahat *ᵥ yA = 0 :=
      hQ.dotProduct_mulVec_zero_iff.mp
        (by simpa using (by nlinarith : yA ⬝ᵥ (decisionMatrix p Γ Sigmahat *ᵥ yA) = 0))
    have hyC_zero : yC = 0 := by
      have hdot0 : yC ⬝ᵥ yC = 0 := by nlinarith
      exact dotProduct_self_eq_zero.mp hdot0
    have hyA_eq : yA = Sum.elim (fun _ ↦ lam) (Fᵀ *ᵥ w + lam • (fun j ↦ H 0 j)) := by
      dsimp only [yA]
      rw [lmiMatrixA_def, fromBlocks_transpose, fromBlocks_mulVec]
      ext idx; rcases idx with idx | idx
      · rw [Fin.eq_zero idx]; simp [z]
      · simp [z, mulVec, dotProduct]; ring
    rw [hyA_eq] at hyA_zero
    obtain ⟨hlam0, hFw⟩ := (ker_decisionMatrix_iff hQ hschurQ lam _).mp hyA_zero
    rw [hlam0, zero_smul, add_zero] at hFw
    have hKp0 : Kpᵀ *ᵥ w = 0 := by
      ext idx; rw [Fin.eq_zero idx]
      have h0 := congrFun hyC_zero 0
      dsimp only [yC] at h0
      rw [lmiMatrixC_def, transpose_fromRows, fromCols_mulVec] at h0
      simp only [z, Sum.elim_comp_inl, Sum.elim_comp_inr, transpose_one, Matrix.one_mulVec,
        Pi.add_apply, Pi.zero_apply, hlam0, add_zero] at h0
      exact h0
    exact ⟨hKp0, hFw⟩
  -- Induct to get `Kpᵀ *ᵥ ((Fᵀ ^ k) *ᵥ v) = 0` for all `k`
  have hpow_ker : ∀ k : ℕ, Sigmahat *ᵥ ((Fᵀ ^ k) *ᵥ v) = 0 := by
    intro k; induction k with
    | zero => simpa using hv_ker
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact (hstep _ ih).2
  have hKp_pow : ∀ k : ℕ, Kpᵀ *ᵥ ((Fᵀ ^ k) *ᵥ v) = 0 := fun k ↦ (hstep _ (hpow_ker k)).1
  let evalV : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ smul_mulVec c M v }
  have hcont : Continuous evalV := LinearMap.continuous_of_finiteDimensional evalV
  have hsum := (hF.transpose.hasSum_steinSeries (Kp * Kpᵀ)).map evalV hcont
  refine tendsto_nhds_unique hsum.tendsto_sum_nat ?_
  have hzero_term : ∀ k : ℕ,
      evalV ((Fᵀ)ᵀ ^ k * (Kp * Kpᵀ) * (Fᵀ ^ k)) = 0 := fun k ↦ by
    change ((Fᵀ)ᵀ ^ k * (Kp * Kpᵀ) * (Fᵀ ^ k)) *ᵥ v = 0
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hKp_pow k, mulVec_zero, mulVec_zero]
  simp_rw [Function.comp_apply, hzero_term, Finset.sum_const_zero]
  exact tendsto_const_nhds

/-! ### Section IV-A: Lemma 1 (`schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero`) -/

/-- Under Schur stability of $F$, non-white observer dynamics, and $\Psi > 0$, any optimal triple
$(p, \Gamma, \widehat{\Sigma})$ whose Riccati LMI is tight ($\mathrm{Schur}(\mathcal{L}(Q)) = 0$)
satisfies $\mathrm{Schur}(Q) = 0$. -/
theorem schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hnw : IsNonWhiteObserver F H Kp) (hΨ : 0 < Ψ)
    (hopt : IsOptimalQ F H Kp Ψ P p Γ Sigmahat)
    (hschurLMI : schurLMI F H Kp Ψ p Γ Sigmahat = 0) :
    schurQ p Γ Sigmahat = 0 := by
  obtain ⟨⟨hQ, hpP, hLMI⟩, hmax⟩ := hopt
  have hschur_nn : 0 ≤ schurQ p Γ Sigmahat := (posSemidef_decisionMatrix_iff.mp hQ).2.2
  by_contra! hne
  have hschur_pos : 0 < schurQ p Γ Sigmahat := lt_of_le_of_ne hschur_nn (Ne.symm hne)
  let Q : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := decisionMatrix p Γ Sigmahat
  let Ξ : Matrix (Fin d) (Fin d) ℝ := lyapunovXi F Kp
  let ΔQ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := perturbDeltaQ H Ξ
  have hΞ_psd : Ξ.PosSemidef := lyapunovXi_posSemidef Kp hF
  have hΞ_symm : Ξ.IsSymm := lyapunovXi_isSymm Kp hF
  have hΞ_eq : Ξ = F * Ξ * Fᵀ + Kp * Kpᵀ := lyapunovXi_eq Kp hF
  have hHΞH : 0 < (H * Ξ * Hᵀ) 0 0 := quad_lyapunovXi_pos hF hnw
  have hQ_symm : Q.IsSymm := hQ.isHermitian.isSymm
  have hΔQ_symm : ΔQ.IsSymm := by
    dsimp only [ΔQ]
    rw [perturbDeltaQ_def, isSymm_fromBlocks_iff]
    refine ⟨transpose_zero, ?_, ?_, ?_⟩
    · rw [transpose_mul, hΞ_symm.eq]
    · rw [transpose_mul, transpose_transpose, hΞ_symm.eq]
    · rw [IsSymm, transpose_neg, hΞ_symm.eq]
  -- Construct `ε > 0` such that `(Q + ε • ΔQ).PosSemidef` via `ker(Q) ⊕ ker(Q)ᗮ`
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin d)
  let K : Submodule ℝ E := LinearMap.ker Q.toEuclideanLin
  have hker_ΔQ : ∀ u ∈ K, ΔQ *ᵥ u.ofLp = 0 := by
    intro u hu
    have hQu : Q *ᵥ u.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu)
    rw [← Sum.elim_comp_inl_inr u.ofLp] at hQu ⊢
    set a : ℝ := (u.ofLp ∘ Sum.inl) 0
    set v : Fin d → ℝ := u.ofLp ∘ Sum.inr
    have huinl : u.ofLp ∘ Sum.inl = fun _ ↦ a := funext fun idx ↦ by rw [Fin.eq_zero idx]
    rw [huinl] at hQu ⊢
    obtain ⟨ha0, hΞv⟩ :=
      lyapunovXi_mulVec_eq_zero_of_mulVec_eq_zero hF hΨ hQ hschur_pos hschurLMI hQu
    dsimp only [ΔQ, Ξ] at hΞv ⊢
    rw [ha0, perturbDeltaQ_def, fromBlocks_mulVec]
    ext idx; rcases idx with idx | idx
    · rw [Fin.eq_zero idx]; simp [← mulVec_mulVec, hΞv]
    · simpa [mulVec, dotProduct] using congrFun hΞv idx
  -- Obtain uniform lower bound `m > 0` for `Q` and upper bound `M_Δ ≥ 0` for `|ΔQ|` on `Kᗮ`
  have hex_bounds : ∃ m > 0, ∃ M_Δ ≥ 0, ∀ r ∈ Kᗮ,
      m * ‖r‖ ^ 2 ≤ r.ofLp ⬝ᵥ (Q *ᵥ r.ofLp) ∧ |r.ofLp ⬝ᵥ (ΔQ *ᵥ r.ofLp)| ≤ M_Δ * ‖r‖ ^ 2 := by
    by_cases hsub : Subsingleton Kᗮ
    · refine ⟨1, zero_lt_one, 0, le_rfl, fun r hr ↦ ?_⟩
      have hr0 : (⟨r, hr⟩ : Kᗮ) = 0 := Subsingleton.elim _ _
      have hrE : r = 0 := congrArg Subtype.val hr0
      simp [hrE]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      let S_sph : Set Kᗮ := Metric.sphere 0 1
      have hS_comp : IsCompact S_sph := isCompact_sphere 0 1
      have hS_ne : S_sph.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      let toVec : E →ₗ[ℝ] (Fin 1 ⊕ Fin d → ℝ) :=
        { toFun := WithLp.ofLp
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let coeE : Kᗮ → (Fin 1 ⊕ Fin d → ℝ) := fun r ↦ toVec r.1
      have hcoeE : Continuous coeE :=
        (LinearMap.continuous_of_finiteDimensional toVec).comp continuous_subtype_val
      let fQ : Kᗮ → ℝ := fun r ↦ coeE r ⬝ᵥ (Q *ᵥ coeE r)
      let fΔ : Kᗮ → ℝ := fun r ↦ |coeE r ⬝ᵥ (ΔQ *ᵥ coeE r)|
      have hfQ_cont : Continuous fQ := by dsimp [fQ]; fun_prop
      have hfΔ_cont : Continuous fΔ := by dsimp [fΔ]; fun_prop
      obtain ⟨r_min, hr_min_mem, hr_min_le⟩ := hS_comp.exists_isMinOn hS_ne hfQ_cont.continuousOn
      obtain ⟨M_Δ0, hM_Δ0⟩ := hS_comp.exists_bound_of_continuousOn hfΔ_cont.continuousOn
      have hm_pos : 0 < fQ r_min := by
        have hnn : 0 ≤ fQ r_min := by
          simpa [fQ] using hQ.dotProduct_mulVec_nonneg (coeE r_min)
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have hQr : Q *ᵥ coeE r_min = 0 :=
          hQ.dotProduct_mulVec_zero_iff.mp (by simpa [fQ] using h0.symm)
        have hmemK : r_min.1 ∈ K := by
          rw [LinearMap.mem_ker]
          exact WithLp.ofLp_injective (p := 2) hQr
        have hinner0 : @inner ℝ E _ r_min.1 r_min.1 = 0 :=
          K.inner_right_of_mem_orthogonal hmemK r_min.2
        have hr0 : r_min.1 = 0 := inner_self_eq_zero.mp hinner0
        have hnorm1 : ‖r_min‖ = 1 := mem_sphere_zero_iff_norm.mp hr_min_mem
        change ‖r_min.1‖ = 1 at hnorm1
        rw [hr0, norm_zero] at hnorm1
        exact zero_ne_one hnorm1
      let M_Δ : ℝ := max M_Δ0 0
      refine ⟨fQ r_min, hm_pos, M_Δ, le_max_right _ _, fun r hr ↦ ?_⟩
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
        let u_unit : Kᗮ := ‖r‖⁻¹ • ⟨r, hr⟩
        have hu_mem : u_unit ∈ S_sph := by
          rw [mem_sphere_zero_iff_norm]
          simp [u_unit, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hu_coe : coeE u_unit = ‖r‖⁻¹ • WithLp.ofLp r := rfl
        have hscaleQ : WithLp.ofLp r ⬝ᵥ (Q *ᵥ WithLp.ofLp r) = ‖r‖ ^ 2 * fQ u_unit := by
          dsimp only [fQ]
          rw [hu_coe, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          field_simp [hnorm_pos.ne']
        have hscaleΔ : |WithLp.ofLp r ⬝ᵥ (ΔQ *ᵥ WithLp.ofLp r)| = ‖r‖ ^ 2 * fΔ u_unit := by
          dsimp only [fΔ]
          rw [hu_coe, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          have h1 :
              ‖r‖ ^ 2 * (‖r‖⁻¹ * (‖r‖⁻¹ * |WithLp.ofLp r ⬝ᵥ (ΔQ *ᵥ WithLp.ofLp r)|)) =
                |WithLp.ofLp r ⬝ᵥ (ΔQ *ᵥ WithLp.ofLp r)| := by field_simp [hnorm_pos.ne']
          exact h1.symm
        have hlow : fQ r_min ≤ fQ u_unit := hr_min_le hu_mem
        have hhigh : fΔ u_unit ≤ M_Δ := by
          have hb := hM_Δ0 u_unit hu_mem
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hb
          exact hb.trans (le_max_left _ _)
        refine ⟨?_, ?_⟩
        · rw [hscaleQ]; nlinarith [sq_nonneg ‖r‖]
        · rw [hscaleΔ]; nlinarith [sq_nonneg ‖r‖]
  obtain ⟨m, hm_pos, M_Δ, hM_Δ_nn, hbounds⟩ := hex_bounds
  let ε : ℝ := m / (M_Δ + 1)
  have hε_pos : 0 < ε := div_pos hm_pos (by linarith)
  have hεM : ε * M_Δ ≤ m := by
    have h1 : ε * (M_Δ + 1) = m := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hQε_psd : (Q + ε • ΔQ).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      (hQ_symm.add (hΔQ_symm.smul ε)) fun x ↦ ?_
    obtain ⟨u, hu, r, hr, hxr⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 x)
    have hx_eq : x = u.ofLp + r.ofLp := congrArg WithLp.ofLp hxr
    have hQu : Q *ᵥ u.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu)
    have hΔQu : ΔQ *ᵥ u.ofLp = 0 := hker_ΔQ u hu
    simp only [hx_eq, add_mulVec, mulVec_add, smul_mulVec, add_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hQu, hΔQu, smul_zero, zero_add, add_zero]
    rw [hQ_symm.dotProduct_mulVec_comm (x := u.ofLp) (y := r.ofLp),
      hΔQ_symm.dotProduct_mulVec_comm (x := u.ofLp) (y := r.ofLp), hQu, hΔQu]
    simp only [dotProduct_zero, zero_add]
    obtain ⟨hlow, hhigh⟩ := hbounds r hr
    have habs_le : -|r.ofLp ⬝ᵥ (ΔQ *ᵥ r.ofLp)| ≤ r.ofLp ⬝ᵥ (ΔQ *ᵥ r.ofLp) := neg_abs_le _
    nlinarith [sq_nonneg ‖r‖]
  -- Perturbed triple `(p, Γ + ε H Ξ, Sigmahat - ε Ξ)` is feasible and strictly increases `psiY`
  let Γε : Matrix (Fin 1) (Fin d) ℝ := Γ + ε • (H * Ξ)
  let Sigmahatε : Matrix (Fin d) (Fin d) ℝ := Sigmahat - ε • Ξ
  have hfeasε : IsFeasibleQ F H Kp Ψ P p Γε Sigmahatε := by
    refine ⟨?_, hpP, ?_⟩
    · rw [← decisionMatrix_add_perturbDeltaQ H hΞ_symm]; exact hQε_psd
    · rw [riccatiLMI_add_perturbDeltaQ F H Kp hΞ_symm]
      nth_rw 1 [hΞ_eq]
      rw [add_sub_cancel_left]
      refine hLMI.add ((posSemidef_fromBlocks_zero_iff.mpr ⟨?_, ?_⟩).smul hε_pos.le)
      · simpa only [Matrix.mul_one] using posSemidef_mul_transpose_self Kp PosDef.one.posSemidef
      · exact posSemidef_RMat_iff.mpr hHΞH.le
  have hle_obj := hmax p Γε Sigmahatε hfeasε
  rw [psiY_add_perturbDeltaQ H hΞ_symm] at hle_obj
  nlinarith

/-! ### Section IV-A: Lemma 2 (`exists_maximal_schurLMI_eq_zero`) -/

/-- Given a feasible triple $(p, \Gamma, \widehat{\Sigma})$ under Schur stability of $F$ and
$\Psi > 0$, there exists a positive-semidefinite increment $Z_+ \succeq 0$ such that
$(p, \Gamma, \widehat{\Sigma} + Z_+)$ is feasible,
$\mathrm{Schur}(\mathcal{L}(Q_{\widehat{\Sigma} + Z_+})) = 0$, and $Z_+ \succeq Z$ for every
$Z \succeq 0$ satisfying $\mathcal{L}(Q_{\widehat{\Sigma} + Z}) \succeq 0$. -/
theorem exists_maximal_schurLMI_eq_zero {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P p : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hΨ : 0 < Ψ)
    (hfeas : IsFeasibleQ F H Kp Ψ P p Γ Sigmahat) :
    ∃ Z_plus : Matrix (Fin d) (Fin d) ℝ,
      Z_plus.PosSemidef ∧
      IsFeasibleQ F H Kp Ψ P p Γ (Sigmahat + Z_plus) ∧
      schurLMI F H Kp Ψ p Γ (Sigmahat + Z_plus) = 0 ∧
      ∀ Z : Matrix (Fin d) (Fin d) ℝ,
        Z.PosSemidef → (riccatiLMI F H Kp Ψ p Γ (Sigmahat + Z)).PosSemidef →
          (Z_plus - Z).PosSemidef := by
  obtain ⟨hQ, hpP, hLMI⟩ := hfeas
  have hSigma_psd : Sigmahat.PosSemidef := (posSemidef_decisionMatrix_iff.mp hQ).1
  have hSigma_symm : Sigmahat.IsSymm := hSigma_psd.isHermitian.isSymm
  set Ψ₀ : ℝ := psiY H Ψ p Γ Sigmahat
  have hΨ₀_pos : 0 < Ψ₀ := psiY_pos H hQ hΨ
  set A₀ : Matrix (Fin d) (Fin d) ℝ := F * Sigmahat * Fᵀ + Ψ • (Kp * Kpᵀ) - Sigmahat
  set B₀ : Matrix (Fin d) (Fin 1) ℝ := F * Γᵀ + F * Sigmahat * Hᵀ + Ψ • Kp
  have hA₀_psd : A₀.PosSemidef := by
    simpa only [riccatiLMI_def, toBlocks_fromBlocks₁₁] using hLMI.toBlocks₁₁
  have hschur₀_eq : A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ) = schurLMI F H Kp Ψ p Γ Sigmahat := by
    rw [schurLMI_def, gainY_def]
    change A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ) = A₀ - Ψ₀ • ((Ψ₀⁻¹ • B₀) * (Ψ₀⁻¹ • B₀)ᵀ)
    congr 1
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      show Ψ₀ * Ψ₀⁻¹ * Ψ₀⁻¹ = Ψ₀⁻¹ by field_simp [hΨ₀_pos.ne']]
  have hQ₀_psd : (A₀ - Ψ₀⁻¹ • (B₀ * B₀ᵀ)).PosSemidef := by
    rw [hschur₀_eq]
    exact (posSemidef_riccatiLMI_iff_posSemidef_schurLMI hSigma_symm hΨ₀_pos).mp hLMI
  -- Relate `Z + schurLMI ... (Sigmahat + Z)` to `generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z`
  have hshift_eq : ∀ Z : Matrix (Fin d) (Fin d) ℝ,
      generalizedRiccatiOp F H A₀ B₀ Ψ₀ Z - Z = schurLMI F H Kp Ψ p Γ (Sigmahat + Z) := by
    intro Z
    have hΨZ : (H * Z * Hᵀ) 0 0 + Ψ₀ = psiY H Ψ p Γ (Sigmahat + Z) := by
      simp only [Ψ₀, psiY_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
    have hBZ : F * Z * Hᵀ + B₀ = F * Γᵀ + F * (Sigmahat + Z) * Hᵀ + Ψ • Kp := by
      dsimp only [B₀]
      rw [Matrix.mul_add, Matrix.add_mul]
      abel
    have hAZ : F * Z * Fᵀ + A₀ - Z =
        F * (Sigmahat + Z) * Fᵀ + Ψ • (Kp * Kpᵀ) - (Sigmahat + Z) := by
      dsimp only [A₀]
      rw [Matrix.mul_add, Matrix.add_mul]
      abel
    dsimp only [generalizedRiccatiOp]
    rw [hΨZ, hBZ, schurLMI_def, gainY_def]
    have heq : F * Z * Fᵀ + A₀ -
        psiY H Ψ p Γ (Sigmahat + Z) •
          (((psiY H Ψ p Γ (Sigmahat + Z))⁻¹ • (F * Γᵀ + F * (Sigmahat + Z) * Hᵀ + Ψ • Kp)) *
            ((psiY H Ψ p Γ (Sigmahat + Z))⁻¹ • (F * Γᵀ + F * (Sigmahat + Z) * Hᵀ + Ψ • Kp))ᵀ) - Z =
        (F * Z * Fᵀ + A₀ - Z) -
        psiY H Ψ p Γ (Sigmahat + Z) •
          (((psiY H Ψ p Γ (Sigmahat + Z))⁻¹ • (F * Γᵀ + F * (Sigmahat + Z) * Hᵀ + Ψ • Kp)) *
            ((psiY H Ψ p Γ (Sigmahat + Z))⁻¹ • (F * Γᵀ + F * (Sigmahat + Z) * Hᵀ + Ψ • Kp))ᵀ) := by
      abel
    rw [heq, hAZ]
  obtain ⟨Z_plus, hZp_psd, hZp_fp, hZp_max⟩ :=
    exists_maximal_generalizedRiccatiOp hF hΨ₀_pos hA₀_psd hQ₀_psd
  have hschur_Zp : schurLMI F H Kp Ψ p Γ (Sigmahat + Z_plus) = 0 := by
    rw [← hshift_eq, hZp_fp, sub_self]
  refine ⟨Z_plus, hZp_psd, ⟨?_, hpP, ?_⟩, hschur_Zp, ?_⟩
  · have hQ_eq : decisionMatrix p Γ (Sigmahat + Z_plus) =
        decisionMatrix p Γ Sigmahat + Matrix.fromBlocks 0 0 0 Z_plus := by
      simp [decisionMatrix_def, fromBlocks_add]
    rw [hQ_eq]
    exact hQ.add (posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, hZp_psd⟩)
  · have hQ_Zp : (decisionMatrix p Γ (Sigmahat + Z_plus)).PosSemidef := by
      have hQ_eq : decisionMatrix p Γ (Sigmahat + Z_plus) =
          decisionMatrix p Γ Sigmahat + Matrix.fromBlocks 0 0 0 Z_plus := by
        simp [decisionMatrix_def, fromBlocks_add]
      rw [hQ_eq]
      exact hQ.add (posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, hZp_psd⟩)
    rw [posSemidef_riccatiLMI_iff_posSemidef_schurLMI
      (hSigma_psd.add hZp_psd).isHermitian.isSymm (psiY_pos H hQ_Zp hΨ), hschur_Zp]
    exact PosSemidef.zero
  · intro Z hZ hLMI_Z
    have hQ_Z : (decisionMatrix p Γ (Sigmahat + Z)).PosSemidef := by
      have hQ_eq : decisionMatrix p Γ (Sigmahat + Z) =
          decisionMatrix p Γ Sigmahat + Matrix.fromBlocks 0 0 0 Z := by
        simp [decisionMatrix_def, fromBlocks_add]
      rw [hQ_eq]
      exact hQ.add (posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, hZ⟩)
    have hschur_Z : (schurLMI F H Kp Ψ p Γ (Sigmahat + Z)).PosSemidef :=
      (posSemidef_riccatiLMI_iff_posSemidef_schurLMI
        (hSigma_psd.add hZ).isHermitian.isSymm (psiY_pos H hQ_Z hΨ)).mp hLMI_Z
    refine hZp_max Z hZ ?_
    rwa [hshift_eq]

/-! ### Section III: Theorem 1 (`feedbackIndepVar_eq_zero_of_isOptimalPair`) -/

/-- Loewner monotonicity of the generalized Schur complement $\mathrm{Schur}(Q)$ in the $(2,2)$
block $\widehat{\Sigma}$: when $Q_1 \succeq 0$ and $\widehat{\Sigma}_2 \succeq \widehat{\Sigma}_1$,
$0 \le \mathrm{Schur}(Q_1) \le \mathrm{Schur}(Q_2)$. -/
theorem schurQ_mono_of_posSemidef_sub {d : ℕ} {p : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
    {Sigmahat₁ Sigmahat₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁ : (decisionMatrix p Γ Sigmahat₁).PosSemidef)
    (hsub : (Sigmahat₂ - Sigmahat₁).PosSemidef) :
    0 ≤ schurQ p Γ Sigmahat₁ ∧ schurQ p Γ Sigmahat₁ ≤ schurQ p Γ Sigmahat₂ := by
  have hQ₂_sub_Q₁ : (decisionMatrix p Γ Sigmahat₂ - decisionMatrix p Γ Sigmahat₁).PosSemidef := by
    have heq : decisionMatrix p Γ Sigmahat₂ - decisionMatrix p Γ Sigmahat₁ =
        Matrix.fromBlocks 0 0 0 (Sigmahat₂ - Sigmahat₁) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [decisionMatrix_def]
    rw [heq]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, hsub⟩
  have hQ₂ : (decisionMatrix p Γ Sigmahat₂).PosSemidef :=
    add_sub_cancel (decisionMatrix p Γ Sigmahat₁) (decisionMatrix p Γ Sigmahat₂) ▸
      hQ₁.add hQ₂_sub_Q₁
  obtain ⟨hSigma₁, _, hschur₁⟩ := posSemidef_decisionMatrix_iff.mp hQ₁
  refine ⟨hschur₁, ?_⟩
  let g : Fin d → ℝ := fun j ↦ Γ 0 j
  let ystar : Fin d → ℝ := -(Sigmahat₂.hermitianPseudoInverse *ᵥ g)
  let ustar : Fin 1 ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) ystar
  have hquad₁ := decisionMatrix_quad_completion hQ₁ 1 ystar
  have hquad₂ := decisionMatrix_quad_completion hQ₂ 1 ystar
  dsimp only [ustar, ystar, g] at hquad₁ hquad₂
  simp only [one_pow, mul_one, one_smul, neg_add_cancel, mulVec_zero, dotProduct_zero,
    add_zero] at hquad₁ hquad₂
  have hnn_term : 0 ≤ (-(Sigmahat₂.hermitianPseudoInverse *ᵥ g) +
      Sigmahat₁.hermitianPseudoInverse *ᵥ g) ⬝ᵥ
      (Sigmahat₁ *ᵥ (-(Sigmahat₂.hermitianPseudoInverse *ᵥ g) +
        Sigmahat₁.hermitianPseudoInverse *ᵥ g)) := by
    simpa using hSigma₁.dotProduct_mulVec_nonneg
      (-(Sigmahat₂.hermitianPseudoInverse *ᵥ g) + Sigmahat₁.hermitianPseudoInverse *ᵥ g)
  have hle_quad : ustar ⬝ᵥ (decisionMatrix p Γ Sigmahat₁ *ᵥ ustar) ≤
      ustar ⬝ᵥ (decisionMatrix p Γ Sigmahat₂ *ᵥ ustar) := by
    have hdiff : 0 ≤ ustar ⬝ᵥ
        ((decisionMatrix p Γ Sigmahat₂ - decisionMatrix p Γ Sigmahat₁) *ᵥ ustar) := by
      simpa using hQ₂_sub_Q₁.dotProduct_mulVec_nonneg ustar
    rw [sub_mulVec, dotProduct_sub] at hdiff
    linarith
  dsimp only [ustar, ystar, g] at hle_quad
  linarith

/-- Under Schur stability of $F$, non-white observer dynamics, and $\Psi > 0$, every optimal pair
$(\Gamma, \widehat{\Sigma})$ to the feedback-capacity convex program satisfies
$M = P - \Gamma \widehat{\Sigma}^\dagger \Gamma^\top = 0$. -/
theorem feedbackIndepVar_eq_zero_of_isOptimalPair {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hnw : IsNonWhiteObserver F H Kp) (hΨ : 0 < Ψ)
    (hopt : IsOptimalPair F H Kp Ψ P Γ Sigmahat) :
    feedbackIndepVar P Γ Sigmahat = 0 := by
  obtain ⟨hfeasQ, hmaxQ⟩ := isOptimalPair_iff_isOptimalQ.mp hopt
  obtain ⟨Z_plus, hZp_psd, hfeas_star, hschurLMI_star, _⟩ :=
    exists_maximal_schurLMI_eq_zero hF hΨ hfeasQ
  have hopt_star : IsOptimalQ F H Kp Ψ P P Γ (Sigmahat + Z_plus) := by
    refine ⟨hfeas_star, fun p' Γ' Sigmahat' hfeas' ↦ (hmaxQ p' Γ' Sigmahat' hfeas').trans ?_⟩
    have hmono : psiY H Ψ P Γ Sigmahat ≤ psiY H Ψ P Γ (Sigmahat + Z_plus) := by
      simp only [psiY_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      linarith [mul_posSemidef_transpose_apply_nonneg H hZp_psd]
    exact hmono
  have hschur_star : schurQ P Γ (Sigmahat + Z_plus) = 0 :=
    schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero hF hnw hΨ hopt_star hschurLMI_star
  have hsub_Z : (Sigmahat + Z_plus - Sigmahat).PosSemidef := by
    rwa [add_sub_cancel_left]
  obtain ⟨h0_le, hle_star⟩ := schurQ_mono_of_posSemidef_sub hfeasQ.1 hsub_Z
  rw [feedbackIndepVar_def]
  linarith

/-- At any optimal pair $(\Gamma, \widehat{\Sigma})$, every realization $m$ bounded in second moment
by $M = \mathrm{feedbackIndepVar}(P, \Gamma, \widehat{\Sigma})$ vanishes ($m = 0$), so the
stationary input law reduces to the purely feedback-driven linear policy
$x_i = \Gamma \widehat{\Sigma}^\dagger (\hat{s}_i - \hat{\hat{s}}_i)$. -/
theorem stationaryInputLaw_eq_of_isOptimalPair {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
    {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ}
    {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hnw : IsNonWhiteObserver F H Kp) (hΨ : 0 < Ψ)
    (hopt : IsOptimalPair F H Kp Ψ P Γ Sigmahat)
    (shat shathat : Fin d → ℝ) {m : ℝ} (hm : m ^ 2 ≤ feedbackIndepVar P Γ Sigmahat) :
    stationaryInputLaw Γ Sigmahat shat shathat m =
      ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ (shat - shathat)) 0 := by
  have hM : feedbackIndepVar P Γ Sigmahat = 0 :=
    feedbackIndepVar_eq_zero_of_isOptimalPair hF hnw hΨ hopt
  rw [hM] at hm
  have hm0 : m = 0 := sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg m))
  rw [stationaryInputLaw_def, hm0, add_zero]

end Papers.arxiv_2609_12069
