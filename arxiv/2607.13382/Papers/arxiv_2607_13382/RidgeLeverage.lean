module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Papers.arxiv_2607_13382.RidgeSampling
public import Papers.arxiv_2607_13382.SpectralDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Ridge Leverage Concentration, Operator Effective Dimension, and Relative Ridge

Formalizes the Matrix Bernstein ridge-leverage concentration theorem,
the `0 < ℓ ≤ τ_1` operator effective-dimension specialization, the
finite-vs-operator effective-dimension separation witness,
relative-ridge scaling, and a concrete `Fin 2` non-vacuity witness from Section 4.2 of Linghu and
Wang (2026) under standard Lean axioms.

## Main declarations

- Ridge concentration: `one_le_of_ridge_sample_complexity`,
  `thm_ridge_tail`, `thm_ridge_concentration`, `ridge_finitePool_decomposition`.
- Operator-finite comparison & relative ridge:
  `operatorEffectiveDim_bound_of_polyellipse_le_singularValue_zero`,
  `exists_additive_spectral_close_large_effectiveDim_ratio`,
  `relativeRidge`, `operatorRidgeScale`, `operatorRidgeScale_bounds_of_spectral_close`,
  `relativeRidge_operator_scale_prob_bound`, `ridge_leverage_witness_fin_two`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 802–894) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\label{cor:deff}`, `\eqref{eq:ridge-sample-complexity}`–
`\eqref{eq:ridge-gram-concentration}`, and relative-ridge
scaling (lines 887–894).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory ProbabilityTheory TauCeti
open scoped InnerProductSpace Matrix MatrixOrder

section RidgeLeverageHelpers

open scoped Matrix.Norms.L2Operator

private lemma norm_le_iff_loewner_two_sided {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) (t : ℝ) :
    ‖A‖ ≤ t ↔ -(t • (1 : Matrix d d ℝ)) ≤ A ∧ A ≤ t • (1 : Matrix d d ℝ) := by
  rw [hA.norm_le_iff_lambdaMax_le, hA.lambdaMax_le_iff_le_smul_one,
    hA.neg.lambdaMax_le_iff_le_smul_one, and_comm]
  refine and_congr ?_ Iff.rfl
  rw [Matrix.le_iff, Matrix.le_iff]
  have heq : t • (1 : Matrix d d ℝ) - -A = A - -(t • (1 : Matrix d d ℝ)) := by abel
  rw [heq]

private noncomputable def matrixMulBothCLM_rl {k m n l : ℕ} (L : Matrix (Fin k) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin k) (Fin l) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ L * A * R
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun A ↦ calc ‖L * A * R‖ ≤ ‖L * A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖A‖) * ‖R‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖L‖ * ‖R‖ * ‖A‖ := by ring

end RidgeLeverageHelpers

/-! ### 3. Ridge Leverage Concentration -/

section RidgeConcentration

open scoped Matrix.Norms.L2Operator

/-- Sample-complexity bound `(8 / 3) * ε⁻¹ ^ 2 * d_eff^G(γ) * log (2 * M / δ) ≤ N` with
`G ≠ 0`, `γ > 0`, `ε ∈ (0, 1)`, and `δ ∈ (0, 1)` automatically implies `1 ≤ N`. -/
theorem one_le_of_ridge_sample_complexity {M N : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hG0 : G ≠ 0) {γ ε δ : ℝ} (hγ : 0 < γ)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (8 / 3 : ℝ) * ε⁻¹ ^ 2 * finiteEffectiveDim G γ * Real.log (2 * (M : ℝ) / δ) ≤
      (N : ℝ)) :
    1 ≤ N := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun hM0 ↦ by
    subst hM0; exact hG0 (Subsingleton.elim G 0)
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have harg : (2 : ℝ) < 2 * (M : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hlog : 0 < Real.log (2 * (M : ℝ) / δ) :=
    lt_trans (Real.log_pos one_lt_two) (Real.log_lt_log zero_lt_two harg)
  have hdeff : 0 < finiteEffectiveDim G γ := finiteEffectiveDim_pos_of_ne_zero hG hG0 hγ
  have hpos : (0 : ℝ) < (8 / 3 : ℝ) * ε⁻¹ ^ 2 * finiteEffectiveDim G γ *
      Real.log (2 * (M : ℝ) / δ) := by positivity
  exact Nat.cast_pos.mp (hpos.trans_le hN)

private lemma ridge_tail_helper {d M N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) (hN1 : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := residualGram ψ μ
    let P := ridgeChristoffelSampleMeasure G γ ψ μ N
    let T := ridgeWhiteningMatrix G γ
    let Ghat := fun pts ↦ ridgeEmpiricalGram ψ pts (fun i ↦ ridgeChristoffelWeight G γ ψ N (pts i))
    P.real {pts | ε ≤ ‖T * (Ghat pts - G) * T‖} ≤
      2 * (M : ℝ) * Real.exp (-(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ)) := by
  intro G P T Ghat
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    subst hM0; exact hG0 (Subsingleton.elim G 0)
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  have hG := posSemidef_residualGram hψ
  have hGsymm : G.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hG.isHermitian
  have hdeff : 0 < finiteEffectiveDim G γ := finiteEffectiveDim_pos_of_ne_zero hG hG0 hγ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let μ_row := ridgeChristoffelMeasure G γ ψ μ
  have : IsProbabilityMeasure μ_row := isProbabilityMeasure_ridgeChristoffelMeasure hψ hG0 hγ
  have : IsProbabilityMeasure P := isProbabilityMeasure_ridgeChristoffelSampleMeasure hψ hG0 hγ N
  let R_γ : ℝ := finiteEffectiveDim G γ / (N : ℝ)
  have hR_pos : 0 < R_γ := div_pos hdeff hNpos
  let C_γ : Matrix (Fin M) (Fin M) ℝ := ridgeWhitenedGram G γ
  have hC_symm : C_γ.IsSymm := isSymm_ridgeWhitenedGram hGsymm γ
  have hC_psd : C_γ.PosSemidef := posSemidef_ridgeWhitenedGram hG γ
  let m : Matrix (Fin M) (Fin M) ℝ := ((N : ℝ)⁻¹) • C_γ
  have hm_symm : m.IsSymm := hC_symm.smul _
  have hm_psd : m.PosSemidef := hC_psd.smul (inv_nonneg.mpr hNpos.le)
  have hm_le_R : m ≤ R_γ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    rw [show R_γ • (1 : Matrix (Fin M) (Fin M) ℝ) =
        ((N : ℝ)⁻¹) • (finiteEffectiveDim G γ • (1 : Matrix (Fin M) (Fin M) ℝ)) by
      dsimp only [R_γ]; rw [smul_smul, div_eq_inv_mul]]
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (ridgeWhitenedGram_le_finiteEffectiveDim_smul_one hG hγ)).smul
      (inv_nonneg.mpr hNpos.le)
  let Y : EuclideanSpace ℝ (Fin d) → Matrix (Fin M) (Fin M) ℝ :=
    ridgeWhitenedContribution G γ ψ N
  have hY_meas : AEMeasurable Y μ_row := aemeasurable_ridgeWhitenedContribution G γ hψ N
  have hY_int : Integrable Y μ_row := Integrable.of_bound hY_meas.aestronglyMeasurable R_γ
    (ae_of_all _ fun x ↦ l2_opNorm_ridgeWhitenedContribution_le hG hγ ψ N x)
  have hY_mean : ∫ x, Y x ∂μ_row = m := integral_ridgeWhitenedContribution hψ hG0 hγ hN1
  let Z : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin M) (Fin M) ℝ :=
    fun i pts ↦ Y (pts i) - m
  have hZ_row_meas : AEMeasurable (fun x ↦ Y x - m) μ_row := hY_meas.sub_const m
  have hZ_ind : iIndepFun Z P := by
    dsimp only [P]; rw [ridgeChristoffelSampleMeasure_def]
    exact iIndepFun_pi (fun _ : Fin N ↦ hZ_row_meas)
  have hZ_meas : ∀ i : Fin N, AEMeasurable (Z i) P := fun i ↦ by
    dsimp only [P]; rw [ridgeChristoffelSampleMeasure_def]
    exact hZ_row_meas.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin N ↦ μ_row) i).quasiMeasurePreserving
  have hZ_symm : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ pts ∂P, (Z i pts).IsSymm := fun i _ ↦
    ae_of_all _ fun pts ↦ (isSymm_ridgeWhitenedContribution hG hγ ψ N (pts i)).sub hm_symm
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, Z i pts ∂P = 0 := fun i _ ↦ by
    dsimp only [P]; rw [ridgeChristoffelSampleMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ_row) i
    have hint := (integral_map (μ := Measure.pi fun _ : Fin N ↦ μ_row) (φ := Function.eval i)
      (measurable_pi_apply i : Measurable (Function.eval i)).aemeasurable
      (hmp.map_eq.symm ▸ hZ_row_meas.aestronglyMeasurable)).symm
    rw [hmp.map_eq] at hint
    change ∫ pts, (fun x ↦ Y x - m) (Function.eval i pts) ∂(Measure.pi fun _ : Fin N ↦ μ_row) =
      0
    rw [hint, integral_sub hY_int (integrable_const m), hY_mean, integral_const, probReal_univ,
      one_smul, sub_self]
  have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ pts ∂P, ‖Z i pts‖ ≤ R_γ := fun i _ ↦
    ae_of_all _ fun pts ↦ by
      have hsym : (Z i pts).IsSymm :=
        (isSymm_ridgeWhitenedContribution hG hγ ψ N (pts i)).sub hm_symm
      rw [norm_le_iff_loewner_two_sided hsym R_γ]
      refine ⟨?_, ?_⟩
      · calc -(R_γ • (1 : Matrix (Fin M) (Fin M) ℝ)) = 0 - R_γ • 1 := by abel
          _ ≤ Y (pts i) - m := sub_le_sub
              (posSemidef_ridgeWhitenedContribution hG hγ ψ N (pts i)).nonneg hm_le_R
      · calc Y (pts i) - m ≤ R_γ • 1 - 0 := sub_le_sub
              (ridgeWhitenedContribution_le_smul_one hG hγ ψ N (pts i)) hm_psd.nonneg
          _ = R_γ • 1 := sub_zero _
  let V : Matrix (Fin M) (Fin M) ℝ := R_γ • C_γ
  have hV_psd : V.PosSemidef := hC_psd.smul hR_pos.le
  have hZ_sq_le : ∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, (Z i pts) ^ 2 ∂P ≤ V := by
    have hZ_row_sq_int : Integrable (fun x ↦ (Y x - m) ^ 2) μ_row := by
      refine Integrable.of_bound (hZ_row_meas.pow_const 2).aestronglyMeasurable (R_γ ^ 2)
        (ae_of_all _ fun x ↦ ?_)
      have hsym : (Y x - m).IsSymm :=
        (isSymm_ridgeWhitenedContribution hG hγ ψ N x).sub hm_symm
      have hbx : ‖Y x - m‖ ≤ R_γ := by
        rw [norm_le_iff_loewner_two_sided hsym R_γ]
        exact ⟨by calc -(R_γ • (1 : Matrix (Fin M) (Fin M) ℝ)) = 0 - R_γ • 1 := by abel
            _ ≤ Y x - m :=
                sub_le_sub (posSemidef_ridgeWhitenedContribution hG hγ ψ N x).nonneg hm_le_R,
          by calc Y x - m ≤ R_γ • 1 - 0 :=
                sub_le_sub (ridgeWhitenedContribution_le_smul_one hG hγ ψ N x) hm_psd.nonneg
            _ = R_γ • 1 := sub_zero _⟩
      exact (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hbx 2)
    have hY2_eq : (fun x ↦ Y x ^ 2) = fun x ↦ R_γ • Y x :=
      funext fun x ↦ ridgeWhitenedContribution_sq_eq hG hγ ψ hN1 x
    have hY2_int : Integrable (fun x ↦ Y x ^ 2) μ_row := by
      rw [hY2_eq]; exact hY_int.smul R_γ
    have hYm_eq : (fun x ↦ Y x * m) =
        fun x ↦ matrixMulBothCLM_rl (1 : Matrix (Fin M) (Fin M) ℝ) m (Y x) :=
      funext fun x ↦ by change Y x * m = 1 * Y x * m; rw [Matrix.one_mul]
    have hmY_eq : (fun x ↦ m * Y x) =
        fun x ↦ matrixMulBothCLM_rl m (1 : Matrix (Fin M) (Fin M) ℝ) (Y x) :=
      funext fun x ↦ by change m * Y x = m * Y x * 1; rw [Matrix.mul_one]
    have hYm_int : Integrable (fun x ↦ Y x * m) μ_row := by
      rw [hYm_eq]; exact (matrixMulBothCLM_rl 1 m).integrable_comp hY_int
    have hmY_int : Integrable (fun x ↦ m * Y x) μ_row := by
      rw [hmY_eq]; exact (matrixMulBothCLM_rl m 1).integrable_comp hY_int
    have hpt_sq (x : EuclideanSpace ℝ (Fin d)) :
        (Y x - m) ^ 2 = Y x ^ 2 - Y x * m - m * Y x + m ^ 2 := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hint_row : ∫ x, (Y x - m) ^ 2 ∂μ_row = R_γ • m - m ^ 2 := by
      rw [integral_congr_ae (ae_of_all _ hpt_sq),
        integral_add (show Integrable (fun x ↦ Y x ^ 2 - Y x * m - m * Y x) μ_row from
          (hY2_int.sub hYm_int).sub hmY_int) (integrable_const (m ^ 2)),
        integral_sub (show Integrable (fun x ↦ Y x ^ 2 - Y x * m) μ_row from
          hY2_int.sub hYm_int) hmY_int,
        integral_sub hY2_int hYm_int]
      have h1 : ∫ x, Y x ^ 2 ∂μ_row = R_γ • m := by rw [hY2_eq, integral_smul, hY_mean]
      have h2 : ∫ x, Y x * m ∂μ_row = m ^ 2 := by
        rw [hYm_eq, (matrixMulBothCLM_rl (1 : Matrix (Fin M) (Fin M) ℝ) m).integral_comp_comm
          hY_int]
        change (1 : Matrix (Fin M) (Fin M) ℝ) * (∫ x, Y x ∂μ_row) * m = m ^ 2
        rw [hY_mean, Matrix.one_mul, sq]
      have h3 : ∫ x, m * Y x ∂μ_row = m ^ 2 := by
        rw [hmY_eq, (matrixMulBothCLM_rl m (1 : Matrix (Fin M) (Fin M) ℝ)).integral_comp_comm
          hY_int]
        change m * (∫ x, Y x ∂μ_row) * (1 : Matrix (Fin M) (Fin M) ℝ) = m ^ 2
        rw [hY_mean, Matrix.mul_one, sq]
      have h4 : ∫ _ : EuclideanSpace ℝ (Fin d), m ^ 2 ∂μ_row = m ^ 2 := by simp
      rw [h1, h2, h3, h4]; abel
    have hrow_le : ∫ x, (Y x - m) ^ 2 ∂μ_row ≤ R_γ • m := by
      rw [hint_row, Matrix.le_iff]
      have hm2 : (m ^ 2).PosSemidef := by
        have hmH : mᴴ = m := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hm_symm.eq]
        rw [sq, show m * m = m * mᴴ by rw [hmH]]
        exact Matrix.posSemidef_self_mul_conjTranspose m
      rw [show R_γ • m - (R_γ • m - m ^ 2) = m ^ 2 by abel]
      exact hm2
    have hterm (i : Fin N) : ∫ pts, (Z i pts) ^ 2 ∂P ≤ R_γ • m := by
      dsimp only [P]; rw [ridgeChristoffelSampleMeasure_def]
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ_row) i
      have hint := (integral_map (μ := Measure.pi fun _ : Fin N ↦ μ_row) (φ := Function.eval i)
        (measurable_pi_apply i : Measurable (Function.eval i)).aemeasurable
        (hmp.map_eq.symm ▸ hZ_row_sq_int.aestronglyMeasurable)).symm
      rw [hmp.map_eq] at hint
      change ∫ pts, (fun x ↦ (Y x - m) ^ 2) (Function.eval i pts)
        ∂(Measure.pi fun _ : Fin N ↦ μ_row) ≤ _
      rw [hint]; exact hrow_le
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, (Z i pts) ^ 2 ∂P
          ≤ ∑ _i : Fin N, R_γ • m := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) • (R_γ • ((N : ℝ)⁻¹ • C_γ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = V := by
          dsimp only [V]; rw [smul_smul, smul_smul]; congr 1; field_simp [hNpos.ne']
  have hbern := Matrix.classical_matrix_bernstein_norm hZ_ind hZ_meas hR_pos.le hZ_symm hZ_mean
    hZ_bdd hV_psd hZ_sq_le hε0.le
  have hsum_eq (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
      ∑ i ∈ (Finset.univ : Finset (Fin N)), Z i pts = T * (Ghat pts - G) * T := by
    calc
      ∑ i : Fin N, (Y (pts i) - m) = (∑ i : Fin N, Y (pts i)) - ∑ _i : Fin N, m :=
          Finset.sum_sub_distrib (f := fun i ↦ Y (pts i)) (g := fun _ ↦ m)
      _ = T * Ghat pts * T - (N : ℝ) • (((N : ℝ)⁻¹) • C_γ) := by
          rw [sum_ridgeWhitenedContribution_eq, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = T * Ghat pts * T - T * G * T := by
          dsimp only [C_γ]
          rw [ridgeWhitenedGram_def, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
      _ = T * (Ghat pts - G) * T := by simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hV_norm : ‖V‖ ≤ R_γ := by
    calc
      ‖V‖ = R_γ * ‖C_γ‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
      _ ≤ R_γ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_ridgeWhitenedGram_le_one hG hγ) hR_pos.le
      _ = R_γ := mul_one R_γ
  have hdenom_pos : 0 < ‖V‖ + R_γ * ε / 3 :=
    add_pos_of_nonneg_of_pos (norm_nonneg V) (by positivity)
  have hdenom_le : ‖V‖ + R_γ * ε / 3 ≤ (4 / 3 : ℝ) * R_γ := by nlinarith
  have hexp_le : -(ε ^ 2 / 2) / (‖V‖ + R_γ * ε / 3) ≤
      -(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ) := by
    have hrew : -(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ) =
        -(ε ^ 2 / 2) / ((4 / 3 : ℝ) * R_γ) := by
      dsimp only [R_γ]; field_simp [hdeff.ne', hNpos.ne']; ring
    rw [hrew, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
  rw [Fintype.card_fin] at hbern
  simp_rw [hsum_eq] at hbern
  exact hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

/-- **Matrix Bernstein tail bound for ridge-leverage sampling**:
for `1 ≤ N`, `ε ∈ (0, 1)`, `γ > 0`, and `G ≠ 0`,
`P.real {pts | ε ≤ ‖T_γ (Ĝ - G) T_γ‖} ≤ 2 M exp(-3 N ε² / (8 d_eff^G(γ)))`. -/
theorem thm_ridge_tail {d M N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) (hN1 : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := residualGram ψ μ
    let P := ridgeChristoffelSampleMeasure G γ ψ μ N
    let T := ridgeWhiteningMatrix G γ
    let Ghat := fun pts ↦ ridgeEmpiricalGram ψ pts (fun i ↦ ridgeChristoffelWeight G γ ψ N (pts i))
    P.real {pts | ε ≤ ‖T * (Ghat pts - G) * T‖} ≤
      2 * (M : ℝ) * Real.exp (-(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ)) :=
  ridge_tail_helper hψ hG0 hγ hN1 hε0 hε1

/-- **Ridge leverage concentration**: for `G ≠ 0`, `γ > 0`, `ε ∈ (0, 1)`, `δ ∈ (0, 1)`, if
`N ≥ (8 / 3) ε⁻² d_eff^G(γ) log(2 M / δ)`, then with `ridgeChristoffelSampleMeasure`-probability
at least `1 - δ`, `‖T_γ (Ĝ - G) T_γ‖ ≤ ε` and equivalently
`(1 - ε)(G + γ I_M) ≤ Ĝ + γ I_M ≤ (1 + ε)(G + γ I_M)`. -/
theorem thm_ridge_concentration {d M N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hG0 : residualGram ψ μ ≠ 0)
    {γ ε δ : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (8 / 3 : ℝ) * ε⁻¹ ^ 2 * finiteEffectiveDim (residualGram ψ μ) γ *
        Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ)) :
    let G := residualGram ψ μ
    let P := ridgeChristoffelSampleMeasure G γ ψ μ N
    let T := ridgeWhiteningMatrix G γ
    let Ghat := fun pts ↦ ridgeEmpiricalGram ψ pts (fun i ↦ ridgeChristoffelWeight G γ ψ N (pts i))
    1 - δ ≤ P.real {pts | ‖T * (Ghat pts - G) * T‖ ≤ ε ∧
      (1 - ε) • (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ)) ≤
        Ghat pts + γ • (1 : Matrix (Fin M) (Fin M) ℝ) ∧
      Ghat pts + γ • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
        (1 + ε) • (G + γ • (1 : Matrix (Fin M) (Fin M) ℝ))} := by
  intro G P T Ghat
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    subst hM0; exact hG0 (Subsingleton.elim G 0)
  have : NeZero M := ⟨hMpos.ne'⟩
  have hG := posSemidef_residualGram hψ
  have hdeff := finiteEffectiveDim_pos_of_ne_zero hG hG0 hγ
  have hN1 := one_le_of_ridge_sample_complexity hG hG0 hγ hε0 hδ0 hδ1 hN
  have : IsProbabilityMeasure (ridgeChristoffelMeasure G γ ψ μ) :=
    isProbabilityMeasure_ridgeChristoffelMeasure hψ hG0 hγ
  have : IsProbabilityMeasure P := isProbabilityMeasure_ridgeChristoffelSampleMeasure hψ hG0 hγ N
  have htail := thm_ridge_tail hψ hG0 hγ hN1 hε0 hε1
  have hexp_le : 2 * (M : ℝ) * Real.exp (-(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ)) ≤
      δ := by
    have h2Mδ : 0 < 2 * (M : ℝ) / δ := div_pos (by positivity) hδ0
    have hlog_le : Real.log (2 * (M : ℝ) / δ) ≤
        (3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ) := by
      have hmul : (8 / 3 : ℝ) * ε⁻¹ ^ 2 * finiteEffectiveDim G γ * Real.log (2 * (M : ℝ) / δ) *
          ((3 * ε ^ 2) / (8 * finiteEffectiveDim G γ)) ≤
          (N : ℝ) * ((3 * ε ^ 2) / (8 * finiteEffectiveDim G γ)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      have hrew_l : (8 / 3 : ℝ) * ε⁻¹ ^ 2 * finiteEffectiveDim G γ * Real.log (2 * (M : ℝ) / δ) *
          ((3 * ε ^ 2) / (8 * finiteEffectiveDim G γ)) = Real.log (2 * (M : ℝ) / δ) := by
        dsimp only [G]; field_simp [hε0.ne', hdeff.ne']
      have hrew_r : (N : ℝ) * ((3 * ε ^ 2) / (8 * finiteEffectiveDim G γ)) =
          (3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ) := by ring
      linarith
    have hexp' : Real.exp (-(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ)) ≤
        δ / (2 * (M : ℝ)) := by
      rw [← inv_div (2 * (M : ℝ)) δ, ← Real.exp_log h2Mδ, ← Real.exp_neg, Real.exp_le_exp]
      linarith [hlog_le, show -(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ) =
        -((3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ)) by ring]
    calc
      2 * (M : ℝ) * Real.exp (-(3 * (N : ℝ) * ε ^ 2) / (8 * finiteEffectiveDim G γ))
          ≤ 2 * (M : ℝ) * (δ / (2 * (M : ℝ))) := mul_le_mul_of_nonneg_left hexp' (by positivity)
      _ = δ := by field_simp [show (M : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hMpos.ne']
  let E : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {pts | ‖T * (Ghat pts - G) * T‖ ≤ ε}
  have hY_meas : AEMeasurable (ridgeWhitenedContribution G γ ψ N)
      (ridgeChristoffelMeasure G γ ψ μ) := aemeasurable_ridgeWhitenedContribution G γ hψ N
  have hsum_meas : AEMeasurable (fun pts : Fin N → EuclideanSpace ℝ (Fin d) ↦
      T * (Ghat pts - G) * T) P := by
    have hfun : (fun pts : Fin N → EuclideanSpace ℝ (Fin d) ↦ T * (Ghat pts - G) * T) =
        fun pts ↦ (∑ i : Fin N, ridgeWhitenedContribution G γ ψ N (pts i)) -
          ridgeWhitenedGram G γ := funext fun pts ↦ by
      rw [sum_ridgeWhitenedContribution_eq, ridgeWhitenedGram_def]
      simp only [Matrix.mul_sub, Matrix.sub_mul]; rfl
    rw [hfun]
    have hm_sum : AEMeasurable (fun pts : Fin N → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin N, ridgeWhitenedContribution G γ ψ N (pts i)) P := by
      dsimp only [P]; rw [ridgeChristoffelSampleMeasure_def]
      exact Finset.univ.aemeasurable_fun_sum fun i _ ↦ hY_meas.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin N ↦ ridgeChristoffelMeasure G γ ψ μ)
          i).quasiMeasurePreserving
    exact hm_sum.sub_const _
  have hE_null : NullMeasurableSet E P :=
    hsum_meas.norm.nullMeasurable measurableSet_Iic
  have hcompl : Eᶜ ⊆ {pts | ε ≤ ‖T * (Ghat pts - G) * T‖} := fun pts hpts ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hpts; exact hpts.le
  have hprob_E : 1 - δ ≤ P.real E := by
    have hsum1 : P.real E + P.real Eᶜ = 1 := by
      rw [measureReal_compl₀ hE_null, probReal_univ, add_sub_cancel]
    linarith [(measureReal_mono hcompl).trans (htail.trans hexp_le)]
  refine hprob_E.trans (measureReal_mono fun pts hpts ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, E] at hpts ⊢
  exact ⟨hpts, (l2_opNorm_ridgeConjugate_le_iff_loewner hG hγ
    (isSymm_ridgeEmpiricalGram ψ pts _) ε).mp hpts⟩

/-- Deterministic plus sampling mismatch decomposition for finite-candidate ridge constructions:
`‖T_γ (Ĝ - G) T_γ‖ ≤ ‖T_γ Ĝ T_γ - H_{P,γ}‖ + ‖H_{P,γ} - C_γ‖`. -/
theorem ridge_finitePool_decomposition {d M P N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (ω : Fin N → ℝ) (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) :
    ‖ridgeWhiteningMatrix G γ * (ridgeEmpiricalGram ψ pts ω - G) * ridgeWhiteningMatrix G γ‖ ≤
      ‖ridgeWhiteningMatrix G γ * ridgeEmpiricalGram ψ pts ω * ridgeWhiteningMatrix G γ -
          ridgeCandidateGram G γ ϖ z ψ‖ +
        ‖ridgeCandidateGram G γ ϖ z ψ - ridgeWhitenedGram G γ‖ := by
  have hsplit : ridgeWhiteningMatrix G γ * (ridgeEmpiricalGram ψ pts ω - G) *
        ridgeWhiteningMatrix G γ =
      ridgeWhiteningMatrix G γ * ridgeEmpiricalGram ψ pts ω * ridgeWhiteningMatrix G γ -
        ridgeWhitenedGram G γ := by
    rw [ridgeWhitenedGram_def]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsplit]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end RidgeConcentration

/-! ### 4. Operator Effective Dimension, Finite-vs-Operator Separation, and Relative Ridge -/

section OperatorFiniteComparisonAndRelativeRidge

open scoped Matrix.Norms.L2Operator

/-- **Operator ridge effective dimension for `0 < ℓ ≤ τ_1`**: direct specialization of
`operatorEffectiveDim_bound_of_polyellipse` to the interval `0 < ℓ ≤ (T.singularValue 0 : ℝ)`
using `(T.singularValue 0 : ℝ) ≤ C₁`. -/
theorem operatorEffectiveDim_bound_of_polyellipse_le_singularValue_zero
    {Θ : Type*} [MeasurableSpace Θ] {d : ℕ} (hd : 1 ≤ d)
    (a_box b_box : Fin d → ℝ) (hab : ∀ i, a_box i < b_box i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ R_ζ)
    {ρ_ell C_k : ℝ} (hρ_ell : 1 < ρ_ell) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k)) :
    let T := residualCovOp (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ
    let C₁ : ℝ := ((ρ_ell + 1) / (ρ_ell - 1)) ^ d * C_k * ρ_ell
    (T.singularValue 0 : ℝ) ≤ C₁ ∧
      ∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ (T.singularValue 0 : ℝ) →
        Summable (fun j : ℕ ↦ (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)) ∧
        ∃ R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
          (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) ∘L R = ContinuousLinearMap.id ℝ _ ∧
          R ∘L (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) = ContinuousLinearMap.id ℝ _ ∧
          (T ∘L R).IsPositive ∧ (T ∘L R).nuclearENorm < ⊤ ∧
          operatorEffectiveDim T ℓ = (T ∘L R).operatorTrace ∧
          operatorEffectiveDim T ℓ ≤ C₂ * (1 + Real.log (C₁ / ℓ)) ^ d := by
  have hdec := spectral_decay_residualCovOp_of_polyellipse hd a_box b_box hab Ω hΩ μ hμΩ ζ ρ
    hζ_meas hζ hRζ hρ_ell hCk hanalytic
  obtain ⟨_, _, C₂, hC₂_pos, hdim⟩ := operatorEffectiveDim_bound_of_polyellipse hd a_box b_box hab
    Ω hΩ μ hμΩ ζ ρ hζ_meas hζ hRζ hρ_ell hCk hanalytic
  exact ⟨hdec.2.2.1, C₂, hC₂_pos, fun ℓ hℓ0 hℓ1 ↦ hdim ℓ hℓ0 (hℓ1.trans hdec.2.2.1)⟩

private lemma eigenval0_diagonal_of_antitone {M : ℕ} {d : Fin M → ℝ} (hd : Antitone d)
    (hnn : ∀ k, 0 ≤ d k) (k : Fin M) :
    eigenval0 (Matrix.PosSemidef.diagonal (show (0 : Fin M → ℝ) ≤ d from hnn)) k = d k := by
  let e : Fin (Fintype.card (Fin M)) ≃ Fin M := finCongr (Fintype.card_fin M)
  let A : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal d
  let b := (EuclideanSpace.basisFun (Fin M) ℝ).reindex e.symm
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.PosSemidef.diagonal (show (0 : Fin M → ℝ) ≤ d from hnn)).isHermitian
  have hbeig (i : Fin (Fintype.card (Fin M))) : A.toEuclideanLin (b i) = d (e i) • b i := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (b i).ofLp = d (e i) • (b i).ofLp
    ext j
    by_cases hij : j = e i
    · subst hij
      simp [A, b, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
        Matrix.mulVec_diagonal]
    · simp [A, b, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
        Matrix.mulVec_diagonal, hij]
  have heq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b
    (fun i j hij ↦ hd (show e i ≤ e j from hij)) (fun i ↦ by simpa using hbeig i)
  rw [eigenval0_def]
  exact (congrFun heq (e.symm k)).trans (congrArg d (e.apply_symm_apply k))

/-- **Additive spectral closeness does not bound multiplicative effective-dimension ratio**:
for every `ε_op > 0`, `B > 0`, `τ₁ > 0`, and `ℓ > 0`, there exist a probability measure `μ` with
residual covariance `T = residualCovOp ...` of norm `τ₁`, an ambient dimension `M ≥ 1`, and a
realized finite residual Gram `G = residualGram ...` such that
`∀ j, |λ_j(G) / M - τ_j| ≤ ε_op * τ₁`, yet `B < d_eff^G(M ℓ) / d_eff^T(ℓ)`. -/
theorem exists_additive_spectral_close_large_effectiveDim_ratio
    {ε_op B τ₁ ℓ : ℝ} (hε : 0 < ε_op) (hτ₁ : 0 < τ₁) (hℓ : 0 < ℓ) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ)
      (hζ : ∀ _ : Fin 1, MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt τ₁) 2 μ)
      (M : ℕ) (μG : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μG)
      (ψG : EuclideanSpace ℝ (Fin 1) → Fin M → ℝ),
      let T := residualCovOp (fun θ : Fin 1 ↦ (hζ θ).toLp (fun _ ↦ Real.sqrt τ₁))
          (Measure.dirac (0 : Fin 1))
      let G := residualGram ψG μG
      0 < M ∧ (∀ m : Fin M, MemLp (fun x ↦ ψG x m) 2 μG) ∧
        T ≠ 0 ∧ (T.singularValue 0 : ℝ) = τ₁ ∧ 0 < operatorEffectiveDim T ℓ ∧
        (∀ j : ℕ, |paddedEigenval0 G j / (M : ℝ) - (T.singularValue j : ℝ)| ≤ ε_op * τ₁) ∧
        B < finiteEffectiveDim G ((M : ℝ) * ℓ) / operatorEffectiveDim T ℓ := by
  let c : ℝ := min (ε_op * τ₁) τ₁
  have hc_pos : 0 < c := lt_min (mul_pos hε hτ₁) hτ₁
  have hc_le_ε : c ≤ ε_op * τ₁ := min_le_left _ _
  have hc_le_τ : c ≤ τ₁ := min_le_right _ _
  let tT : ℝ := τ₁ / (τ₁ + ℓ)
  have htT_pos : 0 < tT := div_pos hτ₁ (add_pos hτ₁ hℓ)
  let rc : ℝ := c / (c + ℓ)
  have hrc_pos : 0 < rc := div_pos hc_pos (add_pos hc_pos hℓ)
  obtain ⟨K, hK⟩ := exists_nat_gt (B * tT / rc)
  let M : ℕ := K + 1
  have hM : 0 < M := Nat.succ_pos K
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let instPμ : IsProbabilityMeasure μ := inferInstance
  have hζ : ∀ _ : Fin 1, MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt τ₁) 2 μ :=
    fun _ ↦ memLp_const (Real.sqrt τ₁)
  let ζL2 : Fin 1 → Lp ℝ 2 μ := fun θ ↦ (hζ θ).toLp (fun _ ↦ Real.sqrt τ₁)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := residualCovOp ζL2 (Measure.dirac (0 : Fin 1))
  have hT_eq_sample : T = sampleCovOp ζL2 := by
    ext u : 1
    refine ext_inner_left ℝ fun v ↦ ?_
    let rank0 := HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 0) (ζL2 0)
    have hcov : residualCovOpHS ζL2 (Measure.dirac (0 : Fin 1)) = rank0 := by
      rw [residualCovOpHS_def, integral_dirac]
    change ⟪v, residualCovOp ζL2 (Measure.dirac (0 : Fin 1)) u⟫_ℝ = ⟪v, sampleCovOp ζL2 u⟫_ℝ
    rw [residualCovOp_def, hcov, HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      ContinuousLinearMap.smulRight_apply, _root_.innerSL_apply_apply, sampleCovOp_apply,
      Fin.sum_univ_one]
  have hG1_eq : l2FeatureGram ζL2 = Matrix.of (fun (_ _ : Fin 1) ↦ τ₁) := by
    ext a b
    rw [l2FeatureGram_apply, L2.inner_def]
    have hint : ∫ x, ⟪ζL2 a x, ζL2 b x⟫_ℝ ∂μ = ∫ _ : EuclideanSpace ℝ (Fin 1), τ₁ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hζ a).coeFn_toLp] with x hxa
      rw [hxa, RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt hτ₁.le]
    rw [hint, integral_dirac]; simp
  have hG1_psd : (l2FeatureGram ζL2).PosSemidef := posSemidef_l2FeatureGram ζL2
  have hsv_eq (j : ℕ) : (T.singularValue j : ℝ) = if j = 0 then τ₁ else 0 := by
    rw [hT_eq_sample, ← paddedEigenval0_l2FeatureGram_eq_singularValue_sampleCovOp ζL2 j]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [paddedEigenval0_of_lt hG1_psd Nat.zero_lt_one]
      have heig0 : eigenval0 hG1_psd 0 = τ₁ := by
        have h1 : (l2FeatureGram ζL2).trace = eigenval0 hG1_psd 0 := by
          rw [hG1_psd.isHermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_one]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
          have heq : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))) 0 =
              (0 : Fin 1) := Subsingleton.elim _ _
          rw [← heq, hG1_psd.isHermitian.eigenvalues_apply_equivOfCardEq, eigenval0_def]
          exact congrArg _ (Fin.ext (by simp))
        rw [← h1, hG1_eq]; simp [Matrix.trace]
      exact heig0
    · rw [paddedEigenval0_of_le _ (Nat.one_le_iff_ne_zero.mpr hj),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
  have hT_ne0 : T ≠ 0 := fun h0 ↦ by
    have hs := hsv_eq 0
    rw [h0] at hs
    simp at hs; linarith
  have hT_sv0 : (T.singularValue 0 : ℝ) = τ₁ := by rw [hsv_eq 0]; rfl
  have hT_deff : operatorEffectiveDim T ℓ = tT := by
    rw [operatorEffectiveDim_def]
    simp_rw [hsv_eq]
    have htsum : ∑' j : ℕ, (if j = 0 then τ₁ else (0 : ℝ)) /
          ((if j = 0 then τ₁ else (0 : ℝ)) + ℓ) =
        ∑' j : ℕ, if j = 0 then tT else 0 := by
      refine tsum_congr fun j ↦ ?_
      split_ifs <;> simp [tT]
    rw [htsum, tsum_ite_eq]
  let xQ : Fin M → EuclideanSpace ℝ (Fin 1) := fun q ↦ WithLp.toLp 2 (fun _ ↦ (q : ℝ))
  let wQ : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  have hwQ : ∀ q, 0 ≤ wQ q := fun _ ↦ inv_nonneg.mpr hMpos.le
  have hwQ_sum : ∑ _q : Fin M, wQ _q = 1 := by
    simp [wQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  let μG : Measure (EuclideanSpace ℝ (Fin 1)) := weightedDiracMeasure xQ wQ
  let instPμG : IsProbabilityMeasure μG := isProbabilityMeasure_weightedDiracMeasure xQ hwQ hwQ_sum
  let dVec : Fin M → ℝ := fun k ↦ if k.1 = 0 then (M : ℝ) * τ₁ else (M : ℝ) * c
  have hd_nn : ∀ k, 0 ≤ dVec k := fun k ↦ by dsimp only [dVec]; split_ifs <;> positivity
  have hd_ant : Antitone dVec := fun a b hab ↦ by
    dsimp only [dVec]
    split_ifs with hb ha ha
    · exact le_rfl
    · exfalso; have : (b : ℕ) = 0 := hb; omega
    · exact mul_le_mul_of_nonneg_left hc_le_τ hMpos.le
    · exact le_rfl
  let ψG : EuclideanSpace ℝ (Fin 1) → Fin M → ℝ :=
    fun x k ↦ if x 0 = (k : ℝ) then Real.sqrt ((M : ℝ) * dVec k) else 0
  have hψG : ∀ m : Fin M, MemLp (fun x ↦ ψG x m) 2 μG := fun m ↦ by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψG x m) :=
      Measurable.ite ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
        (measurableSet_singleton (m : ℝ))) measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt ((M : ℝ) * dVec m))
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [ψG]; split_ifs
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    · rw [norm_zero]; exact Real.sqrt_nonneg _
  have hG_eq : residualGram ψG μG = Matrix.diagonal dVec := by
    rw [← quadratureGram_eq_residualGram xQ hwQ ψG]
    ext a b
    rw [quadratureGram_def, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, wQ, ψG, xQ]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single a (fun q _ hqa ↦ by
        have hne : (q : ℝ) ≠ (a : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hqa)
        simp only [hne, ↓reduceIte, mul_zero]) (fun ha ↦ False.elim (ha (Finset.mem_univ _)))]
      simp only [↓reduceIte, ← sq, Real.sq_sqrt (mul_nonneg hMpos.le (hd_nn a))]
      field_simp [hMpos.ne']
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact Finset.sum_eq_zero fun q _ ↦ by
        by_cases hqa : (q : ℝ) = (a : ℝ)
        · have hqb : (q : ℝ) ≠ (b : ℝ) := fun h ↦
            hab (Fin.ext (Nat.cast_injective (hqa.symm.trans h)))
          simp only [hqb, ↓reduceIte, mul_zero]
        · simp only [hqa, ↓reduceIte, zero_mul, mul_zero]
  have hG_psd : (residualGram ψG μG).PosSemidef := posSemidef_residualGram hψG
  have heig_eq (k : Fin M) : eigenval0 hG_psd k = dVec k := by
    have hdiag : (Matrix.diagonal dVec).PosSemidef :=
      Matrix.PosSemidef.diagonal (show (0 : Fin M → ℝ) ≤ dVec from hd_nn)
    have heq := eigenval0_diagonal_of_antitone hd_ant hd_nn k
    have hc : eigenval0 hG_psd k = eigenval0 hdiag k := by
      simp only [eigenval0_def]; congr 1
    exact hc.trans heq
  have hspec (j : ℕ) :
      |paddedEigenval0 (residualGram ψG μG) j / (M : ℝ) - (T.singularValue j : ℝ)| ≤
        ε_op * τ₁ := by
    rw [hsv_eq j]
    by_cases hj : j < M
    · rw [paddedEigenval0_of_lt hG_psd hj, heig_eq ⟨j, hj⟩]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [dVec, ↓reduceIte, mul_div_cancel_left₀ _ hMpos.ne', sub_self,
          abs_zero]
        positivity
      · simp only [dVec, hj0, ↓reduceIte, mul_div_cancel_left₀ _ hMpos.ne', sub_zero]
        rwa [abs_of_nonneg hc_pos.le]
    · rw [paddedEigenval0_of_le _ (not_lt.mp hj)]
      have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ hM)
      simp only [hj0, ↓reduceIte, zero_div, sub_self, abs_zero]
      positivity
  have hdeffG : finiteEffectiveDim (residualGram ψG μG) ((M : ℝ) * ℓ) =
      tT + (K : ℝ) * rc := by
    rw [finiteEffectiveDim_mul_eq_sum hM hG_psd hℓ]
    simp_rw [heig_eq]
    have hterm (k : Fin M) : (dVec k / (M : ℝ)) / (dVec k / (M : ℝ) + ℓ) =
        if k.1 = 0 then tT else rc := by
      dsimp only [dVec]
      split_ifs
      · simp [hMpos.ne', tT]
      · simp [hMpos.ne', rc]
    simp_rw [hterm]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  have hratio : B < finiteEffectiveDim (residualGram ψG μG) ((M : ℝ) * ℓ) /
      operatorEffectiveDim T ℓ := by
    rw [hT_deff, hdeffG, lt_div_iff₀ htT_pos]
    have hKrc : B * tT < (K : ℝ) * rc := by rwa [div_lt_iff₀ hrc_pos] at hK
    linarith
  exact ⟨μ, instPμ, hζ, M, μG, instPμG, ψG, hM, hψG, hT_ne0, hT_sv0, hT_deff ▸ htT_pos, hspec,
    hratio⟩

section RelativeRidgeScaling

variable {M : ℕ}

/-- Relative finite-matrix ridge parameter `γ = ρ_rel * λ_1(G)`. -/
noncomputable def relativeRidge (G : Matrix (Fin M) (Fin M) ℝ) (ρRel : ℝ) : ℝ :=
  ρRel * paddedEigenval0 G 0

theorem relativeRidge_def (G : Matrix (Fin M) (Fin M) ℝ) (ρRel : ℝ) :
    relativeRidge G ρRel = ρRel * paddedEigenval0 G 0 := by rfl

/-- Rescaled operator ridge parameter `ℓ = γ / M`. -/
noncomputable def operatorRidgeScale (M : ℕ) (γ : ℝ) : ℝ := γ / (M : ℝ)

theorem operatorRidgeScale_def (M : ℕ) (γ : ℝ) : operatorRidgeScale M γ = γ / (M : ℝ) := by rfl

/-- **Deterministic relative-ridge interval bound**:
if `|λ_1(G) / M - τ_1| ≤ ε_op τ_1` and `0 ≤ ρRel`, then for `γ = ρRel λ_1(G)` and
`ℓ = γ / M`, `ρRel (1 - ε_op) τ_1 ≤ ℓ ≤ ρRel (1 + ε_op) τ_1`. -/
theorem operatorRidgeScale_bounds_of_spectral_close {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : Matrix (Fin M) (Fin M) ℝ)
    (T : H →L[ℝ] H) {ρRel ε_op : ℝ} (hρ : 0 ≤ ρRel)
    (hspec : |paddedEigenval0 G 0 / (M : ℝ) - (T.singularValue 0 : ℝ)| ≤
      ε_op * (T.singularValue 0 : ℝ)) :
    let ℓ := operatorRidgeScale M (relativeRidge G ρRel)
    ρRel * (1 - ε_op) * (T.singularValue 0 : ℝ) ≤ ℓ ∧
      ℓ ≤ ρRel * (1 + ε_op) * (T.singularValue 0 : ℝ) := by
  have hℓ : operatorRidgeScale M (relativeRidge G ρRel) =
      ρRel * (paddedEigenval0 G 0 / (M : ℝ)) := by
    rw [operatorRidgeScale_def, relativeRidge_def, mul_div_assoc]
  rw [hℓ]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hspec
  refine ⟨?_, ?_⟩
  · calc
      ρRel * (1 - ε_op) * (T.singularValue 0 : ℝ)
          = ρRel * ((T.singularValue 0 : ℝ) - ε_op * (T.singularValue 0 : ℝ)) := by ring
      _ ≤ ρRel * (paddedEigenval0 G 0 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ
  · calc
      ρRel * (paddedEigenval0 G 0 / (M : ℝ))
          ≤ ρRel * ((T.singularValue 0 : ℝ) + ε_op * (T.singularValue 0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ
      _ = ρRel * (1 + ε_op) * (T.singularValue 0 : ℝ) := by ring

end RelativeRidgeScaling

/-- **High-probability relative-ridge operator scale bound**:
combining `operator_limit_prob_bound` with `γ = ρ_rel λ_1(G)` and `ℓ = γ / M`
gives `0 < ℓ` and `ρ_rel (1 - ε_op) τ_1 ≤ ℓ ≤ ρ_rel (1 + ε_op) τ_1` with probability at least
`1 - δ` whenever `ε_op ∈ (0, 1)`, `0 < δ`, `0 < ρ_rel`, and
`M ≥ R_ζ tr(T) / (δ ε_op² ‖T‖²)`. -/
theorem relativeRidge_operator_scale_prob_bound {Θ : Type*} [MeasurableSpace Θ] {d M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) (hT0 : residualCovOp ζL2 ρ ≠ 0)
    {ε_op δ ρRel : ℝ} (hε0 : 0 < ε_op) (hε1 : ε_op < 1) (hδ : 0 < δ) (hρRel : 0 < ρRel)
    (hM : R_ζ * (residualCovOp ζL2 ρ).operatorTrace /
      (δ * ε_op ^ 2 * ‖residualCovOp ζL2 ρ‖ ^ 2) ≤ (M : ℝ)) :
    let T := residualCovOp ζL2 ρ
    let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ ρ
    1 - δ ≤ P.real {θs |
      let ℓ := operatorRidgeScale M (relativeRidge (l2FeatureGram (ζL2 ∘ θs)) ρRel)
      0 < ℓ ∧ ρRel * (1 - ε_op) * (T.singularValue 0 : ℝ) ≤ ℓ ∧
        ℓ ≤ ρRel * (1 + ε_op) * (T.singularValue 0 : ℝ)} := by
  intro T P
  have hTnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hprob := operator_limit_prob_bound hζ_meas hRζ hT0 hε0 hδ hM
  refine hprob.trans (measureReal_mono fun θs hθs ↦ ?_)
  have hspec0 := hθs.2 0
  have hsv0 : (T.singularValue 0 : ℝ) = ‖T‖ := by
    rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]
  rw [← hsv0] at hspec0
  have hbounds := operatorRidgeScale_bounds_of_spectral_close
    (l2FeatureGram (ζL2 ∘ θs)) T hρRel.le hspec0
  have hℓ_pos : 0 < operatorRidgeScale M (relativeRidge (l2FeatureGram (ζL2 ∘ θs)) ρRel) := by
    have hlo_pos : 0 < ρRel * (1 - ε_op) * (T.singularValue 0 : ℝ) :=
      mul_pos (mul_pos hρRel (sub_pos.mpr hε1)) (hsv0 ▸ hTnorm_pos)
    exact lt_of_lt_of_le hlo_pos hbounds.1
  exact ⟨hℓ_pos, hbounds.1, hbounds.2⟩

end OperatorFiniteComparisonAndRelativeRidge

/-! ### 5. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `M = 2` non-vacuity witness for `thm_ridge_concentration` on an
anisotropic two-feature orthogonal residual Gram `G = diag(2, 1/2)` with ridge `γ = 1 / 2`,
effective dimension `d_eff^G(1/2) = 13 / 10`, tolerance `ε = 1 / 2`, failure probability
`δ = 1 / 2`, and `N = 30`. -/
theorem ridge_leverage_witness_fin_two :
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let xQ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun q ↦ if q = 0 then 0 else p₁
    let wQ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := weightedDiracMeasure xQ wQ
    let ψ : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun x m ↦ if m = 0 then (if x 0 = 0 then 2 else 0) else (if x 0 = 0 then 0 else 1)
    let G := residualGram ψ μ
    let γ : ℝ := 1 / 2
    let T := ridgeWhiteningMatrix G γ
    let Ghat :=
      fun pts ↦ ridgeEmpiricalGram ψ pts (fun i ↦ ridgeChristoffelWeight G γ ψ 30 (pts i))
    G = Matrix.diagonal ![(2 : ℝ), 1 / 2] ∧
      finiteEffectiveDim G γ = 13 / 10 ∧
      1 - (1 / 2 : ℝ) ≤ (ridgeChristoffelSampleMeasure G γ ψ μ 30).real
        {pts | ‖T * (Ghat pts - G) * T‖ ≤ (1 / 2 : ℝ) ∧
          (1 - (1 / 2 : ℝ)) • (G + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤
            Ghat pts + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          Ghat pts + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
            (1 + (1 / 2 : ℝ)) • (G + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))} := by
  intro p₁ xQ wQ μ ψ G γ T Ghat
  have hwQ : ∀ q, 0 ≤ wQ q := fun _ ↦ by norm_num
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_weightedDiracMeasure xQ hwQ (by simp [wQ])
  have hψ : ∀ m : Fin 2, MemLp (fun x ↦ ψ x m) 2 μ := fun m ↦ by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ x m) := by
      have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      by_cases hm0 : m = 0
      · simp only [ψ, hm0, ↓reduceIte]
        exact Measurable.ite (h0 (measurableSet_singleton 0)) measurable_const measurable_const
      · simp only [ψ, hm0, ↓reduceIte]
        exact Measurable.ite (h0 (measurableSet_singleton 0)) measurable_const measurable_const
    exact MemLp.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
      fin_cases m <;> dsimp only [ψ] <;> split_ifs <;> norm_num)
  have hG : G = Matrix.diagonal ![(2 : ℝ), 1 / 2] := by
    have hq := quadratureGram_eq_residualGram xQ hwQ ψ
    change residualGram ψ (weightedDiracMeasure xQ wQ) = _
    rw [← hq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadratureGram_def, ψ, xQ, p₁, wQ, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hG0 : G ≠ 0 := fun h0 ↦ by
    have h00 := congrFun₂ h0 0 0
    rw [hG] at h00; norm_num at h00
  have hdeff : finiteEffectiveDim G γ = 13 / 10 := by
    have hdiag_inv : (G + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![(5 / 2 : ℝ)⁻¹, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hG, ← Matrix.diagonal_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [γ] <;> norm_num
    rw [finiteEffectiveDim_def, hdiag_inv, hG, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two]
    norm_num
  have hN : (8 / 3 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2 * finiteEffectiveDim G γ *
      Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) ≤ (30 : ℝ) := by
    have hlog8 : Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) = 3 * Real.log 2 := by
      rw [show 2 * (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hdeff, hlog8]
    linarith [Real.log_two_lt_d9]
  refine ⟨hG, hdeff, thm_ridge_concentration hψ hG0 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN⟩

end Witnesses

end Papers.arxiv_2607_13382
