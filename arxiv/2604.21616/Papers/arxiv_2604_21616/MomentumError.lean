module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21616.ConditionalBounds
public import Papers.arxiv_2604_21616.SecondMoment

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Momentum Estimation Error Recursion for Generalized SOAP

One-step conditional momentum estimation error recursion (Lemma 1 of the paper) and the initial
momentum error bound at iteration `k = 1`.

## Main declarations

- **Momentum error recursion (Lemma 1)**:
  `Papers.arxiv_2604_21616.gsoap_momentum_error_condExp_le`.
- **Initial momentum error bound**:
  `Papers.arxiv_2604_21616.gsoap_first_step_momentum_error_le`.

## Source correspondence

- `SOAP.tex`:
  - Lemma `\label{momentum-bound-lemma}` and equation `\label{GM-dif-equ}`:
    `gsoap_momentum_error_condExp_le`.
  - Lines 328–341: `gsoap_first_step_momentum_error_le`.

## Formalization Notes

- Standalone Lemma 1 (`\label{momentum-bound-lemma}`, `SOAP.tex:384-392`) states equation
  `\label{GM-dif-equ}` using Assumptions 1–3 without repeating the hyperparameter condition
  `0 ≤ θ < 1` from Theorem 1 (`SOAP.tex:233-245`); for `θ ∉ [0, 1)` the inequality does not hold
  (see `lemma1_theta_range_counterexample` in `StochasticExamples.lean` and
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Algebraic and Integrability Helpers -/

section Helpers

private lemma frobeniusInner_eq_sum_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusInner_eq_inner, Matrix.frobenius_real_inner_eq_sum_mul]

private lemma frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm]; exact norm_nonneg A

private lemma frobeniusNorm_sub_rev {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_sub_rev]

private lemma frobeniusNorm_add_sq_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A + B) ^ 2 =
      frobeniusNorm A ^ 2 + 2 * frobeniusInner A B + frobeniusNorm B ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm,
    frobeniusInner_eq_inner, norm_add_sq_real]

private lemma frobeniusNorm_smul_sq {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (c • A) ^ 2 = c ^ 2 * frobeniusNorm A ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma frobeniusNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact norm_add_le A B

private lemma frobeniusNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact norm_sub_le A B

private lemma young_theta_sq_le {θ u v : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ * u + θ * v) ^ 2 ≤ θ * u ^ 2 + v ^ 2 / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hne : 1 - θ ≠ 0 := h1θ.ne'
  refine (mul_le_mul_iff_left₀ h1θ).mp ?_
  have hid : (1 - θ) * (θ * u ^ 2 + v ^ 2 / (1 - θ)) - (1 - θ) * (θ * u + θ * v) ^ 2 =
      θ * ((1 - θ) * u - θ * v) ^ 2 + (1 - θ ^ 2) * v ^ 2 := by
    field_simp; ring
  have h1 : 0 ≤ θ * ((1 - θ) * u - θ * v) ^ 2 := mul_nonneg hθ0 (sq_nonneg _)
  have h2 : 0 ≤ (1 - θ ^ 2) * v ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma integrable_frobeniusNorm_sq_of_memLpFrob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F : Ω → Matrix (Fin m) (Fin n) ℝ} (hF : MemLp F 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ := by
  have hnorm : MemLp (fun ω ↦ frobeniusNorm (F ω)) 2 μ := by
    simpa only [frobeniusNorm_eq_norm] using hF.norm
  simpa only [Real.norm_of_nonneg (frobeniusNorm_nonneg _)] using
    (memLp_two_iff_integrable_sq_norm hnorm.aestronglyMeasurable).mp hnorm

private lemma integrable_matrix_of_frobeniusNorm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m n : ℕ} {F : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF_meas : AEStronglyMeasurable F μ)
    (hF2 : Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ) :
    Integrable F μ :=
  integrable_matrix_of_norm_sq_le hF_meas
    (fun ω ↦ (opNorm_eq_norm (F ω)).symm.trans_le (opNorm_le_frobeniusNorm (F ω))) hF2

private lemma integrable_frobeniusNorm_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (haes : AEStronglyMeasurable (fun ω ↦ F ω - G ω) μ)
    (hF2 : Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ)
    (hG2 : Integrable (fun ω ↦ frobeniusNorm (G ω) ^ 2) μ) :
    Integrable (fun ω ↦ frobeniusNorm (F ω - G ω) ^ 2) μ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ frobeniusNorm (F ω - G ω) ^ 2) μ := by
    simp_rw [frobeniusNorm_sq_eq_sum_sq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (continuous_pow 2).comp_aestronglyMeasurable
          ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
            |>.comp_aestronglyMeasurable haes)
  refine ((hF2.const_mul 2).add (hG2.const_mul 2)).mono' hsm (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : frobeniusNorm (F ω - G ω) ^ 2 ≤ (frobeniusNorm (F ω) + frobeniusNorm (G ω)) ^ 2 :=
    pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le (F ω) (G ω)) 2
  nlinarith [sq_nonneg (frobeniusNorm (F ω) - frobeniusNorm (G ω))]

private lemma integrable_frobeniusNorm_smul_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} (c : ℝ) {F : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF2 : Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ) :
    Integrable (fun ω ↦ frobeniusNorm (c • F ω) ^ 2) μ := by
  simp_rw [frobeniusNorm_smul_sq]; exact hF2.const_mul (c ^ 2)

private lemma integrable_frobeniusInner_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF_sm : AEStronglyMeasurable F μ) (hG_sm : AEStronglyMeasurable G μ)
    (hF2 : Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ)
    (hG2 : Integrable (fun ω ↦ frobeniusNorm (G ω) ^ 2) μ) :
    Integrable (fun ω ↦ frobeniusInner (F ω) (G ω)) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ frobeniusInner (F ω) (G ω)) μ := by
    simp_rw [frobeniusInner_eq_sum_mul]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
          |>.comp_aestronglyMeasurable hF_sm).mul
          ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
            |>.comp_aestronglyMeasurable hG_sm)
  refine (hF2.add hG2).mono' haes (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  open scoped Matrix.Norms.Frobenius in
  rw [Real.norm_eq_abs, frobeniusInner_eq_inner]
  open scoped Matrix.Norms.Frobenius in
  have hcs := abs_real_inner_le_norm (F ω) (G ω)
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusNorm_eq_norm, ← frobeniusNorm_eq_norm] at hcs
  nlinarith [sq_nonneg (frobeniusNorm (F ω) - frobeniusNorm (G ω))]

private lemma integrable_entry_mul_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF_sm : AEStronglyMeasurable F μ) (hG_sm : AEStronglyMeasurable G μ)
    (hF2 : Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ)
    (hG2 : Integrable (fun ω ↦ frobeniusNorm (G ω) ^ 2) μ)
    (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ F ω i j * G ω i j) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ F ω i j * G ω i j) μ :=
    ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
      |>.comp_aestronglyMeasurable hF_sm).mul
      ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
        |>.comp_aestronglyMeasurable hG_sm)
  refine (hF2.add hG2).mono' haes (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  have hFi : |F ω i j| ≤ frobeniusNorm (F ω) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobeniusNorm_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm (F ω) i j
  have hGi : |G ω i j| ≤ frobeniusNorm (G ω) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobeniusNorm_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm (G ω) i j
  have hprod : |F ω i j| * |G ω i j| ≤ frobeniusNorm (F ω) * frobeniusNorm (G ω) :=
    mul_le_mul hFi hGi (abs_nonneg _) (frobeniusNorm_nonneg _)
  nlinarith [sq_nonneg (frobeniusNorm (F ω) - frobeniusNorm (G ω))]

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
    rw [one_mul, Real.norm_eq_abs]
    have h1 := abs_orthogonal_mul_apply_sq_le_opNorm_sq
      (1 : Matrix.orthogonalGroup (Fin m) ℝ) (1 : Matrix.orthogonalGroup (Fin n) ℝ) A i j
    simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      opNorm_eq_norm, sq_abs] at h1
    change |A i j| ≤ ‖A‖
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa only [sq_abs] using h1)

private lemma stronglyMeasurable_gradF_pi {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : StronglyMeasurable[m₀] X) :
    StronglyMeasurable[m₀] (fun ω ↦ gradF (X ω)) := by
  have hcont : @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix instTopologicalSpaceMatrix gradF := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [Metric.continuous_iff]
    intro X₀ ε hε
    let C : ℝ := ((m * n : ℕ) : ℝ) + 1
    have hC : 0 < C := by positivity
    have hL_nn : 0 ≤ L := by
      open scoped Matrix.Norms.Frobenius in
      exact (isFrobeniusSmooth_iff.mp hf).nonneg
    refine ⟨ε / ((L + 1) * C), by positivity, fun Y hY ↦ ?_⟩
    have hentry : ∀ i' j', |Y i' j' - X₀ i' j'| < ε / ((L + 1) * C) := fun i' j' ↦ by
      have h1 := abs_orthogonal_mul_apply_sq_le_opNorm_sq
        (1 : Matrix.orthogonalGroup (Fin m) ℝ) (1 : Matrix.orthogonalGroup (Fin n) ℝ) (Y - X₀) i' j'
      simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        opNorm_eq_norm, ← dist_eq_norm, Matrix.sub_apply] at h1
      have h2 : |Y i' j' - X₀ i' j'| ≤ dist Y X₀ :=
        (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by simpa only [sq_abs] using h1)
      exact h2.trans_lt hY
    have hfrob_le : frobeniusNorm (Y - X₀) < C * (ε / ((L + 1) * C)) := by
      have hsq : frobeniusNorm (Y - X₀) ^ 2 < (C * (ε / ((L + 1) * C))) ^ 2 := by
        rw [frobeniusNorm_sq_eq_sum_sq]
        simp only [Matrix.sub_apply]
        have hsum : ∑ i' : Fin m, ∑ j' : Fin n, (Y i' j' - X₀ i' j') ^ 2 ≤
            ((m * n : ℕ) : ℝ) * (ε / ((L + 1) * C)) ^ 2 := by
          calc ∑ i' : Fin m, ∑ j' : Fin n, (Y i' j' - X₀ i' j') ^ 2
              ≤ ∑ _i' : Fin m, ∑ _j' : Fin n, (ε / ((L + 1) * C)) ^ 2 :=
                Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hentry i' j').le 2
            _ = ((m * n : ℕ) : ℝ) * (ε / ((L + 1) * C)) ^ 2 := by simp [mul_assoc]
        have hmn_lt : ((m * n : ℕ) : ℝ) < C ^ 2 := by
          have h1 : ((m * n : ℕ) : ℝ) < C := lt_add_one _
          have h2 : (1 : ℝ) ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
          nlinarith
        have hpos_sq : 0 < (ε / ((L + 1) * C)) ^ 2 := by positivity
        nlinarith
      exact (sq_lt_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp hsq
    have hgrad_lip : frobeniusNorm (gradF Y - gradF X₀) ≤ L * frobeniusNorm (Y - X₀) := by
      open scoped Matrix.Norms.Frobenius in
      exact (isFrobeniusSmooth_iff.mp hf).lipschitz Y X₀
    have hgrad_ij : |gradF Y i j - gradF X₀ i j| ≤ frobeniusNorm (gradF Y - gradF X₀) := by
      open scoped Matrix.Norms.Frobenius in
      rw [frobeniusNorm_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm (gradF Y - gradF X₀) i j
    have h_mul : L * frobeniusNorm (Y - X₀) < (L + 1) * (C * (ε / ((L + 1) * C))) := by
      have hC_pos : 0 < C * (ε / ((L + 1) * C)) := by positivity
      calc L * frobeniusNorm (Y - X₀)
          ≤ L * (C * (ε / ((L + 1) * C))) := mul_le_mul_of_nonneg_left hfrob_le.le hL_nn
        _ < (L + 1) * (C * (ε / ((L + 1) * C))) :=
            mul_lt_mul_of_pos_right (lt_add_one L) hC_pos
    have h_lt : (L + 1) * (C * (ε / ((L + 1) * C))) = ε := by
      have hL1 : L + 1 ≠ 0 := by positivity
      have hC_ne : C ≠ 0 := hC.ne'
      field_simp
    rw [Real.dist_eq, ← h_lt]
    exact hgrad_ij.trans_lt (hgrad_lip.trans_lt h_mul)
  exact hcont.comp_stronglyMeasurable hX

private lemma condExp_matrix_apply_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m₁ : MeasurableSpace Ω} {μ : @Measure Ω m₀} {m n : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_int : Integrable E μ) (hE_ce : μ[E | m₁] =ᵐ[μ] 0) (i : Fin m) (j : Fin n) :
    μ[fun ω ↦ E ω i j | m₁] =ᵐ[μ] 0 := by
  have hcomm := (matrixEntryCLM i j).comp_condExp_comm hE_int (m := m₁)
  filter_upwards [hcomm, hE_ce] with ω h1 h2
  have h1' : (μ[E | m₁] ω) i j = μ[fun ω' ↦ E ω' i j | m₁] ω := h1
  have h2' : μ[E | m₁] ω = 0 := h2
  change μ[fun ω' ↦ E ω' i j | m₁] ω = 0
  rw [← h1', h2', Matrix.zero_apply]

private lemma condExp_frobeniusInner_zero_of_stronglyMeasurable_left
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀}
    {m n : ℕ} {A B : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : StronglyMeasurable[m₁] A) (hB_int : Integrable B μ)
    (hB_ce : μ[B | m₁] =ᵐ[μ] 0)
    (hAB_int : ∀ i j, Integrable (fun ω ↦ A ω i j * B ω i j) μ) :
    μ[fun ω ↦ frobeniusInner (A ω) (B ω) | m₁] =ᵐ[μ] 0 := by
  have hentry_sm : ∀ i j, StronglyMeasurable[m₁] (fun ω ↦ A ω i j) := fun i j ↦
    ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
      |>.comp_stronglyMeasurable hA)
  have hB_entry_int : ∀ i j, Integrable (fun ω ↦ B ω i j) μ := fun i j ↦
    (matrixEntryCLM i j).integrable_comp hB_int
  have h_entry_ce : ∀ i j, μ[fun ω ↦ A ω i j * B ω i j | m₁] =ᵐ[μ] 0 := by
    intro i j
    have hpull := condExp_mul_of_stronglyMeasurable_left (hentry_sm i j)
      (hAB_int i j) (hB_entry_int i j)
    have hBz := condExp_matrix_apply_zero hB_int hB_ce i j
    filter_upwards [hpull, hBz] with ω h1 h2
    have h1' : μ[fun ω' ↦ A ω' i j * B ω' i j | m₁] ω = A ω i j * μ[fun ω' ↦ B ω' i j | m₁] ω := h1
    have h2' : μ[fun ω' ↦ B ω' i j | m₁] ω = 0 := h2
    change μ[fun ω' ↦ A ω' i j * B ω' i j | m₁] ω = 0
    rw [h1', h2', mul_zero]
  have hsum_all : μ[∑ i : Fin m, ∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] =ᵐ[μ]
      ∑ i : Fin m, μ[∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] :=
    condExp_finsetSum (fun i _ ↦ integrable_finsetSum' _ fun j _ ↦ hAB_int i j) m₁
  have h_all_row : ∀ᵐ ω ∂μ, ∀ i : Fin m,
      μ[∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] ω =
        (∑ j : Fin n, μ[fun ω ↦ A ω i j * B ω i j | m₁]) ω :=
    ae_all_iff.2 fun i ↦ condExp_finsetSum (fun j _ ↦ hAB_int i j) m₁
  have h_all_zero : ∀ᵐ ω ∂μ, ∀ i j, μ[fun ω ↦ A ω i j * B ω i j | m₁] ω = 0 :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h_entry_ce i j
  have h_eq : (fun ω ↦ frobeniusInner (A ω) (B ω)) =
      ∑ i : Fin m, ∑ j : Fin n, fun ω ↦ A ω i j * B ω i j := by
    ext ω; simp only [Finset.sum_apply, frobeniusInner_eq_sum_mul]
  rw [h_eq]
  filter_upwards [hsum_all, h_all_row, h_all_zero] with ω h1 h2 h3
  have h1' : μ[∑ i : Fin m, ∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] ω =
      ∑ i : Fin m, μ[∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] ω := by
    simpa [Finset.sum_apply] using h1
  change μ[∑ i : Fin m, ∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] ω = 0
  rw [h1']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2' : μ[∑ j : Fin n, fun ω ↦ A ω i j * B ω i j | m₁] ω =
      ∑ j : Fin n, μ[fun ω ↦ A ω i j * B ω i j | m₁] ω := by
    simpa [Finset.sum_apply] using h2 i
  rw [h2']
  exact Finset.sum_eq_zero fun j _ ↦ h3 i j

private lemma gsoap_range_properties {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {m n K : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ) :
    (∀ k, 1 ≤ k → k ≤ K → Integrable (gsoapG cfg X₁ gradOracle P Q k) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm (gsoapG cfg X₁ gradOracle P Q k ω) ^ 2) μ) ∧
    (∀ k, k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm (gsoapM cfg X₁ gradOracle P Q k ω) ^ 2) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 →
      Integrable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 →
      Integrable (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → StronglyMeasurable[ℱ (k - 1)]
      (gsoapX cfg X₁ gradOracle P Q k)) ∧
    (∀ k ≤ K, StronglyMeasurable[ℱ k] (gsoapM cfg X₁ gradOracle P Q k)) := by
  classical
  let P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ := fun s ω ↦ if h : s < K then P s ω else 1
  let Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ := fun s ω ↦ if h : s < K then Q s ω else 1
  let gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun s X ω ↦ if h : 1 ≤ s ∧ s ≤ K then gradOracle s X ω else 0
  have hP'_eq : ∀ r < K, P' r = P r := fun r hr ↦ by ext ω i j; simp [P', hr]
  have hQ'_eq : ∀ r < K, Q' r = Q r := fun r hr ↦ by ext ω i j; simp [Q', hr]
  have hGrad'_eq : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r := fun r hr1 hr2 ↦ by
    ext X ω i j; simp [gradOracle', hr1, hr2]
  have hP'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (P' s ω : Matrix (Fin m) (Fin m) ℝ)) := by
    intro s
    by_cases hs : s < K
    · convert hP s hs using 1; ext ω; simp [P', hs]
    · convert (stronglyMeasurable_const :
        StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin m) (Fin m) ℝ))) using 1
      ext ω; simp [P', hs]
  have hQ'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (Q' s ω : Matrix (Fin n) (Fin n) ℝ)) := by
    intro s
    by_cases hs : s < K
    · convert hQ s hs using 1; ext ω; simp [Q', hs]
    · convert (stronglyMeasurable_const :
        StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ))) using 1
      ext ω; simp [Q', hs]
  have hGrad'_meas : ∀ s, @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
      (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle' s)) := by
    intro s
    by_cases hs : 1 ≤ s ∧ s ≤ K
    · convert hGrad s hs.1 hs.2 using 1; ext ⟨X, ω⟩; simp [gradOracle', hs]
    · have h0 : Function.uncurry (gradOracle' s) = fun _ ↦ (0 : Matrix (Fin m) (Fin n) ℝ) := by
        ext ⟨X, ω⟩; simp [gradOracle', hs]
      rw [h0]
      let m_s : MeasurableSpace Ω := ℱ s
      exact @measurable_const (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ × Ω)
        inferInstance (@Prod.instMeasurableSpace _ _ inferInstance m_s) 0
  have hX'_eq : ∀ s, 1 ≤ s → s ≤ K + 1 →
      gsoapX cfg X₁ gradOracle' P' Q' s = gsoapX cfg X₁ gradOracle P Q s := fun _ _ hs2 ↦
    gsoapX_congr cfg X₁ hs2 hP'_eq hQ'_eq hGrad'_eq
  have hM'_eq : ∀ s ≤ K, gsoapM cfg X₁ gradOracle' P' Q' s = gsoapM cfg X₁ gradOracle P Q s :=
    fun _ hs ↦ gsoapM_congr cfg X₁ hs hP'_eq hQ'_eq hGrad'_eq
  have hG'_eq : ∀ s, 1 ≤ s → s ≤ K →
      gsoapG cfg X₁ gradOracle' P' Q' s = gsoapG cfg X₁ gradOracle P Q s := fun _ hs1 hs2 ↦
    gsoapG_congr cfg X₁ hs1 hs2 hP'_eq hQ'_eq hGrad'_eq
  have hint := gsoap_integrable (ℱ := ℱ) (μ := μ) (K := K) (cfg := cfg) (X₁ := X₁)
    (gradOracle := gradOracle') (P := P') (Q := Q') hf heps hbeta0 hbeta1 hP'_sm hQ'_sm hGrad'_meas
    (fun s hs1 hs2 ↦ by
      rw [hG'_eq s hs1 hs2, hX'_eq s hs1 (hs2.trans (Nat.le_succ K))]
      exact hG_sq s hs1 hs2)
  have hX_sm_out : ∀ k, 1 ≤ k → k ≤ K + 1 →
      StronglyMeasurable[ℱ (k - 1)] (gsoapX cfg X₁ gradOracle P Q k) := by
    intro k hk1 hkK; rw [← hX'_eq k hk1 hkK]
    exact gsoapX_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1
  have hG_sq_out : ∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm (gsoapG cfg X₁ gradOracle P Q k ω) ^ 2) μ := by
    intro k hk1 hkK; rw [← hG'_eq k hk1 hkK]
    exact integrable_frobeniusNorm_sq_of_memLpFrob (hint.1 k hk1 hkK)
  have hGradX_sq_out : ∀ k, 1 ≤ k → k ≤ K + 1 →
      Integrable (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ := by
    intro k hk1 hkK; simp_rw [← hX'_eq k hk1 hkK]
    exact integrable_frobeniusNorm_sq_of_memLpFrob (hint.2.2.2.1 k hk1 hkK)
  refine ⟨?_, hG_sq_out, ?_, ?_, hGradX_sq_out, hX_sm_out, ?_⟩
  · intro k hk1 hkK
    have hsm : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q k) μ := by
      rw [← hG'_eq k hk1 hkK]
      exact ((gsoapG_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1).mono
        (ℱ.le k)).aestronglyMeasurable
    exact integrable_matrix_of_frobeniusNorm_sq hsm (hG_sq_out k hk1 hkK)
  · intro k hk; rw [← hM'_eq k hk]
    exact integrable_frobeniusNorm_sq_of_memLpFrob (hint.2.1 k hk)
  · intro k hk1 hkK
    have hsm : AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ :=
      ((stronglyMeasurable_gradF_pi hf (hX_sm_out k hk1 hkK)).mono
        (ℱ.le (k - 1))).aestronglyMeasurable
    exact integrable_matrix_of_frobeniusNorm_sq hsm (hGradX_sq_out k hk1 hkK)
  · intro k hk; rw [← hM'_eq k hk]
    exact gsoapM_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas k

end Helpers

/-! ### 2. Momentum Estimation Error Recursion (Lemma 1) -/

section MomentumRecursion

variable {m n : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℕ m₀}

/-- **Conditional momentum estimation error recursion**:
For `2 ≤ k`, `0 ≤ cfg.theta < 1`, `0 ≤ cfg.beta ≤ 1`, and `0 < cfg.eps`, the conditional squared
Frobenius momentum estimation error satisfies
`𝔼[‖∇f(X_k) - M_k‖_F^2 | ℱ_{k-1}] ≤ θ ‖M_{k-1} - ∇f(X_{k-1})‖_F^2 +`
`L^2 η^2 / ((1 - θ) √ε) ‖P_{k-2}ᵀ M_{k-1} Q_{k-2} / (V_{k-1} + ε)^{1/4}‖_F^2 + (1 - θ)^2 σ_F^2`. -/
theorem gsoap_momentum_error_condExp_le [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_F : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (htheta0 : 0 ≤ cfg.theta) (htheta1 : cfg.theta < 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (hP : ∀ s ≤ k - 1, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s ≤ k - 1, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ k →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ k → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVar : μ[fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2 |
      ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2) :
    μ[fun ω ↦ frobeniusNorm
        (gradF (gsoapX cfg X₁ gradOracle P Q k ω) - gsoapM cfg X₁ gradOracle P Q k ω) ^ 2 |
        ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ cfg.theta * frobeniusNorm
          (gsoapM cfg X₁ gradOracle P Q (k - 1) ω -
            gradF (gsoapX cfg X₁ gradOracle P Q (k - 1) ω)) ^ 2 +
        L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
          frobeniusNorm (entryDiv
            (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entryFourthRoot
              (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 +
        (1 - cfg.theta) ^ 2 * σ_F ^ 2 := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hk1 : 1 ≤ k := by omega
  have hkm1_pos : 1 ≤ k - 1 := by omega
  have hP_lt : ∀ s < k, StronglyMeasurable[ℱ s] (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)) :=
    fun s hs ↦ hP s (by omega)
  have hQ_lt : ∀ s < k, StronglyMeasurable[ℱ s] (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)) :=
    fun s hs ↦ hQ s (by omega)
  have hprop := gsoap_range_properties (ℱ := ℱ) (μ := μ) (K := k) cfg X₁ gradOracle P Q hf
    heps hbeta0 hbeta1 hP_lt hQ_lt hGrad hG_sq
  let Xk := gsoapX cfg X₁ gradOracle P Q k
  let Xkm1 := gsoapX cfg X₁ gradOracle P Q (k - 1)
  let Mk := gsoapM cfg X₁ gradOracle P Q k
  let Mkm1 := gsoapM cfg X₁ gradOracle P Q (k - 1)
  let Gk := gsoapG cfg X₁ gradOracle P Q k
  let Γk : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ Gk ω - gradF (Xk ω)
  let A : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    cfg.theta • (Mkm1 ω - gradF (Xkm1 ω)) - cfg.theta • (gradF (Xk ω) - gradF (Xkm1 ω))
  let B : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (1 - cfg.theta) • Γk ω
  have hXk_sm : StronglyMeasurable[ℱ (k - 1)] Xk := hprop.2.2.2.2.2.1 k hk1 (by omega)
  have hXkm1_sm : StronglyMeasurable[ℱ (k - 1)] Xkm1 :=
    (hprop.2.2.2.2.2.1 (k - 1) hkm1_pos (by omega)).mono (ℱ.mono (by omega))
  have hMkm1_sm : StronglyMeasurable[ℱ (k - 1)] Mkm1 := hprop.2.2.2.2.2.2 (k - 1) (by omega)
  have hGradXk_sm : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (Xk ω)) :=
    stronglyMeasurable_gradF_pi hf hXk_sm
  have hGradXkm1_sm : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (Xkm1 ω)) :=
    stronglyMeasurable_gradF_pi hf hXkm1_sm
  have hA_sm : StronglyMeasurable[ℱ (k - 1)] A :=
    ((hMkm1_sm.sub hGradXkm1_sm).const_smul cfg.theta).sub
      ((hGradXk_sm.sub hGradXkm1_sm).const_smul cfg.theta)
  have hGk_int : Integrable Gk μ := hprop.1 k hk1 le_rfl
  have hGradXk_int : Integrable (fun ω ↦ gradF (Xk ω)) μ := hprop.2.2.2.1 k hk1 (by omega)
  have hΓk_int : Integrable Γk μ := hGk_int.sub hGradXk_int
  have hB_int : Integrable B μ := hΓk_int.smul (1 - cfg.theta)
  have hGk_sq : Integrable (fun ω ↦ frobeniusNorm (Gk ω) ^ 2) μ := hprop.2.1 k hk1 le_rfl
  have hGradXk_sq : Integrable (fun ω ↦ frobeniusNorm (gradF (Xk ω)) ^ 2) μ :=
    hprop.2.2.2.2.1 k hk1 (by omega)
  have hGradXkm1_sq : Integrable (fun ω ↦ frobeniusNorm (gradF (Xkm1 ω)) ^ 2) μ :=
    hprop.2.2.2.2.1 (k - 1) hkm1_pos (by omega)
  have hMkm1_sq : Integrable (fun ω ↦ frobeniusNorm (Mkm1 ω) ^ 2) μ :=
    hprop.2.2.1 (k - 1) (by omega)
  have hΓk_sq : Integrable (fun ω ↦ frobeniusNorm (Γk ω) ^ 2) μ := hG_sq k hk1 le_rfl
  have hA_sq_int : Integrable (fun ω ↦ frobeniusNorm (A ω) ^ 2) μ :=
    integrable_frobeniusNorm_sub_sq (hA_sm.mono hm).aestronglyMeasurable
      (integrable_frobeniusNorm_smul_sq cfg.theta
        (integrable_frobeniusNorm_sub_sq
          ((hMkm1_sm.sub hGradXkm1_sm).mono hm).aestronglyMeasurable hMkm1_sq hGradXkm1_sq))
      (integrable_frobeniusNorm_smul_sq cfg.theta
        (integrable_frobeniusNorm_sub_sq
          ((hGradXk_sm.sub hGradXkm1_sm).mono hm).aestronglyMeasurable hGradXk_sq hGradXkm1_sq))
  have hB_sq_int : Integrable (fun ω ↦ frobeniusNorm (B ω) ^ 2) μ :=
    integrable_frobeniusNorm_smul_sq (1 - cfg.theta) hΓk_sq
  have hAB_int : Integrable (fun ω ↦ 2 * frobeniusInner (A ω) (B ω)) μ :=
    (integrable_frobeniusInner_of_sq (hA_sm.mono hm).aestronglyMeasurable
      hB_int.aestronglyMeasurable hA_sq_int hB_sq_int).const_mul 2
  have hAB_entry_int : ∀ i j, Integrable (fun ω ↦ A ω i j * B ω i j) μ :=
    integrable_entry_mul_of_sq (hA_sm.mono hm).aestronglyMeasurable
      hB_int.aestronglyMeasurable hA_sq_int hB_sq_int
  have hB_ce : μ[B | ℱ (k - 1)] =ᵐ[μ] 0 := by
    have hΓ_ce : μ[Γk | ℱ (k - 1)] =ᵐ[μ] 0 := by
      have hsub := condExp_sub hGk_int hGradXk_int (ℱ (k - 1))
      have hsm := condExp_of_stronglyMeasurable hm hGradXk_sm hGradXk_int
      filter_upwards [hsub, hUnbiased] with ω h1 h2
      have h1' : μ[Γk | ℱ (k - 1)] ω =
          μ[Gk | ℱ (k - 1)] ω - μ[fun ω' ↦ gradF (Xk ω') | ℱ (k - 1)] ω := h1
      have h2' : μ[Gk | ℱ (k - 1)] ω = gradF (Xk ω) := h2
      change μ[Γk | ℱ (k - 1)] ω = 0
      rw [h1', h2', hsm, sub_self]
    have hsmul := condExp_smul (μ := μ) (1 - cfg.theta) Γk (ℱ (k - 1))
    filter_upwards [hsmul, hΓ_ce] with ω h1 h2
    have h1' : μ[B | ℱ (k - 1)] ω = (1 - cfg.theta) • μ[Γk | ℱ (k - 1)] ω := h1
    have h2' : μ[Γk | ℱ (k - 1)] ω = 0 := h2
    change μ[B | ℱ (k - 1)] ω = 0
    rw [h1', h2', smul_zero]
  have hcross_ce := condExp_frobeniusInner_zero_of_stronglyMeasurable_left
    (B := B) hA_sm hB_int hB_ce hAB_entry_int
  have hA_sq_ce : μ[fun ω ↦ frobeniusNorm (A ω) ^ 2 | ℱ (k - 1)] =
      fun ω ↦ frobeniusNorm (A ω) ^ 2 := by
    refine condExp_of_stronglyMeasurable hm ?_ hA_sq_int
    have hcont : @Continuous (Matrix (Fin m) (Fin n) ℝ) ℝ instTopologicalSpaceMatrix inferInstance
        (fun M ↦ frobeniusNorm M ^ 2) := by
      simp_rw [frobeniusNorm_sq_eq_sum_sq]
      fun_prop
    exact hcont.comp_stronglyMeasurable hA_sm
  have hB_sq_ce : μ[fun ω ↦ frobeniusNorm (B ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ]
      fun _ ↦ (1 - cfg.theta) ^ 2 * σ_F ^ 2 := by
    have h_eq : (fun ω ↦ frobeniusNorm (B ω) ^ 2) =
        fun ω ↦ (1 - cfg.theta) ^ 2 * frobeniusNorm (Γk ω) ^ 2 := by
      ext ω; exact frobeniusNorm_smul_sq (1 - cfg.theta) (Γk ω)
    rw [h_eq]
    have hpull := condExp_smul (μ := μ) ((1 - cfg.theta) ^ 2)
      (fun ω ↦ frobeniusNorm (Γk ω) ^ 2) (ℱ (k - 1))
    filter_upwards [hpull, hVar] with ω h1 h2
    have h1' : μ[fun ω' ↦ (1 - cfg.theta) ^ 2 * frobeniusNorm (Γk ω') ^ 2 | ℱ (k - 1)] ω =
        (1 - cfg.theta) ^ 2 * μ[fun ω' ↦ frobeniusNorm (Γk ω') ^ 2 | ℱ (k - 1)] ω := h1
    have h2' : μ[fun ω' ↦ frobeniusNorm (Γk ω') ^ 2 | ℱ (k - 1)] ω ≤ σ_F ^ 2 := h2
    change μ[fun ω' ↦ (1 - cfg.theta) ^ 2 * frobeniusNorm (Γk ω') ^ 2 | ℱ (k - 1)] ω ≤ _
    rw [h1']
    exact mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
  have h_decomp : (fun ω ↦ frobeniusNorm (gradF (Xk ω) - Mk ω) ^ 2) =
      (fun ω ↦ frobeniusNorm (A ω) ^ 2) +
        ((fun ω ↦ 2 * frobeniusInner (A ω) (B ω)) +
          (fun ω ↦ frobeniusNorm (B ω) ^ 2)) := by
    ext ω
    have hmat : gradF (Xk ω) - Mk ω = -(A ω + B ω) := by
      simp only [A, B, Γk, Mk, Gk, gsoapM_step cfg X₁ gradOracle P Q hk1 ω]
      ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have hneg : frobeniusNorm (-(A ω + B ω)) = frobeniusNorm (A ω + B ω) := by
      open scoped Matrix.Norms.Frobenius in
      rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_neg]
    simp only [Pi.add_apply]
    rw [hmat, hneg, frobeniusNorm_add_sq_eq]
    ring
  have hce_add1 := condExp_add hA_sq_int (hAB_int.add hB_sq_int) (ℱ (k - 1))
  have hce_add2 := condExp_add hAB_int hB_sq_int (ℱ (k - 1))
  have hce_2cross := condExp_smul (μ := μ) (2 : ℝ)
    (fun ω ↦ frobeniusInner (A ω) (B ω)) (ℱ (k - 1))
  have hL : 0 ≤ L := by
    open scoped Matrix.Norms.Frobenius in
    exact (isFrobeniusSmooth_iff.mp hf).nonneg
  have h1θ : 0 < 1 - cfg.theta := sub_pos.mpr htheta1
  have hsqrt_pos : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr heps
  change μ[fun ω ↦ frobeniusNorm (gradF (Xk ω) - Mk ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] _
  rw [h_decomp]
  filter_upwards [hce_add1, hce_add2, hce_2cross, hcross_ce, hB_sq_ce] with ω h1 h2 h3 h4 h5
  have h1' : μ[(fun ω' ↦ frobeniusNorm (A ω') ^ 2) +
      ((fun ω' ↦ 2 * frobeniusInner (A ω') (B ω')) +
        (fun ω' ↦ frobeniusNorm (B ω') ^ 2)) | ℱ (k - 1)] ω =
      μ[fun ω' ↦ frobeniusNorm (A ω') ^ 2 | ℱ (k - 1)] ω +
      μ[(fun ω' ↦ 2 * frobeniusInner (A ω') (B ω')) +
        (fun ω' ↦ frobeniusNorm (B ω') ^ 2) | ℱ (k - 1)] ω := h1
  have h2' : μ[(fun ω' ↦ 2 * frobeniusInner (A ω') (B ω')) +
      (fun ω' ↦ frobeniusNorm (B ω') ^ 2) | ℱ (k - 1)] ω =
      μ[fun ω' ↦ 2 * frobeniusInner (A ω') (B ω') | ℱ (k - 1)] ω +
      μ[fun ω' ↦ frobeniusNorm (B ω') ^ 2 | ℱ (k - 1)] ω := h2
  have h3' : μ[fun ω' ↦ 2 * frobeniusInner (A ω') (B ω') | ℱ (k - 1)] ω =
      2 * μ[fun ω' ↦ frobeniusInner (A ω') (B ω') | ℱ (k - 1)] ω := h3
  have h4' : μ[fun ω' ↦ frobeniusInner (A ω') (B ω') | ℱ (k - 1)] ω = 0 := h4
  have h5' : μ[fun ω' ↦ frobeniusNorm (B ω') ^ 2 | ℱ (k - 1)] ω ≤
      (1 - cfg.theta) ^ 2 * σ_F ^ 2 := h5
  have hA_bound : frobeniusNorm (A ω) ^ 2 ≤
      cfg.theta * frobeniusNorm (Mkm1 ω - gradF (Xkm1 ω)) ^ 2 +
      L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
        frobeniusNorm (entryDiv
          (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
          (entryFourthRoot
            (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 := by
    have htri : frobeniusNorm (A ω) ≤
        cfg.theta * frobeniusNorm (Mkm1 ω - gradF (Xkm1 ω)) +
        cfg.theta * frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) := by
      have h1_tri := frobeniusNorm_sub_le (cfg.theta • (Mkm1 ω - gradF (Xkm1 ω)))
        (cfg.theta • (gradF (Xk ω) - gradF (Xkm1 ω)))
      have hs1 : frobeniusNorm (cfg.theta • (Mkm1 ω - gradF (Xkm1 ω))) =
          cfg.theta * frobeniusNorm (Mkm1 ω - gradF (Xkm1 ω)) := by
        open scoped Matrix.Norms.Frobenius in
        rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg htheta0]
      have hs2 : frobeniusNorm (cfg.theta • (gradF (Xk ω) - gradF (Xkm1 ω))) =
          cfg.theta * frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) := by
        open scoped Matrix.Norms.Frobenius in
        rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg htheta0]
      linarith
    have hsq1 : frobeniusNorm (A ω) ^ 2 ≤
        (cfg.theta * frobeniusNorm (Mkm1 ω - gradF (Xkm1 ω)) +
          cfg.theta * frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω))) ^ 2 :=
      pow_le_pow_left₀ (frobeniusNorm_nonneg _) htri 2
    have hy := young_theta_sq_le htheta0 htheta1
      (u := frobeniusNorm (Mkm1 ω - gradF (Xkm1 ω)))
      (v := frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)))
    have hlip : frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ≤
        L * frobeniusNorm (Xk ω - Xkm1 ω) := by
      open scoped Matrix.Norms.Frobenius in
      exact (isFrobeniusSmooth_iff.mp hf).lipschitz (Xk ω) (Xkm1 ω)
    have hstep_x : Xk ω - Xkm1 ω =
        -(cfg.eta • ((P (k - 2) ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps)) *
          (Q (k - 2) ω : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hkm2_eq : (k - 1) - 1 = k - 2 := by omega
      change gsoapX cfg X₁ gradOracle P Q k ω - gsoapX cfg X₁ gradOracle P Q (k - 1) ω = _
      conv_lhs => rw [hk_eq]
      rw [gsoapX_step cfg X₁ gradOracle P Q hkm1_pos ω]
      simp only [hkm2_eq, Nat.add_sub_cancel, sub_sub_cancel_left]
    have hx_norm : frobeniusNorm (Xk ω - Xkm1 ω) ^ 2 =
        cfg.eta ^ 2 * frobeniusNorm (entryDiv (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
          (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 := by
      have hneg_x : frobeniusNorm (-(cfg.eta • ((P (k - 2) ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps)) *
          (Q (k - 2) ω : Matrix (Fin n) (Fin n) ℝ)ᵀ))) =
          frobeniusNorm (cfg.eta • ((P (k - 2) ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps)) *
          (Q (k - 2) ω : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
        open scoped Matrix.Norms.Frobenius in
        rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_neg]
      rw [hstep_x, hneg_x, frobeniusNorm_smul_sq,
        frobeniusNorm_orthogonal_conj' (P (k - 2) ω) (Q (k - 2) ω)]
    have hdenom_bd := frobeniusNorm_sq_entryDiv_entrySqrt_le
      (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
      (gsoapV cfg X₁ gradOracle P Q (k - 1) ω)
      (gsoapV_nonneg hbeta0 hbeta1 (k - 1) ω) heps
    have hgrad_diff_sq : frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2 / (1 - cfg.theta) ≤
        L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
          frobeniusNorm (entryDiv
            (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entryFourthRoot
              (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 := by
      have h1_lip : frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2 ≤
          L ^ 2 * frobeniusNorm (Xk ω - Xkm1 ω) ^ 2 := by
        calc frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2
            ≤ (L * frobeniusNorm (Xk ω - Xkm1 ω)) ^ 2 :=
              pow_le_pow_left₀ (frobeniusNorm_nonneg _) hlip 2
          _ = L ^ 2 * frobeniusNorm (Xk ω - Xkm1 ω) ^ 2 := by ring
      rw [hx_norm] at h1_lip
      have h2_lip : frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2 ≤
          L ^ 2 * cfg.eta ^ 2 * (frobeniusNorm (entryDiv
            (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
            (entryFourthRoot
              (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 /
            Real.sqrt cfg.eps) := by
        calc frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2
            ≤ L ^ 2 * (cfg.eta ^ 2 * frobeniusNorm (entryDiv
                (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
                (entrySqrt
                  (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2) :=
              h1_lip
          _ ≤ L ^ 2 * (cfg.eta ^ 2 * (frobeniusNorm (entryDiv
                (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
                (entryFourthRoot
                  (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 /
                Real.sqrt cfg.eps)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdenom_bd (sq_nonneg _))
                (sq_nonneg _)
          _ = L ^ 2 * cfg.eta ^ 2 * (frobeniusNorm (entryDiv
                (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
                (entryFourthRoot
                  (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 /
                Real.sqrt cfg.eps) := by ring
      calc frobeniusNorm (gradF (Xk ω) - gradF (Xkm1 ω)) ^ 2 / (1 - cfg.theta)
          ≤ (L ^ 2 * cfg.eta ^ 2 * (frobeniusNorm (entryDiv
              (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
              (entryFourthRoot
                (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 /
              Real.sqrt cfg.eps)) / (1 - cfg.theta) :=
            div_le_div_of_nonneg_right h2_lip h1θ.le
        _ = L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
              frobeniusNorm (entryDiv
                (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
                (entryFourthRoot
                  (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2 := by
              have h1θ_ne : 1 - cfg.theta ≠ 0 := h1θ.ne'
              have hsqrt_ne : Real.sqrt cfg.eps ≠ 0 := hsqrt_pos.ne'
              field_simp
    linarith
  change μ[(fun ω' ↦ frobeniusNorm (A ω') ^ 2) +
    ((fun ω' ↦ 2 * frobeniusInner (A ω') (B ω')) +
      (fun ω' ↦ frobeniusNorm (B ω') ^ 2)) | ℱ (k - 1)] ω ≤ _
  rw [h1', h2', h3', h4', hA_sq_ce]
  linarith

/-- **Initial momentum error bound**:
At `k = 1`, with `M_0 = 0` and `0 ≤ cfg.theta ≤ 1`,
`𝔼[‖∇f(X_1) - M_1‖_F^2] ≤ 2 L (f(X₁) - f^*) + (1 - θ)^2 σ_F^2`. -/
theorem gsoap_first_step_momentum_error_le [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (hlow : ∀ Y, fStar ≤ f Y) (σ_F : ℝ)
    (htheta0 : 0 ≤ cfg.theta) (htheta1 : cfg.theta ≤ 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (hGrad1 : @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
      (@Prod.instMeasurableSpace _ _ inferInstance (ℱ 1)) inferInstance
      (Function.uncurry (gradOracle 1)))
    (hG1_sq : Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q 1 ω - gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) ^ 2) μ)
    (hUnbiased1 : μ[gsoapG cfg X₁ gradOracle P Q 1 | ℱ 0] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q 1 ω))
    (hVar1 : μ[fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q 1 ω - gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) ^ 2 |
      ℱ 0] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2) :
    ∫ ω, frobeniusNorm
        (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ ≤
      2 * L * (f X₁ - fStar) + (1 - cfg.theta) ^ 2 * σ_F ^ 2 := by
  have hm0 : ℱ 0 ≤ m₀ := ℱ.le 0
  let P0 : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ := fun _ _ ↦ 1
  let Q0 : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ := fun _ _ ↦ 1
  have hG1_eq : gsoapG cfg X₁ gradOracle P0 Q0 1 = gsoapG cfg X₁ gradOracle P Q 1 := by
    ext ω; rw [gsoapG_def, gsoapG_def, gsoapX_one, gsoapX_one]
  have hprop := gsoap_range_properties (ℱ := ℱ) (μ := μ) (K := 1) cfg X₁ gradOracle P0 Q0 hf
    heps hbeta0 hbeta1
    (fun s _ ↦ (stronglyMeasurable_const :
      StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin m) (Fin m) ℝ))))
    (fun s _ ↦ (stronglyMeasurable_const :
      StronglyMeasurable[ℱ s] (fun _ : Ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ))))
    (fun s hs1 hs2 ↦ by
      have hs1' : s = 1 := by omega
      subst hs1'; exact hGrad1)
    (fun s hs1 hs2 ↦ by
      have hs1' : s = 1 := by omega
      subst hs1'; rw [hG1_eq]; simpa only [gsoapX_one] using hG1_sq)
  let G1 := gsoapG cfg X₁ gradOracle P Q 1
  let Γ1 : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ gradF X₁ - G1 ω
  have hG1_int : Integrable G1 μ := by
    rw [show G1 = gsoapG cfg X₁ gradOracle P0 Q0 1 from hG1_eq.symm]
    exact hprop.1 1 le_rfl le_rfl
  have hΓ1_int : Integrable Γ1 μ := (integrable_const (gradF X₁)).sub hG1_int
  have hΓ1_sq_int : Integrable (fun ω ↦ frobeniusNorm (Γ1 ω) ^ 2) μ := by
    have heq : (fun ω ↦ frobeniusNorm (Γ1 ω) ^ 2) =
        fun ω ↦ frobeniusNorm (G1 ω - gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) ^ 2 := by
      ext ω; simp only [Γ1, gsoapX_one, G1, frobeniusNorm_sub_rev]
    rw [heq]; exact hG1_sq
  have hcross_int : Integrable (fun ω ↦ 2 * cfg.theta * (1 - cfg.theta) *
      frobeniusInner (gradF X₁) (Γ1 ω)) μ :=
    ((integrable_frobeniusInner_of_sq aestronglyMeasurable_const hΓ1_int.aestronglyMeasurable
      (integrable_const _) hΓ1_sq_int).const_mul _)
  have h_decomp : (fun ω ↦ frobeniusNorm
        (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2) =
      fun ω ↦ cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2 +
        (2 * cfg.theta * (1 - cfg.theta) * frobeniusInner (gradF X₁) (Γ1 ω) +
          (1 - cfg.theta) ^ 2 * frobeniusNorm (Γ1 ω) ^ 2) := by
    ext ω
    have hmat : gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω =
        cfg.theta • gradF X₁ + (1 - cfg.theta) • Γ1 ω := by
      simp only [gsoapX_one, gsoapM_step cfg X₁ gradOracle P Q le_rfl ω, Nat.sub_self, gsoapM_zero,
        smul_zero, zero_add, Γ1, G1]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmat, frobeniusNorm_add_sq_eq, frobeniusNorm_smul_sq, frobeniusNorm_smul_sq]
    have hinner : frobeniusInner (cfg.theta • gradF X₁) ((1 - cfg.theta) • Γ1 ω) =
        cfg.theta * (1 - cfg.theta) * frobeniusInner (gradF X₁) (Γ1 ω) := by
      simp only [frobeniusInner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hinner]
    ring
  have hcross_zero : ∫ ω, frobeniusInner (gradF X₁) (Γ1 ω) ∂μ = 0 := by
    have hΓ1_int_entry : ∀ i j, Integrable (fun ω ↦ Γ1 ω i j) μ := fun i j ↦
      (matrixEntryCLM i j).integrable_comp hΓ1_int
    have h_row_int : ∀ i : Fin m, Integrable (fun ω ↦ ∑ j : Fin n, gradF X₁ i j * Γ1 ω i j) μ :=
      fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (hΓ1_int_entry i j).const_mul (gradF X₁ i j)
    calc ∫ ω, frobeniusInner (gradF X₁) (Γ1 ω) ∂μ
        = ∫ ω, ∑ i : Fin m, ∑ j : Fin n, gradF X₁ i j * Γ1 ω i j ∂μ := by
          refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
          exact frobeniusInner_eq_sum_mul (gradF X₁) (Γ1 ω)
      _ = ∑ i : Fin m, ∫ ω, ∑ j : Fin n, gradF X₁ i j * Γ1 ω i j ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦ h_row_int i
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦
            (hΓ1_int_entry i j).const_mul (gradF X₁ i j)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [integral_const_mul]
          have h_int_eq : ∫ ω, Γ1 ω i j ∂μ = 0 := by
            have h_sub : ∫ ω, Γ1 ω i j ∂μ = ∫ ω, gradF X₁ i j ∂μ - ∫ ω, G1 ω i j ∂μ :=
              integral_sub (integrable_const _) ((matrixEntryCLM i j).integrable_comp hG1_int)
            have hG_ce_int : ∫ ω, μ[G1 | ℱ 0] ω ∂μ = ∫ ω, G1 ω ∂μ := integral_condExp hm0
            have hG_exp : ∫ ω, G1 ω ∂μ = gradF X₁ := by
              rw [← hG_ce_int]
              have hae : μ[G1 | ℱ 0] =ᵐ[μ] fun _ ↦ gradF X₁ := by
                filter_upwards [hUnbiased1] with ω hω
                simpa [G1, gsoapX_one] using hω
              rw [integral_congr_ae hae, integral_const]
              simp
            have hG_entry_exp : ∫ ω, G1 ω i j ∂μ = gradF X₁ i j := by
              have hcomp : ∫ ω, G1 ω i j ∂μ = (∫ ω, G1 ω ∂μ) i j :=
                (matrixEntryCLM i j).integral_comp_comm hG1_int
              rw [hcomp, hG_exp]
            rw [h_sub, integral_const, hG_entry_exp]
            simp
          rw [h_int_eq, mul_zero]
  have hvar_int : ∫ ω, frobeniusNorm (Γ1 ω) ^ 2 ∂μ ≤ σ_F ^ 2 := by
    have hce_int : ∫ ω, μ[fun ω' ↦ frobeniusNorm (Γ1 ω') ^ 2 | ℱ 0] ω ∂μ =
        ∫ ω, frobeniusNorm (Γ1 ω) ^ 2 ∂μ := integral_condExp hm0
    rw [← hce_int]
    have hae : μ[fun ω' ↦ frobeniusNorm (Γ1 ω') ^ 2 | ℱ 0] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2 := by
      have heq : (fun ω' ↦ frobeniusNorm (Γ1 ω') ^ 2) =
          fun ω' ↦ frobeniusNorm (G1 ω' - gradF (gsoapX cfg X₁ gradOracle P Q 1 ω')) ^ 2 := by
        ext ω'; simp only [Γ1, gsoapX_one, G1, frobeniusNorm_sub_rev]
      rw [heq]; exact hVar1
    calc ∫ ω, μ[fun ω' ↦ frobeniusNorm (Γ1 ω') ^ 2 | ℱ 0] ω ∂μ
        ≤ ∫ _ : Ω, σ_F ^ 2 ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) hae
      _ = σ_F ^ 2 := by simp
  have hgrad1_bd : frobeniusNorm (gradF X₁) ^ 2 ≤ 2 * L * (f X₁ - fStar) := by
    by_cases hL_pos : 0 < L
    · exact frobeniusNorm_grad_sq_le_two_mul_sub hf hL_pos hlow X₁
    · have hL0 : L = 0 := by
        open scoped Matrix.Norms.Frobenius in
        exact le_antisymm (not_lt.mp hL_pos) (isFrobeniusSmooth_iff.mp hf).nonneg
      subst hL0
      have hgz := grad_eq_zero_of_isFrobeniusSmooth_zero hf hlow X₁
      rw [hgz]
      open scoped Matrix.Norms.Frobenius in
      simp [frobeniusNorm_eq_norm]
  have htheta_sq : cfg.theta ^ 2 ≤ 1 := by nlinarith
  have hsub_nonneg : 0 ≤ f X₁ - fStar := sub_nonneg.mpr (hlow X₁)
  let f1 : Ω → ℝ := fun _ ↦ cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 2 * cfg.theta * (1 - cfg.theta) * frobeniusInner (gradF X₁) (Γ1 ω)
  let f3 : Ω → ℝ := fun ω ↦ (1 - cfg.theta) ^ 2 * frobeniusNorm (Γ1 ω) ^ 2
  have h_c1 : Integrable f1 μ := integrable_const _
  have hf2_int : Integrable f2 μ := hcross_int
  have h_r2_int : Integrable f3 μ := hΓ1_sq_int.const_mul _
  have hf23_int : Integrable (fun ω ↦ f2 ω + f3 ω) μ := hf2_int.add h_r2_int
  have h_int_eq : ∫ ω, frobeniusNorm
        (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ =
      cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2 +
        (1 - cfg.theta) ^ 2 * ∫ ω, frobeniusNorm (Γ1 ω) ^ 2 ∂μ := by
    calc ∫ ω, frobeniusNorm
          (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ
        = ∫ ω, f1 ω + (f2 ω + f3 ω) ∂μ := by
          rw [h_decomp]
      _ = cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2 +
            (1 - cfg.theta) ^ 2 * ∫ ω, frobeniusNorm (Γ1 ω) ^ 2 ∂μ := by
          rw [integral_add h_c1 hf23_int, integral_add hf2_int h_r2_int]
          simp only [f1, f2, f3, integral_const_mul, integral_const, probReal_univ, one_smul,
            hcross_zero, mul_zero, zero_add]
  rw [h_int_eq]
  have h1 : cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2 ≤ 2 * L * (f X₁ - fStar) := by
    calc cfg.theta ^ 2 * frobeniusNorm (gradF X₁) ^ 2
        ≤ 1 * (2 * L * (f X₁ - fStar)) :=
          mul_le_mul htheta_sq hgrad1_bd (sq_nonneg _) zero_le_one
      _ = 2 * L * (f X₁ - fStar) := one_mul _
  have h2 : (1 - cfg.theta) ^ 2 * ∫ ω, frobeniusNorm (Γ1 ω) ^ 2 ∂μ ≤
      (1 - cfg.theta) ^ 2 * σ_F ^ 2 :=
    mul_le_mul_of_nonneg_left hvar_int (sq_nonneg _)
  linarith

end MomentumRecursion

end Papers.arxiv_2604_21616

end
