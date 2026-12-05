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

public import Papers.arxiv_2604_21616.MomentumError

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Lyapunov Potential and Telescoped Projected-Gradient Bound for Generalized SOAP

Lyapunov potential `Φ_k`, one-step expected descent inequalities (`\label{equ4}` and
`\label{equ5}`), and the telescoped weighted projected-gradient sum bound (`\label{equ6}` and
`SOAP.tex:351-357`).

## Main declarations

- **Lyapunov potential and expected descent**:
  `Papers.arxiv_2604_21616.gsoapLyapunov`,
  `Papers.arxiv_2604_21616.gsoap_first_step_expected_descent`,
  `Papers.arxiv_2604_21616.gsoap_lyapunov_step_le`.
- **Telescoped weighted projected-gradient bound**:
  `Papers.arxiv_2604_21616.gsoap_sum_gradProj_weighted_le`.

## Source correspondence

- `SOAP.tex`:
  - Equations `\label{equ3}`, `\label{equ6}` and lines 342–357.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Integrability Helpers -/

section Helpers

private lemma integral_add3_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f₁ f₂ f₃ : Ω → ℝ) (c₂ c₃ : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ ω, (f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) ∂μ =
      ∫ ω, f₁ ω ∂μ + c₂ * ∫ ω, f₂ ω ∂μ + c₃ * ∫ ω, f₃ ω ∂μ := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + c₂ * f₂ ω) μ := h₁.add (h₂.const_mul c₂)
  rw [integral_add h₁₂ (h₃.const_mul c₃), integral_add h₁ (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

private lemma integral_const_mul2_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f₁ f₂ : Ω → ℝ) (c₁ c₂ c₃ : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    ∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃) ∂μ =
      c₁ * ∫ ω, f₁ ω ∂μ + c₂ * ∫ ω, f₂ ω ∂μ + c₃ := by
  have h₁₂ : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h₁₂ (integrable_const c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm]; exact norm_nonneg A

private lemma frobeniusNorm_sub_rev {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_sub_rev]

private lemma frobeniusNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact norm_sub_le A B

open scoped Matrix.Norms.Frobenius in
private lemma integrable_frobeniusNorm_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F : Ω → Matrix (Fin m) (Fin n) ℝ} (hF : MemLp F 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (F ω) ^ 2) μ := by
  have hnorm : MemLp (fun ω ↦ frobeniusNorm (F ω)) 2 μ := by
    simpa only [frobeniusNorm_eq_norm] using hF.norm
  simpa only [Real.norm_of_nonneg (frobeniusNorm_nonneg _)] using
    (memLp_two_iff_integrable_sq_norm hnorm.aestronglyMeasurable).mp hnorm

open scoped Matrix.Norms.Frobenius in
private lemma integrable_frobeniusNorm_sub_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {F G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (F ω - G ω) ^ 2) μ := by
  have hF2 := integrable_frobeniusNorm_sq_of_memLp hF
  have hG2 := integrable_frobeniusNorm_sq_of_memLp hG
  have haes : AEStronglyMeasurable (fun ω ↦ frobeniusNorm (F ω - G ω) ^ 2) μ := by
    have hsub : AEStronglyMeasurable (fun ω ↦ F ω - G ω) μ :=
      hF.aestronglyMeasurable.sub hG.aestronglyMeasurable
    simp_rw [frobeniusNorm_sq_eq_sum_sq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (continuous_pow 2).comp_aestronglyMeasurable
          ((continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
            |>.comp_aestronglyMeasurable hsub)
  refine ((hF2.const_mul 2).add (hG2.const_mul 2)).mono' haes (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : frobeniusNorm (F ω - G ω) ≤ frobeniusNorm (F ω) + frobeniusNorm (G ω) :=
    frobeniusNorm_sub_le (F ω) (G ω)
  have hnn1 := frobeniusNorm_nonneg (F ω)
  have hnn2 := frobeniusNorm_nonneg (G ω)
  nlinarith [sq_nonneg (frobeniusNorm (F ω) - frobeniusNorm (G ω)),
    mul_le_mul_of_nonneg_left htri (frobeniusNorm_nonneg (F ω - G ω)),
    mul_le_mul_of_nonneg_right htri (add_nonneg hnn1 hnn2)]

private lemma integrable_opNorm_sq_of_gsoap_noise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {cfg : GSOAP} {X₁ : Matrix (Fin m) (Fin n) ℝ}
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ}
    (hG_sm : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sm : AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ)
    (hG_sq : Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ) :
    Integrable (fun ω ↦ opNorm
      (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ :=
  integrable_opNorm_sq_of_frobeniusNorm_sq (hG_sm.sub hGradX_sm) hG_sq

private lemma continuous_gradF_pi {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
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

private lemma stronglyMeasurable_gradF_apply {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : StronglyMeasurable[m₀] X) :
    StronglyMeasurable[m₀] (fun ω ↦ gradF (X ω)) :=
  (continuous_gradF_pi hf).comp_stronglyMeasurable hX

private lemma aestronglyMeasurable_orthogonal_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ}
    {U : Ω → Matrix (Fin m) (Fin m) ℝ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    {V : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hU : AEStronglyMeasurable U μ) (hM : AEStronglyMeasurable M μ)
    (hV : AEStronglyMeasurable V μ) :
    AEStronglyMeasurable (fun ω ↦ (U ω)ᵀ * M ω * V ω) μ := by
  have hmul1 : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
      p.1 * p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]; fun_prop
  have hmul2 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      p.1 * p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]; fun_prop
  have htr : Continuous
      (Matrix.transpose : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  exact hmul2.comp_aestronglyMeasurable
    ((hmul1.comp_aestronglyMeasurable ((htr.comp_aestronglyMeasurable hU).prodMk hM)).prodMk hV)

open scoped Matrix.Norms.Frobenius in
private lemma gsoap_range_properties_lyap {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {m n K : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_op : ℝ)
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
    (∀ k, 1 ≤ k → k ≤ K → MemLp (gsoapG cfg X₁ gradOracle P Q k) 2 μ) ∧
    (∀ k, k ≤ K → MemLp (gsoapM cfg X₁ gradOracle P Q k) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → MemLp (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → Integrable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω)) μ) ∧
    (∀ k, k ≤ K → ∀ i j, Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → StronglyMeasurable[ℱ (k - 1)]
      (gsoapX cfg X₁ gradOracle P Q k)) ∧
    (∀ k ≤ K, StronglyMeasurable[ℱ k] (gsoapM cfg X₁ gradOracle P Q k)) ∧
    (∀ k ≤ K, StronglyMeasurable[ℱ k] (gsoapV cfg X₁ gradOracle P Q k)) ∧
    (∀ k, 1 ≤ k → k ≤ K → StronglyMeasurable[ℱ (k - 1)]
      (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k)) ∧
    (∀ k, 1 ≤ k → k ≤ K → StronglyMeasurable[ℱ k]
      (gsoapG cfg X₁ gradOracle P Q k)) := by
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
  have hV'_eq : ∀ s ≤ K, gsoapV cfg X₁ gradOracle' P' Q' s = gsoapV cfg X₁ gradOracle P Q s :=
    fun _ hs ↦ gsoapV_congr cfg X₁ hs hP'_eq hQ'_eq hGrad'_eq
  have hG'_eq : ∀ s, 1 ≤ s → s ≤ K →
      gsoapG cfg X₁ gradOracle' P' Q' s = gsoapG cfg X₁ gradOracle P Q s := fun _ hs1 hs2 ↦
    gsoapG_congr cfg X₁ hs1 hs2 hP'_eq hQ'_eq hGrad'_eq
  have hint := gsoap_integrable (ℱ := ℱ) (μ := μ) (K := K) (cfg := cfg) (X₁ := X₁)
    (gradOracle := gradOracle') (P := P') (Q := Q') hf heps hbeta0 hbeta1 hP'_sm hQ'_sm hGrad'_meas
    (fun s hs1 hs2 ↦ by
      rw [hG'_eq s hs1 hs2, hX'_eq s hs1 (hs2.trans (Nat.le_succ K))]
      exact hG_sq s hs1 hs2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hkK; rw [← hG'_eq k hk1 hkK]; exact hint.1 k hk1 hkK
  · intro k hk; rw [← hM'_eq k hk]; exact hint.2.1 k hk
  · intro k hk1 hkK; simp_rw [← hX'_eq k hk1 hkK]; exact hint.2.2.2.1 k hk1 hkK
  · intro k hk1 hkK; simp_rw [← hX'_eq k hk1 hkK]; exact hint.2.2.2.2.1 k hk1 hkK
  · intro k hk i j; simp_rw [← hV'_eq k hk]; exact hint.2.2.2.2.2.1 k hk i j
  · intro k hk1 hkK; rw [← hX'_eq k hk1 hkK]
    exact gsoapX_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1
  · intro k hk; rw [← hM'_eq k hk]
    exact gsoapM_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas k
  · intro k hk; rw [← hV'_eq k hk]
    exact gsoapV_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas k
  · intro k hk1 hkK
    rw [← gsoapTildeV_congr cfg X₁ gradF σ_op hk1 hkK hP'_eq hQ'_eq hGrad'_eq]
    exact gsoapTildeV_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas
      (continuous_gradF_pi hf) hk1
  · intro k hk1 hkK; rw [← hG'_eq k hk1 hkK]
    exact gsoapG_stronglyMeasurable hP'_sm hQ'_sm hGrad'_meas hk1

open scoped Matrix.Norms.Frobenius in
private lemma integrable_orthogonal_conj_div_fourthRoot_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {m n : ℕ}
    {M_fn V_fn : Ω → Matrix (Fin m) (Fin n) ℝ}
    {P_fn : Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q_fn : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {eps : ℝ} (heps : 0 < eps)
    (hM_sm : AEStronglyMeasurable M_fn μ)
    (hV_sm : AEStronglyMeasurable V_fn μ)
    (hV_nn : ∀ ω i j, 0 ≤ V_fn ω i j)
    (hP_sm : AEStronglyMeasurable (fun ω ↦ (P_fn ω : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hQ_sm : AEStronglyMeasurable (fun ω ↦ (Q_fn ω : Matrix (Fin n) (Fin n) ℝ)) μ)
    (hM_mem : MemLp M_fn 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (entryDiv
      ((P_fn ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * M_fn ω * (Q_fn ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst (V_fn ω) eps))) ^ 2) μ := by
  let Nmat : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    (P_fn ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * M_fn ω * (Q_fn ω : Matrix (Fin n) (Fin n) ℝ)
  have hM2 := integrable_frobeniusNorm_sq_of_memLp hM_mem
  have hN_sm : AEStronglyMeasurable Nmat μ :=
    aestronglyMeasurable_orthogonal_conj hP_sm hM_sm hQ_sm
  have h_entry_int : ∀ i j, Integrable (fun ω ↦
      (Nmat ω i j) ^ 2 / Real.sqrt (V_fn ω i j + eps)) μ := by
    intro i j
    have hij_sm : AEStronglyMeasurable (fun ω ↦ Nmat ω i j) μ :=
      (continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
        |>.comp_aestronglyMeasurable hN_sm
    have hv_sm : AEStronglyMeasurable (fun ω ↦ V_fn ω i j) μ :=
      (continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
        |>.comp_aestronglyMeasurable hV_sm
    have hsq_int : Integrable (fun ω ↦ (Nmat ω i j) ^ 2) μ := by
      refine (hM2.const_mul 1).mono' ((continuous_pow 2).comp_aestronglyMeasurable hij_sm)
        (ae_of_all μ fun ω ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _),
        ← frobeniusNorm_orthogonal_conj (P_fn ω) (Q_fn ω) (M_fn ω),
        frobeniusNorm_sq_eq_sum_sq]
      exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    exact integrable_div_sqrt_add_eps heps hsq_int (fun _ ↦ sq_nonneg _) hv_sm
      (fun ω ↦ hV_nn ω i j)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin m, ∑ j : Fin n,
      (Nmat ω i j) ^ 2 / Real.sqrt (V_fn ω i j + eps)) μ := by
    have hfn : (fun ω ↦ ∑ i : Fin m, ∑ j : Fin n,
        (Nmat ω i j) ^ 2 / Real.sqrt (V_fn ω i j + eps)) =
        ∑ i : Fin m, ∑ j : Fin n, fun ω ↦
          (Nmat ω i j) ^ 2 / Real.sqrt (V_fn ω i j + eps) := by
      ext ω; simp
    rw [hfn]
    exact integrable_finsetSum' Finset.univ fun i _ ↦
      integrable_finsetSum' Finset.univ fun j _ ↦ h_entry_int i j
  simpa only [Nmat, frobeniusNorm_sq_entryDiv_fourthRoot_addConst] using hsum_int

open scoped Matrix.Norms.Frobenius in
private lemma integrable_gsoapMProj_div_fourthRoot_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {m n : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hM_sm : AEStronglyMeasurable (gsoapM cfg X₁ gradOracle P Q k) μ)
    (hV_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q k) μ)
    (hP_sm : AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hQ_sm : AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ)
    (hM_mem : MemLp (gsoapM cfg X₁ gradOracle P Q k) 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (entryDiv
      (gsoapMProj cfg X₁ gradOracle P Q k ω)
      (entryFourthRoot (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2) μ := by
  simpa only [← gsoapMProj_def] using
    integrable_orthogonal_conj_div_fourthRoot_sq heps hM_sm hV_sm
      (fun ω i j ↦ gsoapV_nonneg hbeta0 hbeta1 k ω i j) hP_sm hQ_sm hM_mem

open scoped Matrix.Norms.Frobenius in
private lemma integrable_gsoapGradProj_div_fourthRoot_V_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {m n : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hGradX_sm : AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ)
    (hV_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q k) μ)
    (hP_sm : AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hQ_sm : AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ)
    (hGradX_mem : MemLp (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2) μ :=
  integrable_orthogonal_conj_div_fourthRoot_sq heps hGradX_sm hV_sm
    (fun ω i j ↦ gsoapV_nonneg hbeta0 hbeta1 k ω i j) hP_sm hQ_sm hGradX_mem

open scoped Matrix.Norms.Frobenius in
private lemma integrable_gsoapGradProj_div_fourthRoot_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {m n : ℕ} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ)
    {k : ℕ} (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (hGradX_sm : AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ)
    (hVtilde_sm : AEStronglyMeasurable (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k) μ)
    (hP_sm : AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)) μ)
    (hQ_sm : AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ)
    (hGradX_mem : MemLp (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ) :
    Integrable (fun ω ↦ frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2) μ :=
  integrable_orthogonal_conj_div_fourthRoot_sq heps hGradX_sm hVtilde_sm
    (fun ω i j ↦ gsoapTildeV_nonneg hbeta0 hbeta1 k ω i j) hP_sm hQ_sm hGradX_mem

end Helpers

/-! ### 2. Lyapunov Potential and Expected Descent Inequalities -/

section LyapunovDescent

variable {m n : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℕ m₀}

/-- Lyapunov potential `Φ_k` at iteration `k ≥ 1`:
`Φ_k = f(X_{k+1}) - f^* + η θ / (2 √ε (1 - θ)) ‖∇f(X_k) - M_k‖_F^2 +`
`η / 4 ‖M'_k / (V_k + ε)^{1/4}‖_F^2`. -/
def gsoapLyapunov (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fStar : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  f (gsoapX cfg X₁ gradOracle P Q (k + 1) ω) - fStar +
    cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
      frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω) -
        gsoapM cfg X₁ gradOracle P Q k ω) ^ 2 +
    cfg.eta / 4 *
      frobeniusNorm (entryDiv
        (gsoapMProj cfg X₁ gradOracle P Q k ω)
        (entryFourthRoot
          (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2

omit m₀ in
private lemma gsoapLyapunov_nonneg (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {fStar : ℝ} (hlow : ∀ Y, fStar ≤ f Y)
    (hη : 0 ≤ cfg.eta) (hθ0 : 0 ≤ cfg.theta) (hθ1 : cfg.theta < 1) (hε : 0 < cfg.eps)
    (k : ℕ) (ω : Ω) :
    0 ≤ gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar k ω := by
  unfold gsoapLyapunov
  have h1 : 0 ≤ f (gsoapX cfg X₁ gradOracle P Q (k + 1) ω) - fStar := sub_nonneg.mpr (hlow _)
  have h1θ : 0 < 1 - cfg.theta := sub_pos.mpr hθ1
  have hsqrt : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr hε
  have h2 : 0 ≤ cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
      frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω) -
        gsoapM cfg X₁ gradOracle P Q k ω) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hη hθ0) (by positivity)) (sq_nonneg _)
  have h3 : 0 ≤ cfg.eta / 4 *
      frobeniusNorm (entryDiv
        (gsoapMProj cfg X₁ gradOracle P Q k ω)
        (entryFourthRoot
          (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2 :=
    mul_nonneg (div_nonneg hη (by norm_num)) (sq_nonneg _)
  linarith

private lemma gsoapLyapunov_integrable [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (fStar : ℝ) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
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
    Integrable (gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar k) μ := by
  have hm : ℱ k ≤ m₀ := ℱ.le k
  have hprop := gsoap_range_properties_lyap (ℱ := ℱ) (μ := μ) (K := K) cfg X₁ gradOracle P Q
    hf (0 : ℝ) heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have hf_int : Integrable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q (k + 1) ω) - fStar) μ :=
    (hprop.2.2.2.1 (k + 1) (by omega) (by omega)).sub (integrable_const fStar)
  have herr_int : Integrable (fun ω ↦ frobeniusNorm
      (gradF (gsoapX cfg X₁ gradOracle P Q k ω) - gsoapM cfg X₁ gradOracle P Q k ω) ^ 2) μ :=
    integrable_frobeniusNorm_sub_sq_of_memLp (hprop.2.2.1 k hk1 (by omega)) (hprop.2.1 k hkK)
  have hM_sm : AEStronglyMeasurable (gsoapM cfg X₁ gradOracle P Q k) μ :=
    ((hprop.2.2.2.2.2.2.1 k hkK).mono hm).aestronglyMeasurable
  have hV_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q k) μ :=
    ((hprop.2.2.2.2.2.2.2.1 k hkK).mono hm).aestronglyMeasurable
  have hP_sm : AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)) μ :=
    ((hP (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable
  have hQ_sm : AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ :=
    ((hQ (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable
  have hmproj_int := integrable_gsoapMProj_div_fourthRoot_sq cfg X₁ gradOracle P Q heps
    hbeta0 hbeta1 hM_sm hV_sm hP_sm hQ_sm (hprop.2.1 k hkK)
  exact (hf_int.add (herr_int.const_mul _)).add (hmproj_int.const_mul _)

private lemma lyapunov_pointwise_step_aux
    {f_next f_curr v_grad m_proj err_sq eta theta eps fStar : ℝ}
    (hθ1 : theta < 1) (hε : 0 < eps)
    (hd : f_next - f_curr ≤ -(eta / 2) * v_grad - (eta / 4) * m_proj +
      eta / (2 * Real.sqrt eps) * err_sq) :
    f_next - fStar +
        eta * theta / (2 * Real.sqrt eps * (1 - theta)) * err_sq +
        eta / 4 * m_proj ≤
      (f_curr - fStar) + (eta / 2) * (-v_grad) +
        eta / (2 * Real.sqrt eps * (1 - theta)) * err_sq := by
  have h1θ_ne : 1 - theta ≠ 0 := (sub_pos.mpr hθ1).ne'
  have hsqrt_ne : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hcoef : eta / (2 * Real.sqrt eps) +
      eta * theta / (2 * Real.sqrt eps * (1 - theta)) =
      eta / (2 * Real.sqrt eps * (1 - theta)) := by
    field_simp; ring
  calc f_next - fStar +
        eta * theta / (2 * Real.sqrt eps * (1 - theta)) * err_sq +
        eta / 4 * m_proj
      ≤ (f_curr - (eta / 2) * v_grad - (eta / 4) * m_proj +
          eta / (2 * Real.sqrt eps) * err_sq) - fStar +
          eta * theta / (2 * Real.sqrt eps * (1 - theta)) * err_sq +
          eta / 4 * m_proj := by linarith
    _ = (f_curr - fStar) + (eta / 2) * (-v_grad) +
          (eta / (2 * Real.sqrt eps) +
            eta * theta / (2 * Real.sqrt eps * (1 - theta))) * err_sq := by ring
    _ = (f_curr - fStar) + (eta / 2) * (-v_grad) +
          eta / (2 * Real.sqrt eps * (1 - theta)) * err_sq := by rw [hcoef]

private lemma lyapunov_moment_step_aux
    {eta theta eps L σ_F errKm1 mprojKm1 : ℝ}
    (hθ1 : theta < 1) (hε : 0 < eps) (hη : 0 ≤ eta)
    (hstep2 : L ^ 2 * eta ^ 2 ≤ eps * (1 - theta) ^ 2 / 2)
    (hmproj_nn : 0 ≤ mprojKm1) :
    eta / (2 * Real.sqrt eps * (1 - theta)) *
        (theta * errKm1 +
          L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps) * mprojKm1 +
          (1 - theta) ^ 2 * σ_F ^ 2) ≤
      eta * theta / (2 * Real.sqrt eps * (1 - theta)) * errKm1 +
        eta / 4 * mprojKm1 +
        eta * (1 - theta) * σ_F ^ 2 / (2 * Real.sqrt eps) := by
  have h1θ : 0 < 1 - theta := sub_pos.mpr hθ1
  have hsqrt : 0 < Real.sqrt eps := Real.sqrt_pos.mpr hε
  have h1θ_ne : 1 - theta ≠ 0 := h1θ.ne'
  have hsqrt_ne : Real.sqrt eps ≠ 0 := hsqrt.ne'
  have h_coef_err : eta / (2 * Real.sqrt eps * (1 - theta)) * theta =
      eta * theta / (2 * Real.sqrt eps * (1 - theta)) := by ring
  have h_coef_mproj : eta / (2 * Real.sqrt eps * (1 - theta)) *
      (L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps)) ≤ eta / 4 := by
    have h_id : eta / (2 * Real.sqrt eps * (1 - theta)) *
        (L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps)) =
        (L ^ 2 * eta ^ 2) * eta / (2 * eps * (1 - theta) ^ 2) := by
      have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt hε.le
      calc eta / (2 * Real.sqrt eps * (1 - theta)) *
            (L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps))
          = (L ^ 2 * eta ^ 2) * eta /
              (2 * (Real.sqrt eps * Real.sqrt eps) * (1 - theta) ^ 2) := by
            field_simp
        _ = (L ^ 2 * eta ^ 2) * eta / (2 * eps * (1 - theta) ^ 2) := by rw [hsq]
    rw [h_id, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hstep2 hη]
  have h_coef_sig : eta / (2 * Real.sqrt eps * (1 - theta)) *
      ((1 - theta) ^ 2 * σ_F ^ 2) =
      eta * (1 - theta) * σ_F ^ 2 / (2 * Real.sqrt eps) := by
    field_simp
  have hdistrib : eta / (2 * Real.sqrt eps * (1 - theta)) *
      (theta * errKm1 +
        L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps) * mprojKm1 +
        (1 - theta) ^ 2 * σ_F ^ 2) =
      (eta / (2 * Real.sqrt eps * (1 - theta)) * theta) * errKm1 +
      (eta / (2 * Real.sqrt eps * (1 - theta)) *
        (L ^ 2 * eta ^ 2 / ((1 - theta) * Real.sqrt eps))) * mprojKm1 +
      eta / (2 * Real.sqrt eps * (1 - theta)) *
        ((1 - theta) ^ 2 * σ_F ^ 2) := by ring
  rw [hdistrib, h_coef_err, h_coef_sig]
  linarith [mul_le_mul_of_nonneg_right h_coef_mproj hmproj_nn]

/-- **First-step expected Lyapunov inequality (`k = 1`)**:
For `1 ≤ K`, `cfg.theta < 1`, `0 ≤ cfg.beta ≤ 1`, `0 < cfg.eps`, `0 ≤ cfg.eta`, and
`L * cfg.eta ≤ Real.sqrt cfg.eps / 2`,
`𝔼[Φ_1] ≤ f(X₁) - f^* - η / 2 𝔼[‖P_0ᵀ ∇f(X_1) Q_0 / (Ṽ_1 + ε)^{1/4}‖_F^2] +`
`η / (2 √ε (1 - θ)) 𝔼[‖∇f(X_1) - M_1‖_F^2]`. -/
theorem gsoap_first_step_expected_descent [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_op : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (htheta1 : cfg.theta < 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (heta0 : 0 ≤ cfg.eta) (hstep1 : L * cfg.eta ≤ Real.sqrt cfg.eps / 2)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased1 : μ[gsoapG cfg X₁ gradOracle P Q 1 | ℱ 0] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q 1 ω))
    (hVarOp1 : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q 1 ω -
      gradF (gsoapX cfg X₁ gradOracle P Q 1 ω))) ^ 2 | ℱ 0] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar 1 ω ∂μ ≤
      f X₁ - fStar -
        cfg.eta / 2 * ∫ ω, frobeniusNorm (entryDiv
          ((P 0 ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) *
            (Q 0 ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op 1 ω) cfg.eps))) ^ 2 ∂μ +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
          ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
            gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ := by
  have hm0 : ℱ 0 ≤ m₀ := ℱ.le 0
  have hprop := gsoap_range_properties_lyap (ℱ := ℱ) (μ := μ) (K := K) cfg X₁ gradOracle P Q
    hf σ_op heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have hG1_aes : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q 1) μ :=
    ((hprop.2.2.2.2.2.2.2.2.2 1 le_rfl hK).mono (ℱ.le 1)).aestronglyMeasurable
  have hG1_int : Integrable (gsoapG cfg X₁ gradOracle P Q 1) μ :=
    integrable_matrix_of_norm_sq_le hG1_aes
      (fun ω ↦ by rw [← opNorm_eq_norm]; exact opNorm_le_frobeniusNorm _)
      (integrable_frobeniusNorm_sq_of_memLp (hprop.1 1 le_rfl hK))
  have hGradX1_sm : StronglyMeasurable[ℱ 0]
      (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) := by
    simp only [gsoapX_one]; exact stronglyMeasurable_const
  have hGradX1_sq : Integrable
      (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) ^ 2) μ :=
    integrable_frobeniusNorm_sq_of_memLp (hprop.2.2.1 1 le_rfl (by omega))
  have hNoiseOp1 : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q 1 ω -
      gradF (gsoapX cfg X₁ gradOracle P Q 1 ω))) ^ 2) μ :=
    integrable_opNorm_sq_of_gsoap_noise
      hG1_aes
      (hGradX1_sm.mono hm0).aestronglyMeasurable
      (hG_sq 1 le_rfl hK)
  have hcond := condExp_neg_frobeniusNorm_sq_div_fourthRoot_gsoapV_le
    (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q gradF σ_op le_rfl hbeta0 hbeta1 heps
    (fun i j ↦ by
      simp only [Nat.sub_self, gsoapV_zero, Matrix.zero_apply]; exact stronglyMeasurable_const)
    (fun i j ↦ by
      simp only [Nat.sub_self, gsoapV_zero, Matrix.zero_apply]; exact integrable_zero _ _ _)
    (stronglyMeasurable_orthogonalGroup_of_val (hP 0 hK))
    (stronglyMeasurable_orthogonalGroup_of_val (hQ 0 hK))
    hGradX1_sm hG1_int hGradX1_sq hNoiseOp1 hUnbiased1 hVarOp1
  let lhsV : Ω → ℝ := fun ω ↦ -(frobeniusNorm (entryDiv
    ((P 0 ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) *
      (Q 0 ω : Matrix (Fin n) (Fin n) ℝ))
    (entryFourthRoot (entryAddConst
      (gsoapV cfg X₁ gradOracle P Q 1 ω) cfg.eps)))) ^ 2
  let rhsTilde : Ω → ℝ := fun ω ↦ -(frobeniusNorm (entryDiv
    ((P 0 ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) *
      (Q 0 ω : Matrix (Fin n) (Fin n) ℝ))
    (entryFourthRoot (entryAddConst
      (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op 1 ω) cfg.eps)))) ^ 2
  have hrhsTilde_int : Integrable rhsTilde μ := by
    have hVtilde_sm : AEStronglyMeasurable
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op 1) μ :=
      ((hprop.2.2.2.2.2.2.2.2.1 1 le_rfl hK).mono hm0).aestronglyMeasurable
    exact (integrable_gsoapGradProj_div_fourthRoot_sq cfg X₁ gradOracle P Q gradF σ_op
      heps hbeta0 hbeta1 (hGradX1_sm.mono hm0).aestronglyMeasurable hVtilde_sm
      ((hP 0 hK).mono hm0).aestronglyMeasurable ((hQ 0 hK).mono hm0).aestronglyMeasurable
      (hprop.2.2.1 1 le_rfl (by omega))).neg
  have h_int_V_le : ∫ ω, lhsV ω ∂μ ≤ ∫ ω, rhsTilde ω ∂μ := by
    have hce_int : ∫ ω, μ[lhsV | ℱ 0] ω ∂μ = ∫ ω, lhsV ω ∂μ := integral_condExp hm0
    rw [← hce_int]
    exact integral_mono_ae integrable_condExp hrhsTilde_int hcond
  have herr1_int : Integrable (fun ω ↦ frobeniusNorm
      (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) - gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2) μ :=
    integrable_frobeniusNorm_sub_sq_of_memLp (hprop.2.2.1 1 le_rfl (by omega)) (hprop.2.1 1 hK)
  have hlhs_int : Integrable lhsV μ := by
    have hV1_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q 1) μ :=
      ((hprop.2.2.2.2.2.2.2.1 1 hK).mono (ℱ.le 1)).aestronglyMeasurable
    exact (integrable_gsoapGradProj_div_fourthRoot_V_sq cfg X₁ gradOracle P Q gradF
      heps hbeta0 hbeta1 (hGradX1_sm.mono hm0).aestronglyMeasurable hV1_sm
      ((hP 0 hK).mono hm0).aestronglyMeasurable ((hQ 0 hK).mono hm0).aestronglyMeasurable
      (hprop.2.2.1 1 le_rfl (by omega))).neg
  have hlyap1_int := gsoapLyapunov_integrable (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf fStar
    le_rfl hK heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have h_ptwise : ∀ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar 1 ω ≤
      (f X₁ - fStar) + (cfg.eta / 2) * lhsV ω +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
          frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
            gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 := by
    intro ω
    have hd := gsoap_one_step_descent cfg X₁ gradOracle P Q hf heps heta0 hstep1 le_rfl ω
      (gsoapV_nonneg hbeta0 hbeta1 1 ω)
    have h10 : (1 : ℕ) - 1 = 0 := rfl
    rw [h10] at hd
    simp only [gsoapX_one] at hd
    unfold gsoapLyapunov lhsV
    simp only [gsoapX_one]
    exact lyapunov_pointwise_step_aux htheta1 heps hd
  have h_int_rhs : Integrable (fun ω ↦ (f X₁ - fStar) + (cfg.eta / 2) * lhsV ω +
      cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
        frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
          gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2) μ :=
    ((integrable_const _).add (hlhs_int.const_mul _)).add (herr1_int.const_mul _)
  have hmono : ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar 1 ω ∂μ ≤
      ∫ ω, ((f X₁ - fStar) + (cfg.eta / 2) * lhsV ω +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
          frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
            gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2) ∂μ :=
    integral_mono hlyap1_int h_int_rhs h_ptwise
  have h_eq1 := integral_add3_const_mul (μ := μ)
    (fun _ ↦ f X₁ - fStar) lhsV
    (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
      gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2)
    (cfg.eta / 2) (cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)))
    (integrable_const _) hlhs_int herr1_int
  rw [h_eq1, integral_const, probReal_univ, one_smul] at hmono
  have h_mul_le : (cfg.eta / 2) * ∫ ω, lhsV ω ∂μ ≤ (cfg.eta / 2) * ∫ ω, rhsTilde ω ∂μ :=
    mul_le_mul_of_nonneg_left h_int_V_le (div_nonneg heta0 zero_le_two)
  have hrhs_neg : ∫ ω, rhsTilde ω ∂μ = -∫ ω, frobeniusNorm (entryDiv
      ((P 0 ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) *
        (Q 0 ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op 1 ω) cfg.eps))) ^ 2 ∂μ :=
    integral_neg _
  calc ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar 1 ω ∂μ
      ≤ f X₁ - fStar + cfg.eta / 2 * ∫ ω, lhsV ω ∂μ +
          cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
            ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
              gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ := hmono
    _ ≤ f X₁ - fStar + cfg.eta / 2 * ∫ ω, rhsTilde ω ∂μ +
          cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
            ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
              gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ := by linarith
    _ = f X₁ - fStar -
          cfg.eta / 2 * ∫ ω, frobeniusNorm (entryDiv
            ((P 0 ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
              gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) *
              (Q 0 ω : Matrix (Fin n) (Fin n) ℝ))
            (entryFourthRoot (entryAddConst
              (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op 1 ω) cfg.eps))) ^ 2 ∂μ +
          cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
            ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
              gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ := by
        rw [hrhs_neg, mul_neg, ← sub_eq_add_neg]

/-- **One-step expected Lyapunov descent (`2 ≤ k ≤ K`)**:
For `2 ≤ k ≤ K`, `0 ≤ cfg.theta < 1`, `0 ≤ cfg.beta ≤ 1`, `0 < cfg.eps`, `0 ≤ cfg.eta`,
`L * cfg.eta ≤ Real.sqrt cfg.eps / 2`, and
`L ^ 2 * cfg.eta ^ 2 ≤ cfg.eps * (1 - cfg.theta) ^ 2 / 2`,
`𝔼[Φ_k] ≤ 𝔼[Φ_{k-1}] - η / 2 𝔼[‖P_{k-1}ᵀ ∇f(X_k) Q_{k-1} / (Ṽ_k + ε)^{1/4}‖_F^2] +`
`η (1 - θ) σ_F^2 / (2 √ε)`. -/
theorem gsoap_lyapunov_step_le [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_F σ_op : ℝ) {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (htheta0 : 0 ≤ cfg.theta) (htheta1 : cfg.theta < 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (heta0 : 0 ≤ cfg.eta)
    (hstep1 : L * cfg.eta ≤ Real.sqrt cfg.eps / 2)
    (hstep2 : L ^ 2 * cfg.eta ^ 2 ≤ cfg.eps * (1 - cfg.theta) ^ 2 / 2)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVarF : μ[fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2 |
      ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar k ω ∂μ ≤
      ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar (k - 1) ω ∂μ -
        cfg.eta / 2 * ∫ ω, frobeniusNorm (entryDiv
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ +
        cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1_pos : 1 ≤ k - 1 := by omega
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hprop := gsoap_range_properties_lyap (ℱ := ℱ) (μ := μ) (K := K) cfg X₁ gradOracle P Q
    hf σ_op heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have h1θ : 0 < 1 - cfg.theta := sub_pos.mpr htheta1
  have hsqrt : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr heps
  have hGk_aes : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q k) μ :=
    ((hprop.2.2.2.2.2.2.2.2.2 k hk1 hkK).mono (ℱ.le k)).aestronglyMeasurable
  have hGk_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ :=
    integrable_matrix_of_norm_sq_le hGk_aes
      (fun ω ↦ by rw [← opNorm_eq_norm]; exact opNorm_le_frobeniusNorm _)
      (integrable_frobeniusNorm_sq_of_memLp (hprop.1 k hk1 hkK))
  have hXk_sm : StronglyMeasurable[ℱ (k - 1)] (gsoapX cfg X₁ gradOracle P Q k) :=
    hprop.2.2.2.2.2.1 k hk1 (by omega)
  have hGradXk_sm : StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) :=
    stronglyMeasurable_gradF_apply hf hXk_sm
  have hGradXk_sq : Integrable
      (fun ω ↦ frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ :=
    integrable_frobeniusNorm_sq_of_memLp (hprop.2.2.1 k hk1 (by omega))
  have hNoiseOp : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ :=
    integrable_opNorm_sq_of_gsoap_noise
      hGk_aes
      (hGradXk_sm.mono hm).aestronglyMeasurable
      (hG_sq k hk1 hkK)
  have hVkm1_sm : ∀ i j, StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) := by
    intro i j
    exact (continuous_apply_apply i j : Continuous fun M : Fin m → Fin n → ℝ ↦ M i j)
      |>.comp_stronglyMeasurable (hprop.2.2.2.2.2.2.2.1 (k - 1) (by omega))
  have hcond_V := condExp_neg_frobeniusNorm_sq_div_fourthRoot_gsoapV_le
    (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q gradF σ_op hk1 hbeta0 hbeta1 heps
    hVkm1_sm (fun i j ↦ hprop.2.2.2.2.1 (k - 1) (by omega) i j)
    (stronglyMeasurable_orthogonalGroup_of_val (hP (k - 1) (by omega)))
    (stronglyMeasurable_orthogonalGroup_of_val (hQ (k - 1) (by omega)))
    hGradXk_sm hGk_int hGradXk_sq hNoiseOp hUnbiased hVarOp
  have hcond_M := gsoap_momentum_error_condExp_le (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf σ_F
    hk2 htheta0 htheta1 hbeta0 hbeta1 heps
    (fun s hs ↦ hP s (by omega)) (fun s hs ↦ hQ s (by omega))
    (fun s hs1 hs2 ↦ hGrad s hs1 (by omega)) (fun s hs1 hs2 ↦ hG_sq s hs1 (by omega))
    hUnbiased hVarF
  let lhsV : Ω → ℝ := fun ω ↦ -(frobeniusNorm (entryDiv
    ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
    (entryFourthRoot (entryAddConst
      (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps)))) ^ 2
  let rhsTilde : Ω → ℝ := fun ω ↦ -(frobeniusNorm (entryDiv
    ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
    (entryFourthRoot (entryAddConst
      (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps)))) ^ 2
  let errK : Ω → ℝ := fun ω ↦ frobeniusNorm
    (gradF (gsoapX cfg X₁ gradOracle P Q k ω) - gsoapM cfg X₁ gradOracle P Q k ω) ^ 2
  let errKm1 : Ω → ℝ := fun ω ↦ frobeniusNorm
    (gsoapM cfg X₁ gradOracle P Q (k - 1) ω -
      gradF (gsoapX cfg X₁ gradOracle P Q (k - 1) ω)) ^ 2
  let mprojKm1 : Ω → ℝ := fun ω ↦ frobeniusNorm (entryDiv
    (gsoapMProj cfg X₁ gradOracle P Q (k - 1) ω)
    (entryFourthRoot
      (entryAddConst (gsoapV cfg X₁ gradOracle P Q (k - 1) ω) cfg.eps))) ^ 2
  have hlhsV_int : Integrable lhsV μ := by
    have hVk_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q k) μ :=
      ((hprop.2.2.2.2.2.2.2.1 k hkK).mono (ℱ.le k)).aestronglyMeasurable
    exact (integrable_gsoapGradProj_div_fourthRoot_V_sq cfg X₁ gradOracle P Q gradF
      heps hbeta0 hbeta1 (hGradXk_sm.mono hm).aestronglyMeasurable hVk_sm
      ((hP (k - 1) (by omega)).mono hm).aestronglyMeasurable
      ((hQ (k - 1) (by omega)).mono hm).aestronglyMeasurable
      (hprop.2.2.1 k hk1 (by omega))).neg
  have hrhsTilde_int : Integrable rhsTilde μ := by
    have hVtilde_sm : AEStronglyMeasurable
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k) μ :=
      ((hprop.2.2.2.2.2.2.2.2.1 k hk1 hkK).mono hm).aestronglyMeasurable
    exact (integrable_gsoapGradProj_div_fourthRoot_sq cfg X₁ gradOracle P Q gradF σ_op
      heps hbeta0 hbeta1 (hGradXk_sm.mono hm).aestronglyMeasurable hVtilde_sm
      ((hP (k - 1) (by omega)).mono hm).aestronglyMeasurable
      ((hQ (k - 1) (by omega)).mono hm).aestronglyMeasurable
      (hprop.2.2.1 k hk1 (by omega))).neg
  have herrK_int : Integrable errK μ :=
    integrable_frobeniusNorm_sub_sq_of_memLp (hprop.2.2.1 k hk1 (by omega)) (hprop.2.1 k hkK)
  have herrKm1_int : Integrable errKm1 μ :=
    integrable_frobeniusNorm_sub_sq_of_memLp (hprop.2.1 (k - 1) (by omega))
      (hprop.2.2.1 (k - 1) hkm1_pos (by omega))
  have hmprojKm1_int : Integrable mprojKm1 μ := by
    have hMkm1_sm : AEStronglyMeasurable (gsoapM cfg X₁ gradOracle P Q (k - 1)) μ :=
      ((hprop.2.2.2.2.2.2.1 (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable
    have hVkm1_mat_sm : AEStronglyMeasurable (gsoapV cfg X₁ gradOracle P Q (k - 1)) μ :=
      ((hprop.2.2.2.2.2.2.2.1 (k - 1) (by omega)).mono (ℱ.le (k - 1))).aestronglyMeasurable
    exact integrable_gsoapMProj_div_fourthRoot_sq cfg X₁ gradOracle P Q heps hbeta0 hbeta1
      hMkm1_sm hVkm1_mat_sm
      ((hP (k - 2) (by omega)).mono (ℱ.le (k - 2))).aestronglyMeasurable
      ((hQ (k - 2) (by omega)).mono (ℱ.le (k - 2))).aestronglyMeasurable
      (hprop.2.1 (k - 1) (by omega))
  have h_int_V_le : ∫ ω, lhsV ω ∂μ ≤ ∫ ω, rhsTilde ω ∂μ := by
    have hce_int : ∫ ω, μ[lhsV | ℱ (k - 1)] ω ∂μ = ∫ ω, lhsV ω ∂μ := integral_condExp hm
    rw [← hce_int]
    exact integral_mono_ae integrable_condExp hrhsTilde_int hcond_V
  have h_int_M_le : ∫ ω, errK ω ∂μ ≤
      cfg.theta * ∫ ω, errKm1 ω ∂μ +
        L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
          ∫ ω, mprojKm1 ω ∂μ +
        (1 - cfg.theta) ^ 2 * σ_F ^ 2 := by
    have hce_int : ∫ ω, μ[errK | ℱ (k - 1)] ω ∂μ = ∫ ω, errK ω ∂μ := integral_condExp hm
    have hrhs_int : Integrable (fun ω ↦ cfg.theta * errKm1 ω +
        L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) * mprojKm1 ω +
        (1 - cfg.theta) ^ 2 * σ_F ^ 2) μ :=
      ((herrKm1_int.const_mul _).add (hmprojKm1_int.const_mul _)).add (integrable_const _)
    rw [← hce_int]
    have hmono := integral_mono_ae integrable_condExp hrhs_int hcond_M
    have h_eqM := integral_const_mul2_add_const (μ := μ) errKm1 mprojKm1
      cfg.theta (L ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps))
      ((1 - cfg.theta) ^ 2 * σ_F ^ 2) herrKm1_int hmprojKm1_int
    rwa [h_eqM] at hmono
  have hlyapK_int := gsoapLyapunov_integrable (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf fStar
    hk1 hkK heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have hlyapKm1_int := gsoapLyapunov_integrable (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf fStar
    hkm1_pos (by omega) heps hbeta0 hbeta1 hP hQ hGrad hG_sq
  have hfXk_int : Integrable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) μ :=
    (hprop.2.2.2.1 k hk1 (by omega)).sub (integrable_const fStar)
  have h_ptwise : ∀ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar k ω ≤
      (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) + (cfg.eta / 2) * lhsV ω +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * errK ω := by
    intro ω
    have hd := gsoap_one_step_descent cfg X₁ gradOracle P Q hf heps heta0 hstep1 hk1 ω
      (gsoapV_nonneg hbeta0 hbeta1 k ω)
    unfold gsoapLyapunov lhsV errK
    exact lyapunov_pointwise_step_aux htheta1 heps hd
  have h_int_rhs : Integrable (fun ω ↦
      (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) + (cfg.eta / 2) * lhsV ω +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * errK ω) μ :=
    (hfXk_int.add (hlhsV_int.const_mul _)).add (herrK_int.const_mul _)
  have hmono := integral_mono hlyapK_int h_int_rhs h_ptwise
  have h_eqR := integral_add3_const_mul (μ := μ)
    (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) lhsV errK
    (cfg.eta / 2) (cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)))
    hfXk_int hlhsV_int herrK_int
  rw [h_eqR] at hmono
  have h_cM_nonneg : 0 ≤ cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) :=
    div_nonneg heta0 (by positivity)
  have h_mul_M := mul_le_mul_of_nonneg_left h_int_M_le h_cM_nonneg
  have h_mul_V := mul_le_mul_of_nonneg_left h_int_V_le (div_nonneg heta0 zero_le_two)
  have hrhs_neg : ∫ ω, rhsTilde ω ∂μ = -∫ ω, frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ :=
    integral_neg _
  have h_lyapKm1_eq : ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar (k - 1) ω ∂μ =
      ∫ ω, (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) ∂μ +
        cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errKm1 ω ∂μ +
        cfg.eta / 4 * ∫ ω, mprojKm1 ω ∂μ := by
    have hk_eq : (k - 1) + 1 = k := by omega
    have hlyap_eq : (fun ω ↦ gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar (k - 1) ω) =
        fun ω ↦ (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) +
          (cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta))) * errKm1 ω +
          (cfg.eta / 4) * mprojKm1 ω := by
      ext ω
      dsimp only [gsoapLyapunov, errKm1, mprojKm1]
      rw [hk_eq, frobeniusNorm_sub_rev]
    have h_eqL := integral_add3_const_mul (μ := μ)
      (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) errKm1 mprojKm1
      (cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta))) (cfg.eta / 4)
      hfXk_int herrKm1_int hmprojKm1_int
    rw [hlyap_eq, h_eqL]
  have h_mproj_nonneg : 0 ≤ ∫ ω, mprojKm1 ω ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have h_expand := lyapunov_moment_step_aux (σ_F := σ_F) (errKm1 := ∫ ω, errKm1 ω ∂μ)
    htheta1 heps heta0 hstep2 h_mproj_nonneg
  have h_step_sum :
      ∫ ω, (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) ∂μ +
        cfg.eta / 2 * ∫ ω, lhsV ω ∂μ +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errK ω ∂μ ≤
      ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar (k - 1) ω ∂μ -
        cfg.eta / 2 * ∫ ω, frobeniusNorm (entryDiv
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ +
        cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by
    have h_m1 : cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errK ω ∂μ ≤
        cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errKm1 ω ∂μ +
          cfg.eta / 4 * ∫ ω, mprojKm1 ω ∂μ +
          cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) :=
      h_mul_M.trans h_expand
    calc ∫ ω, (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) ∂μ +
          cfg.eta / 2 * ∫ ω, lhsV ω ∂μ +
          cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errK ω ∂μ
        ≤ ∫ ω, (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) ∂μ +
            cfg.eta / 2 * ∫ ω, rhsTilde ω ∂μ +
            (cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errKm1 ω ∂μ +
              cfg.eta / 4 * ∫ ω, mprojKm1 ω ∂μ +
              cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) := by linarith
      _ = (∫ ω, (f (gsoapX cfg X₁ gradOracle P Q k ω) - fStar) ∂μ +
            cfg.eta * cfg.theta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) * ∫ ω, errKm1 ω ∂μ +
            cfg.eta / 4 * ∫ ω, mprojKm1 ω ∂μ) +
            cfg.eta / 2 * ∫ ω, rhsTilde ω ∂μ +
            cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by ring
      _ = ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar (k - 1) ω ∂μ -
            cfg.eta / 2 * ∫ ω, frobeniusNorm (entryDiv
              ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
                gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
                (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
              (entryFourthRoot (entryAddConst
                (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ +
            cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by
          rw [← h_lyapKm1_eq, hrhs_neg, mul_neg, ← sub_eq_add_neg]
  exact hmono.trans h_step_sum

private lemma gsoap_lyapunov_telescope_le [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (σ_F σ_op : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (htheta0 : 0 ≤ cfg.theta) (htheta1 : cfg.theta < 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (heta0 : 0 ≤ cfg.eta)
    (hstep1 : L * cfg.eta ≤ Real.sqrt cfg.eps / 2)
    (hstep2 : L ^ 2 * cfg.eta ^ 2 ≤ cfg.eps * (1 - cfg.theta) ^ 2 / 2)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVarF : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar K ω ∂μ ≤
      f X₁ - fStar -
        cfg.eta / 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ +
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
          ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
            gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ +
        ((K : ℝ) - 1) * (cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, sub_self, zero_mul, add_zero]
    exact gsoap_first_step_expected_descent (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf σ_op
      le_rfl htheta1 hbeta0 hbeta1 heps heta0 hstep1 hP hQ hGrad hG_sq
      (hUnbiased 1 le_rfl le_rfl) (hVarOp 1 le_rfl le_rfl)
  | succ K' hK' ih =>
    have ih' := ih
      (fun s hs ↦ hP s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hQ s (Nat.lt_succ_of_lt hs))
      (fun s hs1 hs2 ↦ hGrad s hs1 (Nat.le_succ_of_le hs2))
      (fun s hs1 hs2 ↦ hG_sq s hs1 (Nat.le_succ_of_le hs2))
      (fun s hs1 hs2 ↦ hUnbiased s hs1 (Nat.le_succ_of_le hs2))
      (fun s hs1 hs2 ↦ hVarF s hs1 (Nat.le_succ_of_le hs2))
      (fun s hs1 hs2 ↦ hVarOp s hs1 (Nat.le_succ_of_le hs2))
    have hstep := gsoap_lyapunov_step_le (ℱ := ℱ) (μ := μ) (fStar := fStar) cfg X₁ gradOracle P Q
      hf σ_F σ_op (k := K' + 1) (K := K' + 1) (by omega) le_rfl htheta0 htheta1 hbeta0 hbeta1
      heps heta0 hstep1 hstep2 hP hQ hGrad hG_sq (hUnbiased (K' + 1) (by omega) le_rfl)
      (hVarF (K' + 1) (by omega) le_rfl) (hVarOp (K' + 1) (by omega) le_rfl)
    simp only [Nat.add_sub_cancel] at hstep
    have hsum_eq : ∑ k ∈ Finset.Icc 1 (K' + 1), ∫ ω, frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ =
      (∑ k ∈ Finset.Icc 1 K', ∫ ω, frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ) +
      ∫ ω, frobeniusNorm (entryDiv
        ((P (K' + 1 - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q (K' + 1) ω) *
          (Q (K' + 1 - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op (K' + 1) ω) cfg.eps))) ^ 2 ∂μ := by
      rw [← Finset.sum_Ico_add_eq_sum_Icc (by omega), ← Order.succ_eq_add_one,
        Finset.Ico_succ_right_eq_Icc]
    simp only [Nat.add_sub_cancel] at hsum_eq
    rw [hsum_eq]
    have hcast : (((K' + 1 : ℕ) : ℝ) - 1) *
        (cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) =
        ((K' : ℝ) - 1) * (cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) +
          cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by
      push_cast; ring
    rw [hcast]
    linarith

/-- **Telescoped weighted projected-gradient bound**:
Under the step-size and momentum tuning
`1 - θ = √(L (f(X₁) - f^*) / (K σ̂_F^2))` and `η = √(ε (f(X₁) - f^*) / (4 L K σ̂_F^2))`
with `σ_F^2 ≤ σ̂_F^2` and `L (f(X₁) - f^*) ≤ K σ̂_F^2`,
`∑_{k=1}^K 𝔼[‖P_{k-1}ᵀ ∇f(X_k) Q_{k-1} / (Ṽ_k + ε)^{1/4}‖_F^2] ≤`
`7 √(K σ̂_F^2 L (f(X₁) - f^*) / ε)`. -/
theorem gsoap_sum_gradProj_weighted_le [IsProbabilityMeasure μ]
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L fStar : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (hlow : ∀ Y, fStar ≤ f Y)
    (σ_F σ_op sigmaFHatSq : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (hL_pos : 0 < L) (hsig_pos : 0 < sigmaFHatSq)
    (hsig_ge : σ_F ^ 2 ≤ sigmaFHatSq)
    (hgamma : L * (f X₁ - fStar) ≤ (K : ℝ) * sigmaFHatSq)
    (htheta0 : 0 ≤ cfg.theta) (htheta1 : cfg.theta < 1)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (htheta_eq : 1 - cfg.theta = Real.sqrt (L * (f X₁ - fStar) / ((K : ℝ) * sigmaFHatSq)))
    (heta_eq : cfg.eta = Real.sqrt (cfg.eps * (f X₁ - fStar) / (4 * L * (K : ℝ) * sigmaFHatSq)))
    (hP : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (P s ω : Matrix (Fin m) (Fin m) ℝ)))
    (hQ : ∀ s < K, StronglyMeasurable[ℱ s]
      (fun ω ↦ (Q s ω : Matrix (Fin n) (Fin n) ℝ)))
    (hGrad : ∀ s, 1 ≤ s → s ≤ K →
      @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
        (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
        (Function.uncurry (gradOracle s)))
    (hG_sq : ∀ s, 1 ≤ s → s ≤ K → Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVarF : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ frobeniusNorm
        (gsoapG cfg X₁ gradOracle P Q s ω - gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2 |
        ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_F ^ 2)
    (hVarOp : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ ≤
      7 * Real.sqrt ((K : ℝ) * sigmaFHatSq * L * (f X₁ - fStar) / cfg.eps) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1θ : 0 < 1 - cfg.theta := sub_pos.mpr htheta1
  have hsqrt_eps : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr heps
  have hdiff_pos : 0 < f X₁ - fStar := by
    by_contra hle
    push Not at hle
    have hnonpos : L * (f X₁ - fStar) / ((K : ℝ) * sigmaFHatSq) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL_pos.le hle) (by positivity)
    rw [htheta_eq, Real.sqrt_eq_zero_of_nonpos hnonpos] at h1θ
    exact lt_irrefl 0 h1θ
  have heta_pos : 0 < cfg.eta := by
    rw [heta_eq]
    exact Real.sqrt_pos.mpr (by positivity)
  have hLeta_sq : L ^ 2 * cfg.eta ^ 2 = cfg.eps * (1 - cfg.theta) ^ 2 / 4 := by
    rw [heta_eq, htheta_eq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hstep1 : L * cfg.eta ≤ Real.sqrt cfg.eps / 2 := by
    have h1θ_le : (1 - cfg.theta) ^ 2 ≤ 1 := by
      rw [htheta_eq, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
      exact hgamma
    have hsq : (L * cfg.eta) ^ 2 ≤ (Real.sqrt cfg.eps / 2) ^ 2 := by
      rw [mul_pow, hLeta_sq, div_pow, Real.sq_sqrt heps.le]
      nlinarith
    exact (sq_le_sq₀ (mul_nonneg hL_pos.le heta_pos.le) (by positivity)).mp hsq
  have hstep2 : L ^ 2 * cfg.eta ^ 2 ≤ cfg.eps * (1 - cfg.theta) ^ 2 / 2 := by
    rw [hLeta_sq]
    exact div_le_div_of_nonneg_left (mul_nonneg heps.le (sq_nonneg _)) (by norm_num) (by norm_num)
  have htele := gsoap_lyapunov_telescope_le (ℱ := ℱ) (μ := μ) (fStar := fStar) cfg X₁ gradOracle P Q
    hf σ_F σ_op hK htheta0 htheta1 hbeta0 hbeta1 heps heta_pos.le hstep1 hstep2 hP hQ hGrad hG_sq
    hUnbiased hVarF hVarOp
  have hm1 := gsoap_first_step_momentum_error_le (ℱ := ℱ) (μ := μ) cfg X₁ gradOracle P Q hf hlow
    σ_F htheta0 htheta1.le hbeta0 hbeta1 heps (hGrad 1 le_rfl hK) (hG_sq 1 le_rfl hK)
    (hUnbiased 1 le_rfl hK) (hVarF 1 le_rfl hK)
  have hlyap_nonneg : 0 ≤ ∫ ω, gsoapLyapunov cfg X₁ gradOracle P Q f gradF fStar K ω ∂μ :=
    integral_nonneg (gsoapLyapunov_nonneg cfg X₁ gradOracle P Q gradF hlow heta_pos.le
      htheta0 htheta1 heps K)
  have h_err_term : cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
      ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
        gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ +
      ((K : ℝ) - 1) * (cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) ≤
      L * cfg.eta / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
        (K : ℝ) * cfg.eta * (1 - cfg.theta) * sigmaFHatSq / (2 * Real.sqrt cfg.eps) := by
    have hmul1 : cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
        ∫ ω, frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q 1 ω) -
          gsoapM cfg X₁ gradOracle P Q 1 ω) ^ 2 ∂μ ≤
        cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
          (2 * L * (f X₁ - fStar) + (1 - cfg.theta) ^ 2 * σ_F ^ 2) :=
      mul_le_mul_of_nonneg_left hm1 (div_nonneg heta_pos.le (by positivity))
    have h_id : cfg.eta / (2 * Real.sqrt cfg.eps * (1 - cfg.theta)) *
        (2 * L * (f X₁ - fStar) + (1 - cfg.theta) ^ 2 * σ_F ^ 2) +
        ((K : ℝ) - 1) * (cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps)) =
        L * cfg.eta / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
          (K : ℝ) * cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) := by
      have h1θ_ne : 1 - cfg.theta ≠ 0 := h1θ.ne'
      have hsqrt_ne : Real.sqrt cfg.eps ≠ 0 := hsqrt_eps.ne'
      field_simp; ring
    have hsig_bd : (K : ℝ) * cfg.eta * (1 - cfg.theta) * σ_F ^ 2 / (2 * Real.sqrt cfg.eps) ≤
        (K : ℝ) * cfg.eta * (1 - cfg.theta) * sigmaFHatSq / (2 * Real.sqrt cfg.eps) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsig_ge (by positivity)) (by positivity)
    linarith
  have h_sum_bound : ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ ≤
      2 / cfg.eta * (f X₁ - fStar) +
        2 * L / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
        (K : ℝ) * (1 - cfg.theta) * sigmaFHatSq / Real.sqrt cfg.eps := by
    have h1 : (cfg.eta / 2) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ ≤
        (f X₁ - fStar) +
          L * cfg.eta / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
          (K : ℝ) * cfg.eta * (1 - cfg.theta) * sigmaFHatSq / (2 * Real.sqrt cfg.eps) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two heta_pos.le)
    have heta_ne : cfg.eta ≠ 0 := heta_pos.ne'
    have hsqrt_ne : Real.sqrt cfg.eps ≠ 0 := hsqrt_eps.ne'
    have h1θ_ne : 1 - cfg.theta ≠ 0 := h1θ.ne'
    have h_lhs_id : 2 / cfg.eta * ((cfg.eta / 2) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm
        (entryDiv ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ) =
        ∑ k ∈ Finset.Icc 1 K, ∫ ω, frobeniusNorm (entryDiv
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps))) ^ 2 ∂μ := by
      field_simp
    have h_rhs_id : 2 / cfg.eta * ((f X₁ - fStar) +
        L * cfg.eta / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
        (K : ℝ) * cfg.eta * (1 - cfg.theta) * sigmaFHatSq / (2 * Real.sqrt cfg.eps)) =
        2 / cfg.eta * (f X₁ - fStar) +
          2 * L / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) +
          (K : ℝ) * (1 - cfg.theta) * sigmaFHatSq / Real.sqrt cfg.eps := by
      field_simp
    linarith
  set R : ℝ := Real.sqrt ((K : ℝ) * sigmaFHatSq * L * (f X₁ - fStar) / cfg.eps)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (K : ℝ) * sigmaFHatSq * L * (f X₁ - fStar) / cfg.eps :=
    Real.sq_sqrt (by positivity)
  have hterm1 : 2 / cfg.eta * (f X₁ - fStar) = 4 * R := by
    have hsq : (2 / cfg.eta * (f X₁ - fStar)) ^ 2 = (4 * R) ^ 2 := by
      rw [mul_pow, div_pow, heta_eq, Real.sq_sqrt (by positivity), mul_pow, hR_sq]
      field_simp; norm_num
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hterm2 : 2 * L / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar) = 2 * R := by
    have hsq : (2 * L / (Real.sqrt cfg.eps * (1 - cfg.theta)) * (f X₁ - fStar)) ^ 2 =
        (2 * R) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt heps.le, htheta_eq,
        Real.sq_sqrt (by positivity), mul_pow, hR_sq]
      field_simp
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hterm3 : (K : ℝ) * (1 - cfg.theta) * sigmaFHatSq / Real.sqrt cfg.eps = R := by
    have hsq : ((K : ℝ) * (1 - cfg.theta) * sigmaFHatSq / Real.sqrt cfg.eps) ^ 2 = R ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, htheta_eq, Real.sq_sqrt (by positivity),
        Real.sq_sqrt heps.le, hR_sq]
      field_simp
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  linarith

end LyapunovDescent

end Papers.arxiv_2604_21616

end
