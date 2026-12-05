module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.Units
public import Papers.arxiv_2604_04961.Estimation
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.HoffmanWielandt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nonlinear Network Dynamics: High-Dimensional Lasso and Spectral Convergence

This module formalizes Section 6 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`), covering:

1. **High-dimensional Lasso estimation (Theorem 6.1)**: an explicit diverging-error counterexample
   (`‖Â - A₀‖_F² = √T / 4 → ∞` under the paper's unscaled sparsity and `√T λ_n → ∞` conditions)
   together with a sharp non-asymptotic Lasso oracle inequality `‖Â - A₀‖_F ≤ (3 √s λ) / (2 κ²)`
   and high-dimensional consistency under `s λ_n² → 0`.
2. **High-dimensional spectral convergence (Theorem 6.2)**: an explicit nilpotent Jordan-block
   perturbation counterexample (`‖Ê - A₀‖_F = 2⁻ⁿ → 0` while `max |λ̂ - λ| = 1/2 ↛ 0`) together
   with sharp Weyl (symmetric) and Bauer--Fike (diagonalizable) spectral consistency theorems.

## Main declarations

- **High-dimensional Lasso (Section 6.1--6.5)**:
  `Papers.«arxiv-2604.04961».guardedLogDiv`,
  `Papers.«arxiv-2604.04961».thm_6_1_counterexample`,
  `Papers.«arxiv-2604.04961».thm_6_1_lasso_oracle_bound`,
  `Papers.«arxiv-2604.04961».thm_6_1_high_dim_consistency`.
- **High-dimensional spectral convergence (Section 6.6)**:
  `Papers.«arxiv-2604.04961».jordanNilpotent`,
  `Papers.«arxiv-2604.04961».thm_6_2_counterexample_jordan`,
  `Papers.«arxiv-2604.04961».thm_6_2_symmetric_weyl_consistency`,
  `Papers.«arxiv-2604.04961».thm_6_2_bauer_fike_bound`,
  `Papers.«arxiv-2604.04961».thm_6_2_bauer_fike_consistency`.

## Source correspondence

- Section 6 (`\label{eq:6.sparsity}`, `\label{eq:6.stability}`, `\label{eq:6.lasso}`,
  `\label{eq:6.consistency}`, `\label{eq:6.spectral}`):
  `guardedLogDiv`, `thm_6_1_counterexample`, `thm_6_1_lasso_oracle_bound`,
  `thm_6_1_high_dim_consistency`, `jordanNilpotent`, `thm_6_2_counterexample_jordan`,
  `thm_6_2_symmetric_weyl_consistency`, `thm_6_2_bauer_fike_bound`,
  `thm_6_2_bauer_fike_consistency`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_04961

/-! ### Section 6.1--6.5: High-Dimensional Lasso Counterexample and Oracle Bound (Theorem 6.1) -/

section HighDimensionalLasso

open scoped Matrix.Norms.Frobenius

/-- Positivity-guarded ratio `(log n) / T` (`0` unless `1 ≤ n` and `1 ≤ T`). -/
def guardedLogDiv (n T : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ T then Real.log (n : ℝ) / (T : ℝ) else 0

/-- Definitional unfolding of `guardedLogDiv`. -/
theorem guardedLogDiv_def (n T : ℕ) :
    guardedLogDiv n T = if 1 ≤ n ∧ 1 ≤ T then Real.log (n : ℝ) / (T : ℝ) else 0 := rfl

/-- Evaluation of `guardedLogDiv` when `1 ≤ n` and `1 ≤ T`. -/
theorem guardedLogDiv_of_pos {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    guardedLogDiv n T = Real.log (n : ℝ) / (T : ℝ) := by
  rw [guardedLogDiv_def, ite_eq_left ⟨hn, hT⟩]

/-- **Counterexample to unscaled row-sum sparsity Lasso consistency**:
Take `n(T) = Fin T`, `δ = 1`, `D_f = I_T`, `A₀ = (1/2) I_T`, `Γ̂₀ = I_T`, `Γ̂₁ = (1/2) I_T`, and
`λ_T = T⁻¹/⁴`. All row-sum sparsity, spectral stability, dimension-growth, and penalty-rate
conditions hold (`maxRowSumNorm A₀ ≤ 1`, `ρ(B) = 1/2 < 1`, `(log n) / T → 0`, `λ_T → 0`, and
`√T λ_T → ∞`), yet `Â_T = ((1 - λ_T)/2) I_T` satisfies `‖Â_T - A₀‖_F² = √T / 4 → ∞`. -/
theorem thm_6_1_counterexample :
    let n : ℕ → Type := fun T ↦ Fin T
    let δ : ℝ := 1
    let D_f : (T : ℕ) → Matrix (n T) (n T) ℝ := fun _ ↦ 1
    let A₀ : (T : ℕ) → Matrix (n T) (n T) ℝ := fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin _) (Fin _) ℝ)
    let Γ₀_hat : (T : ℕ) → Matrix (n T) (n T) ℝ := fun _ ↦ 1
    let Γ₁_hat : (T : ℕ) → Matrix (n T) (n T) ℝ :=
      fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin _) (Fin _) ℝ)
    let lam : ℕ → ℝ := fun T ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))
    let A_hat : (T : ℕ) → Matrix (n T) (n T) ℝ :=
      fun T ↦ ((1 - lam T) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ)
    (∀ T ≥ 1, maxRowSumNorm (A₀ T) ≤ 1) ∧
      (∀ T, ∀ μ ∈ spectrum ℂ ((effectiveOperator δ (D_f T) (A₀ T)).map Complex.ofRealHom),
        ‖μ‖ < 1) ∧
      Tendsto (fun T ↦ guardedLogDiv (Fintype.card (n T)) T) atTop (𝓝 0) ∧
      Tendsto lam atTop (𝓝 0) ∧
      Tendsto (fun T : ℕ ↦ √(T : ℝ) * lam T) atTop atTop ∧
      (∀ T : ℕ, 2 ≤ T → IsMinOn (lassoObjective δ (lam T) (D_f T) (Γ₀_hat T) (Γ₁_hat T)) Set.univ
        (A_hat T)) ∧
      (∀ T : ℕ, 2 ≤ T → ‖A_hat T - A₀ T‖ ^ 2 = √(T : ℝ) / 4) ∧
      Tendsto (fun T ↦ ‖A_hat T - A₀ T‖) atTop atTop := by
  dsimp only
  have hrow : ∀ T ≥ 1,
      maxRowSumNorm ((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ≤ 1 := by
    intro T hT
    have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
    rw [maxRowSumNorm_le_iff]
    intro i
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      abs_ite, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    norm_num
  have hspec : ∀ T, ∀ μ ∈ spectrum ℂ
      ((effectiveOperator 1 (1 : Matrix (Fin T) (Fin T) ℝ)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))).map Complex.ofRealHom), ‖μ‖ < 1 := by
    intro T μ hμ
    have hB : (effectiveOperator 1 (1 : Matrix (Fin T) (Fin T) ℝ)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))).map Complex.ofRealHom =
        algebraMap ℂ (Matrix (Fin T) (Fin T) ℂ) (1 / 2 : ℂ) := by
      rw [effectiveOperator_def]
      ext i j
      simp only [sub_self, zero_smul, zero_add, Matrix.mul_one, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
        Complex.ofRealHom_eq_coe]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have hμ_eq : μ = 1 / 2 := by
      by_contra hne
      rw [hB, spectrum.mem_iff] at hμ
      apply hμ
      have hsub_eq : algebraMap ℂ (Matrix (Fin T) (Fin T) ℂ) μ -
          algebraMap ℂ (Matrix (Fin T) (Fin T) ℂ) (1 / 2) =
          algebraMap ℂ (Matrix (Fin T) (Fin T) ℂ) (μ - 1 / 2) := (map_sub _ _ _).symm
      rw [hsub_eq]
      exact (IsUnit.mk0 (μ - 1 / 2) (sub_ne_zero.mpr hne)).map _
    rw [hμ_eq]
    norm_num
  have hlog : Tendsto (fun T ↦ guardedLogDiv (Fintype.card (Fin T)) T) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hnat : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
      hreal.comp tendsto_natCast_atTop_atTop
    refine hnat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [Fintype.card_fin, guardedLogDiv_of_pos hT hT]
  have hlam : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hsqrt_lam : Tendsto (fun T : ℕ ↦ √(T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ))) atTop atTop := by
    have hpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
    norm_num
  have hmin : ∀ T : ℕ, 2 ≤ T → IsMinOn
      (lassoObjective 1 ((T : ℝ) ^ (-(1 / 4 : ℝ))) (1 : Matrix (Fin T) (Fin T) ℝ) 1
        ((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))) Set.univ
      (((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ)) := by
    intro T hT
    rw [isMinOn_univ_iff]
    intro A
    let lam : ℝ := (T : ℝ) ^ (-(1 / 4 : ℝ))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hT_pos _
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]
      rw [Real.rpow_neg hT_pos.le]
      refine inv_lt_one_of_one_lt₀ ?_
      exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < T)) (by norm_num)
    have hM_eq : ∀ X : Matrix (Fin T) (Fin T) ℝ,
        sampleMoment 1 (1 : Matrix (Fin T) (Fin T) ℝ) 1
          ((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) X =
          (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ) - X := by
      intro X
      rw [sampleMoment_def, effectiveOperator_def]
      simp
    rw [lassoObjective_def, lassoObjective_def, hM_eq, hM_eq,
      Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.frobenius_norm_sq_eq_sum_sq,
      entryL1Norm_def, entryL1Norm_def]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.sub_apply]
      have h1 : 1 / 2 - (1 - lam) / 2 = lam / 2 := by ring
      have h2 : |(1 - lam) / 2| = (1 - lam) / 2 := abs_of_pos (by linarith)
      rw [h1, h2]
      rcases le_or_gt 0 (A i i) with hA_nn | hA_neg
      · rw [abs_of_nonneg hA_nn]
        nlinarith [sq_nonneg (A i i - (1 - lam) / 2)]
      · rw [abs_of_neg hA_neg]
        nlinarith [sq_nonneg (A i i)]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        Matrix.sub_apply, zero_sub, neg_sq, abs_zero, mul_zero, add_zero]
      rw [zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hlam_pos.le (abs_nonneg _))
  have hnorm_sq : ∀ T : ℕ, 2 ≤ T →
      ‖(((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))‖ ^ 2 = √(T : ℝ) / 4 := by
    intro T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    rw [Matrix.frobenius_norm_sq_eq_sum_sq]
    have hdiag : ∀ i : Fin T,
        ∑ j : Fin T,
          ((((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ) -
            (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) i j) ^ 2 =
          ((T : ℝ) ^ (-(1 / 4 : ℝ)) / 2) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        ring
      · intro j _ hji
        simp [Matrix.one_apply_ne hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, Real.rpow_neg hT_pos.le, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hT_pos.le, Real.sqrt_eq_rpow]
    have hexp : (T : ℝ) * ((T : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)))⁻¹ = (T : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (T : ℝ) * ((T : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)))⁻¹
            = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-((1 / 4 : ℝ) * (2 : ℕ))) := by
              rw [Real.rpow_one, Real.rpow_neg hT_pos.le]
        _ = (T : ℝ) ^ ((1 : ℝ) + -((1 / 4 : ℝ) * (2 : ℕ))) :=
              (Real.rpow_add hT_pos _ _).symm
        _ = (T : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    calc
      (T : ℝ) * (((T : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)))⁻¹ / 2 ^ 2)
          = ((T : ℝ) * ((T : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)))⁻¹) / 4 := by ring
      _ = (T : ℝ) ^ (1 / 2 : ℝ) / 4 := by rw [hexp]
  have hdiv : Tendsto (fun T : ℕ ↦
      ‖(((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))‖) atTop atTop := by
    have h4 : Tendsto (fun T : ℕ ↦ √(T : ℝ) / 4) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4)
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsq_tendsto : Tendsto (fun T : ℕ ↦
        ‖(((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) • (1 : Matrix (Fin T) (Fin T) ℝ) -
          (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))‖ ^ 2) atTop atTop :=
      h4.congr' (by filter_upwards [eventually_ge_atTop 2] with T hT; exact (hnorm_sq T hT).symm)
    rw [tendsto_atTop] at hsq_tendsto ⊢
    intro b
    filter_upwards [hsq_tendsto ((max b 1) ^ 2)] with T hT
    have hmax_pos : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    have hle : max b 1 ≤ ‖(((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) •
        (1 : Matrix (Fin T) (Fin T) ℝ) - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))‖ := by
      nlinarith [norm_nonneg (((1 - (T : ℝ) ^ (-(1 / 4 : ℝ))) / 2) •
        (1 : Matrix (Fin T) (Fin T) ℝ) - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))]
    exact (le_max_left b 1).trans hle
  exact ⟨hrow, hspec, hlog, hlam, hsqrt_lam, hmin, hnorm_sq, hdiv⟩

/-- **Deterministic Lasso Frobenius oracle bound**:
Let `S ⊆ n × n` contain the support of `A₀` (`|S| ≤ s`) and suppose `lam > 0`. If `A_hat`
minimizes `lassoObjective δ lam D_f Γ₀_hat Γ₁_hat`, the dual score bound
`4 * entryMaxNorm (sampleMoment δ D_f Γ₀_hat Γ₁_hat A₀ * (D_f * Γ₀_hat)ᵀ) ≤ lam` holds, and
the restricted eigenvalue condition `κ ^ 2 * ‖Δ‖_F² ≤ ‖Δ * D_f * Γ₀_hat‖_F²` (`κ > 0`) holds on
the Lasso cone `∑_{p ∉ S} |Δ_p| ≤ 3 ∑_{p ∈ S} |Δ_p|`, then
`‖A_hat - A₀‖_F ≤ (3 * √s * lam) / (2 * κ ^ 2)`. -/
theorem thm_6_1_lasso_oracle_bound {n : Type*} [Fintype n] [DecidableEq n]
    (δ lam κ : ℝ) (hlam : 0 < lam) (hκ : 0 < κ)
    (D_f Γ₀_hat Γ₁_hat A₀ A_hat : Matrix n n ℝ)
    (S : Finset (n × n)) {s : ℕ} (hs : S.card ≤ s)
    (hsupp : ∀ i j, (i, j) ∉ S → A₀ i j = 0)
    (hmin : lassoObjective δ lam D_f Γ₀_hat Γ₁_hat A_hat ≤
      lassoObjective δ lam D_f Γ₀_hat Γ₁_hat A₀)
    (hdual : 4 * entryMaxNorm (sampleMoment δ D_f Γ₀_hat Γ₁_hat A₀ * (D_f * Γ₀_hat)ᵀ) ≤ lam)
    (hre : ∀ Δ : Matrix n n ℝ,
      (∑ p ∈ Sᶜ, |Δ p.1 p.2|) ≤ 3 * (∑ p ∈ S, |Δ p.1 p.2|) →
      κ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * D_f * Γ₀_hat‖ ^ 2) :
    ‖A_hat - A₀‖ ≤ (3 * √(s : ℝ) * lam) / (2 * κ ^ 2) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h0 : A_hat - A₀ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  let Δ : Matrix n n ℝ := A_hat - A₀
  let M₀ : Matrix n n ℝ := sampleMoment δ D_f Γ₀_hat Γ₁_hat A₀
  let U : Matrix n n ℝ := D_f * Γ₀_hat
  have hM_hat : sampleMoment δ D_f Γ₀_hat Γ₁_hat A_hat = M₀ - Δ * U := by
    have hsub := sampleMoment_sub δ D_f Γ₀_hat Γ₁_hat A_hat A₀
    dsimp only [M₀, Δ, U]
    rw [← Matrix.mul_assoc, sub_eq_iff_eq_add.mp hsub]
    abel
  have hnorm_expand : ‖M₀ - Δ * U‖ ^ 2 =
      ‖M₀‖ ^ 2 - 2 * ⟪M₀ * Uᵀ, Δ⟫_ℝ + ‖Δ * U‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have hinner : ⟪M₀, Δ * U⟫_ℝ = ⟪M₀ * Uᵀ, Δ⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hinner]
  have hdual_entry : ∀ i j : n, |(M₀ * Uᵀ) i j| ≤ lam / 4 := by
    intro i j
    have hmax := (entryMaxNorm_le_iff (M₀ * Uᵀ) (lam / 4)).mp
      (by linarith : entryMaxNorm (M₀ * Uᵀ) ≤ lam / 4) i j
    exact hmax
  have hinner_bound : 2 * ⟪M₀ * Uᵀ, Δ⟫_ℝ ≤ (lam / 2) * entryL1Norm Δ := by
    have habs : |⟪M₀ * Uᵀ, Δ⟫_ℝ| ≤ (lam / 4) * entryL1Norm Δ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, entryL1Norm_def, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hdual_entry i j) (abs_nonneg _)
    linarith [le_abs_self ⟪M₀ * Uᵀ, Δ⟫_ℝ]
  have hl1_split : ∀ X : Matrix n n ℝ,
      entryL1Norm X = (∑ p ∈ S, |X p.1 p.2|) + (∑ p ∈ Sᶜ, |X p.1 p.2|) := by
    intro X
    rw [entryL1Norm_def]
    exact (Fintype.sum_prod_type (fun p : n × n ↦ |X p.1 p.2|)).symm.trans
      (Finset.sum_add_sum_compl S (fun p : n × n ↦ |X p.1 p.2|)).symm
  have hl1_diff : entryL1Norm A₀ - entryL1Norm A_hat ≤
      (∑ p ∈ S, |Δ p.1 p.2|) - (∑ p ∈ Sᶜ, |Δ p.1 p.2|) := by
    rw [hl1_split A₀, hl1_split A_hat]
    have hS_le : (∑ p ∈ S, |A₀ p.1 p.2|) - (∑ p ∈ S, |A_hat p.1 p.2|) ≤ ∑ p ∈ S, |Δ p.1 p.2| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp only [Δ]
      rw [Matrix.sub_apply, abs_sub_comm]
      exact abs_sub_abs_le_abs_sub (A₀ p.1 p.2) (A_hat p.1 p.2)
    have hSc_eq : (∑ p ∈ Sᶜ, |A₀ p.1 p.2|) - (∑ p ∈ Sᶜ, |A_hat p.1 p.2|) =
        -(∑ p ∈ Sᶜ, |Δ p.1 p.2|) := by
      have h0 : ∑ p ∈ Sᶜ, |A₀ p.1 p.2| = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [hsupp p.1 p.2 (Finset.mem_compl.mp hp), abs_zero]
      rw [h0, zero_sub]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [Δ]
      rw [Matrix.sub_apply, hsupp p.1 p.2 (Finset.mem_compl.mp hp), sub_zero]
    linarith
  have hbasic : ‖Δ * U‖ ^ 2 ≤
      (3 * lam / 2) * (∑ p ∈ S, |Δ p.1 p.2|) - (lam / 2) * (∑ p ∈ Sᶜ, |Δ p.1 p.2|) := by
    rw [lassoObjective_def, lassoObjective_def, hM_hat, hnorm_expand] at hmin
    have h1 : ‖Δ * U‖ ^ 2 ≤ 2 * ⟪M₀ * Uᵀ, Δ⟫_ℝ + lam * (entryL1Norm A₀ - entryL1Norm A_hat) := by
      linarith
    have h2 : lam * (entryL1Norm A₀ - entryL1Norm A_hat) ≤
        lam * ((∑ p ∈ S, |Δ p.1 p.2|) - (∑ p ∈ Sᶜ, |Δ p.1 p.2|)) :=
      mul_le_mul_of_nonneg_left hl1_diff hlam.le
    rw [hl1_split Δ] at hinner_bound
    linarith
  have hcone : (∑ p ∈ Sᶜ, |Δ p.1 p.2|) ≤ 3 * (∑ p ∈ S, |Δ p.1 p.2|) := by
    have hnonneg : 0 ≤ ‖Δ * U‖ ^ 2 := sq_nonneg _
    nlinarith
  have hcs : ∑ p ∈ S, |Δ p.1 p.2| ≤ √(s : ℝ) * ‖Δ‖ := by
    have h1 : ∑ p ∈ S, (1 : ℝ) * |Δ p.1 p.2| ≤
        √(∑ _ ∈ S, (1 : ℝ) ^ 2) * √(∑ p ∈ S, |Δ p.1 p.2| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ 1) (fun p ↦ |Δ p.1 p.2|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
    have hsub_sum : ∑ p ∈ S, (Δ p.1 p.2) ^ 2 ≤ ‖Δ‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_sq,
        ← Fintype.sum_prod_type (fun p : n × n ↦ Δ p.1 p.2 ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
    have hsqrt_le : √(∑ p ∈ S, (Δ p.1 p.2) ^ 2) ≤ ‖Δ‖ := by
      calc
        √(∑ p ∈ S, (Δ p.1 p.2) ^ 2) ≤ √(‖Δ‖ ^ 2) := Real.sqrt_le_sqrt hsub_sum
        _ = ‖Δ‖ := Real.sqrt_sq (norm_nonneg Δ)
    have hcard_le : √(S.card : ℝ) ≤ √(s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs)
    calc
      ∑ p ∈ S, |Δ p.1 p.2| ≤ √(S.card : ℝ) * √(∑ p ∈ S, (Δ p.1 p.2) ^ 2) := h1
      _ ≤ √(s : ℝ) * ‖Δ‖ :=
            mul_le_mul hcard_le hsqrt_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hre_Δ : κ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * U‖ ^ 2 := by
    simpa only [U, Matrix.mul_assoc] using hre Δ hcone
  have hquad_le : κ ^ 2 * ‖Δ‖ ^ 2 ≤ (3 * lam / 2) * (√(s : ℝ) * ‖Δ‖) := by
    have hsc_nn : 0 ≤ (lam / 2) * ∑ p ∈ Sᶜ, |Δ p.1 p.2| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc
      κ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * U‖ ^ 2 := hre_Δ
      _ ≤ (3 * lam / 2) * (∑ p ∈ S, |Δ p.1 p.2|) := by linarith
      _ ≤ (3 * lam / 2) * (√(s : ℝ) * ‖Δ‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
  rcases (norm_nonneg Δ).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ (by positivity : 0 < 2 * κ ^ 2)]
    have hcancel : κ ^ 2 * ‖Δ‖ ≤ (3 * lam / 2) * √(s : ℝ) := by
      have : (κ ^ 2 * ‖Δ‖) * ‖Δ‖ ≤ ((3 * lam / 2) * √(s : ℝ)) * ‖Δ‖ := by
        linarith [show κ ^ 2 * ‖Δ‖ ^ 2 = (κ ^ 2 * ‖Δ‖) * ‖Δ‖ by ring,
          show (3 * lam / 2) * (√(s : ℝ) * ‖Δ‖) = ((3 * lam / 2) * √(s : ℝ)) * ‖Δ‖ by ring]
      exact le_of_mul_le_mul_right this hpos
    linarith

/-- **High-dimensional Lasso consistency in probability**:
Along a sequence of network dimensions `n_k` and sample sizes `T_k`, if `A₀ k` has support size
at most `s k` with `s k * (lam k) ^ 2 → 0` (`lam k > 0`), and with probability approaching `1`
the dual score bound `4 * ‖M̂_k(A₀ k) (D_{f,k} Γ̂_{0,k})ᵀ‖_max ≤ lam k` and cone restricted
eigenvalue condition with constant `κ > 0` hold, then `‖Â_k - A₀ k‖_F → 0` in probability. -/
theorem thm_6_1_high_dim_consistency {ι : Type*} {l : Filter ι}
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    (δ κ : ℝ) (hκ : 0 < κ)
    (lam : ι → ℝ) (hlam : ∀ k, 0 < lam k)
    (D_f A₀ : (k : ι) → Matrix (n k) (n k) ℝ)
    (S : (k : ι) → Finset (n k × n k)) (s : ι → ℕ)
    (hs : ∀ k, (S k).card ≤ s k)
    (hsupp : ∀ k i j, (i, j) ∉ S k → A₀ k i j = 0)
    (A_hat Γ₀_hat Γ₁_hat : (k : ι) → Ω k → Matrix (n k) (n k) ℝ)
    (hmin : ∀ k ω,
      lassoObjective δ (lam k) (D_f k) (Γ₀_hat k ω) (Γ₁_hat k ω) (A_hat k ω) ≤
        lassoObjective δ (lam k) (D_f k) (Γ₀_hat k ω) (Γ₁_hat k ω) (A₀ k))
    (hdual_prob : Tendsto (fun k ↦ (P k).real
      {ω | ¬ (4 * entryMaxNorm (sampleMoment δ (D_f k) (Γ₀_hat k ω) (Γ₁_hat k ω) (A₀ k) *
        (D_f k * Γ₀_hat k ω)ᵀ) ≤ lam k)}) l (𝓝 0))
    (hre_prob : Tendsto (fun k ↦ (P k).real
      {ω | ¬ (∀ Δ : Matrix (n k) (n k) ℝ,
        (∑ p ∈ (S k)ᶜ, |Δ p.1 p.2|) ≤ 3 * (∑ p ∈ S k, |Δ p.1 p.2|) →
        κ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * D_f k * Γ₀_hat k ω‖ ^ 2)}) l (𝓝 0))
    (h_rate : Tendsto (fun k ↦ (s k : ℝ) * (lam k) ^ 2) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun k ↦ (P k).real {ω | ε ≤ ‖A_hat k ω - A₀ k‖}) l (𝓝 0) := by
  intro ε hε
  let B : ι → ℝ := fun k ↦ (3 * √(s k : ℝ) * lam k) / (2 * κ ^ 2)
  have hB_tendsto : Tendsto B l (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (B k) ^ 2) l (𝓝 0) := by
      have hconst : Tendsto (fun k ↦ (9 / (4 * κ ^ 4)) * ((s k : ℝ) * (lam k) ^ 2)) l (𝓝 0) := by
        simpa only [mul_zero] using h_rate.const_mul (9 / (4 * κ ^ 4))
      refine hconst.congr fun k ↦ ?_
      dsimp only [B]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt.congr fun k ↦
      Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (hlam k).le) (by positivity))
  have hsum : Tendsto (fun k ↦
      (P k).real {ω | ¬ (4 * entryMaxNorm (sampleMoment δ (D_f k) (Γ₀_hat k ω) (Γ₁_hat k ω) (A₀ k) *
        (D_f k * Γ₀_hat k ω)ᵀ) ≤ lam k)} +
      (P k).real {ω | ¬ (∀ Δ : Matrix (n k) (n k) ℝ,
        (∑ p ∈ (S k)ᶜ, |Δ p.1 p.2|) ≤ 3 * (∑ p ∈ S k, |Δ p.1 p.2|) →
        κ ^ 2 * ‖Δ‖ ^ 2 ≤ ‖Δ * D_f k * Γ₀_hat k ω‖ ^ 2)}) l (𝓝 0) := by
    simpa only [add_zero] using hdual_prob.add hre_prob
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hB_tendsto.eventually (gt_mem_nhds hε)] with k hk
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hok
  have horacle := thm_6_1_lasso_oracle_bound δ (lam k) κ (hlam k) hκ
    (D_f k) (Γ₀_hat k ω) (Γ₁_hat k ω) (A₀ k) (A_hat k ω)
    (S k) (hs k) (hsupp k) (hmin k ω) hok.1 hok.2
  exact not_le_of_gt hk (hω.trans horacle)

end HighDimensionalLasso

/-! ### Section 6.6: Spectral Convergence Counterexample and Sharp Repairs (Theorem 6.2) -/

section SpectralConvergence

open scoped Matrix.Norms.Frobenius

/-- Upper-bidiagonal nilpotent Jordan shift matrix `J_m` of size `m × m` (`(J_m)_{i, i+1} = 1`). -/
def jordanNilpotent (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ if j.val = i.val + 1 then (1 : ℝ) else 0

/-- Definitional unfolding of `jordanNilpotent`. -/
theorem jordanNilpotent_def (m : ℕ) :
    jordanNilpotent m =
      Matrix.of fun i j : Fin m ↦ if j.val = i.val + 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `jordanNilpotent`. -/
@[simp, grind =]
theorem jordanNilpotent_apply (m : ℕ) (i j : Fin m) :
    jordanNilpotent m i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- **Counterexample for Jordan-block spectral instability**:
Let `J_m` be the `m × m` nilpotent Jordan shift (`m ≥ 2`) and let `E_m` have a single nonzero
entry `(E_m)_{m-1, 0} = 2⁻ᵐ`. Then `J_m` is sparse (`maxRowSumNorm J_m ≤ 1`), `J_m` is Schur
stable (`spectrum ℂ J_m = {0}`), and `‖(J_m + E_m) - J_m‖_F = 2⁻ᵐ → 0`, yet `1/2` is an
eigenvalue of `J_m + E_m`, so `max_k |λ̂_k - λ_k| = 1/2 ↛ 0`. -/
theorem thm_6_2_counterexample_jordan :
    let E : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ :=
      fun m ↦ Matrix.of fun i j : Fin m ↦
        if i.val + 1 = m ∧ j.val = 0 then (1 / 2 : ℝ) ^ m else 0
    (∀ m, maxRowSumNorm (jordanNilpotent m) ≤ 1) ∧
      (∀ m, ∀ μ ∈ spectrum ℂ ((jordanNilpotent m).map Complex.ofRealHom), μ = 0) ∧
      (∀ m ≥ 2, ‖(jordanNilpotent m + E m) - jordanNilpotent m‖ = (1 / 2 : ℝ) ^ m) ∧
      Tendsto (fun m ↦ ‖(jordanNilpotent m + E m) - jordanNilpotent m‖) atTop (𝓝 0) ∧
      (∀ m ≥ 2, (1 / 2 : ℂ) ∈ spectrum ℂ ((jordanNilpotent m + E m).map Complex.ofRealHom)) := by
  dsimp only
  let E : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ :=
    fun m ↦ Matrix.of fun i j : Fin m ↦
      if i.val + 1 = m ∧ j.val = 0 then (1 / 2 : ℝ) ^ m else 0
  have hrow : ∀ m, maxRowSumNorm (jordanNilpotent m) ≤ 1 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [maxRowSumNorm_def]
      have hemp : (Set.range fun i : Fin 0 ↦ ∑ j : Fin 0, |jordanNilpotent 0 i j|) = ∅ :=
        Set.range_eq_empty _
      rw [hemp, Real.sSup_empty]
      exact zero_le_one
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      rw [maxRowSumNorm_le_iff]
      intro i
      by_cases hi : i.val + 1 < m
      · let j₀ : Fin m := ⟨i.val + 1, hi⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀]
        · intro j _ hne
          have hval : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h)
          simp [hval]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      · have h0 : ∑ j : Fin m, |jordanNilpotent m i j| = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hval : j.val ≠ i.val + 1 := by omega
          simp [hval]
        rw [h0]
        exact zero_le_one
  have hspec0 : ∀ m, ∀ μ ∈ spectrum ℂ ((jordanNilpotent m).map Complex.ofRealHom), μ = 0 := by
    intro m μ hμ
    let Jc : Matrix (Fin m) (Fin m) ℂ := (jordanNilpotent m).map Complex.ofRealHom
    have hpow_entry : ∀ k : ℕ, ∀ i j : Fin m,
        (Jc ^ k) i j = if j.val = i.val + k then (1 : ℂ) else 0 := by
      intro k
      induction k with
      | zero =>
          intro i j
          rw [pow_zero]
          by_cases hij : i = j
          · subst hij
            simp
          · have hval : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
            simp [Matrix.one_apply_ne hij, hval]
      | succ k ih =>
          intro i j
          rw [pow_succ, Matrix.mul_apply]
          by_cases hik : i.val + k < m
          · let l₀ : Fin m := ⟨i.val + k, hik⟩
            rw [Finset.sum_eq_single l₀]
            · rw [ih i l₀]
              simp only [l₀, ↓reduceIte, one_mul, Jc, Matrix.map_apply, jordanNilpotent_apply,
                Complex.ofRealHom_eq_coe]
              by_cases hj : j.val = i.val + (k + 1)
              · have hj' : i.val + (k + 1) = i.val + k + 1 := Nat.add_assoc i.val k 1
                simp [hj, hj']
              · have hj' : j.val ≠ i.val + k + 1 := by omega
                simp [hj, hj']
            · intro l _ hne
              have hval : l.val ≠ i.val + k := fun h ↦ hne (Fin.ext h)
              rw [ih i l, ite_eq_right hval, zero_mul]
            · intro hmem
              exact absurd (Finset.mem_univ l₀) hmem
          · have h0 : ∑ l : Fin m, (Jc ^ k) i l * Jc l j = 0 := by
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have hval : l.val ≠ i.val + k := by omega
              rw [ih i l, ite_eq_right hval, zero_mul]
            have hj : j.val ≠ i.val + (k + 1) := by omega
            rw [h0, ite_eq_right hj]
    have hnil : Jc ^ m = 0 := by
      ext i j
      rw [hpow_entry m i j]
      have hval : j.val ≠ i.val + m := by omega
      simp [hval]
    have hpow_mem : μ ^ m ∈ spectrum ℂ (Jc ^ m) := spectrum.pow_mem_pow Jc m hμ
    rw [hnil] at hpow_mem
    by_contra hμ_ne
    have hpow_ne : μ ^ m ≠ 0 := pow_ne_zero m hμ_ne
    rw [spectrum.mem_iff] at hpow_mem
    apply hpow_mem
    refine ⟨⟨algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (μ ^ m) - 0,
      (μ ^ m)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ), ?_, ?_⟩, rfl⟩
    · rw [sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
        mul_inv_cancel₀ hpow_ne, one_smul, mul_one]
    · rw [sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
        inv_mul_cancel₀ hpow_ne, one_smul, mul_one]
  have hnorm_E : ∀ m ≥ 2, ‖(jordanNilpotent m + E m) - jordanNilpotent m‖ = (1 / 2 : ℝ) ^ m := by
    intro m hm
    rw [add_sub_cancel_left]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_sq]
    let i_last : Fin m := ⟨m - 1, by omega⟩
    let j_zero : Fin m := ⟨0, by omega⟩
    rw [Finset.sum_eq_single i_last]
    · rw [Finset.sum_eq_single j_zero]
      · have hcond : i_last.val + 1 = m ∧ j_zero.val = 0 := ⟨by dsimp [i_last]; omega, rfl⟩
        simp [E, hcond.1, hcond.2]
      · intro j _ hne
        have hj0 : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [E, hj0]
      · intro hmem
        exact absurd (Finset.mem_univ j_zero) hmem
    · intro i _ hne
      have hi_ne : i.val + 1 ≠ m := fun h ↦ hne (Fin.ext (by dsimp [i_last]; omega))
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [E, hi_ne]
    · intro hmem
      exact absurd (Finset.mem_univ i_last) hmem
  have htendsto :
      Tendsto (fun m ↦ ‖(jordanNilpotent m + E m) - jordanNilpotent m‖) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact (hnorm_E m hm).symm
  have heig : ∀ m ≥ 2,
      (1 / 2 : ℂ) ∈ spectrum ℂ ((jordanNilpotent m + E m).map Complex.ofRealHom) := by
    intro m hm
    let B : Matrix (Fin m) (Fin m) ℂ := (jordanNilpotent m + E m).map Complex.ofRealHom
    let v : Fin m → ℂ := fun k ↦ (1 / 2 : ℂ) ^ k.val
    have hv_ne : v ≠ 0 := by
      intro h0
      have h00 := congrFun h0 ⟨0, by omega⟩
      simp [v] at h00
    have hBv : B *ᵥ v = (1 / 2 : ℂ) • v := by
      ext i
      simp only [B, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
        jordanNilpotent_apply, E, Matrix.of_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply,
        smul_eq_mul]
      by_cases hi : i.val + 1 < m
      · let j₁ : Fin m := ⟨i.val + 1, hi⟩
        rw [Finset.sum_eq_single j₁]
        · simp [j₁, v, pow_succ', mul_comm]
        · intro j _ hne
          have h1 : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h)
          have h2 : ¬ (i.val + 1 = m ∧ j.val = 0) := by omega
          simp [h1, h2]
        · intro hmem
          exact absurd (Finset.mem_univ j₁) hmem
      · let j₀ : Fin m := ⟨0, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have h1 : j₀.val ≠ i.val + 1 := by dsimp [j₀]; omega
          have h2 : i.val + 1 = m ∧ j₀.val = 0 := ⟨by omega, rfl⟩
          rw [ite_eq_right h1, ite_eq_left h2]
          simp only [v, j₀, pow_zero, mul_one, zero_add, Complex.ofReal_pow,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
          have hm_eq : i.val + 1 = m := by omega
          calc
            (1 / 2 : ℂ) ^ m = (1 / 2 : ℂ) ^ (i.val + 1) := by rw [hm_eq]
            _ = 1 / 2 * (1 / 2) ^ i.val := pow_succ' _ _
        · intro j _ hne
          have h1 : j.val ≠ i.val + 1 := by omega
          have h2 : ¬ (i.val + 1 = m ∧ j.val = 0) := fun h ↦ hne (Fin.ext h.2)
          simp [h1, h2]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
    rw [spectrum.mem_iff]
    intro hunit
    have hdet : IsUnit (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    apply hv_ne
    have hmul0 : (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, hBv, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self]
    calc
      v = ((algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B)⁻¹ *
            (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B)) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B)⁻¹ *ᵥ
            ((algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2) - B) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  exact ⟨hrow, hspec0, hnorm_E, htendsto, heig⟩

private lemma l2_opNorm_le_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖E‖) ≤ ‖E‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun x ↦
    Matrix.norm_toEuclideanLin_le_frobenius_mul E x

/-- **Symmetric Weyl eigenvalue convergence**:
When `Â` and `A₀` are symmetric, every sorted eigenvalue satisfies Weyl's Lipschitz bound
`|λ_i(Â) - λ_i(A₀)| ≤ ‖Â - A₀‖_F`, so `‖Â - A₀‖_F → 0` implies uniform convergence of all
eigenvalues `sup_i |λ_i(Â) - λ_i(A₀)| → 0` regardless of how fast `n` grows. -/
theorem thm_6_2_symmetric_weyl_consistency {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A_hat : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA_hat : A_hat.IsSymm) :
    let hH₀ := Matrix.isHermitian_iff_isSymm.mpr hA₀
    let hH_hat := Matrix.isHermitian_iff_isSymm.mpr hA_hat
    ∀ i : Fin (Fintype.card n),
      |hH_hat.eigenvalues₀ i - hH₀.eigenvalues₀ i| ≤ ‖A_hat - A₀‖ := by
  intro hH₀ hH_hat i
  have hweyl := (open scoped Matrix.Norms.L2Operator in
    hH_hat.abs_eigenvalues₀_sub_le_norm hH₀ i)
  exact hweyl.trans (l2_opNorm_le_frobenius (A_hat - A₀))

end SpectralConvergence

section BauerFike

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_map_ofReal_le {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) :
    ‖E.map Complex.ofRealHom‖ ≤ ‖E‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x j).re)
  let xi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x j).im)
  have hx_sq : ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, xr, xi]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre_entry : ∀ i : n,
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (E.map Complex.ofRealHom) x) i).re =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) E xr) i := by
    intro i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, xr]
  have him_entry : ∀ i : n,
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (E.map Complex.ofRealHom) x) i).im =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) E xi) i := by
    intro i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, xi]
  have hy_sq : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (E.map Complex.ofRealHom) x‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) E xr‖ ^ 2 +
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) E xi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hre_entry i, ← him_entry i]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) E
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hy_sq, mul_pow, hx_sq, mul_add]
  exact add_le_add
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm xr) 2)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm xi) 2)

/-- **Bauer--Fike spectral perturbation bound**:
If `A₀` is diagonalizable over `ℂ` as `A₀ = V diag(λ) V⁻¹` (`IsUnit V`), then every complex
eigenvalue `μ` of `Â` lies within distance `‖V‖_op ‖V⁻¹‖_op ‖Â - A₀‖_op` of some eigenvalue `λ_k`
of `A₀`. -/
theorem thm_6_2_bauer_fike_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A_hat : Matrix n n ℝ) (V : Matrix n n ℂ) (lam : n → ℂ)
    (hV : IsUnit V) (hdiag : A₀.map Complex.ofRealHom = V * Matrix.diagonal lam * V⁻¹)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A_hat.map Complex.ofRealHom)) :
    ∃ k : n, ‖μ - lam k‖ ≤ ‖V‖ * ‖V⁻¹‖ * ‖A_hat - A₀‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    rw [spectrum.mem_iff] at hμ
    exact hμ ⟨⟨algebraMap ℂ (Matrix n n ℂ) μ - A_hat.map Complex.ofRealHom, 0,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  by_cases hex : ∃ k : n, μ = lam k
  · obtain ⟨k, rfl⟩ := hex
    refine ⟨k, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg V) (norm_nonneg V⁻¹)) (norm_nonneg (A_hat - A₀))
  push Not at hex
  have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hVinv_unit : IsUnit V⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hV_det.inv
  let D : Matrix n n ℂ := Matrix.diagonal (fun k ↦ μ - lam k)
  let Dinv : Matrix n n ℂ := Matrix.diagonal (fun k ↦ (μ - lam k)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, mul_inv_cancel₀ (sub_ne_zero.mpr (hex i))]
    · simp [D, Dinv, hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, inv_mul_cancel₀ (sub_ne_zero.mpr (hex i))]
    · simp [D, Dinv, hij]
  have hD_unit : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
  let M₀ : Matrix n n ℂ := algebraMap ℂ (Matrix n n ℂ) μ - A₀.map Complex.ofRealHom
  have hM₀_eq : M₀ = V * D * V⁻¹ := by
    dsimp only [M₀, D]
    rw [hdiag, Algebra.algebraMap_eq_smul_one]
    have hsmul : μ • (1 : Matrix n n ℂ) = V * (μ • (1 : Matrix n n ℂ)) * V⁻¹ := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hV_det]
    rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  let u₀ : (Matrix n n ℂ)ˣ :=
    { val := M₀
      inv := V * Dinv * V⁻¹
      val_inv := by
        rw [hM₀_eq]
        calc
          V * D * V⁻¹ * (V * Dinv * V⁻¹)
              = V * (D * ((V⁻¹ * V) * Dinv)) * V⁻¹ := by simp only [Matrix.mul_assoc]
          _ = V * (D * Dinv) * V⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mul]
          _ = 1 := by rw [hDDinv, Matrix.mul_one, Matrix.mul_nonsing_inv _ hV_det]
      inv_val := by
        rw [hM₀_eq]
        calc
          V * Dinv * V⁻¹ * (V * D * V⁻¹)
              = V * (Dinv * ((V⁻¹ * V) * D)) * V⁻¹ := by simp only [Matrix.mul_assoc]
          _ = V * (Dinv * D) * V⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mul]
          _ = 1 := by rw [hDinvD, Matrix.mul_one, Matrix.mul_nonsing_inv _ hV_det] }
  let M_hat : Matrix n n ℂ := algebraMap ℂ (Matrix n n ℂ) μ - A_hat.map Complex.ofRealHom
  have hu₀_val : (u₀ : Matrix n n ℂ) = M₀ := rfl
  have hu₀_inv : (↑u₀⁻¹ : Matrix n n ℂ) = V * Dinv * V⁻¹ := rfl
  have hdiff_norm : ‖M_hat - M₀‖ ≤ ‖A_hat - A₀‖ := by
    have hdiff : M_hat - M₀ = -((A_hat - A₀).map Complex.ofRealHom) := by
      ext i j
      simp [M_hat, M₀]
    rw [hdiff]
    exact (norm_neg _).trans_le (l2_opNorm_map_ofReal_le (A_hat - A₀))
  have hu₀_inv_pos : 0 < ‖V * Dinv * V⁻¹‖ := by
    rw [← hu₀_inv]
    exact Units.norm_pos u₀⁻¹
  have hnot_nearby : ¬ (‖M_hat - M₀‖ < ‖V * Dinv * V⁻¹‖⁻¹) := by
    intro hlt
    rw [← hu₀_val, ← hu₀_inv] at hlt
    rw [spectrum.mem_iff] at hμ
    exact hμ (u₀.ofNearby M_hat hlt).isUnit
  have h1_le : 1 ≤ ‖V * Dinv * V⁻¹‖ * ‖M_hat - M₀‖ := by
    have hle : ‖V * Dinv * V⁻¹‖⁻¹ ≤ ‖M_hat - M₀‖ := not_lt.mp hnot_nearby
    exact ((inv_le_iff_one_le_mul₀ hu₀_inv_pos).mp hle).trans_eq (mul_comm _ _)
  have hinv_norm : ‖V * Dinv * V⁻¹‖ ≤ ‖V‖ * ‖Dinv‖ * ‖V⁻¹‖ :=
    (norm_mul_le (V * Dinv) V⁻¹).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le V Dinv) (norm_nonneg V⁻¹))
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : n ↦ ‖(μ - lam j)⁻¹‖) Finset.univ_nonempty
  have hDinv_norm : ‖Dinv‖ ≤ ‖μ - lam k‖⁻¹ := by
    dsimp only [Dinv]
    rw [Matrix.l2_opNorm_diagonal, ← norm_inv]
    exact (pi_norm_le_iff_of_nonneg (x := fun j ↦ (μ - lam j)⁻¹)
      (norm_nonneg (μ - lam k)⁻¹)).mpr fun j ↦ hk_max j (Finset.mem_univ j)
  have hμk_pos : 0 < ‖μ - lam k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hex k))
  have hprod : 1 ≤ ‖V‖ * ‖μ - lam k‖⁻¹ * ‖V⁻¹‖ * ‖A_hat - A₀‖ := by
    have hstep1 : ‖V * Dinv * V⁻¹‖ * ‖M_hat - M₀‖ ≤
        (‖V‖ * ‖Dinv‖ * ‖V⁻¹‖) * ‖A_hat - A₀‖ :=
      mul_le_mul hinv_norm hdiff_norm (norm_nonneg (M_hat - M₀))
        (mul_nonneg (mul_nonneg (norm_nonneg V) (norm_nonneg Dinv)) (norm_nonneg V⁻¹))
    have hstep2 : (‖V‖ * ‖Dinv‖ * ‖V⁻¹‖) * ‖A_hat - A₀‖ ≤
        (‖V‖ * ‖μ - lam k‖⁻¹ * ‖V⁻¹‖) * ‖A_hat - A₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDinv_norm (norm_nonneg V))
          (norm_nonneg V⁻¹))
        (norm_nonneg (A_hat - A₀))
    exact h1_le.trans (hstep1.trans hstep2)
  have hmul_k := mul_le_mul_of_nonneg_left hprod hμk_pos.le
  rw [mul_one] at hmul_k
  refine ⟨k, ?_⟩
  calc
    ‖μ - lam k‖ ≤ ‖μ - lam k‖ * (‖V‖ * ‖μ - lam k‖⁻¹ * ‖V⁻¹‖ * ‖A_hat - A₀‖) := hmul_k
    _ = (‖μ - lam k‖ * ‖μ - lam k‖⁻¹) * (‖V‖ * ‖V⁻¹‖ * ‖A_hat - A₀‖) := by ring
    _ = ‖V‖ * ‖V⁻¹‖ * ‖A_hat - A₀‖ := by
          rw [mul_inv_cancel₀ hμk_pos.ne', one_mul]

/-- **Bauer--Fike high-dimensional spectral consistency**:
If `A₀ k = V k * diag(lam k) * (V k)⁻¹` with bounded eigenvector condition number
`‖V k‖_op * ‖(V k)⁻¹‖_op * ‖Â k - A₀ k‖_F → 0`, then the worst-case eigenvalue matching error
`sup_{μ ∈ σ(Â k)} inf_j |μ - lam k j|` converges to `0`. -/
theorem thm_6_2_bauer_fike_consistency {ι : Type*} {l : Filter ι}
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (A₀ A_hat : (k : ι) → Matrix (n k) (n k) ℝ)
    (V : (k : ι) → Matrix (n k) (n k) ℂ) (lam : (k : ι) → n k → ℂ)
    (hV : ∀ k, IsUnit (V k))
    (hdiag : ∀ k, (A₀ k).map Complex.ofRealHom = V k * Matrix.diagonal (lam k) * (V k)⁻¹)
    (hcond : Tendsto (fun k ↦
      (‖V k‖ * ‖(V k)⁻¹‖) *
        (open scoped Matrix.Norms.Frobenius in ‖A_hat k - A₀ k‖)) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ k in l, ∀ μ ∈ spectrum ℂ ((A_hat k).map Complex.ofRealHom),
      ∃ j : n k, ‖μ - lam k j‖ < ε := by
  intro ε hε
  filter_upwards [hcond.eventually (gt_mem_nhds hε)] with k hk μ hμ
  obtain ⟨j, hj⟩ := thm_6_2_bauer_fike_bound (A₀ k) (A_hat k) (V k) (lam k) (hV k) (hdiag k) hμ
  refine ⟨j, hj.trans_lt (lt_of_le_of_lt ?_ hk)⟩
  exact mul_le_mul_of_nonneg_left (l2_opNorm_le_frobenius (A_hat k - A₀ k))
    (mul_nonneg (norm_nonneg (V k)) (norm_nonneg (V k)⁻¹))

end BauerFike

end Papers.arxiv_2604_04961
