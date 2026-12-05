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

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Second-Moment Sum Lemma for Generalized SOAP

Inductive entrywise unrolling and double-sum geometric series bound for the conditional
second-moment majorants `gsoapTildeV` (Lemma 2 of the paper).

## Main declarations

- **One-step and entrywise unrolling**:
  `Papers.arxiv_2604_21616.gsoap_second_moment_one_step`,
  `Papers.arxiv_2604_21616.gsoap_second_moment_entry_le`.
- **Second-moment sum lemma**:
  `Papers.arxiv_2604_21616.gsoap_second_moment_integral_sum_le`,
  `Papers.arxiv_2604_21616.gsoap_second_moment_sum_le`.

## Source correspondence

- `SOAP.tex`: Lemma `\label{second-moment-lemma}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix

/-! ### 1. Algebraic Helpers for Square-Root Splitting and Index Swapping -/

section Helpers

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

private lemma sqrt_add_split_le {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    Real.sqrt (A + B) ≤ Real.sqrt A + B / Real.sqrt (A + B) := by
  have hAB : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  have hsAB : 0 < Real.sqrt (A + B) := Real.sqrt_pos.mpr hAB
  have hdiv : A / Real.sqrt (A + B) ≤ A / Real.sqrt A := div_le_div_of_nonneg_left
    hA.le (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB))
  have hA_eq : A / Real.sqrt A = Real.sqrt A := Real.div_sqrt
  have hsum : Real.sqrt (A + B) = A / Real.sqrt (A + B) + B / Real.sqrt (A + B) := by
    rw [← add_div, eq_div_iff hsAB.ne', Real.mul_self_sqrt hAB.le]
  linarith

private lemma scaled_sq_div_sqrt_le {bt beta V D2 sig2 eps : ℝ}
    (hbt0 : 0 ≤ bt) (hbt1 : bt ≤ 1) (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hV : 0 ≤ V) (hD2 : 0 ≤ D2) (hsig2 : 0 ≤ sig2) (heps : 0 < eps) :
    (bt * (1 - beta)) * D2 /
        Real.sqrt ((bt * beta * V + (1 - bt * beta) * sig2 + eps) + (bt * (1 - beta)) * D2) ≤
      Real.sqrt bt * (1 - beta) *
        (D2 / Real.sqrt (beta * V + (1 - beta) * (D2 + sig2) + eps)) := by
  have h1beta : 0 ≤ 1 - beta := sub_nonneg.mpr hbeta1
  have htilde_pos : 0 < beta * V + (1 - beta) * (D2 + sig2) + eps := by
    have h1 := mul_nonneg hbeta0 hV; have h2 := mul_nonneg h1beta (add_nonneg hD2 hsig2); linarith
  have hdenom_le : bt * (beta * V + (1 - beta) * (D2 + sig2) + eps) ≤
      (bt * beta * V + (1 - bt * beta) * sig2 + eps) + (bt * (1 - beta)) * D2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hbt1) hsig2
    have h2 := mul_nonneg (sub_nonneg.mpr hbt1) heps.le; linarith
  have hsqrt_prod : Real.sqrt bt * Real.sqrt (beta * V + (1 - beta) * (D2 + sig2) + eps) ≤
      Real.sqrt ((bt * beta * V + (1 - bt * beta) * sig2 + eps) + (bt * (1 - beta)) * D2) := by
    rw [← Real.sqrt_mul hbt0]; exact Real.sqrt_le_sqrt hdenom_le
  rcases eq_or_lt_of_le hbt0 with rfl | hbt_pos
  · simp
  · have hs_prod_pos := mul_pos (Real.sqrt_pos.mpr hbt_pos) (Real.sqrt_pos.mpr htilde_pos)
    have hdiv_le := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hbt0 h1beta) hD2) hs_prod_pos hsqrt_prod
    have hsq_bt : bt / Real.sqrt bt = Real.sqrt bt := Real.div_sqrt
    calc
      (bt * (1 - beta)) * D2 /
          Real.sqrt ((bt * beta * V + (1 - bt * beta) * sig2 + eps) + (bt * (1 - beta)) * D2)
        ≤ (bt * (1 - beta)) * D2 /
            (Real.sqrt bt * Real.sqrt (beta * V + (1 - beta) * (D2 + sig2) + eps)) := hdiv_le
      _ = (bt / Real.sqrt bt) * (1 - beta) *
            (D2 / Real.sqrt (beta * V + (1 - beta) * (D2 + sig2) + eps)) := by ring
      _ = Real.sqrt bt * (1 - beta) *
            (D2 / Real.sqrt (beta * V + (1 - beta) * (D2 + sig2) + eps)) := by rw [hsq_bt]

private lemma sum_Icc_Icc_comm (K : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 k, f k t =
      ∑ t ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc t K, f k t := by
  have h1 : ∀ k ∈ Finset.Icc 1 K,
      ∑ t ∈ Finset.Icc 1 k, f k t = ∑ t ∈ Finset.Icc 1 K, if t ≤ k then f k t else 0 := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have h2 : ∀ t ∈ Finset.Icc 1 K,
      ∑ k ∈ Finset.Icc t K, f k t = ∑ k ∈ Finset.Icc 1 K, if t ≤ k then f k t else 0 := by
    intro t ht; rw [Finset.mem_Icc] at ht; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht ↦ (h2 t ht).symm

private lemma sum_Icc_sqrt_pow_mul_one_sub_le {beta : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1) (t K : ℕ) :
    (∑ k ∈ Finset.Icc t K, Real.sqrt (beta ^ (k - t))) * (1 - beta) ≤ 2 := by
  set q := Real.sqrt beta
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg beta
  have hq_lt : q < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hbeta1)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h_sum_q : ∑ k ∈ Finset.Icc t K, Real.sqrt (beta ^ (k - t)) =
      ∑ r ∈ Finset.range (K + 1 - t), q ^ r := by
    rw [← Finset.Ico_succ_right_eq_Icc t K, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Nat.add_sub_cancel_left, sqrt_pow_nonneg hbeta0 r]
  rw [h_sum_q, geom_sum_eq hq_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hdiv_le := div_le_div_of_nonneg_right
    (sub_le_self 1 (pow_nonneg hq_nn (K + 1 - t))) h1q_pos.le
  have h1beta_eq : 1 - beta = (1 - q) * (1 + q) := by
    have hq2 : q * q = beta := Real.mul_self_sqrt hbeta0; linarith
  have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (sub_nonneg.mpr hbeta1.le)
  have h_simp : 1 / (1 - q) * (1 - beta) = 1 + q := by
    rw [h1beta_eq]; field_simp [h1q_pos.ne']
  linarith

end Helpers

/-! ### 2. Second-Moment Unrolling and Sum Lemma -/

section SecondMomentSum

open scoped Matrix.Norms.L2Operator

variable {m n : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m₀} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
  (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)

private lemma integrable_projGrad_ratio
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (s : ℕ) (i : Fin m) (j : Fin n)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (s - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (s - 1)] (P (s - 1)))
    (hQ : StronglyMeasurable[ℱ (s - 1)] (Q (s - 1)))
    (hGradX : StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ) :
    Integrable (fun ω ↦ ((P (s - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q s ω) *
      (Q (s - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
      Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op s ω i j + cfg.eps)) μ := by
  have hD_sq_int := integrable_projGrad_apply_sq cfg X₁ gradOracle P Q gradF s
    hP hQ hGradX hGradX_sq i j
  have htilde_meas : AEStronglyMeasurable
      (fun ω ↦ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op s ω i j) μ := by
    simp_rw [gsoapTildeV_apply]
    exact (hV_int.const_mul cfg.beta).aestronglyMeasurable.add
      (((hD_sq_int.aestronglyMeasurable).add_const (σ_op ^ 2)).const_mul (1 - cfg.beta))
  refine integrable_div_sqrt_add_eps heps hD_sq_int (fun _ ↦ sq_nonneg _) htilde_meas fun ω ↦ ?_
  rw [gsoapTildeV_apply]
  exact add_nonneg (mul_nonneg hbeta0 (gsoapV_nonneg hbeta0 hbeta1 (s - 1) ω i j))
    (mul_nonneg (sub_nonneg.mpr hbeta1) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma sqrt_gsoapTildeV_one_step [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (k : ℕ) (i : Fin m) (j : Fin n)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1) (heps : 0 < cfg.eps)
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ) :
    ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
      ∫ ω, Real.sqrt (cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
        (1 - cfg.beta) * σ_op ^ 2 + cfg.eps) ∂μ +
        (1 - cfg.beta) *
          ∫ ω, ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
            Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ := by
  let D : Ω → ℝ := fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  let A : Ω → ℝ := fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
    (1 - cfg.beta) * σ_op ^ 2 + cfg.eps
  let B : Ω → ℝ := fun ω ↦ (1 - cfg.beta) * (D ω) ^ 2
  have hD_sq_int := integrable_projGrad_apply_sq cfg X₁ gradOracle P Q gradF k
    hP hQ hGradX hGradX_sq i j
  have hA_pos : ∀ ω, 0 < A ω := fun ω ↦ add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hbeta0 (gsoapV_nonneg hbeta0 hbeta1.le (k - 1) ω i j))
      (mul_nonneg (sub_nonneg.mpr hbeta1.le) (sq_nonneg σ_op))) heps
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ mul_nonneg (sub_nonneg.mpr hbeta1.le) (sq_nonneg (D ω))
  have h_tilde_eq : ∀ ω,
      gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps = A ω + B ω := by
    intro ω; rw [gsoapTildeV_apply]; simp only [A, B, D]; ring
  have hA_int : Integrable A μ :=
    ((hV_int.const_mul cfg.beta).add (integrable_const _)).add (integrable_const _)
  have hsqrt_AB_int : Integrable (fun ω ↦ Real.sqrt (A ω + B ω)) μ :=
    integrable_sqrt_of_nonneg (hA_int.add (hD_sq_int.const_mul (1 - cfg.beta)))
      fun ω ↦ (add_pos_of_pos_of_nonneg (hA_pos ω) (hB_nn ω)).le
  have hsqrt_A_int := integrable_sqrt_of_nonneg hA_int fun ω ↦ (hA_pos ω).le
  have hratio_int := integrable_projGrad_ratio cfg X₁ gradOracle P Q gradF σ_op k i j
    hbeta0 hbeta1.le heps hV_int hP hQ hGradX hGradX_sq
  have h_pt : ∀ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ≤
      Real.sqrt (A ω) + (1 - cfg.beta) * ((D ω) ^ 2 /
        Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) := by
    intro ω; rw [h_tilde_eq ω]
    have hsplit := sqrt_add_split_le (hA_pos ω) (hB_nn ω)
    have hB_eq : B ω / Real.sqrt (A ω + B ω) =
        (1 - cfg.beta) * ((D ω) ^ 2 / Real.sqrt (A ω + B ω)) := by simp only [B, mul_div_assoc]
    linarith
  have h_lhs_int : Integrable
      (fun ω ↦ Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ := by
    simpa only [h_tilde_eq] using hsqrt_AB_int
  have hmono : ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
      ∫ ω, (Real.sqrt (A ω) + (1 - cfg.beta) * ((D ω) ^ 2 /
        Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps))) ∂μ :=
    integral_mono h_lhs_int (hsqrt_A_int.add (hratio_int.const_mul (1 - cfg.beta))) h_pt
  rw [integral_add hsqrt_A_int (hratio_int.const_mul (1 - cfg.beta)), integral_const_mul] at hmono
  exact hmono

/-- One-step inductive inequality for the second-moment lemma:
for `0 ≤ cfg.beta < 1`, `0 < cfg.eps`, and `1 ≤ k - t`, bounds
`∫ ω, Real.sqrt (cfg.beta ^ t * V_{k-t,i,j} + (1 - cfg.beta ^ t) * σ_op ^ 2 + cfg.eps) ∂μ`
by the `(t + 1)`-step integral plus `Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta)` times the
projected gradient ratio integral at index `k - t`. -/
theorem gsoap_second_moment_one_step [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (k t : ℕ) (i : Fin m) (j : Fin n)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1) (heps : 0 < cfg.eps) (ht : 1 ≤ k - t)
    (hV_meas : StronglyMeasurable[ℱ (k - t - 1)]
      (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j))
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - t - 1)] (P (k - t - 1)))
    (hQ : StronglyMeasurable[ℱ (k - t - 1)] (Q (k - t - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - t - 1)]
      (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q (k - t)) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q (k - t) ω -
      gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω))) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q (k - t) | ℱ (k - t - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω))
    (hVar : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q (k - t) ω -
      gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω))) ^ 2 | ℱ (k - t - 1)] ≤ᵐ[μ]
      fun _ ↦ σ_op ^ 2) :
    ∫ ω, Real.sqrt (cfg.beta ^ t * gsoapV cfg X₁ gradOracle P Q (k - t) ω i j +
        (1 - cfg.beta ^ t) * σ_op ^ 2 + cfg.eps) ∂μ ≤
      ∫ ω, Real.sqrt (cfg.beta ^ (t + 1) * gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j +
        (1 - cfg.beta ^ (t + 1)) * σ_op ^ 2 + cfg.eps) ∂μ +
        Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) *
          ∫ ω, ((P (k - t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω) *
            (Q (k - t - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
            Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op (k - t) ω i j +
              cfg.eps) ∂μ := by
  have hm : ℱ (k - t - 1) ≤ m₀ := ℱ.le (k - t - 1)
  have hbt_nn : 0 ≤ cfg.beta ^ t := pow_nonneg hbeta0 t
  have hbt_le : cfg.beta ^ t ≤ 1 := pow_le_one₀ hbeta0 hbeta1.le
  have hbt1_nn : 0 ≤ cfg.beta ^ (t + 1) := pow_nonneg hbeta0 (t + 1)
  have hbt1_le : cfg.beta ^ (t + 1) ≤ 1 := pow_le_one₀ hbeta0 hbeta1.le
  let D : Ω → ℝ := fun ω ↦ ((P (k - t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q (k - t) ω) *
    (Q (k - t - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  let C : Ω → ℝ := fun ω ↦ cfg.beta ^ (t + 1) * gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j +
    (1 - cfg.beta ^ t) * σ_op ^ 2 + cfg.eps
  let Y : Ω → ℝ := fun ω ↦
    (cfg.beta ^ t * (1 - cfg.beta)) * (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω i j) ^ 2
  have hGproj_sq_int := integrable_gsoapGProj_apply_sq cfg X₁ gradOracle P Q gradF (k - t)
    hP hQ hGradX hG_int hGradX_sq hNoise_sq i j
  have hGproj_sq_le := condExp_gsoapGProj_apply_sq_le cfg X₁ gradOracle P Q gradF σ_op (k - t)
    hP hQ hGradX hG_int hGradX_sq hNoise_sq hUnbiased hVar i j
  have hC_meas : StronglyMeasurable[ℱ (k - t - 1)] C :=
    ((hV_meas.const_mul (cfg.beta ^ (t + 1))).add stronglyMeasurable_const).add
      stronglyMeasurable_const
  have hC_int : Integrable C μ :=
    ((hV_int.const_mul (cfg.beta ^ (t + 1))).add (integrable_const _)).add (integrable_const _)
  have hC_pos : ∀ ω, 0 < C ω := fun ω ↦ add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hbt1_nn (gsoapV_nonneg hbeta0 hbeta1.le (k - t - 1) ω i j))
      (mul_nonneg (sub_nonneg.mpr hbt_le) (sq_nonneg σ_op))) heps
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦
    mul_nonneg (mul_nonneg hbt_nn (sub_nonneg.mpr hbeta1.le)) (sq_nonneg _)
  have h_inside_eq : ∀ ω, cfg.beta ^ t * gsoapV cfg X₁ gradOracle P Q (k - t) ω i j +
      (1 - cfg.beta ^ t) * σ_op ^ 2 + cfg.eps = C ω + Y ω := by
    intro ω; rw [gsoapV_step_apply cfg X₁ gradOracle P Q ht ω i j]; simp only [C, Y, pow_succ]; ring
  have hCY_int : Integrable (fun ω ↦ C ω + Y ω) μ :=
    hC_int.add (hGproj_sq_int.const_mul (cfg.beta ^ t * (1 - cfg.beta)))
  have hj := condExp_sqrt_le hm
    (ae_of_all μ fun ω ↦ (add_pos_of_pos_of_nonneg (hC_pos ω) (hY_nn ω)).le) hCY_int
    (integrable_sqrt_of_nonneg hCY_int fun ω ↦ (add_pos_of_pos_of_nonneg (hC_pos ω) (hY_nn ω)).le)
  have hC_ce := condExp_of_stronglyMeasurable hm hC_meas hC_int
  have hY_ce : μ[Y | ℱ (k - t - 1)] =ᵐ[μ] fun ω ↦ (cfg.beta ^ t * (1 - cfg.beta)) *
      μ[fun ω' ↦ (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω' i j) ^ 2 | ℱ (k - t - 1)] ω := by
    change μ[(cfg.beta ^ t * (1 - cfg.beta)) •
        fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω i j) ^ 2 | ℱ (k - t - 1)] =ᵐ[μ]
      (cfg.beta ^ t * (1 - cfg.beta)) •
        μ[fun ω' ↦ (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω' i j) ^ 2 | ℱ (k - t - 1)]
    exact condExp_smul (cfg.beta ^ t * (1 - cfg.beta))
      (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω i j) ^ 2) (ℱ (k - t - 1))
  have hCY_add := condExp_add hC_int (hGproj_sq_int.const_mul (cfg.beta ^ t * (1 - cfg.beta)))
    (ℱ (k - t - 1))
  let A : Ω → ℝ := fun ω ↦ cfg.beta ^ (t + 1) * gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j +
    (1 - cfg.beta ^ (t + 1)) * σ_op ^ 2 + cfg.eps
  let B : Ω → ℝ := fun ω ↦ (cfg.beta ^ t * (1 - cfg.beta)) * (D ω) ^ 2
  have hA_pos : ∀ ω, 0 < A ω := fun ω ↦ add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hbt1_nn (gsoapV_nonneg hbeta0 hbeta1.le (k - t - 1) ω i j))
      (mul_nonneg (sub_nonneg.mpr hbt1_le) (sq_nonneg σ_op))) heps
  have hA_int : Integrable A μ :=
    ((hV_int.const_mul (cfg.beta ^ (t + 1))).add (integrable_const _)).add (integrable_const _)
  have hsqrt_A_int := integrable_sqrt_of_nonneg hA_int fun ω ↦ (hA_pos ω).le
  have hratio_int := integrable_projGrad_ratio cfg X₁ gradOracle P Q gradF σ_op (k - t) i j
    hbeta0 hbeta1.le heps hV_int hP hQ hGradX hGradX_sq
  have h_ce_le : μ[fun ω ↦ Real.sqrt (C ω + Y ω) | ℱ (k - t - 1)] ≤ᵐ[μ]
      fun ω ↦ Real.sqrt (A ω) + Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) * ((D ω) ^ 2 /
        Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op (k - t) ω i j + cfg.eps)) := by
    filter_upwards [hj, hCY_add, hY_ce, hGproj_sq_le] with ω hjω haddω hYω hgpω
    have hjω' : μ[fun ω' ↦ Real.sqrt (C ω' + Y ω') | ℱ (k - t - 1)] ω ≤
        Real.sqrt (μ[fun ω' ↦ C ω' + Y ω' | ℱ (k - t - 1)] ω) := hjω
    have haddω' : μ[fun ω' ↦ C ω' + Y ω' | ℱ (k - t - 1)] ω =
        μ[C | ℱ (k - t - 1)] ω + μ[Y | ℱ (k - t - 1)] ω := haddω
    have hYω' : μ[Y | ℱ (k - t - 1)] ω = (cfg.beta ^ t * (1 - cfg.beta)) *
        μ[fun ω' ↦ (gsoapGProj cfg X₁ gradOracle P Q (k - t) ω' i j) ^ 2 |
          ℱ (k - t - 1)] ω := hYω
    have h_inner_le : μ[fun ω' ↦ C ω' + Y ω' | ℱ (k - t - 1)] ω ≤ A ω + B ω := by
      rw [haddω', hC_ce, hYω']
      have hmul := mul_le_mul_of_nonneg_left hgpω (mul_nonneg hbt_nn (sub_nonneg.mpr hbeta1.le))
      have h_alg : C ω + (cfg.beta ^ t * (1 - cfg.beta)) * ((D ω) ^ 2 + σ_op ^ 2) =
          A ω + B ω := by simp only [A, B, C, pow_succ]; ring
      linarith
    have hsplit := sqrt_add_split_le (hA_pos ω)
      (mul_nonneg (mul_nonneg hbt_nn (sub_nonneg.mpr hbeta1.le)) (sq_nonneg (D ω)))
    have hB_bound := scaled_sq_div_sqrt_le hbt_nn hbt_le hbeta0 hbeta1.le
      (gsoapV_nonneg (cfg := cfg) (X₁ := X₁) (gradOracle := gradOracle) (P := P) (Q := Q)
        hbeta0 hbeta1.le (k - t - 1) ω i j)
      (sq_nonneg (D ω)) (sq_nonneg σ_op) heps
    have hAB_eq : A ω + B ω = (cfg.beta ^ t * cfg.beta *
        gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j +
        (1 - cfg.beta ^ t * cfg.beta) * σ_op ^ 2 + cfg.eps) +
        (cfg.beta ^ t * (1 - cfg.beta)) * (D ω) ^ 2 := by simp only [A, B, pow_succ]
    have htilde_eq : gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op (k - t) ω i j + cfg.eps =
        cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - t - 1) ω i j +
          (1 - cfg.beta) * ((D ω) ^ 2 + σ_op ^ 2) + cfg.eps := by rw [gsoapTildeV_apply]
    rw [← hAB_eq, ← htilde_eq] at hB_bound
    exact (hjω'.trans (Real.sqrt_le_sqrt h_inner_le)).trans (by linarith)
  simp_rw [h_inside_eq]
  have hint_mono : ∫ ω, μ[fun ω' ↦ Real.sqrt (C ω' + Y ω') | ℱ (k - t - 1)] ω ∂μ ≤
      ∫ ω, (Real.sqrt (A ω) + Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) * ((D ω) ^ 2 /
        Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op (k - t) ω i j + cfg.eps))) ∂μ :=
    integral_mono_ae integrable_condExp
      (hsqrt_A_int.add (hratio_int.const_mul (Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta)))) h_ce_le
  rw [integral_condExp hm,
    integral_add hsqrt_A_int (hratio_int.const_mul (Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta))),
    integral_const_mul] at hint_mono
  exact hint_mono

private lemma integrable_gsoapG_of_sq [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (s : ℕ)
    (hG_meas : StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (hGradX : StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
      gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ) :
    Integrable (gsoapG cfg X₁ gradOracle P Q s) μ := by
  have hGs0 : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q s) μ :=
    (hG_meas.mono (ℱ.le s)).aestronglyMeasurable
  have hGradX0 : AEStronglyMeasurable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)) μ :=
    (hGradX.mono (ℱ.le (s - 1))).aestronglyMeasurable
  have hGrad_int := integrable_matrix_of_norm_sq_le hGradX0
    (fun ω ↦ (opNorm_eq_norm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))).symm ▸
      opNorm_le_frobeniusNorm _) hGradX_sq
  have hDiff_int := integrable_matrix_of_norm_sq_le (hGs0.sub hGradX0)
    (fun ω ↦ (opNorm_eq_norm _).symm.le) hNoise_sq
  simpa only [sub_add_cancel] using hDiff_int.add hGrad_int

private lemma integrable_gsoapV_of_range [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℕ)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < K, StronglyMeasurable[ℱ s] (Q s))
    (hG_meas : ∀ s, 1 ≤ s → s ≤ K → StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (hGradX : ∀ s, 1 ≤ s → s ≤ K →
      StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ) :
    ∀ r ≤ K, ∀ i j, Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q r ω i j) μ :=
  fun r hr i j ↦ integrable_gsoapV_apply cfg X₁ gradOracle P Q gradF r
    (fun s hs ↦ hP s (hs.trans_le hr)) (fun s hs ↦ hQ s (hs.trans_le hr))
    (fun s hs1 hs2 ↦ hGradX s hs1 (hs2.trans hr))
    (fun s hs1 hs2 ↦ integrable_gsoapG_of_sq cfg X₁ gradOracle P Q gradF s
      (hG_meas s hs1 (hs2.trans hr)) (hGradX s hs1 (hs2.trans hr))
      (hGradX_sq s hs1 (hs2.trans hr)) (hNoise_sq s hs1 (hs2.trans hr)))
    (fun s hs1 hs2 ↦ hGradX_sq s hs1 (hs2.trans hr))
    (fun s hs1 hs2 ↦ hNoise_sq s hs1 (hs2.trans hr)) i j

/-- Entrywise unrolled bound for the second-moment lemma:
for `1 ≤ k`, `0 ≤ cfg.beta < 1`, and `0 < cfg.eps`,
`∫ ω, Real.sqrt (gsoapTildeV ... k ω i j + cfg.eps) ∂μ ≤ Real.sqrt (σ_op ^ 2 + cfg.eps) +`
`∑ t ∈ Finset.Icc 1 k, Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) *`
`∫ ω, ((P (t - 1) ω)ᵀ * gradF (gsoapX ... t ω) * Q (t - 1) ω) i j ^ 2 /`
`Real.sqrt (gsoapTildeV ... t ω i j + cfg.eps) ∂μ`. -/
theorem gsoap_second_moment_entry_le [IsProbabilityMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) (j : Fin n)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1) (heps : 0 < cfg.eps)
    (hP : ∀ s < k, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < k, StronglyMeasurable[ℱ s] (Q s))
    (hG_meas : ∀ s, 1 ≤ s → s ≤ k → StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (hGradX : ∀ s, 1 ≤ s → s ≤ k →
      StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : ∀ s, 1 ≤ s → s ≤ k →
      Integrable (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : ∀ s, 1 ≤ s → s ≤ k →
      Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ k →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVar : ∀ s, 1 ≤ s → s ≤ k →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
        fun _ ↦ σ_op ^ 2) :
    ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
      Real.sqrt (σ_op ^ 2 + cfg.eps) +
        ∑ t ∈ Finset.Icc 1 k,
          Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) *
            ∫ ω, ((P (t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
              gradF (gsoapX cfg X₁ gradOracle P Q t ω) *
              (Q (t - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
              Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op t ω i j + cfg.eps) ∂μ := by
  have hG_int : ∀ s, 1 ≤ s → s ≤ k → Integrable (gsoapG cfg X₁ gradOracle P Q s) μ :=
    fun s hs1 hs2 ↦ integrable_gsoapG_of_sq cfg X₁ gradOracle P Q gradF s
      (hG_meas s hs1 hs2) (hGradX s hs1 hs2) (hGradX_sq s hs1 hs2) (hNoise_sq s hs1 hs2)
  have hV_meas_all : ∀ r ≤ k,
      StronglyMeasurable[ℱ r] (fun ω ↦ gsoapV cfg X₁ gradOracle P Q r ω i j) :=
    fun r hr ↦ stronglyMeasurable_gsoapV_apply cfg X₁ gradOracle P Q r
      (fun s hs ↦ hP s (hs.trans_le hr)) (fun s hs ↦ hQ s (hs.trans_le hr))
      (fun s hs1 hs2 ↦ hG_meas s hs1 (hs2.trans hr)) i j
  have hV_int_all := integrable_gsoapV_of_range cfg X₁ gradOracle P Q gradF k
    hP hQ hG_meas hGradX hGradX_sq hNoise_sq
  let ratioInt : ℕ → ℝ := fun s ↦
    ∫ ω, ((P (s - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * gradF (gsoapX cfg X₁ gradOracle P Q s ω) *
      (Q (s - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
      Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op s ω i j + cfg.eps) ∂μ
  have h_unroll : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
        ∫ ω, Real.sqrt (cfg.beta ^ r * gsoapV cfg X₁ gradOracle P Q (k - r) ω i j +
            (1 - cfg.beta ^ r) * σ_op ^ 2 + cfg.eps) ∂μ +
          ∑ t ∈ Finset.range r,
            Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) * ratioInt (k - t) := by
    intro r hr1 hrk
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero,
          Real.sqrt_one, one_mul, Nat.sub_zero]
        exact sqrt_gsoapTildeV_one_step cfg X₁ gradOracle P Q gradF σ_op k i j hbeta0 hbeta1 heps
          (hV_int_all (k - 1) (Nat.sub_le k 1) i j) (hP (k - 1) (Nat.sub_lt hk one_pos))
          (hQ (k - 1) (Nat.sub_lt hk one_pos)) (hGradX k hk le_rfl) (hGradX_sq k hk le_rfl)
      · have hkt : 1 ≤ k - r := by omega
        have hkt_le : k - r ≤ k := Nat.sub_le k r
        have hkt_lt : k - r - 1 < k := by omega
        have h_one := gsoap_second_moment_one_step cfg X₁ gradOracle P Q gradF σ_op k r i j
          hbeta0 hbeta1 heps hkt (hV_meas_all (k - r - 1) (Nat.sub_le k (r + 1)))
          (hV_int_all (k - r - 1) (Nat.sub_le k (r + 1)) i j) (hP (k - r - 1) hkt_lt)
          (hQ (k - r - 1) hkt_lt) (hGradX (k - r) hkt hkt_le) (hG_int (k - r) hkt hkt_le)
          (hGradX_sq (k - r) hkt hkt_le) (hNoise_sq (k - r) hkt hkt_le)
          (hUnbiased (k - r) hkt hkt_le) (hVar (k - r) hkt hkt_le)
        have ih' := ih hr_pos ((Nat.le_succ r).trans hrk)
        rw [Finset.sum_range_succ, ← Nat.sub_sub k r 1]; exact ih'.trans (by linarith)
  have hk_bound := h_unroll k hk le_rfl
  have h0_term : ∫ ω, Real.sqrt (cfg.beta ^ k * gsoapV cfg X₁ gradOracle P Q (k - k) ω i j +
      (1 - cfg.beta ^ k) * σ_op ^ 2 + cfg.eps) ∂μ ≤ Real.sqrt (σ_op ^ 2 + cfg.eps) := by
    simp only [Nat.sub_self, gsoapV_zero, Matrix.zero_apply, mul_zero, zero_add,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine Real.sqrt_le_sqrt ?_; have hbk_nn : 0 ≤ cfg.beta ^ k := pow_nonneg hbeta0 k
    nlinarith [sq_nonneg σ_op]
  have hsum_eq : ∑ t ∈ Finset.range k,
      Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) * ratioInt (k - t) =
      ∑ t ∈ Finset.Icc 1 k, Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * ratioInt t := by
    rw [← Finset.sum_range_reflect (fun t ↦ Real.sqrt (cfg.beta ^ t) * (1 - cfg.beta) *
      ratioInt (k - t)) k]
    have h_range_congr : ∑ x ∈ Finset.range k,
        Real.sqrt (cfg.beta ^ (k - 1 - x)) * (1 - cfg.beta) * ratioInt (k - (k - 1 - x)) =
        ∑ x ∈ Finset.range k,
          Real.sqrt (cfg.beta ^ (k - (x + 1))) * (1 - cfg.beta) * ratioInt (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mem_range] at hx
      have h1 : k - (k - 1 - x) = x + 1 := by omega
      have h2 : k - 1 - x = k - (x + 1) := by omega
      rw [h1, h2]
    rw [h_range_congr, ← Finset.Ico_succ_right_eq_Icc 1 k, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, add_comm 1]
  linarith [h0_term, hsum_eq]

/-- Second-moment sum lemma in total-expectation (`∫ ω, ... ∂μ`) form:
for `0 ≤ cfg.beta < 1` and `0 < cfg.eps`,
`∑ k ∈ Finset.Icc 1 K, ∑ i, ∑ j, ∫ ω, Real.sqrt (gsoapTildeV ... k ω i j + cfg.eps) ∂μ ≤`
`K * m * n * Real.sqrt (σ_op ^ 2 + cfg.eps) +`
`2 * ∑ t ∈ Finset.Icc 1 K, ∫ ω, (frobeniusNorm (entryDiv (P_{t-1}ᵀ ∇f(X_t) Q_{t-1})`
`(entryFourthRoot (entryAddConst Ṽ_t ε)))) ^ 2 ∂μ`. -/
theorem gsoap_second_moment_integral_sum_le [IsProbabilityMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ) (K : ℕ)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1) (heps : 0 < cfg.eps)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < K, StronglyMeasurable[ℱ s] (Q s))
    (hG_meas : ∀ s, 1 ≤ s → s ≤ K → StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (hGradX : ∀ s, 1 ≤ s → s ≤ K →
      StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVar : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
        fun _ ↦ σ_op ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
      ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
      (K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) +
        2 * ∑ t ∈ Finset.Icc 1 K, ∫ ω, (frobeniusNorm (entryDiv
          ((P (t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q t ω) *
            (Q (t - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op t ω) cfg.eps)))) ^ 2 ∂μ := by
  let f : ℕ → Fin m → Fin n → Ω → ℝ := fun t i j ω ↦
    ((P (t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q t ω) *
      (Q (t - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 /
      Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op t ω i j + cfg.eps)
  let stepFrobInt : ℕ → ℝ := fun t ↦
    ∫ ω, (frobeniusNorm (entryDiv
      ((P (t - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q t ω) *
        (Q (t - 1) ω : Matrix (Fin n) (Fin n) ℝ))
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op t ω) cfg.eps)))) ^ 2 ∂μ
  have hV_int_all := integrable_gsoapV_of_range cfg X₁ gradOracle P Q gradF K
    hP hQ hG_meas hGradX hGradX_sq hNoise_sq
  have hratio_int : ∀ t, 1 ≤ t → t ≤ K → ∀ i j, Integrable (f t i j) μ :=
    fun t ht1 htK i j ↦ integrable_projGrad_ratio cfg X₁ gradOracle P Q gradF σ_op t i j
      hbeta0 hbeta1.le heps (hV_int_all (t - 1) ((Nat.sub_le t 1).trans htK) i j)
      (hP (t - 1) (by omega)) (hQ (t - 1) (by omega)) (hGradX t ht1 htK) (hGradX_sq t ht1 htK)
  have hstep_sum_eq : ∀ t, 1 ≤ t → t ≤ K →
      ∑ i : Fin m, ∑ j : Fin n, ∫ ω, f t i j ω ∂μ = stepFrobInt t := by
    intro t ht1 htK; dsimp only [stepFrobInt]
    simp_rw [frobeniusNorm_sq_entryDiv_fourthRoot_addConst]
    have h_sum_j_int : ∀ i : Fin m, Integrable (fun ω ↦ ∑ j : Fin n, f t i j ω) μ := by
      intro i; rw [← Finset.sum_fn]
      exact integrable_finsetSum' Finset.univ fun j _ ↦ hratio_int t ht1 htK i j
    have h_inner : ∀ i : Fin m,
        (∫ ω, ∑ j : Fin n, f t i j ω ∂μ) = ∑ j : Fin n, ∫ ω, f t i j ω ∂μ :=
      fun i ↦ by simpa only [Finset.sum_apply] using
        integral_finsetSum Finset.univ fun j _ ↦ hratio_int t ht1 htK i j
    have h_outer :
        (∫ ω, ∑ i : Fin m, ∑ j : Fin n, f t i j ω ∂μ) =
        ∑ i : Fin m, ∫ ω, ∑ j : Fin n, f t i j ω ∂μ := by
      simpa only [Finset.sum_apply] using integral_finsetSum Finset.univ fun i _ ↦ h_sum_j_int i
    rw [h_outer]; exact Finset.sum_congr rfl fun i _ ↦ (h_inner i).symm
  have hk_entry : ∀ k ∈ Finset.Icc 1 K, ∀ i j,
      ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
        Real.sqrt (σ_op ^ 2 + cfg.eps) +
          ∑ t ∈ Finset.Icc 1 k, Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) *
            ∫ ω, f t i j ω ∂μ := by
    intro k hk i j; rw [Finset.mem_Icc] at hk
    exact gsoap_second_moment_entry_le cfg X₁ gradOracle P Q gradF σ_op hk.1 i j
      hbeta0 hbeta1 heps (fun s hs ↦ hP s (hs.trans_le hk.2)) (fun s hs ↦ hQ s (hs.trans_le hk.2))
      (fun s hs1 hs2 ↦ hG_meas s hs1 (hs2.trans hk.2))
      (fun s hs1 hs2 ↦ hGradX s hs1 (hs2.trans hk.2))
      (fun s hs1 hs2 ↦ hGradX_sq s hs1 (hs2.trans hk.2))
      (fun s hs1 hs2 ↦ hNoise_sq s hs1 (hs2.trans hk.2))
      (fun s hs1 hs2 ↦ hUnbiased s hs1 (hs2.trans hk.2))
      (fun s hs1 hs2 ↦ hVar s hs1 (hs2.trans hk.2))
  have h_sum1 : ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
      ∫ ω, Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) ∂μ ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
        (Real.sqrt (σ_op ^ 2 + cfg.eps) +
          ∑ t ∈ Finset.Icc 1 k, Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) *
            ∫ ω, f t i j ω ∂μ) :=
    Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hk_entry k hk i j
  have h_const_sum : ∑ _k ∈ Finset.Icc 1 K, ∑ _i : Fin m, ∑ _j : Fin n,
      Real.sqrt (σ_op ^ 2 + cfg.eps) =
      (K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) := by
    simp [Finset.sum_const, Nat.card_Icc, mul_assoc]
  have h_swap_ij : ∀ k ∈ Finset.Icc 1 K,
      ∑ i : Fin m, ∑ j : Fin n, ∑ t ∈ Finset.Icc 1 k,
        Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * ∫ ω, f t i j ω ∂μ =
      ∑ t ∈ Finset.Icc 1 k, Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * stepFrobInt t := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have h1 : ∀ i : Fin m, ∑ j : Fin n, ∑ t ∈ Finset.Icc 1 k,
        Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * ∫ ω, f t i j ω ∂μ =
      ∑ t ∈ Finset.Icc 1 k, ∑ j : Fin n,
        Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * ∫ ω, f t i j ω ∂μ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht; simp_rw [← Finset.mul_sum]
    rw [hstep_sum_eq t ht.1 (ht.2.trans hk.2)]
  have h_swap_kt : ∑ k ∈ Finset.Icc 1 K, ∑ t ∈ Finset.Icc 1 k,
      Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * stepFrobInt t =
      ∑ t ∈ Finset.Icc 1 K, (∑ k ∈ Finset.Icc t K, Real.sqrt (cfg.beta ^ (k - t))) *
        (1 - cfg.beta) * stepFrobInt t := by
    rw [sum_Icc_Icc_comm K
      fun k t ↦ Real.sqrt (cfg.beta ^ (k - t)) * (1 - cfg.beta) * stepFrobInt t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; simp_rw [← Finset.sum_mul]
  have h_double_le : ∑ t ∈ Finset.Icc 1 K,
      (∑ k ∈ Finset.Icc t K, Real.sqrt (cfg.beta ^ (k - t))) * (1 - cfg.beta) * stepFrobInt t ≤
      2 * ∑ t ∈ Finset.Icc 1 K, stepFrobInt t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
      (sum_Icc_sqrt_pow_mul_one_sub_le hbeta0 hbeta1 t K) (integral_nonneg fun ω ↦ sq_nonneg _)
  simp_rw [Finset.sum_add_distrib, h_const_sum] at h_sum1
  have h_second_eq := (Finset.sum_congr rfl h_swap_ij).trans h_swap_kt
  linarith

/-- Second-moment sum lemma in iterated conditional-expectation form:
`∑ k ∈ Finset.Icc 1 K, ∑ i, ∑ j,`
`∫ ω, (μ[fun ω' ↦ Real.sqrt (gsoapTildeV ... k ω' i j + cfg.eps) | ℱ (k - 1)]) ω ∂μ ≤`
`K * m * n * Real.sqrt (σ_op ^ 2 + cfg.eps) + 2 * ∑ t ∈ Finset.Icc 1 K,`
`∫ ω, (μ[fun ω' ↦ (frobeniusNorm (entryDiv (P_{t-1}ᵀ ∇f(X_t) Q_{t-1})`
`(entryFourthRoot (entryAddConst Ṽ_t ε)))) ^ 2 | ℱ (t - 1)]) ω ∂μ`. -/
theorem gsoap_second_moment_sum_le [IsProbabilityMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ) (K : ℕ)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta < 1) (heps : 0 < cfg.eps)
    (hP : ∀ s < K, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < K, StronglyMeasurable[ℱ s] (Q s))
    (hG_meas : ∀ s, 1 ≤ s → s ≤ K → StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (hGradX : ∀ s, 1 ≤ s → s ≤ K →
      StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hGradX_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : ∀ s, 1 ≤ s → s ≤ K →
      Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hUnbiased : ∀ s, 1 ≤ s → s ≤ K →
      μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω))
    (hVar : ∀ s, 1 ≤ s → s ≤ K →
      μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
        fun _ ↦ σ_op ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m, ∑ j : Fin n,
      ∫ ω, (μ[fun ω' ↦ Real.sqrt
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω' i j + cfg.eps) | ℱ (k - 1)]) ω ∂μ ≤
      (K : ℝ) * (m : ℝ) * (n : ℝ) * Real.sqrt (σ_op ^ 2 + cfg.eps) +
        2 * ∑ t ∈ Finset.Icc 1 K, ∫ ω, (μ[fun ω' ↦ (frobeniusNorm (entryDiv
          ((P (t - 1) ω' : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q t ω') *
            (Q (t - 1) ω' : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst
            (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op t ω') cfg.eps)))) ^ 2 |
          ℱ (t - 1)]) ω ∂μ := by
  simp_rw [integral_condExp (ℱ.le _)]
  exact gsoap_second_moment_integral_sum_le cfg X₁ gradOracle P Q gradF σ_op K
    hbeta0 hbeta1 heps hP hQ hG_meas hGradX hGradX_sq hNoise_sq hUnbiased hVar

end SecondMomentSum

end Papers.arxiv_2604_21616

end
