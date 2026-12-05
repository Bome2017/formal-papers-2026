module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.GaussianVariance
public import Papers.arxiv_2605_23362.GaussianKnownUpper

import Mathlib.Analysis.Asymptotics.Ring

/-!
# Est-IVWE-Gaussian Error Rate

Theorem F.4 (`906Gaussian.tex`, Appendix F.1; proof in `907Proof-Gaussian.tex`, Appendix G.1) for
Algorithm 2 (`estIvweGaussianAlgorithm`), reusing Phase-I Gaussian sample-variance concentration
(`GaussianVariance.lean`), known-variance Gaussian tail bounds (`GaussianKnownUpper.lean`), and
the two-phase trajectory disintegration (`TwoPhase.lean`).

## Source correspondence

- `906Gaussian.tex`, `907Proof-Gaussian.tex`: `estIvweGaussian_budgetEfficient_explicit`,
  `estIvweGaussian_budgetEfficient`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal NNReal

private lemma estIvweGaussian_error_algebra {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {σ σ_hat : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {B B' η L U : ℝ}
    (hB : 0 < B) (hB' : 0 < B') (hB'_le : B' ≤ B) (hB_half : B - B' ≤ B / 2)
    (hσ : ∀ k j, 0 < σ k j) (hσ_hat : ∀ k j, 0 < σ_hat k j) (hc : ∀ j, 0 < c j)
    (hL : 0 < L) (hU : 0 < U)
    (hlow : ∀ k j, (σ_hat k j) ^ 2 / U ≤ (σ k j) ^ 2)
    (hhigh : ∀ k j, (σ k j) ^ 2 ≤ (σ_hat k j) ^ 2 / L)
    (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hfloor : ∀ k : Fin K,
      (1 - η) * (B' * oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
          c (optimalJudge σ_hat c k)) ≤
        (phaseTwoPulls p c B' σ_hat k (optimalJudge σ_hat c k) : ℝ)) :
    let N₂ := phaseTwoPulls p c B' σ_hat
    ‖WithLp.toLp p (fun k : Fin K ↦
        (σ k (optimalJudge σ_hat c k)) / √(N₂ k (optimalJudge σ_hat c k) : ℝ))‖ ≤
      (1 + η) * (1 + (B - B') / B) * √((U / L) * optimalAllocObj p σ c / B) := by
  intro N₂
  have hp1 : 1 ≤ p := Fact.out
  let α : ℝ := allocExp p
  let jhat : Fin K → Fin J := optimalJudge σ_hat c
  let mhat : Fin K → ℝ := minCostVar σ_hat c
  let m : Fin K → ℝ := minCostVar σ c
  have hmhat_pos : ∀ k, 0 < mhat k := minCostVar_pos hσ_hat hc
  have hm_pos : ∀ k, 0 < m k := minCostVar_pos hσ hc
  let Shat : ℝ := ∑ k : Fin K, (mhat k) ^ α
  let S : ℝ := ∑ k : Fin K, (m k) ^ α
  have hShat_pos : 0 < Shat :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hmhat_pos k) α) Finset.univ_nonempty
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hm_pos k) α) Finset.univ_nonempty
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have hB'_inv : 1 / √B' ≤ (1 + (B - B') / B) / √B := by
    have h2 := rpow_neg_half_one_sub_le (x := (B - B') / B)
      ⟨div_nonneg (by linarith) hB.le, (div_le_iff₀ hB).mpr (by linarith)⟩
    rw [show 1 - (B - B') / B = B' / B by field_simp [hB.ne']; ring,
      Real.div_rpow hB'.le hB.le, Real.rpow_neg hB'.le, Real.rpow_neg hB.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h2
    have h3 : (√B')⁻¹ / (√B)⁻¹ = √B / √B' := by
      field_simp [(Real.sqrt_pos.mpr hB').ne', (Real.sqrt_pos.mpr hB).ne']
    rw [h3, div_le_iff₀ (Real.sqrt_pos.mpr hB')] at h2
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hB') (Real.sqrt_pos.mpr hB)]; linarith
  have hcoord : ∀ k : Fin K,
      |σ k (jhat k) / √(N₂ k (jhat k) : ℝ)| ≤
        ((1 + η) / √(B' * L)) * √Shat * (mhat k) ^ ((1 - α) / 2) := fun k ↦ by
    have hω_pos : 0 < oracleAlloc p σ_hat c k (jhat k) := by
      simp only [oracleAlloc_apply, jhat, ↓reduceIte]
      exact div_pos (Real.rpow_pos_of_pos (hmhat_pos k) α) hShat_pos
    rw [abs_of_nonneg (div_nonneg (hσ k (jhat k)).le (Real.sqrt_nonneg _))]
    have hN_sqrt : √(1 - η) * √(B' * oracleAlloc p σ_hat c k (jhat k) / c (jhat k)) ≤
        √(N₂ k (jhat k) : ℝ) := by
      rw [← Real.sqrt_mul h1η.le]; exact Real.sqrt_le_sqrt (hfloor k)
    have hσ_le : σ k (jhat k) ≤ σ_hat k (jhat k) / √L := by
      have := Real.sqrt_le_sqrt (hhigh k (jhat k))
      rwa [Real.sqrt_sq (hσ k (jhat k)).le, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (hσ_hat k (jhat k)).le] at this
    have h_ratio : σ_hat k (jhat k) / √(B' * oracleAlloc p σ_hat c k (jhat k) / c (jhat k)) =
        (1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2) := by
      rw [show oracleAlloc p σ_hat c k (jhat k) = (mhat k) ^ α / Shat by
        simp [oracleAlloc_apply, jhat, mhat, Shat, α]]
      have hrad : B' * ((mhat k) ^ α / Shat) / c (jhat k) =
          (B' / Shat) * (σ_hat k (jhat k)) ^ 2 * (mhat k) ^ (α - 1) := by
        rw [Real.rpow_sub (hmhat_pos k), Real.rpow_one]
        dsimp only [mhat, jhat]; rw [minCostVar_def]
        have hσ2_ne : (σ_hat k (optimalJudge σ_hat c k)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (hσ_hat k (optimalJudge σ_hat c k)).ne'
        have hm_ne :
            (c (optimalJudge σ_hat c k) * (σ_hat k (optimalJudge σ_hat c k)) ^ 2) ^ α ≠ 0 :=
          (Real.rpow_pos_of_pos (mul_pos (hc _) (sq_pos_of_pos (hσ_hat k _))) α).ne'
        field_simp [hShat_pos.ne', (hc (optimalJudge σ_hat c k)).ne',
          (hσ_hat k (optimalJudge σ_hat c k)).ne', hσ2_ne, hm_ne]
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_div hB'.le, Real.sqrt_sq (hσ_hat k (jhat k)).le, Real.sqrt_eq_rpow]
      simp_rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (hmhat_pos k).le]
      have hinv : ((mhat k) ^ ((α - 1) * (1 / 2)))⁻¹ = (mhat k) ^ ((1 - α) / 2) := by
        rw [← Real.rpow_neg (hmhat_pos k).le]; congr 1; ring
      have hne1 : B' ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB' _).ne'
      have hne2 : Shat ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hShat_pos _).ne'
      have hne3 : σ_hat k (jhat k) ≠ 0 := (hσ_hat k (jhat k)).ne'
      have hne4 : (mhat k) ^ ((α - 1) * (1 / 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos (hmhat_pos k) _).ne'
      rw [← hinv]; field_simp [hne1, hne2, hne3, hne4]
    have hη_sqrt : (√(1 - η))⁻¹ ≤ 1 + η := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1η.le]; exact rpow_neg_half_one_sub_le hη
    have hrad_pos : 0 < B' * oracleAlloc p σ_hat c k (jhat k) / c (jhat k) :=
      div_pos (mul_pos hB' hω_pos) (hc (jhat k))
    have hfactor_nn : 0 ≤ (1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2) :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (hmhat_pos k).le _)
    calc σ k (jhat k) / √(N₂ k (jhat k) : ℝ)
        ≤ (σ_hat k (jhat k) / √L) /
            (√(1 - η) * √(B' * oracleAlloc p σ_hat c k (jhat k) / c (jhat k))) :=
          div_le_div₀ (div_nonneg (hσ_hat k (jhat k)).le (Real.sqrt_nonneg L)) hσ_le
            (mul_pos (Real.sqrt_pos.mpr h1η) (Real.sqrt_pos.mpr hrad_pos)) hN_sqrt
      _ = (√(1 - η))⁻¹ * (√L)⁻¹ * ((1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2)) := by
          rw [← h_ratio]; ring
      _ ≤ (1 + η) * (√L)⁻¹ * ((1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_sqrt (by positivity))
            hfactor_nn
      _ = ((1 + η) / √(B' * L)) * √Shat * (mhat k) ^ ((1 - α) / 2) := by
          rw [Real.sqrt_mul hB'.le]; ring
  have hShat_le : Shat ^ (1 / (2 * α)) ≤ √U * S ^ (1 / (2 * α)) := by
    have hα_pos : 0 < α := allocExp_pos hp1
    have hmhat_le : ∀ k : Fin K, mhat k ≤ U * m k := fun k ↦ by
      have hUσ : (σ_hat k (optimalJudge σ c k)) ^ 2 ≤ U * (σ k (optimalJudge σ c k)) ^ 2 := by
        linarith [(div_le_iff₀ hU).mp (hlow k (optimalJudge σ c k))]
      calc mhat k ≤ c (optimalJudge σ c k) * (σ_hat k (optimalJudge σ c k)) ^ 2 :=
            minCostVar_le σ_hat c k (optimalJudge σ c k)
        _ ≤ c (optimalJudge σ c k) * (U * (σ k (optimalJudge σ c k)) ^ 2) :=
            mul_le_mul_of_nonneg_left hUσ (hc _).le
        _ = U * m k := by simp only [m, minCostVar_def]; ring
    have hsum_le : Shat ≤ U ^ α * S := by
      calc Shat ≤ ∑ k : Fin K, (U * m k) ^ α :=
            Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (hmhat_pos k).le (hmhat_le k) hα_pos.le
        _ = U ^ α * S := by simp_rw [Real.mul_rpow hU.le (hm_pos _).le, ← Finset.mul_sum]; rfl
    calc Shat ^ (1 / (2 * α))
        ≤ (U ^ α * S) ^ (1 / (2 * α)) := Real.rpow_le_rpow hShat_pos.le hsum_le (by positivity)
      _ = (U ^ α) ^ (1 / (2 * α)) * S ^ (1 / (2 * α)) :=
          Real.mul_rpow (Real.rpow_nonneg hU.le _) hS_pos.le
      _ = √U * S ^ (1 / (2 * α)) := by
          rw [← Real.rpow_mul hU.le, Real.sqrt_eq_rpow]; congr 2; field_simp [hα_pos.ne']
  have hnorm_mhat : √Shat * ‖WithLp.toLp p (fun k : Fin K ↦ (mhat k) ^ ((1 - α) / 2))‖ =
      Shat ^ (1 / (2 * α)) := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · have hα1 : α = 1 := by simp [α]
      rw [show (fun k : Fin K ↦ (mhat k) ^ ((1 - α) / 2)) = fun _ ↦ 1 from
          funext fun _ ↦ by simp [hα1], PiLp.norm_eq_ciSup,
        show (⨆ _ : Fin K, ‖(1 : ℝ)‖) = 1 by simp, mul_one, Real.sqrt_eq_rpow, hα1]
      norm_num
    · have hr_pos : 0 < p.toReal := zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp hp1)
      have hα_eq : α = p.toReal / (p.toReal + 2) := allocExp_of_ne_top hp
      rw [PiLp.norm_eq_sum hr_pos]
      have hsum_eq : (∑ k : Fin K, ‖(mhat k) ^ ((1 - α) / 2)‖ ^ p.toReal) = Shat :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hmhat_pos k).le _),
            ← Real.rpow_mul (hmhat_pos k).le]
          congr 1; rw [hα_eq]; field_simp [(by positivity : p.toReal + 2 ≠ 0)]; ring
      rw [hsum_eq, Real.sqrt_eq_rpow, ← Real.rpow_add hShat_pos]
      congr 1
      rw [hα_eq, show (1 / 2 : ℝ) + 1 / p.toReal = 1 / (2 * (p.toReal / (p.toReal + 2))) by
        field_simp [hr_pos.ne', (by positivity : p.toReal + 2 ≠ 0)]]
  have hS_opt : S ^ (1 / (2 * α)) = √(optimalAllocObj p σ c) := by
    rw [optimalAllocObj_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hS_pos.le]; congr 1; dsimp [α]; ring
  have hopt_nn : 0 ≤ optimalAllocObj p σ c := by
    rw [optimalAllocObj_def]; exact Real.rpow_nonneg hS_pos.le _
  have h1η_nn : 0 ≤ 1 + η := by linarith [hη.1]
  calc ‖WithLp.toLp p (fun k : Fin K ↦ σ k (jhat k) / √(N₂ k (jhat k) : ℝ))‖
      ≤ ‖WithLp.toLp p (fun k : Fin K ↦
          (((1 + η) / √(B' * L)) * √Shat) * (mhat k) ^ ((1 - α) / 2))‖ := piLp_norm_mono hcoord
    _ = ((1 + η) / √(B' * L)) * Shat ^ (1 / (2 * α)) := by
        rw [piLp_norm_const_mul (by positivity), mul_assoc, hnorm_mhat]
    _ ≤ ((1 + η) / √(B' * L)) * (√U * S ^ (1 / (2 * α))) :=
        mul_le_mul_of_nonneg_left hShat_le (by positivity)
    _ = (1 + η) * (1 / √B') * ((√U / √L) * √(optimalAllocObj p σ c)) := by
        rw [hS_opt, Real.sqrt_mul hB'.le]; ring
    _ ≤ (1 + η) * ((1 + (B - B') / B) / √B) * ((√U / √L) * √(optimalAllocObj p σ c)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB'_inv h1η_nn) (by positivity)
    _ = (1 + η) * (1 + (B - B') / B) * √((U / L) * optimalAllocObj p σ c / B) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div hU.le]; ring

private noncomputable def estIvweGaussianEstFn {K J N₀ T₂ : ℕ}
    (h : Hist K J (K * J * N₀ + T₂)) : Fin K → ℝ :=
  histIvweEstimator (fun k j ↦ if phaseOneStdDev h k j = 0 then 1 else phaseOneStdDev h k j)
    (phaseTwoHist h)

private lemma measurable_estIvweGaussianEstFn {K J N₀ T₂ : ℕ} :
    Measurable (@estIvweGaussianEstFn K J N₀ T₂) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun h : Hist K J (K * J * N₀ + T₂) ↦ estIvweGaussianEstFn h k) =
      fun h ↦
        (∑ j : Fin J, (pullCount (phaseTwoHist h) k j : ℝ) /
          (if phaseOneStdDev h k j = 0 then (1 : ℝ) else phaseOneStdDev h k j) ^ 2)⁻¹ *
        ∑ j : Fin J, (pullCount (phaseTwoHist h) k j : ℝ) * histPairMean (phaseTwoHist h) k j /
          (if phaseOneStdDev h k j = 0 then (1 : ℝ) else phaseOneStdDev h k j) ^ 2 := by
    funext h; dsimp only [estIvweGaussianEstFn]; rw [histIvweEstimator_apply, ivweCombine_def]
  rw [heq]
  have hσm : ∀ j, Measurable fun h : Hist K J (K * J * N₀ + T₂) ↦
      if phaseOneStdDev h k j = 0 then (1 : ℝ) else phaseOneStdDev h k j := fun j ↦
    Measurable.ite ((measurable_phaseOneStdDev k j) (MeasurableSet.singleton 0))
      measurable_const (measurable_phaseOneStdDev k j)
  refine Measurable.mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_from_top.comp ((measurable_pullCount k j).comp measurable_phaseTwoHist))).div
        ((hσm j).pow_const 2)).inv
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_from_top.comp ((measurable_pullCount k j).comp measurable_phaseTwoHist))).mul
        ((measurable_histPairMean k j).comp measurable_phaseTwoHist)).div ((hσm j).pow_const 2))

private lemma measurableSet_phaseOneSandwich {K J N₀ : ℕ} (σ : Fin K → Fin J → ℝ) (U L : ℝ) :
    MeasurableSet {h₁ : Hist K J (K * J * N₀) | ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L} := by
  rw [show {h₁ : Hist K J (K * J * N₀) | ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L} =
      ⋂ k : Fin K, ⋂ j : Fin J,
        ({h₁ | (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2} ∩
          {h₁ | (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L}) by
    ext h₁; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
  have hm : Measurable fun h₁ : Hist K J (K * J * N₀) ↦ prefixPhaseOneStdDev le_rfl h₁ k j :=
    (measurable_pi_apply j).comp
      ((measurable_pi_apply k).comp (measurable_prefixPhaseOneStdDev le_rfl))
  exact (measurableSet_le ((hm.pow_const 2).div_const U) measurable_const).inter
    (measurableSet_le measurable_const ((hm.pow_const 2).div_const L))

private lemma estIvweGaussian_phaseOne_good_compl_le {K J N₀ : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} (c : Fin J → ℝ) {B δ ε₀ U L : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j)
    (h4ε₀_lt : 4 * ε₀ < (N₀ : ℝ) - 1) (hε₀_eq : ε₀ = Real.log (4 * (K : ℝ) * (J : ℝ) / δ))
    (hU : U = 1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1))
    (hL : L = 1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1))) :
    let T₁ := K * J * N₀
    let μ₁ := trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
      (gaussianScoreEnv s σ) T₁ le_rfl
    let G₁ : Set (Hist K J T₁) := {h₁ | ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L}
    μ₁ G₁ᶜ ≤ ENNReal.ofReal (δ / 2) := by
  intro T₁ μ₁ G₁
  have hlog : Real.log (2 * (K : ℝ) * (J : ℝ) / (δ / 2)) = ε₀ := by
    rw [hε₀_eq]; congr 1; ring
  have hconc := estIvweGaussian_phaseOne_variance_concentration p s c
    (B := B) (δ := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hσ (hlog ▸ h4ε₀_lt)
  simp only [hlog, ← hU, ← hL] at hconc
  let T₂ := phaseTwoHorizon K c B N₀
  let S_big : Set (Hist K J (T₁ + T₂)) := {h | ∀ k j,
    (phaseOneStdDev h k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧ (σ k j) ^ 2 ≤ (phaseOneStdDev h k j) ^ 2 / L}
  have hS_big_meas : MeasurableSet S_big := by
    rw [show S_big = ⋂ k : Fin K, ⋂ j : Fin J,
        ({h | (phaseOneStdDev h k j) ^ 2 / U ≤ (σ k j) ^ 2} ∩
          {h | (σ k j) ^ 2 ≤ (phaseOneStdDev h k j) ^ 2 / L}) by
      ext h; simp only [mem_iInter, mem_inter_iff, S_big]; rfl]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
      (measurableSet_le (((measurable_phaseOneStdDev k j).pow_const 2).div_const U)
        measurable_const).inter
      (measurableSet_le measurable_const
        (((measurable_phaseOneStdDev k j).pow_const 2).div_const L))
  have hG₁_meas : MeasurableSet G₁ := measurableSet_phaseOneSandwich σ U L
  have hpre : Function.uncurry (@joinHist K J T₁ T₂) ⁻¹' S_big = G₁ ×ˢ Set.univ := by
    ext ⟨h₁, h₂⟩
    simp only [mem_preimage, Function.uncurry, mem_prod, mem_univ, and_true, S_big, G₁,
      mem_ofPred_eq, phaseOneStdDev_joinHist]
  have htraj := trajMeasure_estIvweGaussianAlgorithm p c B N₀ (gaussianScoreEnv s σ)
  have hμ₁_eq :
      (trajMeasure (estIvweGaussianAlgorithm p c B N₀) (gaussianScoreEnv s σ)).real S_big =
        μ₁.real G₁ := by
    rw [htraj, map_measureReal_apply measurable_joinHist hS_big_meas, hpre,
      measureReal_def, Measure.compProd_apply_prod hG₁_meas MeasurableSet.univ]
    simp only [measure_univ, setLIntegral_one, ← measureReal_def]; rfl
  rw [show _ = (trajMeasure (estIvweGaussianAlgorithm p c B N₀) (gaussianScoreEnv s σ)).real S_big
    from rfl, hμ₁_eq] at hconc
  have hsum := measureReal_add_measureReal_compl hG₁_meas (μ := μ₁)
  rw [probReal_univ, measureReal_def, measureReal_def] at hsum
  rw [← ofReal_measureReal (measure_ne_top μ₁ G₁ᶜ), measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by rw [measureReal_def] at hconc; linarith)

private lemma estIvweGaussian_good_fiber_bad_le {K J N₀ : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {B B' δ η U L ε : ℝ} (hB : 0 < B) (hB' : 0 < B') (hB'_le : B' ≤ B) (hB_half : B - B' ≤ B / 2)
    (hB'_eq : B' = B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) (hδ : δ ∈ Ioo 0 1)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hL_pos : 0 < L) (hU_pos : 0 < U) (hκ_le : U / L ≤ 13 / 4)
    (hε_eq : ε = (1 + η) * (1 + (B - B') / B) *
      √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)))
    {h₁ : Hist K J (K * J * N₀)}
    (hh₁ : ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L)
    (hfl_k : ∀ k : Fin K,
      (1 - η) * (B' * oracleAlloc p (prefixPhaseOneStdDev le_rfl h₁) c k
            (optimalJudge (prefixPhaseOneStdDev le_rfl h₁) c k) /
          c (optimalJudge (prefixPhaseOneStdDev le_rfl h₁) c k)) ≤
        (phaseTwoPulls p c B' (prefixPhaseOneStdDev le_rfl h₁) k
          (optimalJudge (prefixPhaseOneStdDev le_rfl h₁) c k) : ℝ)) :
    let T₂ := phaseTwoHorizon K c B N₀
    let E : Set (Hist K J (K * J * N₀ + T₂)) :=
      {h | ‖WithLp.toLp p (estIvweGaussianEstFn h - s)‖ ≤ ε}
    twoPhaseKernel p c B N₀ id measurable_id (gaussianScoreEnv s σ) T₂ le_rfl h₁
        (Prod.mk h₁ ⁻¹' (Function.uncurry joinHist ⁻¹' Eᶜ)) ≤ ENNReal.ofReal (δ / 2) := by
  intro T₂ E
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hlog_pos : 0 < Real.log (4 * (K : ℝ) / δ) := log_mul_pos_of_Ioo (by norm_num) hδ
  let σ_hat := prefixPhaseOneStdDev le_rfl h₁
  let N₂ := phaseTwoPulls p c B' σ_hat
  let jhat := optimalJudge σ_hat c
  have hσ_hat_nn : ∀ k j, 0 ≤ σ_hat k j := fun _ _ ↦ by
    dsimp only [σ_hat]; rw [prefixPhaseOneStdDev_apply]; exact Real.sqrt_nonneg _
  have hσ_hat_pos : ∀ k j, 0 < σ_hat k j := fun k j ↦ by
    have hsq : 0 < (σ_hat k j) ^ 2 :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos (hσ k j)) hL_pos) ((le_div_iff₀ hL_pos).mp (hh₁ k j).2)
    exact lt_of_le_of_ne (hσ_hat_nn k j) (fun h0 ↦ by simp [← h0] at hsq)
  have hT₂_le : ∑ k : Fin K, ∑ j : Fin J, N₂ k j ≤ T₂ := (phaseTwo_cost_le hc hB'.le hB'_eq σ_hat).1
  have hN₂_zero : ∀ k j, j ≠ jhat k → N₂ k j = 0 := fun k j hj ↦ by
    simp [N₂, phaseTwoPulls_apply, oracleAlloc_apply, jhat, hj]
  have hN₂_pos : ∀ k : Fin K, 0 < N₂ k (jhat k) := fun k ↦ by
    have hden : 0 < ∑ k' : Fin K, (minCostVar σ_hat c k') ^ (allocExp p) :=
      Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_hat_pos hc k') _)
        Finset.univ_nonempty
    have hω : 0 < oracleAlloc p σ_hat c k (jhat k) := by
      simp only [oracleAlloc_apply, jhat, ↓reduceIte]
      exact div_pos (Real.rpow_pos_of_pos (minCostVar_pos hσ_hat_pos hc k) _) hden
    exact_mod_cast lt_of_lt_of_le (mul_pos (by linarith [hη.2]) (div_pos (mul_pos hB' hω) (hc _)))
      (hfl_k k)
  have halg_err := estIvweGaussian_error_algebra hB hB' hB'_le hB_half hσ hσ_hat_pos hc
    hL_pos hU_pos (fun k j ↦ (hh₁ k j).1) (fun k j ↦ (hh₁ k j).2) hη hfl_k
  let τ : Fin K → ℝ := fun k ↦
    √(2 * Real.log (4 * (K : ℝ) / δ)) * (σ k (jhat k) / √(N₂ k (jhat k) : ℝ))
  have hτ_le_ε : ‖WithLp.toLp p τ‖ ≤ ε := by
    rw [show τ = fun k ↦ √(2 * Real.log (4 * (K : ℝ) / δ)) *
        (σ k (jhat k) / √(N₂ k (jhat k) : ℝ)) from rfl, piLp_norm_const_mul (by positivity)]
    have hopt_nn : 0 ≤ optimalAllocObj p σ c := by
      rw [optimalAllocObj_def]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (minCostVar_nonneg (fun j ↦ (hc j).le) k) _) _
    have hfac_nn : 0 ≤ (1 + η) * (1 + (B - B') / B) :=
      mul_nonneg (by linarith [hη.1]) (add_nonneg zero_le_one (div_nonneg (by linarith) hB.le))
    calc √(2 * Real.log (4 * (K : ℝ) / δ)) *
          ‖WithLp.toLp p (fun k ↦ σ k (jhat k) / √(N₂ k (jhat k) : ℝ))‖
        ≤ √(2 * Real.log (4 * (K : ℝ) / δ)) *
            ((1 + η) * (1 + (B - B') / B) * √((U / L) * optimalAllocObj p σ c / B)) :=
          mul_le_mul_of_nonneg_left halg_err (by positivity)
      _ ≤ √(2 * Real.log (4 * (K : ℝ) / δ)) *
            ((1 + η) * (1 + (B - B') / B) * √((13 / 4) * optimalAllocObj p σ c / B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hκ_le hopt_nn) hB.le)) hfac_nn) (by positivity)
      _ = ε := by
          rw [hε_eq]
          have h1 : √(2 * Real.log (4 * (K : ℝ) / δ)) * √(13 / 4 * optimalAllocObj p σ c / B) =
              √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          rw [← h1]; ring
  let μ₂ := trajMeasure (ivweAlgorithm N₂ σ T₂) (gaussianScoreEnv s σ)
  have hker_eq :
      twoPhaseKernel p c B N₀ id measurable_id (gaussianScoreEnv s σ) T₂ le_rfl h₁ = μ₂ := by
    rw [twoPhaseKernel_apply, trajPrefixMeasure_ivweAlgorithm]
    dsimp only [μ₂]
    rw [trajMeasure_ivweAlgorithm, show B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j = B' from
      hB'_eq.symm]
    rfl
  rw [hker_eq]
  have hest_ae : ∀ᵐ h₂ ∂μ₂, estIvweGaussianEstFn (joinHist h₁ h₂) = histIvweEstimator σ h₂ := by
    filter_upwards [ae_pullCount_ivwe σ (gaussianScoreEnv s σ) hT₂_le] with h₂ hh₂
    ext k
    have h2 : histIvweEstimator σ h₂ k = histPairMean h₂ k (jhat k) := by
      rw [histIvweEstimator_apply]
      exact ivweCombine_single_judge (by rw [hh₂]; exact hN₂_pos k)
        (fun j hj ↦ by rw [hh₂]; exact hN₂_zero k j hj) (hσ k (jhat k)).ne'
    have h1 : estIvweGaussianEstFn (joinHist h₁ h₂) k = histPairMean h₂ k (jhat k) := by
      dsimp only [estIvweGaussianEstFn]
      rw [histIvweEstimator_apply, phaseTwoHist_joinHist]
      refine ivweCombine_single_judge (by rw [hh₂]; exact hN₂_pos k)
        (fun j hj ↦ by rw [hh₂]; exact hN₂_zero k j hj) ?_
      rw [phaseOneStdDev_joinHist]; split_ifs with h0
      · exact one_ne_zero
      · exact h0
    rw [h1, h2]
  have hsub_ae : μ₂ (Prod.mk h₁ ⁻¹' (Function.uncurry joinHist ⁻¹' Eᶜ)) ≤
      μ₂ (⋃ k : Fin K, {h₂ : Hist K J T₂ | τ k ≤ |histIvweEstimator σ h₂ k - s k|}) := by
    refine measure_mono_ae ?_
    filter_upwards [hest_ae] with h₂ hh₂ hbad
    simp only [mem_preimage, Function.uncurry, mem_compl_iff, E, mem_ofPred_eq, not_le, hh₂] at hbad
    by_contra hall; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hall
    exact hbad.not_ge ((piLp_norm_mono fun k ↦ (hall k).le).trans hτ_le_ε)
  have htail_k : ∀ k : Fin K,
      μ₂.real {h₂ : Hist K J T₂ | τ k ≤ |histIvweEstimator σ h₂ k - s k|} ≤
        δ / (2 * K) := fun k ↦ by
    have hlaw := hasLaw_ivwe_coord_error N₂ s hσ k hT₂_le ⟨jhat k, hN₂_pos k⟩
    dsimp only at hlaw
    have hIk_eq : (∑ j : Fin J, (N₂ k j : ℝ) / (σ k j) ^ 2) =
        (N₂ k (jhat k) : ℝ) / (σ k (jhat k)) ^ 2 := by
      rw [Finset.sum_eq_single (jhat k) (fun _ _ hj ↦ by simp [hN₂_zero k _ hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    let σk : ℝ := σ k (jhat k) / √(N₂ k (jhat k) : ℝ)
    have hN₂_posR : (0 : ℝ) < (N₂ k (jhat k) : ℝ) := Nat.cast_pos.mpr (hN₂_pos k)
    have hσk_pos : 0 < σk := div_pos (hσ k (jhat k)) (Real.sqrt_pos.mpr hN₂_posR)
    have hσk_sq : σk ^ 2 = (∑ j : Fin J, (N₂ k j : ℝ) / (σ k j) ^ 2)⁻¹ := by
      rw [hIk_eq]; dsimp [σk]; rw [div_pow, Real.sq_sqrt hN₂_posR.le, inv_div]
    have hvar_eq : (⟨σk ^ 2, sq_nonneg σk⟩ : ℝ≥0) =
        ⟨(∑ j : Fin J, (N₂ k j : ℝ) / (σ k j) ^ 2)⁻¹,
          inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ by positivity)⟩ :=
      NNReal.coe_injective hσk_sq
    have hlaw' : HasLaw (fun h₂ : Hist K J T₂ ↦ histIvweEstimator σ h₂ k - s k)
        (gaussianReal 0 ⟨σk ^ 2, sq_nonneg σk⟩) μ₂ := by
      rw [hvar_eq]; exact hlaw
    refine (measureReal_abs_ge_le_of_hasLaw_gaussianReal hlaw' hσk_pos
      (by dsimp [τ]; positivity)).trans_eq ?_
    have hexp : -(τ k) ^ 2 / (2 * σk ^ 2) = -Real.log (4 * (K : ℝ) / δ) := by
      change -(√(2 * Real.log (4 * (K : ℝ) / δ)) * σk) ^ 2 / (2 * σk ^ 2) = _
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hσk_pos.ne']
    rw [hexp, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1)]
    field_simp [hK_pos.ne', hδ.1.ne']; norm_num
  refine hsub_ae.trans ?_
  rw [← ofReal_measureReal (measure_ne_top μ₂ _)]
  refine ENNReal.ofReal_le_ofReal <| (measureReal_iUnion_fintype_le _).trans <|
    (Finset.sum_le_sum fun k _ ↦ htail_k k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK_pos.ne']

/-- **Explicit finite-sample Theorem F.4**: with
`N₀ = 1 + ⌈16 * log(4KJ / δ)⌉₊`, remaining budget `B' = B - N₀ K ∑ c_j ≥ B / 2`, and rounding
margin `η ∈ [0, 1/2]` such that `(1 - η) * B' * ω*_{k,j*(k)}(σ̂) / c_{j*(k)} ≤ ⌊...⌋₊` whenever
`σ̂` lies in the Phase-I concentration sandwich, **Est-IVWE-Gaussian** is `(B, δ, ℓ_p)`-budget
efficient with explicit error rate
`(1 + η) * (1 + N₀ K (∑ c_j) / B) * √(13 * 𝒜_p*(σ, c) * log(4K / δ) / (2B))`. -/
theorem estIvweGaussian_budgetEfficient_explicit {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {B δ η : ℝ} (hB : 0 < B) (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j) (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hB_half : 2 * ((1 + ⌈16 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ)⌉₊ : ℕ) : ℝ) *
        (K : ℝ) * (∑ j : Fin J, c j) ≤ B)
    (hfloor_good :
      let N₀ : ℕ := 1 + ⌈16 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ)⌉₊
      let ε₀ : ℝ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ)
      let B' : ℝ := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
      ∀ σ_hat : Fin K → Fin J → ℝ,
        (∀ k j, 0 ≤ σ_hat k j) →
        (∀ k j, (σ_hat k j) ^ 2 / (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤
            (σ k j) ^ 2 ∧
          (σ k j) ^ 2 ≤ (σ_hat k j) ^ 2 / (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)))) →
        ∀ k : Fin K,
          (1 - η) * (B' * oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
              c (optimalJudge σ_hat c k)) ≤
            (phaseTwoPulls p c B' σ_hat k (optimalJudge σ_hat c k) : ℝ)) :
    let N₀ : ℕ := 1 + ⌈16 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ)⌉₊
    IsGaussianBudgetEfficient (estIvweGaussianAlgorithm p c B N₀) s σ c p B δ
      ((1 + η) * (1 + (N₀ : ℝ) * (K : ℝ) * (∑ j : Fin J, c j) / B) *
        √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B))) := by
  intro N₀
  let ε₀ : ℝ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ)
  let C : ℝ := (K : ℝ) * ∑ j : Fin J, c j
  let B' : ℝ := B - (N₀ : ℝ) * C
  let T₁ : ℕ := K * J * N₀
  let T₂ : ℕ := phaseTwoHorizon K c B N₀
  let ε : ℝ := (1 + η) * (1 + (N₀ : ℝ) * C / B) *
    √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B))
  have hε₀_pos : 0 < ε₀ := log_div_pos_of_Ioo (by norm_num) hδ
  have hd_ge : 16 * ε₀ ≤ (N₀ : ℝ) - 1 := by
    rw [show (N₀ : ℝ) - 1 = (⌈16 * ε₀⌉₊ : ℝ) by dsimp [N₀, ε₀]; push_cast; ring]
    exact Nat.le_ceil _
  have hd_pos : 0 < (N₀ : ℝ) - 1 := by linarith
  have h4ε₀_lt : 4 * ε₀ < (N₀ : ℝ) - 1 := by linarith
  let u : ℝ := √(ε₀ / ((N₀ : ℝ) - 1))
  have hu_le : u ≤ 1 / 4 := by
    dsimp [u]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr (by linarith))
  let U : ℝ := 1 + 2 * u + 2 * ε₀ / ((N₀ : ℝ) - 1)
  let L : ℝ := 1 - 2 * u
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hU_pos : 0 < U := by dsimp [U, u]; positivity
  have hκ_le : U / L ≤ 13 / 4 := by
    have hdiv : 2 * ε₀ / ((N₀ : ℝ) - 1) ≤ 1 / 8 := (div_le_iff₀ hd_pos).mpr (by linarith)
    rw [div_le_iff₀ hL_pos]; dsimp [U, L]; linarith
  have hB_half' : 2 * (N₀ : ℝ) * C ≤ B := by simpa [N₀, C, mul_assoc] using hB_half
  have hB'_pos : 0 < B' := by
    have hC_pos : 0 < C := mul_pos (Nat.cast_pos.mpr (NeZero.pos K))
      (Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty)
    have : (0 : ℝ) < N₀ := by positivity
    dsimp [B']; nlinarith
  have hB'_le : B' ≤ B := by
    have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ (hc j).le)
    dsimp [B']; nlinarith
  have hB'_eq : B' = B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j := by dsimp [B', C]; ring
  let μ₁ := trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
    (gaussianScoreEnv s σ) T₁ le_rfl
  let ker₂ := twoPhaseKernel p c B N₀ id measurable_id (gaussianScoreEnv s σ) T₂ le_rfl
  let alg : SequentialAlgorithm K J (T₁ + T₂) := estIvweGaussianAlgorithm p c B N₀
  have htraj : trajMeasure alg (gaussianScoreEnv s σ) =
      (μ₁ ⊗ₘ ker₂).map (Function.uncurry joinHist) :=
    trajMeasure_estIvweGaussianAlgorithm p c B N₀ (gaussianScoreEnv s σ)
  have hest_meas : Measurable (@estIvweGaussianEstFn K J N₀ T₂) := measurable_estIvweGaussianEstFn
  have hest_ker : alg.estimator = Kernel.deterministic estIvweGaussianEstFn hest_meas := by
    ext h S _; rw [Kernel.deterministic_apply, estIvweGaussianAlgorithm_estimator_apply]; rfl
  have hrun : runMeasure alg (gaussianScoreEnv s σ) =
      (trajMeasure alg (gaussianScoreEnv s σ)).map fun h ↦ (h, estIvweGaussianEstFn h) := by
    rw [runMeasure_def, hest_ker, Measure.compProd_deterministic hest_meas]
  have hpair : Measurable fun h : Hist K J (T₁ + T₂) ↦ (h, estIvweGaussianEstFn h) :=
    measurable_id.prodMk hest_meas
  rw [show (1 + η) * (1 + (N₀ : ℝ) * (K : ℝ) * (∑ j : Fin J, c j) / B) *
      √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) = ε by
    dsimp only [ε, C]; ring_nf]
  refine (isGaussianBudgetEfficient_iff.trans isEnvBudgetEfficient_iff).mpr ⟨?_, ?_⟩
  · let E : Set (Hist K J (T₁ + T₂)) := {h | ‖WithLp.toLp p (estIvweGaussianEstFn h - s)‖ ≤ ε}
    have hE_meas : MeasurableSet E :=
      measurableSet_le ((measurable_piLp_norm p).comp (hest_meas.sub measurable_const))
        measurable_const
    have hS_q : MeasurableSet
        {q : Hist K J (T₁ + T₂) × (Fin K → ℝ) | ‖WithLp.toLp p (q.2 - s)‖ ≤ ε} :=
      measurableSet_le ((measurable_piLp_norm p).comp (measurable_snd.sub measurable_const))
        measurable_const
    have hrun_eq : (runMeasure alg (gaussianScoreEnv s σ)).real
        {q | ‖WithLp.toLp p (q.2 - s)‖ ≤ ε} = (trajMeasure alg (gaussianScoreEnv s σ)).real E := by
      rw [hrun, map_measureReal_apply hpair hS_q]; rfl
    rw [hrun_eq]
    let G₁ : Set (Hist K J T₁) := {h₁ | ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / U ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / L}
    have hG₁_meas : MeasurableSet G₁ := measurableSet_phaseOneSandwich σ U L
    have hG₁_compl_le : μ₁ G₁ᶜ ≤ ENNReal.ofReal (δ / 2) :=
      estIvweGaussian_phaseOne_good_compl_le (p := p) (B := B) s c hδ hσ h4ε₀_lt rfl rfl rfl
    have hε_rw : ε = (1 + η) * (1 + (B - B') / B) *
        √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) := by
      dsimp [ε, B']; ring_nf
    have hfiber_bad : ∀ h₁ ∈ G₁,
        ker₂ h₁ (Prod.mk h₁ ⁻¹' (Function.uncurry joinHist ⁻¹' Eᶜ)) ≤ ENNReal.ofReal (δ / 2) :=
      fun h₁ hh₁ ↦ estIvweGaussian_good_fiber_bad_le s hB hB'_pos hB'_le (by dsimp [B']; linarith)
        hB'_eq hδ hσ hc hη hL_pos hU_pos hκ_le hε_rw hh₁ fun k ↦ by
          simpa only [N₀, ε₀, B', C, mul_assoc] using
            hfloor_good (prefixPhaseOneStdDev le_rfl h₁)
              (fun _ _ ↦ by rw [prefixPhaseOneStdDev_apply]; exact Real.sqrt_nonneg _)
              hh₁ k
    have hE_compl_le : (trajMeasure alg (gaussianScoreEnv s σ)) Eᶜ ≤ ENNReal.ofReal δ := by
      rw [htraj, Measure.map_apply measurable_joinHist hE_meas.compl,
        Measure.compProd_apply (measurable_joinHist hE_meas.compl)]
      let f : Hist K J T₁ → ℝ≥0∞ := fun h₁ ↦
        ker₂ h₁ (Prod.mk h₁ ⁻¹' (Function.uncurry joinHist ⁻¹' Eᶜ))
      have hf_meas : Measurable f :=
        Kernel.measurable_kernel_prodMk_left (measurable_joinHist hE_meas.compl)
      rw [show (∫⁻ h₁, ker₂ h₁ (Prod.mk h₁ ⁻¹' (Function.uncurry joinHist ⁻¹' Eᶜ)) ∂μ₁) =
          (∫⁻ h₁ in G₁, f h₁ ∂μ₁) + ∫⁻ h₁ in G₁ᶜ, f h₁ ∂μ₁ from
        (lintegral_add_compl f hG₁_meas).symm]
      have hpart1 : ∫⁻ h₁ in G₁, f h₁ ∂μ₁ ≤ ENNReal.ofReal (δ / 2) :=
        calc ∫⁻ h₁ in G₁, f h₁ ∂μ₁
            ≤ ∫⁻ _ in G₁, ENNReal.ofReal (δ / 2) ∂μ₁ :=
              setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hfiber_bad)
          _ = ENNReal.ofReal (δ / 2) * μ₁ G₁ := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (δ / 2) := by
              calc ENNReal.ofReal (δ / 2) * μ₁ G₁
                  ≤ ENNReal.ofReal (δ / 2) * 1 := by
                    gcongr; exact (measure_mono (subset_univ G₁)).trans_eq measure_univ
                _ = ENNReal.ofReal (δ / 2) := mul_one _
      have hpart2 : ∫⁻ h₁ in G₁ᶜ, f h₁ ∂μ₁ ≤ ENNReal.ofReal (δ / 2) :=
        calc ∫⁻ h₁ in G₁ᶜ, f h₁ ∂μ₁
            ≤ ∫⁻ _ in G₁ᶜ, (1 : ℝ≥0∞) ∂μ₁ :=
              setLIntegral_mono' hG₁_meas.compl fun _ _ ↦
                (measure_mono (subset_univ _)).trans_eq measure_univ
          _ = μ₁ G₁ᶜ := setLIntegral_one _
          _ ≤ ENNReal.ofReal (δ / 2) := hG₁_compl_le
      exact (add_le_add hpart1 hpart2).trans_eq (by
        rw [← ENNReal.ofReal_add (by linarith [hδ.1]) (by linarith [hδ.1])]; congr 1; ring)
    have hreal_compl : (trajMeasure alg (gaussianScoreEnv s σ)).real Eᶜ ≤ δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_compl_le).trans_eq
        (ENNReal.toReal_ofReal hδ.1.le)
    have hsum := measureReal_add_measureReal_compl hE_meas
      (μ := trajMeasure alg (gaussianScoreEnv s σ))
    rw [probReal_univ] at hsum; linarith
  · have hcost_q : MeasurableSet
        {q : Hist K J (T₁ + T₂) × (Fin K → ℝ) | totalCost c q.1 ≤ B} :=
      measurableSet_le ((measurable_totalCost c).comp measurable_fst) measurable_const
    rw [hrun, ae_map_iff hpair.aemeasurable hcost_q, htraj]
    exact ae_totalCost_twoPhase_le (p := p) id measurable_id (gaussianScoreEnv s σ) hc
      (by dsimp [B', C] at hB'_pos; linarith)

/-- **Theorem F.4 (`\label{thm:est-ivwe-Gaussian}`, asymptotic error rate)**: for any fixed
instance `(s, σ, c)` with `0 < σ_{k,j}`, `0 < c_j`, `p ∈ [1, ∞]`, `δ ∈ (0, 1)`, and
`N₀ = 1 + ⌈16 * log(4KJ / δ)⌉₊`, there exists a positive error-rate function `ε : ℝ → ℝ` such that
for all sufficiently large budgets `B`, **Est-IVWE-Gaussian** is `(B, δ, ℓ_p)`-budget efficient
with error rate `ε B`, and
`ε B - √(13 * 𝒜_p*(σ, c) * log(4K / δ) / (2B)) = O(√𝒜_p*(σ, c) * (log(KJ / δ))^{3/2} / B^{3/2})`
as `B → ∞`. -/
theorem estIvweGaussian_budgetEfficient {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {δ : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    let N₀ : ℕ := 1 + ⌈16 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ)⌉₊
    ∃ ε : ℝ → ℝ,
      (∀ᶠ B in atTop, 0 < ε B ∧
        IsGaussianBudgetEfficient (estIvweGaussianAlgorithm p c B N₀) s σ c p B δ (ε B)) ∧
      (fun B : ℝ ↦ ε B - √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)))
        =O[atTop]
      (fun B : ℝ ↦ √(optimalAllocObj p σ c) *
        (Real.log ((K : ℝ) * (J : ℝ) / δ)) ^ (3 / 2 : ℝ) / B ^ (3 / 2 : ℝ)) := by
  intro N₀
  let ε₀ : ℝ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ)
  let C : ℝ := (K : ℝ) * ∑ j : Fin J, c j
  let α : ℝ := allocExp p
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hj1 : (1 : ℝ) ≤ J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hε₀_pos : 0 < ε₀ := Real.log_pos (by rw [one_lt_div hδ.1]; nlinarith [hδ.2])
  have hlogKJ_pos : 0 < Real.log ((K : ℝ) * (J : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; nlinarith [hδ.2])
  have hlog4K_pos : 0 < Real.log (4 * (K : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hC_pos : 0 < C := mul_pos (Nat.cast_pos.mpr (NeZero.pos K))
    (Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty)
  have hopt_pos : 0 < optimalAllocObj p σ c := by
    rw [optimalAllocObj_def]
    exact Real.rpow_pos_of_pos (Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ hc k) _) Finset.univ_nonempty) _
  let m : Fin K → ℝ := minCostVar σ c
  have hm_pos : ∀ k, 0 < m k := minCostVar_pos hσ hc
  let S : ℝ := ∑ k : Fin K, (m k) ^ α
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hm_pos k) α) Finset.univ_nonempty
  let cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le (hc 0) (Finset.le_sup' c (Finset.mem_univ 0))
  let mmin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hmmin_pos : 0 < mmin := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
    dsimp only [mmin]; rw [hk₀]; exact hm_pos k₀
  let q₀ : ℝ := (1 / 2) ^ α * mmin ^ α / ((13 / 8) ^ α * S * cmax)
  have hq₀_pos : 0 < q₀ := by have _ : 0 < α := allocExp_pos Fact.out; dsimp [q₀]; positivity
  let M : ℝ := 2 / q₀
  have hM_pos : 0 < M := by positivity
  let ε : ℝ → ℝ := fun B ↦ (1 + M / B) * (1 + (N₀ : ℝ) * C / B) *
    √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B))
  let B₀ : ℝ := max (max (2 * M) (2 * (N₀ : ℝ) * C)) 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε, ?_, ?_⟩
  · rw [eventually_atTop]; refine ⟨B₀, fun B hB_ge ↦ ?_⟩
    have hB : 0 < B := hB₀_pos.trans_le hB_ge
    have hB_2M : 2 * M ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB_ge
    have hB_half : 2 * (N₀ : ℝ) * C ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB_ge
    have hη : M / B ∈ Icc (0 : ℝ) (1 / 2) := ⟨by positivity, (div_le_iff₀ hB).mpr (by linarith)⟩
    refine ⟨by dsimp [ε]; positivity, ?_⟩
    have hB_half_raw : 2 * ((1 + ⌈16 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ)⌉₊ : ℕ) : ℝ) *
        (K : ℝ) * (∑ j : Fin J, c j) ≤ B := by simpa [N₀, C, mul_assoc] using hB_half
    have hmain := estIvweGaussian_budgetEfficient_explicit (p := p) s hB hδ hσ hc hη hB_half_raw ?_
    · simpa [ε, N₀, C, mul_assoc] using hmain
    · intro N₀' _ B' σ_hat _ hsand k
      have hd_ge : 16 * ε₀ ≤ (N₀ : ℝ) - 1 := by
        rw [show (N₀ : ℝ) - 1 = (⌈16 * ε₀⌉₊ : ℝ) by dsimp [N₀, ε₀]; push_cast; ring]
        exact Nat.le_ceil _
      have hd_pos : 0 < (N₀ : ℝ) - 1 := by linarith
      let u : ℝ := √(ε₀ / ((N₀ : ℝ) - 1))
      have hu_le : u ≤ 1 / 4 := by
        dsimp [u]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr (by linarith))
      have hL_ge : 1 / 2 ≤ 1 - 2 * u := by linarith
      have hU_le : 1 + 2 * u + 2 * ε₀ / ((N₀ : ℝ) - 1) ≤ 13 / 8 := by
        have hdiv : 2 * ε₀ / ((N₀ : ℝ) - 1) ≤ 1 / 8 := (div_le_iff₀ hd_pos).mpr (by linarith)
        linarith
      have hU_pos : 0 < 1 + 2 * u + 2 * ε₀ / ((N₀ : ℝ) - 1) := by dsimp [u]; positivity
      have hL_pos : 0 < 1 - 2 * u := by linarith
      have hmhat_ge : ∀ k', (1 / 2) * m k' ≤ minCostVar σ_hat c k' := fun k' ↦ by
        have h1 := (le_div_iff₀ hL_pos).mp (hsand k' (optimalJudge σ_hat c k')).2
        have hcpos : 0 ≤ c (optimalJudge σ_hat c k') * (σ k' (optimalJudge σ_hat c k')) ^ 2 :=
          mul_nonneg (hc _).le (sq_nonneg _)
        calc (1 / 2) * m k'
            ≤ (1 / 2) * (c (optimalJudge σ_hat c k') * (σ k' (optimalJudge σ_hat c k')) ^ 2) :=
              mul_le_mul_of_nonneg_left (minCostVar_le σ c k' _) (by norm_num)
          _ ≤ (1 - 2 * u) *
                (c (optimalJudge σ_hat c k') * (σ k' (optimalJudge σ_hat c k')) ^ 2) :=
              mul_le_mul_of_nonneg_right hL_ge hcpos
          _ = c (optimalJudge σ_hat c k') * ((σ k' (optimalJudge σ_hat c k')) ^ 2 * (1 - 2 * u)) :=
              by ring
          _ ≤ c (optimalJudge σ_hat c k') * (σ_hat k' (optimalJudge σ_hat c k')) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (hc _).le
          _ = minCostVar σ_hat c k' := (minCostVar_def _ _ _).symm
      have hmhat_le : ∀ k', minCostVar σ_hat c k' ≤ (13 / 8) * m k' := fun k' ↦ by
        have h1 := (div_le_iff₀ hU_pos).mp (hsand k' (optimalJudge σ c k')).1
        calc minCostVar σ_hat c k'
            ≤ c (optimalJudge σ c k') * (σ_hat k' (optimalJudge σ c k')) ^ 2 :=
              minCostVar_le σ_hat c k' _
          _ ≤ c (optimalJudge σ c k') * ((1 + 2 * u + 2 * ε₀ / ((N₀ : ℝ) - 1)) *
                (σ k' (optimalJudge σ c k')) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (hc _).le
          _ ≤ c (optimalJudge σ c k') * ((13 / 8) * (σ k' (optimalJudge σ c k')) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hU_le (sq_nonneg _)) (hc _).le
          _ = (13 / 8) * m k' := by simp only [m, minCostVar_def]; ring
      have hα_pos : 0 < α := allocExp_pos Fact.out
      have hShat_pos : 0 < ∑ k' : Fin K, (minCostVar σ_hat c k') ^ α :=
        Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos
          (lt_of_lt_of_le (mul_pos (by norm_num) (hm_pos k')) (hmhat_ge k')) α) Finset.univ_nonempty
      have hShat_le : ∑ k' : Fin K, (minCostVar σ_hat c k') ^ α ≤ (13 / 8) ^ α * S := by
        calc ∑ k' : Fin K, (minCostVar σ_hat c k') ^ α
            ≤ ∑ k' : Fin K, ((13 / 8) * m k') ^ α :=
              Finset.sum_le_sum fun k' _ ↦ Real.rpow_le_rpow
                (minCostVar_nonneg (fun j ↦ (hc j).le) k') (hmhat_le k') hα_pos.le
          _ = (13 / 8) ^ α * S := by
              have hmul : ∀ k' : Fin K, ((13 / 8) * m k') ^ α = (13 / 8) ^ α * (m k') ^ α :=
                fun k' ↦ Real.mul_rpow (by norm_num) (hm_pos k').le
              simp_rw [hmul, ← Finset.mul_sum]; rfl
      have hnum_ge : (1 / 2) ^ α * mmin ^ α ≤ (minCostVar σ_hat c k) ^ α := by
        rw [← Real.mul_rpow (by norm_num) hmmin_pos.le]
        exact Real.rpow_le_rpow (by positivity)
          ((mul_le_mul_of_nonneg_left (Finset.inf'_le m (Finset.mem_univ k)) (by norm_num)).trans
            (hmhat_ge k)) hα_pos.le
      have hω_div_ge : q₀ ≤ oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
          c (optimalJudge σ_hat c k) := by
        simp only [oracleAlloc_apply, ↓reduceIte]; rw [div_div]
        exact div_le_div₀ (Real.rpow_nonneg (minCostVar_nonneg (fun j ↦ (hc j).le) k) α) hnum_ge
          (mul_pos hShat_pos (hc _))
          (mul_le_mul hShat_le (Finset.le_sup' c (Finset.mem_univ _)) (hc _).le
            (mul_nonneg (Real.rpow_nonneg (by norm_num) α) hS_pos.le))
      set x : ℝ := B' * oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
        c (optimalJudge σ_hat c k)
      have hB'_ge : B / 2 ≤ B' := by dsimp [B', N₀', C] at hB_half ⊢; linarith
      have hx_ge : B / M ≤ x := by
        rw [show x = B' * (oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
          c (optimalJudge σ_hat c k)) by dsimp [x]; ring]
        calc B / M = (B / 2) * q₀ := by dsimp [M]; field_simp [hq₀_pos.ne']
          _ ≤ B' * (oracleAlloc p σ_hat c k (optimalJudge σ_hat c k) /
                c (optimalJudge σ_hat c k)) :=
              mul_le_mul hB'_ge hω_div_ge hq₀_pos.le (by linarith)
      have hfl_ge : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have h1_le : 1 ≤ (M / B) * x := by
        have hmul := mul_le_mul_of_nonneg_left hx_ge (by positivity : 0 ≤ M / B)
        have hcan : (M / B) * (B / M) = 1 := by field_simp [hB.ne', hM_pos.ne']
        linarith
      rw [phaseTwoPulls_apply]
      change (1 - M / B) * x ≤ (⌊x⌋₊ : ℝ); nlinarith
  · rw [Asymptotics.isBigO_iff]
    let Aconst : ℝ := (M + (N₀ : ℝ) * C + M * ((N₀ : ℝ) * C)) *
      √(13 * Real.log (4 * (K : ℝ) / δ) / 2) /
        (Real.log ((K : ℝ) * (J : ℝ) / δ)) ^ (3 / 2 : ℝ)
    refine ⟨Aconst, eventually_atTop.mpr ⟨B₀, fun B hB_ge ↦ ?_⟩⟩
    have hB : 0 < B := hB₀_pos.trans_le hB_ge
    have hB1 : 1 ≤ B := (le_max_right _ _).trans hB_ge
    have hsqrt_lead : √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) =
        √(13 * Real.log (4 * (K : ℝ) / δ) / 2) * √(optimalAllocObj p σ c) / √B := by
      rw [show 13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B) =
          (13 * Real.log (4 * (K : ℝ) / δ) / 2) * optimalAllocObj p σ c / B by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hdiff_eq : ε B - √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) =
        (M / B + (N₀ : ℝ) * C / B + M * ((N₀ : ℝ) * C) / B ^ 2) *
          √(13 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / (2 * B)) := by
      dsimp [ε]; ring
    have hB_rpow : B ^ (3 / 2 : ℝ) = B * √B := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hB, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), hsqrt_lead, hB_rpow]
    have hfactor : M / B + (N₀ : ℝ) * C / B + M * ((N₀ : ℝ) * C) / B ^ 2 ≤
        (M + (N₀ : ℝ) * C + M * ((N₀ : ℝ) * C)) / B := by
      have hsq : M * ((N₀ : ℝ) * C) / B ^ 2 ≤ M * ((N₀ : ℝ) * C) / B :=
        div_le_div_of_nonneg_left (by positivity) hB (by nlinarith)
      have : (M + (N₀ : ℝ) * C + M * ((N₀ : ℝ) * C)) / B =
          M / B + (N₀ : ℝ) * C / B + M * ((N₀ : ℝ) * C) / B := by ring
      linarith
    calc (M / B + (N₀ : ℝ) * C / B + M * ((N₀ : ℝ) * C) / B ^ 2) *
          (√(13 * Real.log (4 * (K : ℝ) / δ) / 2) * √(optimalAllocObj p σ c) / √B)
        ≤ ((M + (N₀ : ℝ) * C + M * ((N₀ : ℝ) * C)) / B) *
            (√(13 * Real.log (4 * (K : ℝ) / δ) / 2) * √(optimalAllocObj p σ c) / √B) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = Aconst * (√(optimalAllocObj p σ c) *
            (Real.log ((K : ℝ) * (J : ℝ) / δ)) ^ (3 / 2 : ℝ) / (B * √B)) := by
          dsimp [Aconst]
          field_simp [(Real.rpow_pos_of_pos hlogKJ_pos _).ne', hB.ne', (Real.sqrt_pos.mpr hB).ne']

end Papers.arxiv_2605_23362
