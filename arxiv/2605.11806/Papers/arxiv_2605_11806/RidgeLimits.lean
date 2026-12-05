module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11806.RidgeEstimators

import Mathlib.Tactic.Positivity

/-!
# Asymptotic Limiting Reductions of Ridge-Regularized AKRR (`arXiv:2605.11806`)

Formalizes the boundary limits from Section 4 (`sec_ridge`) of Bing and Wang
(`arXiv:2605.11806`):

* As $\mu \to \infty$, `akrrRidgeAlpha` vanishes (`tendsto_akrrRidgeAlpha_atTop_mu`),
  `akrrRidgeG` converges in `H` to standard KRR (`tendsto_akrrRidgeG_atTop_mu`), and
  `akrrRidgePred` converges pointwise to standard KRR (`tendsto_akrrRidgePred_atTop_mu`).
* As $\lambda \to \infty$, `akrrRidgeG` vanishes (`tendsto_akrrRidgeG_atTop_lam`),
  `akrrRidgeAlpha` converges to linear ridge regression (`tendsto_akrrRidgeAlpha_atTop_lam`),
  and `akrrRidgePred` converges pointwise to linear ridge regression
  (`tendsto_akrrRidgePred_atTop_lam`).
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Matrix ProbabilityTheory RKHS Topology
open scoped BigOperators InnerProductSpace

section RidgeLimits

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

private lemma krrObjective_sub_krrEstimator_ge (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (g : H) :
    lam * ‖g - RKHS.krrEstimator H X y hlam‖ ^ 2 ≤
      RKHS.krrObjective H X y lam g -
        RKHS.krrObjective H X y lam (RKHS.krrEstimator H X y hlam) := by
  have hexcess := (RKHS.sampleEvalOp H X).tikhonovFunctional_sub_tikhonovMinimizer hlam
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
      (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ • y i))
    0 g
  rw [← RKHS.krrObjective_eq_tikhonovFunctional, ← RKHS.krrObjective_eq_tikhonovFunctional,
    ← RKHS.krrEstimator_def] at hexcess
  nlinarith [sq_nonneg ‖RKHS.sampleEvalOp H X (g - RKHS.krrEstimator H X y hlam)‖]

private lemma akrrRidgeAlpha_norm_sq_le (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    mu * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2 ≤ akrrRidgeObjective H X y mu lam α g := by
  have hmin := isMinOn_akrrRidgeObjective H hn X y hmu hlam (Set.mem_univ (α, g))
  change akrrRidgeObjective H X y mu lam (akrrRidgeAlpha H X y mu lam)
      (akrrRidgeG H X y mu lam) ≤
    akrrRidgeObjective H X y mu lam α g at hmin
  rw [akrrRidgeObjective_def] at hmin
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ -
        akrrRidgeG H X y mu lam (X i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * ‖akrrRidgeG H X y mu lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

private lemma akrrRidgeG_norm_sq_le (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    lam * ‖akrrRidgeG H X y mu lam‖ ^ 2 ≤ akrrRidgeObjective H X y mu lam α g := by
  have hmin := isMinOn_akrrRidgeObjective H hn X y hmu hlam (Set.mem_univ (α, g))
  change akrrRidgeObjective H X y mu lam (akrrRidgeAlpha H X y mu lam)
      (akrrRidgeG H X y mu lam) ≤
    akrrRidgeObjective H X y mu lam α g at hmin
  rw [akrrRidgeObjective_def] at hmin
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ -
        akrrRidgeG H X y mu lam (X i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ mu * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
  linarith

/-- As `mu → ∞`, the ridge linear estimator `akrrRidgeAlpha H X y mu lam` vanishes. -/
theorem tendsto_akrrRidgeAlpha_atTop_mu (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun mu ↦ akrrRidgeAlpha H X y mu lam) atTop (𝓝 0) := by
  let C : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (C / ε ^ 2 + 1), fun mu hmu ↦ ?_⟩
  have hmu_pos : 0 < mu := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hmu)
  have hbd := akrrRidgeAlpha_norm_sq_le H hn X y hmu_pos hlam 0 0
  have h00 : akrrRidgeObjective H X y mu lam (0 : EuclideanSpace ℝ (Fin d)) (0 : H) = C := by
    simp [akrrRidgeObjective_def, C]
  rw [h00] at hbd
  have hmu_big : C / ε ^ 2 < mu := by
    have h1 := (le_max_right (1 : ℝ) (C / ε ^ 2 + 1)).trans hmu
    linarith
  have hsq : ‖akrrRidgeAlpha H X y mu lam‖ ^ 2 < ε ^ 2 := by
    calc ‖akrrRidgeAlpha H X y mu lam‖ ^ 2 ≤ C / mu := (le_div_iff₀' hmu_pos).mpr hbd
      _ < ε ^ 2 := by
          rw [div_lt_iff₀' hmu_pos]
          have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
          calc C = (C / ε ^ 2) * ε ^ 2 := by field_simp [he2.ne']
            _ < mu * ε ^ 2 := mul_lt_mul_of_pos_right hmu_big he2
  rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- As `mu → ∞`, the ridge RKHS component `akrrRidgeG H X y mu lam` converges in `H` to the
standard KRR estimator `RKHS.krrEstimator H X y hlam` (`sec_ridge`). -/
theorem tendsto_akrrRidgeG_atTop_mu (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun mu ↦ akrrRidgeG H X y mu lam) atTop (𝓝 (RKHS.krrEstimator H X y hlam)) := by
  let gInf := RKHS.krrEstimator H X y hlam
  let C : ℝ := RKHS.krrObjective H X y lam gInf
  have hC : 0 ≤ C := by
    rw [show C = RKHS.krrObjective H X y lam gInf from rfl, RKHS.krrObjective_def]
    positivity
  let M : ℝ := ∑ i : Fin n, ‖(X i : EuclideanSpace ℝ (Fin d))‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hobj_bd : ∀ mu : ℝ, 0 < mu →
      RKHS.krrObjective H X y lam (akrrRidgeG H X y mu lam) - C ≤
        2 * Real.sqrt C * M * ‖akrrRidgeAlpha H X y mu lam‖ +
          M ^ 2 * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2 := fun mu hmu ↦ by
    set α := akrrRidgeAlpha H X y mu lam
    set g := akrrRidgeG H X y mu lam
    have hmin := isMinOn_akrrRidgeObjective H hn X y hmu hlam (Set.mem_univ (0, gInf))
    change akrrRidgeObjective H X y mu lam α g ≤
      akrrRidgeObjective H X y mu lam (0 : EuclideanSpace ℝ (Fin d)) gInf at hmin
    have h0g : akrrRidgeObjective H X y mu lam (0 : EuclideanSpace ℝ (Fin d)) gInf = C := by
      simp only [C, akrrRidgeObjective_def, RKHS.krrObjective_def, inner_zero_right, sub_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        Real.norm_eq_abs, sq_abs]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0g] at hmin
    let r : Fin n → ℝ := fun i ↦ y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)
    have hr_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 ≤ C := by
      rw [akrrRidgeObjective_def] at hmin
      have ha : 0 ≤ mu * ‖α‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
      have hg : 0 ≤ lam * ‖g‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      linarith
    have hXi_le : ∀ i : Fin n, ‖(X i : EuclideanSpace ℝ (Fin d))‖ ≤ M := fun i ↦
      Finset.single_le_sum (f := fun j : Fin n ↦ ‖(X j : EuclideanSpace ℝ (Fin d))‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hr_le : ∀ i : Fin n, |r i| ≤ Real.sqrt ((n : ℝ) * C) := fun i ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hi_sq : r i ^ 2 ≤ (n : ℝ) * C := by
        have hs : r i ^ 2 ≤ ∑ j : Fin n, r j ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ r j ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hs' : ∑ j : Fin n, r j ^ 2 ≤ (n : ℝ) * C := by
          calc ∑ j : Fin n, r j ^ 2 = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, r j ^ 2) := by
                field_simp [hn_pos.ne']
            _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_left hr_sq hn_pos.le
        exact hs.trans hs'
      calc |r i| = Real.sqrt (r i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((n : ℝ) * C) := Real.sqrt_le_sqrt hi_sq
    have hr_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, |r i| ≤ Real.sqrt C := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcs : (∑ i : Fin n, |r i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, |r i| ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ |r i|)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using h
      have hsq_le : (∑ i : Fin n, |r i|) ^ 2 ≤ ((n : ℝ) * Real.sqrt C) ^ 2 := by
        calc (∑ i : Fin n, |r i|) ^ 2
            ≤ (n : ℝ) * ∑ i : Fin n, r i ^ 2 := by simpa only [sq_abs] using hcs
          _ = (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2) := by
              field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) ^ 2 * C := mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)
          _ = ((n : ℝ) * Real.sqrt C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
      have hsum_le : ∑ i : Fin n, |r i| ≤ (n : ℝ) * Real.sqrt C :=
        nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hn_pos.le (Real.sqrt_nonneg _))
          (by simpa only [sq] using hsq_le)
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, |r i|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.sqrt C) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = Real.sqrt C := by field_simp [hn_pos.ne']
    let e : Fin n → ℝ := fun i ↦ ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ
    have he_le : ∀ i : Fin n, |e i| ≤ M * ‖α‖ := fun i ↦ by
      calc |e i| ≤ ‖(X i : EuclideanSpace ℝ (Fin d))‖ * ‖α‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖α‖ := mul_le_mul_of_nonneg_right (hXi_le i) (norm_nonneg _)
    have hpt : ∀ i : Fin n, (y i - g (X i)) ^ 2 - r i ^ 2 ≤
        2 * |r i| * (M * ‖α‖) + (M * ‖α‖) ^ 2 := fun i ↦ by
      have hid : y i - g (X i) = r i + e i := by simp only [r, e]; ring
      have h1 : 2 * r i * e i ≤ 2 * |r i| * (M * ‖α‖) := by
        calc 2 * r i * e i ≤ |2 * r i * e i| := le_abs_self _
          _ = 2 * |r i| * |e i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * |r i| * (M * ‖α‖) :=
              mul_le_mul_of_nonneg_left (he_le i) (by positivity)
      have h2 : e i ^ 2 ≤ (M * ‖α‖) ^ 2 := by
        calc e i ^ 2 = |e i| ^ 2 := (sq_abs _).symm
          _ ≤ (M * ‖α‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (he_le i) 2
      rw [hid]
      linarith [show (r i + e i) ^ 2 = r i ^ 2 + 2 * r i * e i + e i ^ 2 from by ring]
    have hdiff_obj : RKHS.krrObjective H X y lam g - C ≤
        RKHS.krrObjective H X y lam g - akrrRidgeObjective H X y mu lam α g := by
      linarith
    have hobj_eq : RKHS.krrObjective H X y lam g - akrrRidgeObjective H X y mu lam α g ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((y i - g (X i)) ^ 2 - r i ^ 2) := by
      rw [RKHS.krrObjective_def, akrrRidgeObjective_def]
      have hsum_sub : ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g (X i) - y i‖ ^ 2) -
            ((n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((y i - g (X i)) ^ 2 - r i ^ 2) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        ring
      have hmu_nn : 0 ≤ mu * ‖α‖ ^ 2 := mul_nonneg hmu.le (sq_nonneg _)
      change ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g (X i) - y i‖ ^ 2 + lam * ‖g‖ ^ 2) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 + mu * ‖α‖ ^ 2 + lam * ‖g‖ ^ 2) ≤ _
      linarith
    have hsum_bd : (n : ℝ)⁻¹ * ∑ i : Fin n, ((y i - g (X i)) ^ 2 - r i ^ 2) ≤
        2 * Real.sqrt C * M * ‖α‖ + M ^ 2 * ‖α‖ ^ 2 := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((y i - g (X i)) ^ 2 - r i ^ 2)
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * |r i| * (M * ‖α‖) + (M * ‖α‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |r i|) * (M * ‖α‖) + (M * ‖α‖) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add, ← Finset.sum_mul, ← Finset.mul_sum]
            have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
            field_simp [hn_ne]
        _ ≤ 2 * Real.sqrt C * (M * ‖α‖) + (M * ‖α‖) ^ 2 := by
            gcongr
        _ = 2 * Real.sqrt C * M * ‖α‖ + M ^ 2 * ‖α‖ ^ 2 := by ring
    exact hdiff_obj.trans (hobj_eq.trans hsum_bd)
  have hnorm_tend : Tendsto (fun mu ↦ ‖akrrRidgeAlpha H X y mu lam‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_akrrRidgeAlpha_atTop_mu H hn X y hlam).norm
  have hrhs_tend : Tendsto
      (fun mu ↦ (2 * Real.sqrt C * M * ‖akrrRidgeAlpha H X y mu lam‖ +
        M ^ 2 * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2) / lam) atTop (𝓝 0) := by
    have hnum : Tendsto
        (fun mu ↦ 2 * Real.sqrt C * M * ‖akrrRidgeAlpha H X y mu lam‖ +
          M ^ 2 * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2) atTop (𝓝 0) := by
      have h1 := hnorm_tend.const_mul (2 * Real.sqrt C * M)
      have h2 := (hnorm_tend.pow 2).const_mul (M ^ 2)
      simpa using h1.add h2
    simpa using hnum.div_const lam
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hrhs_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨max 1 K₁, fun mu hmu ↦ ?_⟩
  have hmu_pos : 0 < mu := lt_of_lt_of_le zero_lt_one ((le_max_left 1 K₁).trans hmu)
  have hK := hK₁ mu ((le_max_right 1 K₁).trans hmu)
  rw [Real.dist_eq, sub_zero] at hK
  have hrhs_lt : (2 * Real.sqrt C * M * ‖akrrRidgeAlpha H X y mu lam‖ +
      M ^ 2 * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2) / lam < ε ^ 2 :=
    (le_abs_self _).trans_lt hK
  have hsq_le : ‖akrrRidgeG H X y mu lam - gInf‖ ^ 2 ≤
      (2 * Real.sqrt C * M * ‖akrrRidgeAlpha H X y mu lam‖ +
        M ^ 2 * ‖akrrRidgeAlpha H X y mu lam‖ ^ 2) / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    exact (krrObjective_sub_krrEstimator_ge H X y hlam _).trans (hobj_bd mu hmu_pos)
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (hsq_le.trans_lt hrhs_lt)

/-- As `mu → ∞`, the ridge predictor `akrrRidgePred H X y mu lam x` converges pointwise to the
standard KRR predictor `RKHS.krrEstimator H X y hlam x` (`sec_ridge`). -/
theorem tendsto_akrrRidgePred_atTop_mu (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ↥𝒳) :
    Tendsto (fun mu ↦ akrrRidgePred H X y mu lam x) atTop
      (𝓝 (RKHS.krrEstimator H X y hlam x)) := by
  have hlin : Tendsto
      (fun mu ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ) atTop (𝓝 0) := by
    have hcont : Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦
        ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) :=
      continuous_const.inner continuous_id
    simpa only [Function.comp_def, inner_zero_right] using
      (hcont.tendsto 0).comp (tendsto_akrrRidgeAlpha_atTop_mu H hn X y hlam)
  have hnonlin : Tendsto (fun mu ↦ akrrRidgeG H X y mu lam x) atTop
      (𝓝 (RKHS.krrEstimator H X y hlam x)) := by
    have hev : Continuous (fun g : H ↦ g x) := by
      have heq : (fun g : H ↦ g x) = RKHS.eval H x := funext fun g ↦ (RKHS.eval_apply x g).symm
      rw [heq]
      exact (RKHS.eval H x).continuous
    simpa only [Function.comp_def] using
      (hev.tendsto (RKHS.krrEstimator H X y hlam)).comp
        (tendsto_akrrRidgeG_atTop_mu H hn X y hlam)
  simpa only [akrrRidgePred_def, zero_add] using hlin.add hnonlin

/-- As `lam → ∞`, the ridge RKHS component `akrrRidgeG H X y mu lam` vanishes in `H`. -/
theorem tendsto_akrrRidgeG_atTop_lam (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun lam ↦ akrrRidgeG H X y mu lam) atTop (𝓝 0) := by
  let C : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (C / ε ^ 2 + 1), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hlam)
  have hbd := akrrRidgeG_norm_sq_le H hn X y hmu hlam_pos 0 0
  have h00 : akrrRidgeObjective H X y mu lam (0 : EuclideanSpace ℝ (Fin d)) (0 : H) = C := by
    simp [akrrRidgeObjective_def, C]
  rw [h00] at hbd
  have hlam_big : C / ε ^ 2 < lam := by
    have h1 := (le_max_right (1 : ℝ) (C / ε ^ 2 + 1)).trans hlam
    linarith
  have hsq : ‖akrrRidgeG H X y mu lam‖ ^ 2 < ε ^ 2 := by
    calc ‖akrrRidgeG H X y mu lam‖ ^ 2 ≤ C / lam := (le_div_iff₀' hlam_pos).mpr hbd
      _ < ε ^ 2 := by
          rw [div_lt_iff₀' hlam_pos]
          have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
          calc C = (C / ε ^ 2) * ε ^ 2 := by field_simp [he2.ne']
            _ < lam * ε ^ 2 := mul_lt_mul_of_pos_right hlam_big he2
  rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- As `lam → ∞`, the ridge linear estimator `akrrRidgeAlpha H X y mu lam` converges to the pure
linear ridge regression estimator `(Xᵀ X + n μ I_d)⁻¹ Xᵀ y` (`sec_ridge`). -/
theorem tendsto_akrrRidgeAlpha_atTop_lam (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun lam ↦ akrrRidgeAlpha H X y mu lam) atTop
      (𝓝 (akrrRidgeProfileAlpha X y mu 0)) := by
  have hvec : Tendsto (fun lam ↦ fun i : Fin n ↦ y i - akrrRidgeG H X y mu lam (X i)) atTop
      (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro i
    have hev : Continuous (fun g : H ↦ g (X i)) := by
      have heq : (fun g : H ↦ g (X i)) = RKHS.eval H (X i) :=
        funext fun g ↦ (RKHS.eval_apply (X i) g).symm
      rw [heq]
      exact (RKHS.eval H (X i)).continuous
    have h0x : (0 : H) (X i) = 0 := by rw [← RKHS.eval_apply, map_zero]
    have ht : Tendsto (fun lam ↦ akrrRidgeG H X y mu lam (X i)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, h0x] using
        (hev.tendsto 0).comp (tendsto_akrrRidgeG_atTop_lam H hn X y hmu)
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  let M := (ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * mu) • 1)⁻¹ *
    (designMatrix X)ᵀ
  have hmul_cont : Continuous (fun v : Fin n → ℝ ↦ M *ᵥ v) := by
    have hmeq : (fun v : Fin n → ℝ ↦ M *ᵥ v) = M.mulVecLin := funext fun _ ↦ rfl
    rw [hmeq]
    exact M.mulVecLin.continuous_of_finiteDimensional
  have hcont : Continuous (fun v : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ v)) := by
    have heq : (fun v : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ v)) =
        fun v : Fin n → ℝ ↦
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm (M *ᵥ v) := by
      ext v j
      rw [PiLp.continuousLinearEquiv_symm_apply]
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp hmul_cont
  have heq : (fun lam ↦ akrrRidgeAlpha H X y mu lam) =
      fun lam ↦ WithLp.toLp 2 (M *ᵥ (fun i : Fin n ↦ y i - akrrRidgeG H X y mu lam (X i))) := by
    ext lam j
    simp [akrrRidgeAlpha_def, akrrRidgeProfileAlpha_def, M, Matrix.mulVec_mulVec]
    rfl
  have hlim : WithLp.toLp 2 (M *ᵥ y) = akrrRidgeProfileAlpha X y mu 0 := by
    have hz : (y - fun i : Fin n ↦ (0 : ↥𝒳 → ℝ) (X i)) = y := by
      ext i
      simp
    ext j
    simp only [akrrRidgeProfileAlpha_def, M, Matrix.mulVec_mulVec, hz]
  rw [heq, ← hlim]
  exact (hcont.tendsto y).comp hvec

/-- As `lam → ∞`, the ridge predictor `akrrRidgePred H X y mu lam x` converges pointwise to the
linear ridge regression predictor `⟪x, akrrRidgeProfileAlpha X y mu 0⟫_ℝ` (`sec_ridge`). -/
theorem tendsto_akrrRidgePred_atTop_lam (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {mu : ℝ} (hmu : 0 < mu) (x : ↥𝒳) :
    Tendsto (fun lam ↦ akrrRidgePred H X y mu lam x) atTop
      (𝓝 ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeProfileAlpha X y mu 0⟫_ℝ) := by
  have hlin : Tendsto
      (fun lam ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ) atTop
      (𝓝 ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeProfileAlpha X y mu 0⟫_ℝ) := by
    have hcont : Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦
        ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) :=
      continuous_const.inner continuous_id
    simpa only [Function.comp_def] using
      (hcont.tendsto (akrrRidgeProfileAlpha X y mu 0)).comp
        (tendsto_akrrRidgeAlpha_atTop_lam H hn X y hmu)
  have hnonlin : Tendsto (fun lam ↦ akrrRidgeG H X y mu lam x) atTop (𝓝 0) := by
    have hev : Continuous (fun g : H ↦ g x) := by
      have heq : (fun g : H ↦ g x) = RKHS.eval H x := funext fun g ↦ (RKHS.eval_apply x g).symm
      rw [heq]
      exact (RKHS.eval H x).continuous
    have h0x : (0 : H) x = 0 := by rw [← RKHS.eval_apply, map_zero]
    simpa only [Function.comp_def, h0x] using
      (hev.tendsto 0).comp (tendsto_akrrRidgeG_atTop_lam H hn X y hmu)
  simpa only [akrrRidgePred_def, add_zero] using hlin.add hnonlin

end RidgeLimits

end Papers.arxiv_2605_11806
