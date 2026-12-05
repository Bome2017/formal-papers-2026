module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Jorge
   Rivera-Noriega, "A class of non-cylindrical domains for parabolic equations",
   arXiv:2601.12609, https://arxiv.org/abs/2601.12609. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12609.NonCylindricalDefs

/-!
# $\mathrm{Lip}(1, 1/2)$ Regularity of Non-Cylindrical Star-Like Domains (Theorem 6)

This module formalizes Theorem 6 and the concrete time-varying cylinder witness in Section 2.3
of Alberto Domínguez Corella and Jorge Rivera-Noriega,
*"A class of non-cylindrical domains for parabolic equations"* (`arXiv:2601.12609`),
under standard Lean axioms, building on Definitions 4–5 and their structural properties in
`Papers.arxiv_2601_12609.NonCylindricalDefs`.

## Main declarations

* `Papers.arxiv_2601_12609.IsNonCylindricalStarlikeLipOneHalfDomain.isLipOneHalfDomain`: every
  non-cylindrical star-like domain of class $\mathrm{Lip}(1, 1/2)$ in
  $\mathbb{R} \times \mathbb{R}^{m+1}$ is a $\mathrm{Lip}(1, 1/2)$ domain.
* `Papers.arxiv_2601_12609.parabolicOscillatingCylinder`,
  `Papers.arxiv_2601_12609.isNonCylindricalStarlikeLipOneHalfDomain_parabolicOscillatingCylinder`,
  and `Papers.arxiv_2601_12609.isLipOneHalfDomain_parabolicOscillatingCylinder`: concrete
  non-cylindrical time-varying cylinder $r < 2 + \tfrac{1}{2}\max(-1, \min(1, s))$ in
  $\mathbb{R} \times \mathbb{R}^2$.

## Source correspondence

* Theorem 6 (`IsNonCylindricalStarlikeLipOneHalfDomain.isLipOneHalfDomain`): Section 2.3 of
  `arXiv:2601.12609`.
-/

public section

namespace Papers.arxiv_2601_12609

open Set Metric Topology
open Internal

/-! ### Every non-cylindrical star-like $\mathrm{Lip}(1, 1/2)$ domain is a $\mathrm{Lip}(1, 1/2)$
domain (Theorem 6) -/

private noncomputable def parabolicRadialChartFun {m : ℕ}
    (φ_rot : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (y₀ η : ℝ)
    (hu_nz : ∀ x' : EuclideanSpace ℝ (Fin m), ∀ y ∈ Metric.ball y₀ η, joinLast (x', y) ≠ 0)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × ℝ) : ℝ := by
  classical
  exact if hy : q.2 ∈ Metric.ball y₀ η then
    (φ_rot (q.1.1, radialUnit (joinLast (q.1.2, q.2)) (hu_nz q.1.2 q.2 hy))) ^ 2 -
      ‖joinLast (q.1.2, q.2)‖ ^ 2
  else 0

private lemma parabolicRadialChartFun_apply {m : ℕ}
    {φ_rot : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    {y₀ η : ℝ}
    {hu_nz : ∀ x' : EuclideanSpace ℝ (Fin m), ∀ y ∈ Metric.ball y₀ η, joinLast (x', y) ≠ 0}
    {t : ℝ} {x' : EuclideanSpace ℝ (Fin m)} {y : ℝ} (hy : y ∈ Metric.ball y₀ η) :
    parabolicRadialChartFun φ_rot y₀ η hu_nz ((t, x'), y) =
      (φ_rot (t, radialUnit (joinLast (x', y)) (hu_nz x' y hy))) ^ 2 -
        ‖joinLast (x', y)‖ ^ 2 := by
  classical
  simp only [parabolicRadialChartFun, hy, ↓reduceDIte]

private lemma parabolicRadialChartFun_lip {m : ℕ}
    {φ_rot : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    {s₀ K₀ M lam₀ s y₀ η r₀ : ℝ}
    (hK₀ : 0 < K₀) (hM : 0 < M) (hlam₀ : 0 < lam₀) (hη : η = lam₀ / 2)
    (hs_cases : s = 1 ∨ s = -1) (hy₀ : y₀ = s * lam₀)
    (hr₀_le : r₀ ≤ η)
    (hφ_rot_sq_lip : ∀ t₁ ω₁ t₂ ω₂,
      |φ_rot (t₁, ω₁) ^ 2 - φ_rot (t₂, ω₂) ^ 2| ≤
        2 * K₀ * M * (Real.sqrt |t₁ - t₂| +
          ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖))
    (ht_lower : ∀ y ∈ Metric.ball y₀ η, lam₀ / 2 ≤ |y|)
    (hu_nz : ∀ x' : EuclideanSpace ℝ (Fin m), ∀ y ∈ Metric.ball y₀ η, joinLast (x', y) ≠ 0) :
    ∀ t₁ x₁ y₁ t₂ x₂ y₂,
      (t₁, x₁) ∈ Metric.ball (s₀, (0 : EuclideanSpace ℝ (Fin m))) r₀ →
      y₁ ∈ Metric.ball y₀ η →
      (t₂, x₂) ∈ Metric.ball (s₀, (0 : EuclideanSpace ℝ (Fin m))) r₀ →
      y₂ ∈ Metric.ball y₀ η →
      |parabolicRadialChartFun φ_rot y₀ η hu_nz ((t₁, x₁), y₁) -
          parabolicRadialChartFun φ_rot y₀ η hu_nz ((t₂, x₂), y₂)| ≤
        (2 * K₀ * M + 4 * K₀ * M / lam₀ + 4 * lam₀) *
          (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by
  have hy₀_abs : |y₀| = lam₀ := by
    rcases hs_cases with rfl | rfl <;> simp [hy₀, abs_of_pos hlam₀]
  intro t₁ x₁ y₁ t₂ x₂ y₂ hp₁ hy₁ hp₂ hy₂
  rw [parabolicRadialChartFun_apply hy₁, parabolicRadialChartFun_apply hy₂]
  set u₁ := joinLast (x₁, y₁)
  set u₂ := joinLast (x₂, y₂)
  have hr₁_ge : lam₀ / 2 ≤ ‖u₁‖ :=
    le_trans (ht_lower y₁ hy₁) (by simpa [u₁] using abs_splitLast_snd_le u₁)
  have hr₂_ge : lam₀ / 2 ≤ ‖u₂‖ :=
    le_trans (ht_lower y₂ hy₂) (by simpa [u₂] using abs_splitLast_snd_le u₂)
  have hr₁_pos : 0 < ‖u₁‖ := by linarith
  have hr₂_pos : 0 < ‖u₂‖ := by linarith
  have hu_diff : ‖u₁ - u₂‖ ≤ ‖x₁ - x₂‖ + |y₁ - y₂| := by
    have hsub : u₁ - u₂ = joinLast (x₁ - x₂, y₁ - y₂) := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [u₁, u₂, PiLp.sub_apply]
    have hsq := norm_joinLast_sq (x₁ - x₂, y₁ - y₂)
    rw [← hsub] at hsq
    nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂),
      sq_abs (y₁ - y₂)]
  have hx₁_lt : ‖x₁‖ < r₀ := by
    have h1 : ‖(t₁, x₁) - (s₀, (0 : EuclideanSpace ℝ (Fin m)))‖ < r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp₁
    simpa using (norm_snd_le ((t₁, x₁) - (s₀, (0 : EuclideanSpace ℝ (Fin m))))).trans_lt h1
  have hx₂_lt : ‖x₂‖ < r₀ := by
    have h1 : ‖(t₂, x₂) - (s₀, (0 : EuclideanSpace ℝ (Fin m)))‖ < r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp₂
    simpa using (norm_snd_le ((t₂, x₂) - (s₀, (0 : EuclideanSpace ℝ (Fin m))))).trans_lt h1
  have hu₁_le : ‖u₁‖ ≤ 2 * lam₀ := by
    rw [Metric.mem_ball, Real.dist_eq] at hy₁
    have hy₁_abs : |y₁| ≤ lam₀ + lam₀ / 2 := by
      have := abs_sub_abs_le_abs_sub y₁ y₀
      linarith [hy₀_abs, hη]
    have hsq : ‖u₁‖ ^ 2 = ‖x₁‖ ^ 2 + y₁ ^ 2 := by simp [u₁]
    have hy₁_sq : y₁ ^ 2 = |y₁| ^ 2 := (sq_abs y₁).symm
    have hx₁_le : ‖x₁‖ ≤ lam₀ / 2 := by linarith [hr₀_le, hη]
    have hsum_sq : ‖x₁‖ ^ 2 + y₁ ^ 2 ≤ (2 * lam₀) ^ 2 := by
      nlinarith [norm_nonneg x₁, abs_nonneg y₁]
    nlinarith [norm_nonneg u₁]
  have hu₂_le : ‖u₂‖ ≤ 2 * lam₀ := by
    rw [Metric.mem_ball, Real.dist_eq] at hy₂
    have hy₂_abs : |y₂| ≤ lam₀ + lam₀ / 2 := by
      have := abs_sub_abs_le_abs_sub y₂ y₀
      linarith [hy₀_abs, hη]
    have hsq : ‖u₂‖ ^ 2 = ‖x₂‖ ^ 2 + y₂ ^ 2 := by simp [u₂]
    have hy₂_sq : y₂ ^ 2 = |y₂| ^ 2 := (sq_abs y₂).symm
    have hx₂_le : ‖x₂‖ ≤ lam₀ / 2 := by linarith [hr₀_le, hη]
    have hsum_sq : ‖x₂‖ ^ 2 + y₂ ^ 2 ≤ (2 * lam₀) ^ 2 := by
      nlinarith [norm_nonneg x₂, abs_nonneg y₂]
    nlinarith [norm_nonneg u₂]
  have hω_dist : ‖(radialUnit u₁ (hu_nz x₁ y₁ hy₁) : EuclideanSpace ℝ (Fin (m + 1))) -
      radialUnit u₂ (hu_nz x₂ y₂ hy₂)‖ ≤ (2 / lam₀) * ‖u₁ - u₂‖ := by
    have hsph := spherical_sub_norm_sq (radialUnit u₁ (hu_nz x₁ y₁ hy₁))
      (radialUnit u₂ (hu_nz x₂ y₂ hy₂)) hr₁_pos hr₂_pos
    rw [norm_smul_radialUnit, norm_smul_radialUnit] at hsph
    have hnum : ‖u₁ - u₂‖ ^ 2 - |‖u₁‖ - ‖u₂‖| ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
      nlinarith [sq_nonneg |‖u₁‖ - ‖u₂‖|]
    have hnonneg_num : 0 ≤ ‖u₁ - u₂‖ ^ 2 - |‖u₁‖ - ‖u₂‖| ^ 2 := by
      have := norm_smul_sub_smul_sq_sub_sq (radialUnit u₁ (hu_nz x₁ y₁ hy₁))
        (radialUnit u₂ (hu_nz x₂ y₂ hy₂)) ‖u₁‖ ‖u₂‖
      rw [norm_smul_radialUnit, norm_smul_radialUnit] at this
      rw [this]
      positivity
    have hprod : lam₀ ^ 2 / 4 ≤ ‖u₁‖ * ‖u₂‖ := by nlinarith
    have hinv : ‖u₁‖⁻¹ * ‖u₂‖⁻¹ ≤ 4 / lam₀ ^ 2 := by
      have h1 := inv_anti₀ (by positivity : 0 < lam₀ ^ 2 / 4) hprod
      rw [mul_inv, inv_div] at h1
      exact h1
    have hsq : ‖(radialUnit u₁ (hu_nz x₁ y₁ hy₁) : EuclideanSpace ℝ (Fin (m + 1))) -
        radialUnit u₂ (hu_nz x₂ y₂ hy₂)‖ ^ 2 ≤ ((2 / lam₀) * ‖u₁ - u₂‖) ^ 2 := by
      calc _ = ‖u₁‖⁻¹ * ‖u₂‖⁻¹ * (‖u₁ - u₂‖ ^ 2 - |‖u₁‖ - ‖u₂‖| ^ 2) := hsph
        _ ≤ (4 / lam₀ ^ 2) * ‖u₁ - u₂‖ ^ 2 := mul_le_mul hinv hnum hnonneg_num (by positivity)
        _ = ((2 / lam₀) * ‖u₁ - u₂‖) ^ 2 := by ring
    nlinarith [norm_nonneg ((radialUnit u₁ (hu_nz x₁ y₁ hy₁) : EuclideanSpace ℝ (Fin (m + 1))) -
      radialUnit u₂ (hu_nz x₂ y₂ hy₂)),
      mul_nonneg (by positivity : 0 ≤ 2 / lam₀) (norm_nonneg (u₁ - u₂))]
  have hω_dist' : ‖(radialUnit u₁ (hu_nz x₁ y₁ hy₁) : EuclideanSpace ℝ (Fin (m + 1))) -
      radialUnit u₂ (hu_nz x₂ y₂ hy₂)‖ ≤ (2 / lam₀) * (‖x₁ - x₂‖ + |y₁ - y₂|) :=
    hω_dist.trans (mul_le_mul_of_nonneg_left hu_diff (by positivity))
  have hterm1 : |φ_rot (t₁, radialUnit u₁ (hu_nz x₁ y₁ hy₁)) ^ 2 -
      φ_rot (t₂, radialUnit u₂ (hu_nz x₂ y₂ hy₂)) ^ 2| ≤
      (2 * K₀ * M + 4 * K₀ * M / lam₀) * (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by
    have hbase := hφ_rot_sq_lip t₁ (radialUnit u₁ (hu_nz x₁ y₁ hy₁))
      t₂ (radialUnit u₂ (hu_nz x₂ y₂ hy₂))
    have harg : Real.sqrt |t₁ - t₂| +
        ‖(radialUnit u₁ (hu_nz x₁ y₁ hy₁) : EuclideanSpace ℝ (Fin (m + 1))) -
          radialUnit u₂ (hu_nz x₂ y₂ hy₂)‖ ≤
        Real.sqrt |t₁ - t₂| + (2 / lam₀) * (‖x₁ - x₂‖ + |y₁ - y₂|) := by
      linarith
    have hmul : 2 * K₀ * M * (Real.sqrt |t₁ - t₂| + (2 / lam₀) * (‖x₁ - x₂‖ + |y₁ - y₂|)) ≤
        (2 * K₀ * M + 4 * K₀ * M / lam₀) * (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by
      have hc1 : 0 ≤ 2 * K₀ * M := by positivity
      have hc2 : 0 ≤ 4 * K₀ * M / lam₀ := by positivity
      have heq : (2 * K₀ * M + 4 * K₀ * M / lam₀) *
            (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) =
          2 * K₀ * M * (Real.sqrt |t₁ - t₂| + (2 / lam₀) * (‖x₁ - x₂‖ + |y₁ - y₂|)) +
            2 * K₀ * M * (‖x₁ - x₂‖ + |y₁ - y₂|) +
            (4 * K₀ * M / lam₀) * Real.sqrt |t₁ - t₂| := by ring
      linarith [mul_nonneg hc1 (add_nonneg (norm_nonneg (x₁ - x₂)) (abs_nonneg (y₁ - y₂))),
        mul_nonneg hc2 (Real.sqrt_nonneg |t₁ - t₂|)]
    exact hbase.trans ((mul_le_mul_of_nonneg_left harg (by positivity)).trans hmul)
  have hterm2 : |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| ≤
      (4 * lam₀) * (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by
    have hdiff : ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = (‖u₁‖ - ‖u₂‖) * (‖u₁‖ + ‖u₂‖) := by ring
    have hsum_le : ‖u₁‖ + ‖u₂‖ ≤ 4 * lam₀ := by linarith
    have hsum_nonneg : 0 ≤ ‖u₁‖ + ‖u₂‖ := by linarith
    calc |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2|
        = |‖u₁‖ - ‖u₂‖| * (‖u₁‖ + ‖u₂‖) := by
            rw [hdiff, abs_mul, abs_of_nonneg hsum_nonneg]
      _ ≤ ‖u₁ - u₂‖ * (4 * lam₀) :=
            mul_le_mul (abs_norm_sub_norm_le u₁ u₂) hsum_le hsum_nonneg (norm_nonneg (u₁ - u₂))
      _ = (4 * lam₀) * ‖u₁ - u₂‖ := mul_comm _ _
      _ ≤ (4 * lam₀) * (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by
            have : ‖u₁ - u₂‖ ≤ ‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂| := by
              linarith [Real.sqrt_nonneg |t₁ - t₂|]
            exact mul_le_mul_of_nonneg_left this (by positivity)
  calc |(φ_rot (t₁, radialUnit u₁ (hu_nz x₁ y₁ hy₁)) ^ 2 - ‖u₁‖ ^ 2) -
        (φ_rot (t₂, radialUnit u₂ (hu_nz x₂ y₂ hy₂)) ^ 2 - ‖u₂‖ ^ 2)|
      = |(φ_rot (t₁, radialUnit u₁ (hu_nz x₁ y₁ hy₁)) ^ 2 -
          φ_rot (t₂, radialUnit u₂ (hu_nz x₂ y₂ hy₂)) ^ 2) - (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2)| := by ring_nf
    _ ≤ |φ_rot (t₁, radialUnit u₁ (hu_nz x₁ y₁ hy₁)) ^ 2 -
          φ_rot (t₂, radialUnit u₂ (hu_nz x₂ y₂ hy₂)) ^ 2| + |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| := abs_sub _ _
    _ ≤ (2 * K₀ * M + 4 * K₀ * M / lam₀ + 4 * lam₀) *
          (‖x₁ - x₂‖ + Real.sqrt |t₁ - t₂| + |y₁ - y₂|) := by linarith

private lemma parabolicRadialChartFun_nondeg {m : ℕ}
    {φ_rot : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    {s₀ K₀ M lam₀ s y₀ η r₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hK₀ : 0 < K₀) (hM : 0 < M) (hη : η = lam₀ / 2)
    (hs_cases : s = 1 ∨ s = -1) (hy₀ : y₀ = s * lam₀)
    (hr₀_bound : r₀ ≤ lam₀ ^ 3 / (16 * K₀ * M + 1))
    (hφ_rot_sq_lip : ∀ t₁ ω₁ t₂ ω₂,
      |φ_rot (t₁, ω₁) ^ 2 - φ_rot (t₂, ω₂) ^ 2| ≤
        2 * K₀ * M * (Real.sqrt |t₁ - t₂| +
          ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖))
    (ht_lower : ∀ y ∈ Metric.ball y₀ η, lam₀ / 2 ≤ |y|)
    (hu_nz : ∀ x' : EuclideanSpace ℝ (Fin m), ∀ y ∈ Metric.ball y₀ η, joinLast (x', y) ≠ 0) :
    ∀ t x' y₁ y₂,
      (t, x') ∈ Metric.ball (s₀, (0 : EuclideanSpace ℝ (Fin m))) r₀ →
      y₁ ∈ Metric.ball y₀ η →
      y₂ ∈ Metric.ball y₀ η →
      (lam₀ / 2) * |y₁ - y₂| ≤
        |parabolicRadialChartFun φ_rot y₀ η hu_nz ((t, x'), y₁) -
          parabolicRadialChartFun φ_rot y₀ η hu_nz ((t, x'), y₂)| := by
  intro t x' y₁ y₂ htx hy₁ hy₂
  rw [parabolicRadialChartFun_apply hy₁, parabolicRadialChartFun_apply hy₂]
  set u₁ := joinLast (x', y₁)
  set u₂ := joinLast (x', y₂)
  set P₁ := φ_rot (t, radialUnit u₁ (hu_nz x' y₁ hy₁)) ^ 2
  set P₂ := φ_rot (t, radialUnit u₂ (hu_nz x' y₂ hy₂)) ^ 2
  have ht_sign : 0 ≤ y₁ * y₂ := by
    rw [Metric.mem_ball, Real.dist_eq] at hy₁ hy₂
    have h1 := abs_lt.1 hy₁
    have h2 := abs_lt.1 hy₂
    rcases hs_cases with rfl | rfl
    · simp only [hy₀, one_mul, hη] at h1 h2
      have hy1_pos : 0 < y₁ := by linarith
      have hy2_pos : 0 < y₂ := by linarith
      exact mul_nonneg hy1_pos.le hy2_pos.le
    · simp only [hy₀, neg_one_mul, hη] at h1 h2
      have hy1_neg : y₁ < 0 := by linarith
      have hy2_neg : y₂ < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos hy1_neg.le hy2_neg.le
  have hω_step := norm_radialUnit_sub_le_of_same_init (x' := x') hlam₀
    (ht_lower y₁ hy₁) (ht_lower y₂ hy₂) ht_sign
  have hx'_lt : ‖x'‖ < lam₀ ^ 3 / (16 * K₀ * M + 1) := by
    have h1 : ‖(t, x') - (s₀, (0 : EuclideanSpace ℝ (Fin m)))‖ < r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using htx
    have h2 : ‖x'‖ < r₀ := by
      simpa using (norm_snd_le ((t, x') - (s₀, (0 : EuclideanSpace ℝ (Fin m))))).trans_lt h1
    exact lt_of_lt_of_le h2 hr₀_bound
  have hlip_term : |P₁ - P₂| ≤ (lam₀ / 2) * |y₁ - y₂| := by
    have h1 : |P₁ - P₂| ≤ 2 * K₀ * M * ‖(radialUnit u₁ (hu_nz x' y₁ hy₁) :
        EuclideanSpace ℝ (Fin (m + 1))) - radialUnit u₂ (hu_nz x' y₂ hy₂)‖ := by
      simpa [P₁, P₂] using hφ_rot_sq_lip t (radialUnit u₁ (hu_nz x' y₁ hy₁))
        t (radialUnit u₂ (hu_nz x' y₂ hy₂))
    have h2 : 2 * K₀ * M * ((4 * ‖x'‖ / lam₀ ^ 2) * |y₁ - y₂|) ≤ (lam₀ / 2) * |y₁ - y₂| := by
      have hcoef : 2 * K₀ * M * (4 * ‖x'‖ / lam₀ ^ 2) ≤ lam₀ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hlam₀)]
        have h3 : ‖x'‖ * (16 * K₀ * M + 1) ≤ lam₀ ^ 3 :=
          (le_div_iff₀ (by positivity)).1 hx'_lt.le
        nlinarith [norm_nonneg x']
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg (y₁ - y₂))
    exact h1.trans ((mul_le_mul_of_nonneg_left hω_step (by positivity)).trans h2)
  have hnorm_diff : ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = (y₁ + y₂) * (y₁ - y₂) := by
    have h1 := norm_joinLast_sq (x', y₁)
    have h2 := norm_joinLast_sq (x', y₂)
    dsimp [u₁, u₂]
    linarith
  have hsum_y : lam₀ ≤ |y₁ + y₂| := by
    rw [Metric.mem_ball, Real.dist_eq] at hy₁ hy₂
    have h1 := abs_lt.1 hy₁
    have h2 := abs_lt.1 hy₂
    rcases hs_cases with rfl | rfl
    · simp only [hy₀, one_mul, hη] at h1 h2
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [hy₀, neg_one_mul, hη] at h1 h2
      rw [abs_of_neg (by linarith)]
      linarith
  have hquad_term : lam₀ * |y₁ - y₂| ≤ |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| := by
    rw [hnorm_diff, abs_mul]
    exact mul_le_mul_of_nonneg_right hsum_y (abs_nonneg (y₁ - y₂))
  have htri := abs_sub_abs_le_abs_sub (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) (P₁ - P₂)
  have hrew : (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) - (P₁ - P₂) = -((P₁ - ‖u₁‖ ^ 2) - (P₂ - ‖u₂‖ ^ 2)) := by
    ring
  rw [hrew, abs_neg] at htri
  linarith

/-- **Theorem 6.** Every non-cylindrical star-like domain of class $\mathrm{Lip}(1, 1/2)$ in
$\mathbb{R} \times \mathbb{R}^{m+1}$ is a $\mathrm{Lip}(1, 1/2)$ domain. -/
theorem IsNonCylindricalStarlikeLipOneHalfDomain.isLipOneHalfDomain {m : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsNonCylindricalStarlikeLipOneHalfDomain Ω) :
    IsLipOneHalfDomain Ω := by
  have hconn := isConnected_of_isNonCylindricalStarlikeLipOneHalfDomain hΩ
  have hfr_cl := (frontier_closure_eq_frontier_of_isNonCylindricalStarlikeLipOneHalfDomain hΩ).symm
  obtain ⟨hopen, φ, M, δ₀, K₀, hM, hδ₀, hK₀, hbounds, hlip, hΩ_eq⟩ :=
    isNonCylindricalStarlikeLipOneHalfDomain_iff.mp hΩ
  rw [isLipOneHalfDomain_iff]
  refine ⟨hopen, hconn, hfr_cl, ?_⟩
  intro X₀ hX₀
  rw [hΩ_eq, frontier_radialTimeSet_eq hM hδ₀ hK₀ hbounds hlip] at hX₀
  rcases X₀ with ⟨s₀, x₀⟩
  obtain ⟨ω₀, hx₀_eq⟩ := hX₀
  dsimp only at hx₀_eq
  subst hx₀_eq
  set lam₀ := φ (s₀, ω₀)
  have hlam₀ : 0 < lam₀ := lt_trans hδ₀ (hbounds s₀ ω₀).1
  obtain ⟨R, s, hR_det, hs_cases, hR_last⟩ := exists_oriented_rotation_to_last ω₀
  have hs_sq : s ^ 2 = 1 := by
    rcases hs_cases with rfl | rfl <;> norm_num
  set y₀ := s * lam₀
  have hy₀_abs : |y₀| = lam₀ := by
    rcases hs_cases with rfl | rfl <;> simp [y₀, abs_of_pos hlam₀]
  let φ_rot : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ :=
    fun q => φ (q.1, ⟨R q.2, by simp⟩)
  have hφ_rot_bounds : ∀ t ω, δ₀ < φ_rot (t, ω) ∧ φ_rot (t, ω) < K₀ := fun t ω => hbounds _ _
  have hφ_rot_lip : ∀ t₁ ω₁ t₂ ω₂,
      |φ_rot (t₁, ω₁) - φ_rot (t₂, ω₂)| ≤
        M * (Real.sqrt |t₁ - t₂| +
          ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖) := by
    intro t₁ ω₁ t₂ ω₂
    simpa [φ_rot, ← map_sub] using hlip t₁ ⟨R ω₁, by simp⟩ t₂ ⟨R ω₂, by simp⟩
  have hφ_rot_sq_lip : ∀ t₁ ω₁ t₂ ω₂,
      |φ_rot (t₁, ω₁) ^ 2 - φ_rot (t₂, ω₂) ^ 2| ≤
        2 * K₀ * M * (Real.sqrt |t₁ - t₂| +
          ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖) := by
    intro t₁ ω₁ t₂ ω₂
    have hdiff : φ_rot (t₁, ω₁) ^ 2 - φ_rot (t₂, ω₂) ^ 2 =
        (φ_rot (t₁, ω₁) - φ_rot (t₂, ω₂)) * (φ_rot (t₁, ω₁) + φ_rot (t₂, ω₂)) := by ring
    have hsum : φ_rot (t₁, ω₁) + φ_rot (t₂, ω₂) ≤ 2 * K₀ := by
      linarith [(hφ_rot_bounds t₁ ω₁).2, (hφ_rot_bounds t₂ ω₂).2]
    have hpos_sum : 0 ≤ φ_rot (t₁, ω₁) + φ_rot (t₂, ω₂) := by
      linarith [hδ₀, (hφ_rot_bounds t₁ ω₁).1, (hφ_rot_bounds t₂ ω₂).1]
    rw [hdiff, abs_mul, abs_of_nonneg hpos_sum]
    calc |φ_rot (t₁, ω₁) - φ_rot (t₂, ω₂)| * (φ_rot (t₁, ω₁) + φ_rot (t₂, ω₂))
        ≤ (M * (Real.sqrt |t₁ - t₂| + ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖)) *
            (2 * K₀) :=
          mul_le_mul (hφ_rot_lip t₁ ω₁ t₂ ω₂) hsum hpos_sum (by positivity)
      _ = 2 * K₀ * M * (Real.sqrt |t₁ - t₂| +
            ‖(ω₁ : EuclideanSpace ℝ (Fin (m + 1))) - ω₂‖) := by ring
  let η : ℝ := lam₀ / 2
  have hη : 0 < η := half_pos hlam₀
  let r₀ : ℝ := min η (lam₀ ^ 3 / (16 * K₀ * M + 1))
  have hr₀ : 0 < r₀ := lt_min hη (by positivity)
  have ht_lower : ∀ y ∈ Metric.ball y₀ η, lam₀ / 2 ≤ |y| := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have habs := abs_lt.1 hy
    rcases hs_cases with rfl | rfl
    · simp only [y₀, one_mul, η] at habs
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [y₀, neg_one_mul, η] at habs
      rw [abs_of_neg (by linarith)]
      linarith
  have hu_nz : ∀ x' : EuclideanSpace ℝ (Fin m), ∀ y ∈ Metric.ball y₀ η,
      joinLast (x', y) ≠ 0 := by
    intro x' y hy h
    have h1 : y = 0 := by
      simpa using congrArg (fun z => z.ofLp (Fin.last m)) h
    have h2 : |y| = 0 := by simp [h1]
    linarith [ht_lower y hy]
  let f_real := parabolicRadialChartFun φ_rot y₀ η hu_nz
  let a : ℝ × EuclideanSpace ℝ (Fin m) := (s₀, 0)
  have hf_zero : f_real (a, y₀) = 0 := by
    have hy₀_mem : y₀ ∈ Metric.ball y₀ η := Metric.mem_ball_self hη
    change parabolicRadialChartFun φ_rot y₀ η hu_nz ((s₀, 0), y₀) = 0
    rw [parabolicRadialChartFun_apply hy₀_mem]
    have hjoin : joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀) =
        lam₀ • joinLast ((0 : EuclideanSpace ℝ (Fin m)), s) := by
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp [y₀, mul_comm]
    have hnorm_join : ‖joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀)‖ = lam₀ := by
      have hsq := norm_joinLast_sq ((0 : EuclideanSpace ℝ (Fin m)), y₀)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        at hsq
      have hsq2 : ‖joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀)‖ ^ 2 = lam₀ ^ 2 := by
        rw [hsq, ← sq_abs y₀, hy₀_abs]
      nlinarith [norm_nonneg (joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀))]
    have hunit : radialUnit (joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀)) (hu_nz 0 y₀ hy₀_mem) =
        ⟨joinLast (0, s), by
          rw [mem_sphere_zero_iff_norm]
          have hsq := norm_joinLast_sq ((0 : EuclideanSpace ℝ (Fin m)), s)
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
            hs_sq] at hsq
          nlinarith [norm_nonneg (joinLast ((0 : EuclideanSpace ℝ (Fin m)), s))]⟩ := by
      ext1
      rw [coe_radialUnit, hnorm_join, hjoin, smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul]
    rw [hunit, hnorm_join]
    simp [φ_rot, hR_last, lam₀]
  let M₁ : ℝ := 2 * K₀ * M + 4 * K₀ * M / lam₀ + 4 * lam₀
  have hM₁ : 0 < M₁ := by positivity
  let K₂ : ℝ := lam₀ / 2
  have hK₂ : 0 < K₂ := half_pos hlam₀
  have hf_lip := parabolicRadialChartFun_lip (s₀ := s₀) (r₀ := r₀) hK₀ hM hlam₀ rfl hs_cases rfl
    (min_le_left _ _) hφ_rot_sq_lip ht_lower hu_nz
  have hf_nondeg := parabolicRadialChartFun_nondeg (s₀ := s₀) (r₀ := r₀) hlam₀ hK₀ hM rfl hs_cases
    rfl (min_le_right _ _) hφ_rot_sq_lip ht_lower hu_nz
  let U_1 : Set (EuclideanSpace ℝ (Fin 1)) := realEquivE1 '' Metric.ball y₀ η
  have hU_1_open : IsOpen U_1 := realEquivE1.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  let b₁ : EuclideanSpace ℝ (Fin 1) := realEquivE1 y₀
  have hb₁ : b₁ ∈ U_1 := ⟨y₀, Metric.mem_ball_self hη, rfl⟩
  let f₁ : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun q => realEquivE1 (f_real (q.1, realEquivE1.symm q.2))
  obtain ⟨V_m, φ₁, hVm_open, ha_Vm, _, _, hφ₁_lip_on, hzero_set, -⟩ :=
    parabolic_implicitFunctionTheorem (a := a) (b := b₁) (f := f₁)
      Metric.isOpen_ball hU_1_open
      (Metric.mem_ball_self hr₀) hb₁
      (by simp [f₁, b₁, hf_zero]) hM₁ hK₂
      (fun t x y s z w htx hy hsz hw => by
        obtain ⟨y₁, hy₁, rfl⟩ := hy
        obtain ⟨y₂, hy₂, rfl⟩ := hw
        simp only [f₁, LinearIsometryEquiv.symm_apply_apply, ← map_sub,
          LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        exact hf_lip t x y₁ s z y₂ htx hy₁ hsz hy₂)
      (fun t x y w htx hy hw => by
        obtain ⟨y₁, hy₁, rfl⟩ := hy
        obtain ⟨y₂, hy₂, rfl⟩ := hw
        simp only [f₁, LinearIsometryEquiv.symm_apply_apply, ← map_sub,
          LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        exact hf_nondeg t x y₁ y₂ htx hy₁ hy₂)
  obtain ⟨L₁, hL₁, hφ₁_lip⟩ := isLipOneHalfOn_iff.mp hφ₁_lip_on
  let ψ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun u => realEquivE1.symm (φ₁ u)
  have hψ_center : ψ a = y₀ := by
    have hmem : (a, b₁) ∈
        {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin 1) |
          p ∈ V_m ∧ y ∈ U_1 ∧ f₁ (p, y) = 0} :=
      ⟨ha_Vm, hb₁, by simp [f₁, b₁, hf_zero]⟩
    rw [hzero_set] at hmem
    obtain ⟨u', -, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hφb⟩
    simp [ψ, hφb, b₁]
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hVm_open a ha_Vm
  have hr_eb_sub : euclidBallSpaceTime a r ⊆ V_m :=
    (euclidBallSpaceTime_subset_ball a r).trans hr_sub
  have hψ_lip : IsLipOneHalfOn ψ (euclidBallSpaceTime a r) := by
    rw [isLipOneHalfOn_iff]
    refine ⟨L₁, hL₁, fun u hu v hv => ?_⟩
    calc ‖ψ u - ψ v‖
        = ‖realEquivE1.symm (φ₁ u - φ₁ v)‖ := by rw [← map_sub]
      _ = ‖φ₁ u - φ₁ v‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ L₁ * (Real.sqrt |u.1 - v.1| + ‖u.2 - v.2‖) :=
          hφ₁_lip u (hr_eb_sub hu) v (hr_eb_sub hv)
  refine ⟨R, a, r, y₀, η, ψ, hR_det, hr, hη, hψ_lip, ?_⟩
  dsimp only
  let Φ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => (p.1, R p.2)
  have hΦ_inj : Function.Injective Φ := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    exact Prod.ext h1 (R.injective h2)
  have hX₀_eq : (s₀, lam₀ • (ω₀ : EuclideanSpace ℝ (Fin (m + 1)))) =
      Φ (s₀, joinLast (0, y₀)) := by
    ext1
    · rfl
    · have hjoin : joinLast ((0 : EuclideanSpace ℝ (Fin m)), y₀) =
          lam₀ • joinLast ((0 : EuclideanSpace ℝ (Fin m)), s) := by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp [y₀, mul_comm]
      change lam₀ • (ω₀ : EuclideanSpace ℝ (Fin (m + 1))) = R (joinLast (0, y₀))
      rw [hjoin, map_smul, hR_last]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(s₀, joinLast (0, y₀)), ⟨?_, ?_⟩, hX₀_eq.symm⟩
    · simpa [a] using mem_euclidBallSpaceTime_self (c := a) hr
    · simp [Metric.mem_ball_self hη]
  · refine ⟨(s₀, joinLast (0, y₀)), ⟨?_, ?_⟩, hX₀_eq.symm⟩
    · simpa [a] using mem_euclidBallSpaceTime_self (c := a) hr
    · simp [a, hψ_center]
  · ext X
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, ⟨hqr, hqy⟩, rfl⟩, hX_fr⟩
      refine ⟨⟨q, ⟨hqr, hqy⟩, rfl⟩, ⟨q, ⟨hqr, ?_⟩, rfl⟩⟩
      rw [hΩ_eq, frontier_radialTimeSet_eq hM hδ₀ hK₀ hbounds hlip, mem_ofPred_eq] at hX_fr
      obtain ⟨ω, hRq⟩ := hX_fr
      let ω' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        ⟨R.symm ω, by simp⟩
      have hq2_eq : q.2 = φ_rot (q.1, ω') • (ω' : EuclideanSpace ℝ (Fin (m + 1))) := by
        have : R q.2 = φ (q.1, ω) • (ω : EuclideanSpace ℝ (Fin (m + 1))) := hRq
        calc q.2 = R.symm (R q.2) := (R.symm_apply_apply q.2).symm
          _ = R.symm (φ (q.1, ω) • (ω : EuclideanSpace ℝ (Fin (m + 1)))) := by rw [this]
          _ = φ_rot (q.1, ω') • (ω' : EuclideanSpace ℝ (Fin (m + 1))) := by
            simp [φ_rot, ω', map_smul]
      have hq2_nz : q.2 ≠ 0 := by
        have h := hu_nz (splitLast q.2).1 (splitLast q.2).2 hqy
        rwa [joinLast_splitLast] at h
      have hω'_norm : ‖(ω' : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
        mem_sphere_zero_iff_norm.1 ω'.2
      have hφ_rot_pos : 0 < φ_rot (q.1, ω') := lt_trans hδ₀ (hφ_rot_bounds q.1 ω').1
      have hnorm_q2 : ‖q.2‖ = φ_rot (q.1, ω') := by
        have := congrArg norm hq2_eq
        simpa [norm_smul, Real.norm_of_nonneg hφ_rot_pos.le, hω'_norm] using this
      have hunit_q2 : radialUnit q.2 hq2_nz = ω' := by
        have h12 : radialUnit q.2 hq2_nz =
            radialUnit (φ_rot (q.1, ω') • (ω' : EuclideanSpace ℝ (Fin (m + 1))))
            (smul_ne_zero hφ_rot_pos.ne' (sphere_one_ne_zero ω')) := by
          ext1
          simp [coe_radialUnit, hq2_eq]
        exact h12.trans (radialUnit_smul ω' hφ_rot_pos)
      have hunit_join : radialUnit (joinLast ((splitLast q.2).1, (splitLast q.2).2))
          (hu_nz (splitLast q.2).1 (splitLast q.2).2 hqy) = ω' := by
        ext1
        have hjl : joinLast ((splitLast q.2).1, (splitLast q.2).2) = q.2 := joinLast_splitLast q.2
        rw [coe_radialUnit, hjl, ← coe_radialUnit q.2 hq2_nz]
        exact congrArg Subtype.val hunit_q2
      have hf_val : f_real ((q.1, (splitLast q.2).1), (splitLast q.2).2) = 0 := by
        change parabolicRadialChartFun φ_rot y₀ η hu_nz
          ((q.1, (splitLast q.2).1), (splitLast q.2).2) = 0
        rw [parabolicRadialChartFun_apply hqy, hunit_join]
        have hjl : joinLast ((splitLast q.2).1, (splitLast q.2).2) = q.2 := joinLast_splitLast q.2
        rw [hjl, hnorm_q2, sub_self]
      have hmem_z : ((q.1, (splitLast q.2).1), realEquivE1 (splitLast q.2).2) ∈
          {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin 1) |
            p ∈ V_m ∧ y ∈ U_1 ∧ f₁ (p, y) = 0} :=
        ⟨hr_eb_sub hqr, ⟨(splitLast q.2).2, hqy, rfl⟩, by simp [f₁, hf_val]⟩
      rw [hzero_set] at hmem_z
      obtain ⟨u', -, heq⟩ := hmem_z
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hφ_eq⟩
      dsimp only [ψ]
      rw [hφ_eq, LinearIsometryEquiv.symm_apply_apply]
    · rintro ⟨⟨q, ⟨hqr, hqy⟩, rfl⟩, ⟨q', «hq'Σ», heq⟩⟩
      have hq_eq : q' = q := hΦ_inj heq
      rw [hq_eq] at «hq'Σ»
      refine ⟨⟨q, ⟨hqr, hqy⟩, rfl⟩, ?_⟩
      rw [hΩ_eq, frontier_radialTimeSet_eq hM hδ₀ hK₀ hbounds hlip, mem_ofPred_eq]
      have hφ_eq : φ₁ (q.1, (splitLast q.2).1) = realEquivE1 (splitLast q.2).2 := by
        apply realEquivE1.symm.injective
        simpa [ψ] using «hq'Σ».2
      have hmem_z : ((q.1, (splitLast q.2).1), realEquivE1 (splitLast q.2).2) ∈
          {(p, y) : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin 1) |
            p ∈ V_m ∧ y ∈ U_1 ∧ f₁ (p, y) = 0} := by
        rw [hzero_set]
        exact ⟨(q.1, (splitLast q.2).1), hr_eb_sub hqr, by simp [hφ_eq]⟩
      obtain ⟨-, -, hf1_zero⟩ := hmem_z
      have hf_val : f_real ((q.1, (splitLast q.2).1), (splitLast q.2).2) = 0 := by
        dsimp only [f₁] at hf1_zero
        rw [LinearIsometryEquiv.symm_apply_apply] at hf1_zero
        exact realEquivE1.injective (hf1_zero.trans (map_zero realEquivE1).symm)
      have hq2_nz : q.2 ≠ 0 := by
        have h := hu_nz (splitLast q.2).1 (splitLast q.2).2 hqy
        rwa [joinLast_splitLast] at h
      change parabolicRadialChartFun φ_rot y₀ η hu_nz
        ((q.1, (splitLast q.2).1), (splitLast q.2).2) = 0 at hf_val
      rw [parabolicRadialChartFun_apply hqy, sub_eq_zero] at hf_val
      set ω' := radialUnit (joinLast ((splitLast q.2).1, (splitLast q.2).2))
        (hu_nz (splitLast q.2).1 (splitLast q.2).2 hqy)
      have hjl : joinLast ((splitLast q.2).1, (splitLast q.2).2) = q.2 := joinLast_splitLast q.2
      rw [hjl] at hf_val
      have hnorm_eq : ‖q.2‖ = φ_rot (q.1, ω') := by
        have h1 : 0 ≤ ‖q.2‖ := norm_nonneg q.2
        have h2 : 0 ≤ φ_rot (q.1, ω') := (lt_trans hδ₀ (hφ_rot_bounds q.1 ω').1).le
        nlinarith
      have hunit_eq : radialUnit q.2 hq2_nz = ω' := by
        ext1
        rw [coe_radialUnit, ← hjl]
        exact (coe_radialUnit (joinLast ((splitLast q.2).1, (splitLast q.2).2)) _).symm
      have hq2_rep : q.2 = φ_rot (q.1, ω') • (ω' : EuclideanSpace ℝ (Fin (m + 1))) := by
        rw [← hnorm_eq, ← hunit_eq]
        exact (norm_smul_radialUnit q.2 hq2_nz).symm
      refine ⟨⟨R ω', by simp⟩, ?_⟩
      change R q.2 = φ (q.1, ⟨R ω', by simp⟩) • (R ω' : EuclideanSpace ℝ (Fin (m + 1)))
      rw [hq2_rep, map_smul]

/-! ### Concrete non-cylindrical time-varying cylinder witness -/

/-- The non-cylindrical time-varying cylinder in $\mathbb{R} \times \mathbb{R}^2$ bounded in
cylindrical coordinates by $r = 2 + \tfrac{1}{2}\mathrm{clamp}(s)$, where
$\mathrm{clamp}(s) = \max(-1, \min(1, s))$. -/
def parabolicOscillatingCylinder : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : ℝ),
    0 ≤ r ∧ r < 2 + (1 / 2) * max (-1) (min 1 p.1) ∧ p.2 = r • (ω : EuclideanSpace ℝ (Fin 2))}

/-- The time-varying cylinder `parabolicOscillatingCylinder` is a non-cylindrical star-like domain
of class $\mathrm{Lip}(1, 1/2)$. -/
theorem isNonCylindricalStarlikeLipOneHalfDomain_parabolicOscillatingCylinder :
    IsNonCylindricalStarlikeLipOneHalfDomain parabolicOscillatingCylinder := by
  refine isNonCylindricalStarlikeLipOneHalfDomain_of_radialFun
    (φ := fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      2 + (1 / 2) * max (-1) (min 1 q.1))
    (M := 1) (δ₀ := 1) (K₀ := 3) zero_lt_one zero_lt_one (by norm_num) ?_ ?_
  · intro s _
    have hlo : (-1 : ℝ) ≤ max (-1) (min 1 s) := le_max_left _ _
    have hhi : max (-1) (min 1 s) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    constructor <;> linarith
  · intro t₁ ω₁ t₂ ω₂
    have hsub : 2 + (1 / 2) * max (-1) (min 1 t₁) - (2 + (1 / 2) * max (-1) (min 1 t₂)) =
        (1 / 2) * (max (-1) (min 1 t₁) - max (-1) (min 1 t₂)) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_mul]
    have hclamp_lip : |max (-1 : ℝ) (min 1 t₁) - max (-1) (min 1 t₂)| ≤ |t₁ - t₂| := by
      rcases le_total t₁ t₂ with h12 | h21
      · rw [abs_of_nonpos (sub_nonpos.2 h12), neg_sub, abs_le]
        simp only [max_def, min_def]
        split_ifs <;> constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h21), abs_le]
        simp only [max_def, min_def]
        split_ifs <;> constructor <;> linarith
    have hsin_sqrt : |max (-1 : ℝ) (min 1 t₁) - max (-1) (min 1 t₂)| ≤ 2 * Real.sqrt |t₁ - t₂| := by
      by_cases hle : |t₁ - t₂| ≤ 1
      · have hsq : Real.sqrt |t₁ - t₂| ^ 2 = |t₁ - t₂| := Real.sq_sqrt (abs_nonneg _)
        have hrt_le : Real.sqrt |t₁ - t₂| ≤ 1 := by
          nlinarith [Real.sqrt_nonneg |t₁ - t₂|]
        nlinarith [Real.sqrt_nonneg |t₁ - t₂|]
      · push Not at hle
        have h1 : |max (-1 : ℝ) (min 1 t₁) - max (-1) (min 1 t₂)| ≤ 2 := by
          rw [abs_le]
          simp only [max_def, min_def]
          split_ifs <;> constructor <;> linarith
        have hrt_ge : 1 ≤ Real.sqrt |t₁ - t₂| := by
          have hsq : Real.sqrt |t₁ - t₂| ^ 2 = |t₁ - t₂| := Real.sq_sqrt (abs_nonneg _)
          nlinarith [Real.sqrt_nonneg |t₁ - t₂|]
        linarith
    linarith [norm_nonneg ((ω₁ : EuclideanSpace ℝ (Fin 2)) - ω₂)]

/-- By Theorem 6, the oscillating cylinder `parabolicOscillatingCylinder` is a
$\mathrm{Lip}(1, 1/2)$ domain in $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isLipOneHalfDomain_parabolicOscillatingCylinder :
    IsLipOneHalfDomain parabolicOscillatingCylinder :=
  isNonCylindricalStarlikeLipOneHalfDomain_parabolicOscillatingCylinder.isLipOneHalfDomain

end Papers.arxiv_2601_12609
