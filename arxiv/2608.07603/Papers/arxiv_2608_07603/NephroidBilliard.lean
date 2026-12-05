module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidBilliardLevelSet
public import Papers.arxiv_2608_07603.NephroidBilliardString
public import Papers.arxiv_2608_07603.AlgebraicSurface
public import Papers.arxiv_2608_07603.PiecewiseAlgebraic
public import Papers.arxiv_2608_07603.NephroidCaustic
public import TauCeti.Analysis.Analytic.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algebraicity of Billiard Tables with Nephroid Caustic

Formalizes the Main Theorem for the convexified upper half of the nephroid in Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, lines 126, 155, 161–205, 300–304), building on the
local analytic level-curve theory (`NephroidBilliardLevelSet`) and string construction
(`NephroidBilliardString`):

1. **Lemma 1 specialization and Lemma 3 branch gluing**: specializes
   `rational_surface_contained_in_algebraic_surface` to all four rational sign branches `(ε₁, ε₂)`
   and to constant level `L₀`, and proves Lemma 3 branch gluing
   (`nephroid_billiard_sign_branch_gluing`).
2. **Main Theorems and non-vacuity witness**: proves `main_theorem_nephroid_billiard_algebraic`,
   its `nephroidParam` and `ContDiffOn ℝ 1` variants, and `nephroid_billiard_witness`.

## Main declarations

- `Papers.arxiv_2608_07603.exists_trivariate_nephroid_branch`,
  `Papers.arxiv_2608_07603.nephroidStringLength_nonconst`,
  `Papers.arxiv_2608_07603.exists_bivariate_nephroid_level_eq_zero`,
  `Papers.arxiv_2608_07603.exists_bivariate_nephroid_branch_level_eq_zero`,
  `Papers.arxiv_2608_07603.nephroid_billiard_sign_branch_gluing`,
  `Papers.arxiv_2608_07603.nephroid_billiard_analytic_branch_gluing`.
- `Papers.arxiv_2608_07603.main_theorem_nephroid_billiard_algebraic`,
  `Papers.arxiv_2608_07603.main_theorem_nephroidParam_billiard_algebraic`,
  `Papers.arxiv_2608_07603.main_theorem_nephroid_billiard_algebraic_contDiff`,
  `Papers.arxiv_2608_07603.nephroid_billiard_witness`.

## Source correspondence

Formalizes `main.tex`, lines 126, 155, 161–205, and 300–304.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Lemma 1 specialization, 4-branch algebraicity, and Lemma 3 gluing -/

section Lemma1AndBranchGluing

/-- **Lemma 1 specialization to the nephroid**: for any real weights `ε₁, ε₂ : ℝ`, the rational
branch surface `(nephroidTangentX, nephroidTangentY, L_{ε₁, ε₂})` is contained in a nonzero
trivariate real algebraic surface `F = 0`. -/
theorem exists_trivariate_nephroid_branch (ε₁ ε₂ : ℝ) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧
      ∀ t₁ t₂ : ℝ,
        t₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
        t₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
        Real.sin (2 * (t₁ - t₂)) ≠ 0 →
        MvPolynomial.eval
          ![nephroidTangentX t₁ t₂, nephroidTangentY t₁ t₂,
            (16 / 3) + 2 * (Real.sin t₁ - Real.sin t₂) +
              ε₁ * nephroidSignedSeg₁ t₁ t₂ + ε₂ * nephroidSignedSeg₂ t₁ t₂] F = 0 := by
  obtain ⟨PX, QX, PY, QY, PL, QL, hrat⟩ := nephroidTangent_and_string_real_rational ε₁ ε₂
  have hpi6 := nephroidUpperDomain_pi_div_six_witness.1
  have h0 := hrat (-Real.pi / 6) (Real.pi / 6)
    ⟨hpi6.1, lt_trans hpi6.2.1 hpi6.2.2.1⟩ ⟨lt_trans hpi6.1 hpi6.2.1, hpi6.2.2.1⟩
    (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hpi6)
  have hQX : QX ≠ 0 := fun h ↦ h0.1 (by simp [h])
  have hQY : QY ≠ 0 := fun h ↦ h0.2.1 (by simp [h])
  have hQL : QL ≠ 0 := fun h ↦ h0.2.2.1 (by simp [h])
  obtain ⟨F, hF, -, hFeval⟩ := rational_surface_contained_in_algebraic_surface PX PY PL QX QY QL
    hQX hQY hQL
  refine ⟨F, hF, fun t₁ t₂ ht₁ ht₂ hsin ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, hx, hy, hl⟩ := hrat t₁ t₂ ht₁ ht₂ hsin
  rw [hx, hy, hl]
  exact hFeval ![Real.tan (t₁ / 2), Real.tan (t₂ / 2)] hq1 hq2 hq3

private lemma mem_nephroidUpperDomain_pi_div_twelve :
    ((-Real.pi / 12 : ℝ), (Real.pi / 12 : ℝ)) ∈ nephroidUpperDomain := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith [Real.pi_pos]

/-- Exact evaluation `nephroidStringLength (-π / 6) (π / 6) = 20 / 3`. -/
lemma nephroidStringLength_pi_div_six :
    nephroidStringLength (-Real.pi / 6) (Real.pi / 6) = 20 / 3 := by
  rw [nephroidStringLength_eq nephroidUpperDomain_pi_div_six_witness.1]
  have h1 : (-Real.pi / 6 + Real.pi / 6) / 2 = 0 := by ring
  have h2 : (Real.pi / 6 - (-Real.pi / 6)) / 2 = Real.pi / 6 := by ring
  have h3 : Real.pi / 6 - (-Real.pi / 6) = Real.pi / 3 := by ring
  rw [h1, h2, h3, Real.cos_zero, Real.sin_pi_div_six, Real.cos_pi_div_three]
  norm_num

/-- Non-constancy of `nephroidStringLength` on `nephroidUpperDomain`, witnessed by
`(-π / 6, π / 6)` and `(-π / 12, π / 12)`. -/
theorem nephroidStringLength_nonconst :
    nephroidStringLength (-Real.pi / 6) (Real.pi / 6) ≠
      nephroidStringLength (-Real.pi / 12) (Real.pi / 12) := by
  rw [nephroidStringLength_pi_div_six,
    nephroidStringLength_eq mem_nephroidUpperDomain_pi_div_twelve]
  have h1 : (-Real.pi / 12 + Real.pi / 12) / 2 = 0 := by ring
  have h2 : (Real.pi / 12 - (-Real.pi / 12)) / 2 = Real.pi / 12 := by ring
  have h3 : Real.pi / 12 - (-Real.pi / 12) = Real.pi / 6 := by ring
  rw [h1, h2, h3, Real.cos_zero]
  have hsin_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 12) < 1 / 2 := by
    simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 12 < Real.pi / 6)
  have hcos_gt : 1 / 2 < Real.cos (Real.pi / 6) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3)
  have hpow : Real.sin (Real.pi / 12) ^ 3 < (1 / 2) ^ 3 :=
    pow_lt_pow_left₀ hsin_lt hsin_pos.le (by norm_num)
  have hdiv : Real.sin (Real.pi / 12) ^ 3 / Real.cos (Real.pi / 6) < 1 / 4 := by
    rw [div_lt_iff₀ (by linarith : 0 < Real.cos (Real.pi / 6))]
    nlinarith
  have hmul : (16 / 3 : ℝ) * 1 * Real.sin (Real.pi / 12) ^ 3 / Real.cos (Real.pi / 6) < 4 / 3 := by
    rw [mul_one, mul_div_assoc]; linarith
  linarith

private lemma nephroidSignedSeg_symm_mul_cos {t : ℝ}
    (hsin : Real.sin (2 * (-t - t)) ≠ 0) :
    nephroidSignedSeg₁ (-t) t * Real.cos (2 * t) = (nephroidParam t).1 ∧
      nephroidSignedSeg₂ (-t) t * Real.cos (2 * t) = (nephroidParam t).1 := by
  have hx0 : nephroidTangentX (-t) t = 0 := by
    rw [nephroidTangentX_def, show -t - 2 * t = -(3 * t) by ring,
      show 2 * -t - t = -(3 * t) by ring, show 2 * -t + t = -t by ring,
      show -t + 2 * t = t by ring, Real.cos_neg, Real.cos_neg]
    ring
  obtain ⟨hu1, hu2⟩ := nephroidTangentPoint_eq_add_unitTangent hsin
  have hfst1 := congrArg Prod.fst hu1
  have hfst2 := congrArg Prod.fst hu2
  simp only [nephroidTangentPoint_fst, hx0, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
    smul_eq_mul, mul_neg, Real.cos_neg, nephroidParam_neg] at hfst1 hfst2
  exact ⟨by linarith, by linarith⟩

private lemma nephroidStringBranch_nonconst {ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ ({-1, 1} : Set ℝ)) (hε₂ : ε₂ ∈ ({-1, 1} : Set ℝ)) :
    (16 / 3) + 2 * (Real.sin (-Real.pi / 6) - Real.sin (Real.pi / 6)) +
        ε₁ * nephroidSignedSeg₁ (-Real.pi / 6) (Real.pi / 6) +
        ε₂ * nephroidSignedSeg₂ (-Real.pi / 6) (Real.pi / 6) ≠
      (16 / 3) + 2 * (Real.sin (-Real.pi / 12) - Real.sin (Real.pi / 12)) +
        ε₁ * nephroidSignedSeg₁ (-Real.pi / 12) (Real.pi / 12) +
        ε₂ * nephroidSignedSeg₂ (-Real.pi / 12) (Real.pi / 12) := by
  have h6 := nephroidUpperDomain_pi_div_six_witness.1
  have h12 := mem_nephroidUpperDomain_pi_div_twelve
  have hm6 := nephroidSignedSeg_symm_mul_cos
    (by simpa [neg_div] using sin_two_sub_ne_zero_of_mem_nephroidUpperDomain h6)
  have hm12 := nephroidSignedSeg_symm_mul_cos
    (by simpa [neg_div] using sin_two_sub_ne_zero_of_mem_nephroidUpperDomain h12)
  rw [← neg_div] at hm6 hm12
  have hsin_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 12) < 1 / 2 := by
    simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 12 < Real.pi / 6)
  have hcos_gt : 1 / 2 < Real.cos (Real.pi / 6) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3)
  have hr6_1 : nephroidSignedSeg₁ (-Real.pi / 6) (Real.pi / 6) = 5 / 3 := by
    have hp := hm6.1
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      nephroidParam_fst_eq_sin_poly, Real.sin_pi_div_six] at hp
    linarith
  have hr6_2 : nephroidSignedSeg₂ (-Real.pi / 6) (Real.pi / 6) = 5 / 3 := by
    have hp := hm6.2
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      nephroidParam_fst_eq_sin_poly, Real.sin_pi_div_six] at hp
    linarith
  have hr12_eq : nephroidSignedSeg₁ (-Real.pi / 12) (Real.pi / 12) =
      nephroidSignedSeg₂ (-Real.pi / 12) (Real.pi / 12) := by
    have h1 := hm12.1; have h2 := hm12.2
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring] at h1 h2
    exact mul_right_cancel₀ (by linarith) (h1.trans h2.symm)
  have hr12_pos : 0 < nephroidSignedSeg₁ (-Real.pi / 12) (Real.pi / 12) :=
    nephroidSignedSeg₁_pos h12
  have hr12_lt : nephroidSignedSeg₁ (-Real.pi / 12) (Real.pi / 12) < 5 / 3 := by
    have hp := hm12.1
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, nephroidParam_fst_eq_sin_poly] at hp
    have hpoly : 2 * Real.sin (Real.pi / 12) - (4 / 3) * Real.sin (Real.pi / 12) ^ 3 < 5 / 6 := by
      have hfac : 5 / 6 - (2 * Real.sin (Real.pi / 12) - (4 / 3) * Real.sin (Real.pi / 12) ^ 3) =
          (1 / 2 - Real.sin (Real.pi / 12)) *
            (5 / 3 - (2 / 3) * Real.sin (Real.pi / 12) -
              (4 / 3) * Real.sin (Real.pi / 12) ^ 2) := by ring
      have h1 : 0 < 5 / 3 - (2 / 3) * Real.sin (Real.pi / 12) -
          (4 / 3) * Real.sin (Real.pi / 12) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hsin_rw6 : Real.sin (-Real.pi / 6) - Real.sin (Real.pi / 6) = -1 := by
    rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]; ring
  have hsin_rw12 : Real.sin (-Real.pi / 12) - Real.sin (Real.pi / 12) =
      -2 * Real.sin (Real.pi / 12) := by
    rw [show (-Real.pi / 12 : ℝ) = -(Real.pi / 12) by ring, Real.sin_neg]; ring
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · rw [neg_one_mul, neg_one_mul, hr6_1, hr6_2, hr12_eq, hsin_rw6, hsin_rw12]; linarith
  · rw [neg_one_mul, one_mul, hr6_1, hr6_2, hr12_eq, hsin_rw6, hsin_rw12]; linarith
  · rw [one_mul, neg_one_mul, hr6_1, hr6_2, hr12_eq, hsin_rw6, hsin_rw12]; linarith
  · rw [one_mul, one_mul, one_mul, one_mul]
    intro heq
    apply nephroidStringLength_nonconst
    rw [nephroidStringLength_def, planarNorm_nephroidTangent_sub_left h6,
      planarNorm_nephroidTangent_sub_right h6, nephroidStringLength_def,
      planarNorm_nephroidTangent_sub_left h12, planarNorm_nephroidTangent_sub_right h12]
    linarith

/-- **Constant-level bivariate algebraic equation**: for every level `L₀ : ℝ`, there exists a
nonzero bivariate polynomial `G : MvPolynomial (Fin 2) ℝ` vanishing at every point
`P ∈ nephroidExteriorUpper` with `nephroidStringLengthAt P = L₀`. -/
theorem exists_bivariate_nephroid_level_eq_zero (L₀ : ℝ) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧
      ∀ P ∈ nephroidExteriorUpper, nephroidStringLengthAt P = L₀ →
        MvPolynomial.eval ![P.1, P.2] G = 0 := by
  obtain ⟨F, hF, hFeval⟩ := exists_trivariate_nephroid_branch 1 1
  let X : ℝ × ℝ → ℝ := fun q ↦ nephroidTangentX q.1 q.2
  let Y : ℝ × ℝ → ℝ := fun q ↦ nephroidTangentY q.1 q.2
  let L : ℝ × ℝ → ℝ := fun q ↦ nephroidStringLength q.1 q.2
  have hX : ContinuousOn X nephroidUpperDomain :=
    continuous_fst.continuousOn.comp analyticOnNhd_nephroidTangentPoint.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hY : ContinuousOn Y nephroidUpperDomain :=
    continuous_snd.continuousOn.comp analyticOnNhd_nephroidTangentPoint.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hFeval_U : ∀ q ∈ nephroidUpperDomain, MvPolynomial.eval ![X q, Y q, L q] F = 0 := by
    intro q hq
    have hL_eq : L q = (16 / 3) + 2 * (Real.sin q.1 - Real.sin q.2) +
        1 * nephroidSignedSeg₁ q.1 q.2 + 1 * nephroidSignedSeg₂ q.1 q.2 := by
      dsimp only [L]
      rw [nephroidStringLength_def, planarNorm_nephroidTangent_sub_left hq,
        planarNorm_nephroidTangent_sub_right hq]
      ring
    rw [hL_eq]
    exact hFeval q.1 q.2 ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩ ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩
      (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)
  obtain ⟨G, hG, hGeval⟩ := exists_bivariate_eval_eq_zero_of_trivariate_on_open F hF
    nephroidUpperDomain isOpen_nephroidUpperDomain convex_nephroidUpperDomain.isPreconnected
    X Y L hX hY analyticOnNhd_nephroidStringLength
    ⟨(-Real.pi / 6, Real.pi / 6), nephroidUpperDomain_pi_div_six_witness.1,
      (-Real.pi / 12, Real.pi / 12), mem_nephroidUpperDomain_pi_div_twelve,
      nephroidStringLength_nonconst⟩
    hFeval_U L₀
  refine ⟨G, hG, fun P hP hLP ↦ ?_⟩
  let q := nephroidUpperInv P
  have hq : q ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : nephroidTangentPoint q.1 q.2 = P := nephroidTangentPoint_nephroidUpperInv hP
  have hx : X q = P.1 := by simpa [X] using congrArg Prod.fst hP_eq
  have hy : Y q = P.2 := by simpa [Y] using congrArg Prod.snd hP_eq
  have hLq : L q = L₀ := by
    simpa [L, nephroidStringLengthAt_def] using hLP
  simpa [hx, hy] using hGeval q hq hLq

/-- Constant-level bivariate algebraic equation for any sign branch `(ε₁, ε₂) ∈ {-1, 1}²` on
`nephroidUpperDomain`. -/
theorem exists_bivariate_nephroid_branch_level_eq_zero {ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ ({-1, 1} : Set ℝ)) (hε₂ : ε₂ ∈ ({-1, 1} : Set ℝ)) (L₀ : ℝ) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧
      ∀ q ∈ nephroidUpperDomain,
        (16 / 3) + 2 * (Real.sin q.1 - Real.sin q.2) +
          ε₁ * nephroidSignedSeg₁ q.1 q.2 + ε₂ * nephroidSignedSeg₂ q.1 q.2 = L₀ →
        MvPolynomial.eval ![nephroidTangentX q.1 q.2, nephroidTangentY q.1 q.2] G = 0 := by
  obtain ⟨F, hF, hFeval⟩ := exists_trivariate_nephroid_branch ε₁ ε₂
  let X : ℝ × ℝ → ℝ := fun q ↦ nephroidTangentX q.1 q.2
  let Y : ℝ × ℝ → ℝ := fun q ↦ nephroidTangentY q.1 q.2
  let L : ℝ × ℝ → ℝ := fun q ↦
    (16 / 3) + 2 * (Real.sin q.1 - Real.sin q.2) +
      ε₁ * nephroidSignedSeg₁ q.1 q.2 + ε₂ * nephroidSignedSeg₂ q.1 q.2
  have hX : ContinuousOn X nephroidUpperDomain :=
    continuous_fst.continuousOn.comp analyticOnNhd_nephroidTangentPoint.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hY : ContinuousOn Y nephroidUpperDomain :=
    continuous_snd.continuousOn.comp analyticOnNhd_nephroidTangentPoint.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hL : AnalyticOnNhd ℝ L nephroidUpperDomain := by
    intro q hq
    have hP_an := analyticOnNhd_nephroidTangentPoint q hq
    have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) q := analyticAt_fst
    have hp2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) q := analyticAt_snd
    have hnp1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ nephroidParam p.1) q := by
      simp only [nephroidParam_def]
      exact ((Real.analyticAt_sin.comp hp1).add (analyticAt_const.mul
        (Real.analyticAt_sin.comp (analyticAt_const.mul hp1)))).prod
        ((Real.analyticAt_cos.comp hp1).add (analyticAt_const.mul
          (Real.analyticAt_cos.comp (analyticAt_const.mul hp1))))
    have hnp2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ nephroidParam p.2) q := by
      simp only [nephroidParam_def]
      exact ((Real.analyticAt_sin.comp hp2).add (analyticAt_const.mul
        (Real.analyticAt_sin.comp (analyticAt_const.mul hp2)))).prod
        ((Real.analyticAt_cos.comp hp2).add (analyticAt_const.mul
          (Real.analyticAt_cos.comp (analyticAt_const.mul hp2))))
    have hr1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ nephroidSignedSeg₁ p.1 p.2) q := by
      simp only [show (fun p : ℝ × ℝ ↦ nephroidSignedSeg₁ p.1 p.2) = fun p ↦
        ((nephroidTangentPoint p.1 p.2 - nephroidParam p.1).1 * Real.cos (2 * p.1) -
          (nephroidTangentPoint p.1 p.2 - nephroidParam p.1).2 * Real.sin (2 * p.1)) from
        funext fun p ↦ nephroidSignedSeg₁_def p.1 p.2]
      exact (((analyticAt_fst.comp (hP_an.sub hnp1)).mul
          (Real.analyticAt_cos.comp (analyticAt_const.mul hp1))).sub
        ((analyticAt_snd.comp (hP_an.sub hnp1)).mul
          (Real.analyticAt_sin.comp (analyticAt_const.mul hp1))))
    have hr2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ nephroidSignedSeg₂ p.1 p.2) q := by
      simp only [show (fun p : ℝ × ℝ ↦ nephroidSignedSeg₂ p.1 p.2) = fun p ↦
        -((nephroidTangentPoint p.1 p.2 - nephroidParam p.2).1 * Real.cos (2 * p.2) -
          (nephroidTangentPoint p.1 p.2 - nephroidParam p.2).2 * Real.sin (2 * p.2)) from
        funext fun p ↦ nephroidSignedSeg₂_def p.1 p.2]
      exact ((((analyticAt_fst.comp (hP_an.sub hnp2)).mul
          (Real.analyticAt_cos.comp (analyticAt_const.mul hp2))).sub
        ((analyticAt_snd.comp (hP_an.sub hnp2)).mul
          (Real.analyticAt_sin.comp (analyticAt_const.mul hp2))))).neg
    exact ((analyticAt_const.add (analyticAt_const.mul
        ((Real.analyticAt_sin.comp hp1).sub (Real.analyticAt_sin.comp hp2)))).add
      (analyticAt_const.mul hr1)).add (analyticAt_const.mul hr2)
  exact exists_bivariate_eval_eq_zero_of_trivariate_on_open F hF nephroidUpperDomain
    isOpen_nephroidUpperDomain convex_nephroidUpperDomain.isPreconnected X Y L hX hY hL
    ⟨(-Real.pi / 6, Real.pi / 6), nephroidUpperDomain_pi_div_six_witness.1,
      (-Real.pi / 12, Real.pi / 12), mem_nephroidUpperDomain_pi_div_twelve,
      nephroidStringBranch_nonconst hε₁ hε₂⟩
    (fun q hq ↦ hFeval q.1 q.2 ⟨hq.1, lt_trans hq.2.1 hq.2.2.1⟩
      ⟨lt_trans hq.1 hq.2.1, hq.2.2.1⟩ (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq)) L₀

/-- **Lemma 3 branch gluing**: if a smooth regular curve `γ : ℝ → ℝ × ℝ` (`ContDiffAt ℝ ⊤ γ t₀`,
`deriv γ t₀ ≠ 0`) switches at `t₀` between two irreducible bivariate polynomial factors `F₁, F₂`
(arising from two rational sign branches at constant level `L₀`), then `F₁ = C c * F₂` for some
`c ≠ 0` and `F₁` vanishes identically on `(t₀ - δ, t₀ + δ)`. -/
theorem nephroid_billiard_sign_branch_gluing
    {t₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffAt ℝ ⊤ γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
    (∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0) := by
  obtain ⟨c, hc, hF_eq⟩ :=
    smooth_piecewise_irreducible_param_eq_smul hδ hγ hγ' hF₁ hF₂ hleft hright
  refine ⟨⟨c, hc, hF_eq⟩, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | h_eq | hgt
  · exact hleft t ⟨ht.1, hlt⟩
  · subst h_eq
    have hcont : ContinuousAt (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] F₁) t :=
      ((analyticAt_eval_mvPolynomial_fin_two F₁ (γ t)).continuousAt).comp hγ.continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self t hδ)) hleft)
  · have h2 := hright t ⟨hgt, ht.2⟩
    rw [hF_eq, map_mul, h2, mul_zero]

/-- **Analytic Lemma 3 branch gluing**: if a smooth regular curve `γ` (`ContDiffAt ℝ ⊤ γ t₀`,
`deriv γ t₀ ≠ 0`) is real-analytic on `(t₀ - δ, t₀)` and `(t₀, t₀ + δ)` and satisfies nonzero
bivariate equations `G₁(γ t) = 0` on `(t₀ - δ, t₀)` and `G₂(γ t) = 0` on `(t₀, t₀ + δ)`, then
a single irreducible factor `F` of `G₁` vanishes on all of `(t₀ - δ, t₀ + δ)`. -/
theorem nephroid_billiard_analytic_branch_gluing
    {t₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffAt ℝ ⊤ γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    (hγ_an₁ : AnalyticOnNhd ℝ γ (Set.Ioo (t₀ - δ) t₀))
    (hγ_an₂ : AnalyticOnNhd ℝ γ (Set.Ioo t₀ (t₀ + δ)))
    {G₁ G₂ : MvPolynomial (Fin 2) ℝ} (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] G₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] G₂ = 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F = 0 := by
  obtain ⟨F₁, hF₁, hF₁_ev⟩ := exists_irreducible_factor_vanishing_on_analytic_arc G₁ hG₁
    (t₀ - δ) t₀ (sub_lt_self t₀ hδ) (fun t ↦ (γ t).1) (fun t ↦ (γ t).2)
    (fun t ht ↦ analyticAt_fst.comp (hγ_an₁ t ht))
    (fun t ht ↦ analyticAt_snd.comp (hγ_an₁ t ht)) hleft
  obtain ⟨F₂, hF₂, hF₂_ev⟩ := exists_irreducible_factor_vanishing_on_analytic_arc G₂ hG₂
    t₀ (t₀ + δ) (lt_add_of_pos_right t₀ hδ) (fun t ↦ (γ t).1) (fun t ↦ (γ t).2)
    (fun t ht ↦ analyticAt_fst.comp (hγ_an₂ t ht))
    (fun t ht ↦ analyticAt_snd.comp (hγ_an₂ t ht)) hright
  exact ⟨F₁, hF₁, (nephroid_billiard_sign_branch_gluing hδ hγ hγ' hF₁ hF₂ hF₁_ev hF₂_ev).2⟩

end Lemma1AndBranchGluing

/-! ### 2. Headline Main Theorems and non-vacuity witness -/

section MainTheorem

private lemma eq_C_mul_rename_swap {F₁ F₂ : MvPolynomial (Fin 2) ℝ} {c : ℝ}
    (h : MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F₁ =
      MvPolynomial.C c * MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F₂) :
    F₁ = MvPolynomial.C c * F₂ := by
  let e := MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  have hback := congrArg e.symm h
  rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  have hC : e.symm (MvPolynomial.C c) = MvPolynomial.C c := by
    change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1).symm (MvPolynomial.C c) =
      MvPolynomial.C c
    exact MvPolynomial.rename_C _ c
  rwa [hC] at hback

private lemma eval_rename_swap_fin2 (F : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F) =
      MvPolynomial.eval ![b, a] F := by
  change MvPolynomial.eval ![a, b] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F) = _
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun v ↦ MvPolynomial.eval v F) (funext fun i ↦ by fin_cases i <;> simp)

private lemma local_factor_glue_interval {s δ t₂ δ₂ : ℝ}
    (hδ₂ : 0 < δ₂) (ht₂ : t₂ ∈ Set.Ioo (s - δ) (s + δ)) :
    ∃ r > 0, Set.Ioo (t₂ - r) (t₂ + r) ⊆ Set.Ioo (s - δ) (s + δ) ∩ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioo (a := s - δ) (b := s + δ)).mem_nhds ht₂)
      ((isOpen_Ioo (a := t₂ - δ₂) (b := t₂ + δ₂)).mem_nhds
        ⟨sub_lt_self t₂ hδ₂, lt_add_of_pos_right t₂ hδ₂⟩))
  exact ⟨r, hr, fun u hu ↦ hr_sub (by rw [Real.ball_eq_Ioo]; exact hu)⟩

/-- **Main Theorem (Algebraicity of billiard tables with convexified upper-half nephroid
caustic)**: for any differentiable regular curve `Γ : ℝ → ℝ × ℝ` on `Set.Ioo a b` (`a < b`) in
the upper half-plane `y > 0` having `nephroidHalfClosedCurve` as an enclosing caustic, there exists
an irreducible bivariate real polynomial `F : MvPolynomial (Fin 2) ℝ` (`Irreducible F`) such that
`MvPolynomial.eval ![(Γ s).1, (Γ s).2] F = 0` for all `s ∈ Set.Ioo a b`. -/
theorem main_theorem_nephroid_billiard_algebraic
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s)
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧
      ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![(Γ s).1, (Γ s).2] F = 0 := by
  obtain ⟨_, L₀, _, hL_const, _⟩ :=
    nephroidStringLengthAt_const_of_isCausticForCurve hab hΓ_diff hΓ_reg hΓ_pos hΓ_caus hΓ_enc
  obtain ⟨G, hG, hGeval⟩ := exists_bivariate_nephroid_level_eq_zero L₀
  have hlocal : ∀ s ∈ Set.Ioo a b,
      ∃ (δ : ℝ) (F : MvPolynomial (Fin 2) ℝ), 0 < δ ∧ Irreducible F ∧
        Set.Ioo (s - δ) (s + δ) ⊆ Set.Ioo a b ∧
        (∀ t ∈ Set.Ioo (s - δ) (s + δ), MvPolynomial.eval ![(Γ t).1, (Γ t).2] F = 0) ∧
        (∀ (F_a : MvPolynomial (Fin 2) ℝ), Irreducible F_a →
          (∃ t₂ ∈ Set.Ioo (s - δ) (s + δ), ∃ δ₂ > 0,
            ∀ t ∈ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) ∩ Set.Ioo a b,
              MvPolynomial.eval ![(Γ t).1, (Γ t).2] F_a = 0) →
          ∀ t ∈ Set.Ioo (s - δ) (s + δ), MvPolynomial.eval ![(Γ t).1, (Γ t).2] F_a = 0) := by
    intro s hs
    rcases local_analytic_graph_of_isCausticForCurve hab hΓ_diff hΓ_reg hΓ_pos hΓ_caus hΓ_enc hs
      with ⟨_, δ, ε, _, g, hδ, hε, _, hsub, hg_an, _, hprop, _, hg_ext, _⟩ |
        ⟨_, δ, ε, _, g, hδ, hε, _, hsub, hg_an, _, hprop, _, hg_ext, _⟩
    · obtain ⟨F, hF, hFeval⟩ := exists_irreducible_factor_vanishing_on_analytic_arc G hG
        ((Γ s).1 - ε) ((Γ s).1 + ε) (by linarith) id g analyticOnNhd_id hg_an fun x hx ↦
          hGeval (x, g x) (hg_ext x hx).1 ((hg_ext x hx).2.trans (hL_const s hs))
      refine ⟨δ, F, hδ, hF, hsub, fun t ht ↦ ?_, fun F_a hF_a ⟨t₂, ht₂, δ₂, hδ₂, hFa_ev⟩ t ht ↦ ?_⟩
      · have hp := hprop t ht
        rw [hp.2.1]; exact hFeval (Γ t).1 hp.1
      · obtain ⟨r, hr, hIoo_r⟩ := local_factor_glue_interval hδ₂ ht₂
        have hcont : ContinuousOn (fun u ↦ (Γ u).1) (Set.Ioo (t₂ - r) (t₂ + r)) := fun u hu ↦
          (differentiableAt_fst.comp u
            (hΓ_diff u (hsub (hIoo_r hu).1))).continuousAt.continuousWithinAt
        have hder : HasDerivAt (fun u ↦ (Γ u).1) (deriv (fun u ↦ (Γ u).1) t₂) t₂ :=
          (differentiableAt_fst.comp t₂ (hΓ_diff t₂ (hsub ht₂))).hasDerivAt
        obtain ⟨η, _, hη_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hr hcont hder
          (hprop t₂ ht₂).2.2
        obtain ⟨c, hc, hc_eq⟩ := eq_C_mul_of_irreducible_infinite_common_zeros hF hF_a
          (Set.Ioo_infinite (by linarith : (Γ t₂).1 - η < (Γ t₂).1 + η)) (f := g)
          (fun x hx ↦ by
            obtain ⟨u, hu, rfl⟩ := hη_sub hx
            exact hFeval (Γ u).1 (hprop u (hIoo_r hu).1).1)
          (fun x hx ↦ by
            obtain ⟨u, hu, rfl⟩ := hη_sub hx
            have hu_mem := hIoo_r hu
            have hy_eq : (Γ u).2 = g (Γ u).1 := congrArg Prod.snd (hprop u hu_mem.1).2.1
            change MvPolynomial.eval ![(Γ u).1, g (Γ u).1] F_a = 0
            rw [← hy_eq]
            exact hFa_ev u ⟨hu_mem.2, hsub hu_mem.1⟩)
        have hFt := hFeval (Γ t).1 (hprop t ht).1
        rw [hc_eq, map_mul] at hFt
        rw [(hprop t ht).2.1]
        exact (mul_eq_zero.mp hFt).resolve_left (by rw [MvPolynomial.eval_C]; exact hc)
    · obtain ⟨F, hF, hFeval⟩ := exists_irreducible_factor_vanishing_on_analytic_arc G hG
        ((Γ s).2 - ε) ((Γ s).2 + ε) (by linarith) g id hg_an analyticOnNhd_id fun y hy ↦
          hGeval (g y, y) (hg_ext y hy).1 ((hg_ext y hy).2.trans (hL_const s hs))
      refine ⟨δ, F, hδ, hF, hsub, fun t ht ↦ ?_, fun F_a hF_a ⟨t₂, ht₂, δ₂, hδ₂, hFa_ev⟩ t ht ↦ ?_⟩
      · have hp := hprop t ht
        rw [hp.2.1]; exact hFeval (Γ t).2 hp.1
      · obtain ⟨r, hr, hIoo_r⟩ := local_factor_glue_interval hδ₂ ht₂
        have hcont : ContinuousOn (fun u ↦ (Γ u).2) (Set.Ioo (t₂ - r) (t₂ + r)) := fun u hu ↦
          (differentiableAt_snd.comp u
            (hΓ_diff u (hsub (hIoo_r hu).1))).continuousAt.continuousWithinAt
        have hder : HasDerivAt (fun u ↦ (Γ u).2) (deriv (fun u ↦ (Γ u).2) t₂) t₂ :=
          (differentiableAt_snd.comp t₂ (hΓ_diff t₂ (hsub ht₂))).hasDerivAt
        obtain ⟨η, _, hη_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hr hcont hder
          (hprop t₂ ht₂).2.2
        let e := MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
        obtain ⟨c, hc, hc_eq⟩ := eq_C_mul_of_irreducible_infinite_common_zeros
          (F₁ := e F) (F₂ := e F_a)
          ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF)
          ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF_a)
          (Set.Ioo_infinite (by linarith : (Γ t₂).2 - η < (Γ t₂).2 + η)) (f := g)
          (fun y hy ↦ by
            obtain ⟨u, hu, rfl⟩ := hη_sub hy
            change MvPolynomial.eval ![(Γ u).2, g (Γ u).2] (e F) = 0
            rw [eval_rename_swap_fin2]
            exact hFeval (Γ u).2 (hprop u (hIoo_r hu).1).1)
          (fun y hy ↦ by
            obtain ⟨u, hu, rfl⟩ := hη_sub hy
            have hu_mem := hIoo_r hu
            have hx_eq : (Γ u).1 = g (Γ u).2 := congrArg Prod.fst (hprop u hu_mem.1).2.1
            change MvPolynomial.eval ![(Γ u).2, g (Γ u).2] (e F_a) = 0
            rw [eval_rename_swap_fin2, ← hx_eq]
            exact hFa_ev u ⟨hu_mem.2, hsub hu_mem.1⟩)
        have hFt := hFeval (Γ t).2 (hprop t ht).1
        rw [eq_C_mul_rename_swap hc_eq, map_mul] at hFt
        rw [(hprop t ht).2.1]
        exact (mul_eq_zero.mp hFt).resolve_left (by rw [MvPolynomial.eval_C]; exact hc)
  set s₀ := (a + b) / 2
  have hs₀ : s₀ ∈ Set.Ioo a b := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
  obtain ⟨δ₀, F₀, hδ₀, hF₀, _, hF₀_ev, _⟩ := hlocal s₀ hs₀
  let U : Set ℝ := {s ∈ Set.Ioo a b | ∃ δ > 0,
    ∀ t ∈ Set.Ioo (s - δ) (s + δ) ∩ Set.Ioo a b, MvPolynomial.eval ![(Γ t).1, (Γ t).2] F₀ = 0}
  let W : Set ℝ := Set.Ioo a b \ U
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun s ⟨hs, δ, hδ, hev⟩ ↦
    ⟨Set.Ioo (s - δ) (s + δ) ∩ Set.Ioo a b, fun s' ⟨hs', hs'ab⟩ ↦
      ⟨hs'ab, min (s' - (s - δ)) (s + δ - s'), lt_min (sub_pos.mpr hs'.1) (sub_pos.mpr hs'.2),
        fun t ⟨ht, htab⟩ ↦ hev t ⟨⟨by linarith [min_le_left (s' - (s - δ)) (s + δ - s'), ht.1],
          by linarith [min_le_right (s' - (s - δ)) (s + δ - s'), ht.2]⟩, htab⟩⟩,
      isOpen_Ioo.inter isOpen_Ioo, ⟨⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩, hs⟩⟩
  have hW_open : IsOpen W := isOpen_iff_forall_mem_open.mpr fun s ⟨hs, hns⟩ ↦ by
    obtain ⟨δ, _, hδ, _, hsub, _, hglue⟩ := hlocal s hs
    refine ⟨Set.Ioo (s - δ) (s + δ), fun t ht ↦ ⟨hsub ht, fun htU ↦ ?_⟩, isOpen_Ioo,
      ⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩⟩
    obtain ⟨_, δ₂, hδ₂, hFa_ev⟩ := htU
    exact hns ⟨hs, δ, hδ, fun u hu ↦ hglue F₀ hF₀ ⟨t, ht, δ₂, hδ₂, hFa_ev⟩ u hu.1⟩
  have hU_sub : Set.Ioo a b ⊆ U := isPreconnected_Ioo.subset_left_of_subset_union hU_open hW_open
    disjoint_sdiff_self_right
    (fun s hs ↦ by by_cases h : s ∈ U <;> [exact Or.inl h; exact Or.inr ⟨hs, h⟩])
    ⟨s₀, hs₀, hs₀, δ₀, hδ₀, fun t ht ↦ hF₀_ev t ht.1⟩
  refine ⟨F₀, hF₀, fun s hs ↦ ?_⟩
  obtain ⟨_, δ, hδ, hev⟩ := hU_sub hs
  exact hev s ⟨⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩, hs⟩

/-- Variant of `main_theorem_nephroid_billiard_algebraic` for `IsCausticForCurve Γ nephroidParam
(Set.Ioo a b) (Set.Ioo (-Real.pi / 2) (Real.pi / 2))`. -/
theorem main_theorem_nephroidParam_billiard_algebraic
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s)
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidParam (Set.Ioo a b)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)))
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧
      ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![(Γ s).1, (Γ s).2] F = 0 := by
  have hΓ_ext : ∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper := fun s hs ↦
    mem_nephroidExteriorUpper_of_planarDet_ne_zero (hΓ_pos s hs) (hΓ_enc s hs)
  exact main_theorem_nephroid_billiard_algebraic hab hΓ_diff hΓ_reg hΓ_pos
    ((isCausticForCurve_nephroidParam_iff hΓ_ext).mp hΓ_caus) hΓ_enc

/-- Convenience `ContDiffOn ℝ 1` variant of `main_theorem_nephroid_billiard_algebraic`. -/
theorem main_theorem_nephroid_billiard_algebraic_contDiff
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_cd : ContDiffOn ℝ 1 Γ (Set.Ioo a b))
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧
      ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![(Γ s).1, (Γ s).2] F = 0 :=
  main_theorem_nephroid_billiard_algebraic hab
    (fun _ hs ↦ (hΓ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero)
    hΓ_reg hΓ_pos hΓ_caus hΓ_enc

/-- **Non-vacuity witness**: there exists a real-analytic smooth regular billiard table arc `Γ` on
a nonempty open interval `Set.Ioo a b` (`a < b`) satisfying all hypotheses of
`main_theorem_nephroid_billiard_algebraic`, instantiated via the string construction through
`nephroidTangentPoint (-π / 6) (π / 6)` with constant string length `20 / 3`. -/
theorem nephroid_billiard_witness :
    ∃ a b : ℝ, a < b ∧ ∃ Γ : ℝ → ℝ × ℝ,
      (-Real.pi / 6) ∈ Set.Ioo a b ∧
      Γ (-Real.pi / 6) = nephroidTangentPoint (-Real.pi / 6) (Real.pi / 6) ∧
      ContDiffOn ℝ ∞ Γ (Set.Ioo a b) ∧
      AnalyticOnNhd ℝ Γ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s) ∧
      (∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0) ∧
      (∀ s ∈ Set.Ioo a b, 0 < (Γ s).2) ∧
      (∀ s ∈ Set.Ioo a b, nephroidStringLengthAt (Γ s) = 20 / 3) ∧
      IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ ∧
      IsCausticForCurve Γ nephroidParam (Set.Ioo a b) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
        Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) := by
  obtain ⟨δ, t₂, hδ, _, _, hpt, _, hΓ_ext, hΓ_len, hΓ_an, hΓ_cd, hΓ_reg, hΓ_caus, hΓ_pcaus,
    hΓ_enc⟩ := exists_analytic_nephroidString_arc nephroidUpperDomain_pi_div_six_witness.1
  refine ⟨-Real.pi / 6 - δ, -Real.pi / 6 + δ, by linarith,
    fun t₁ ↦ nephroidTangentPoint t₁ (t₂ t₁),
    ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, hpt, hΓ_cd, hΓ_an,
    fun s hs ↦ (hΓ_an s hs).differentiableAt, hΓ_reg,
    fun s hs ↦ (hΓ_ext s hs).2,
    fun s hs ↦ (hΓ_len s hs).trans nephroidStringLength_pi_div_six,
    hΓ_caus, hΓ_pcaus, hΓ_enc⟩

end MainTheorem

end Papers.arxiv_2608_07603

end
