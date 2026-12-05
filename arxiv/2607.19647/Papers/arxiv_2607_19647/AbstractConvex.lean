module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Sirotenko, "On the Universality of
   Simple Trust-Region Algorithms", arXiv:2607.19647, https://arxiv.org/abs/2607.19647. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2607_19647.Algorithm

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Universal Convex Complexity Mechanism (`arXiv:2607.19647`, Section 3)

Abstract convex iteration-complexity mechanism for the parameterized quadratic trust-region
framework: function-gap model-decrease property (`lem:convex_model_decrease_alpha`), testability
remark (`rem:testability_of_fcd`), inductive lower bound on trust-region radii
(`lem:cvx_abstract_thm_lower_bound_radii`), function-gap convergence rate on successful iterations
(`lem:successful_rate_abstract`), and the abstract universal convex iteration complexity theorem
(`thm:main_abstract_convex_result`).

## Main declarations

- **Constants & hitting index**: `constBeta`, `constMuCvx`, `constCCvx`, `kCvx`,
  `functionGap_kCvx_le`.
- **Projection & model decrease**: `dist_minimizerSet_eq_norm_sub_metricProj`,
  `convex_model_decrease_alpha`, `functionGap_le_dist_mul_norm_grad`.
- **Convex complexity mechanism**: `cvx_abstract_thm_lower_bound_radii`,
  `successful_rate_abstract`, `main_abstract_convex_result`.

## Source correspondence

Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"*, `arXiv:2607.19647`
(`arxiv_submission1.tex`):
- `\label{lem:convex_model_decrease_alpha}`: `convex_model_decrease_alpha`.
- `\label{rem:testability_of_fcd}`: `functionGap_le_dist_mul_norm_grad`.
- `\label{lem:cvx_abstract_thm_lower_bound_radii}`: `cvx_abstract_thm_lower_bound_radii`.
- `\label{lem:successful_rate_abstract}`: `successful_rate_abstract`.
- `\label{thm:main_abstract_convex_result}`: `main_abstract_convex_result`.
-/

public section

open Filter Optimization PaperLib.Optimization.FirstOrder Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_19647

section Constants

/-- Model-decrease threshold constant
`β = min (D / F₀^α) (((1 - η₂) / (2 * C_f * D)) ^ α)`. -/
@[expose] noncomputable def constBeta (ν Lν η₂ D F₀ : ℝ) : ℝ :=
  min (D / F₀ ^ constAlpha ν) (((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν)

theorem constBeta_def (ν Lν η₂ D F₀ : ℝ) :
    constBeta ν Lν η₂ D F₀ =
      min (D / F₀ ^ constAlpha ν) (((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν) := rfl

theorem constBeta_le_div (ν Lν η₂ D F₀ : ℝ) :
    constBeta ν Lν η₂ D F₀ ≤ D / F₀ ^ constAlpha ν := min_le_left _ _

theorem constBeta_le_rpow (ν Lν η₂ D F₀ : ℝ) :
    constBeta ν Lν η₂ D F₀ ≤ ((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν :=
  min_le_right _ _

theorem constBeta_pos {ν Lν η₂ D F₀ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν) (hη₂ : η₂ < 1)
    (hD : 0 < D) (hF₀ : 0 < F₀) : 0 < constBeta ν Lν η₂ D F₀ := by
  have h1ν : 0 < 1 + ν := by linarith
  have h2ν : 0 < 2 + ν := by linarith
  have hCf : 0 < constCf ν Lν := by
    rw [constCf_def]
    exact div_pos hLν (mul_pos h1ν h2ν)
  have hleft : 0 < D / F₀ ^ constAlpha ν := div_pos hD (Real.rpow_pos_of_pos hF₀ _)
  have hbase : 0 < (1 - η₂) / (2 * constCf ν Lν * D) :=
    div_pos (sub_pos.mpr hη₂) (mul_pos (mul_pos two_pos hCf) hD)
  exact lt_min hleft (Real.rpow_pos_of_pos hbase _)

/-- Normalized trust-region radius lower bound factor `μ_cvx = min (γ₁ * β_cvx) (Δ₀ / F₀^α)`. -/
@[expose] noncomputable def constMuCvx (ν γ₁ βcvx Δ₀ F₀ : ℝ) : ℝ :=
  min (γ₁ * βcvx) (Δ₀ / F₀ ^ constAlpha ν)

theorem constMuCvx_def (ν γ₁ βcvx Δ₀ F₀ : ℝ) :
    constMuCvx ν γ₁ βcvx Δ₀ F₀ = min (γ₁ * βcvx) (Δ₀ / F₀ ^ constAlpha ν) := rfl

theorem constMuCvx_pos {ν γ₁ βcvx Δ₀ F₀ : ℝ} (hγ₁ : 0 < γ₁) (hβ : 0 < βcvx)
    (hΔ₀ : 0 < Δ₀) (hF₀ : 0 < F₀) : 0 < constMuCvx ν γ₁ βcvx Δ₀ F₀ :=
  lt_min (mul_pos hγ₁ hβ) (div_pos hΔ₀ (Real.rpow_pos_of_pos hF₀ _))

/-- Convex complexity rate constant `C_cvx = η₁ * (1 + η₂) * κ_cvx * μ_cvx / (2 * D)`. -/
@[expose] noncomputable def constCCvx (η₁ η₂ κcvx μcvx D : ℝ) : ℝ :=
  η₁ * (1 + η₂) * κcvx * μcvx / (2 * D)

theorem constCCvx_def (η₁ η₂ κcvx μcvx D : ℝ) :
    constCCvx η₁ η₂ κcvx μcvx D = η₁ * (1 + η₂) * κcvx * μcvx / (2 * D) := rfl

theorem constCCvx_pos {η₁ η₂ κcvx μcvx D : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hκ : 0 < κcvx) (hμ : 0 < μcvx) (hD : 0 < D) : 0 < constCCvx η₁ η₂ κcvx μcvx D := by
  rw [constCCvx_def]
  exact div_pos (mul_pos (mul_pos (mul_pos hη₁ (by linarith)) hκ) hμ) (by linarith)

/-- First iteration `k_cvx(ε) = min { k ∈ ℕ | f (x k) - infValue f ≤ ε }`. -/
@[expose] noncomputable def kCvx {H : Type*} (f : H → ℝ) (x : ℕ → H) (ε : ℝ) : ℕ :=
  sInf { k : ℕ | f (x k) - infValue f ≤ ε }

theorem kCvx_def {H : Type*} (f : H → ℝ) (x : ℕ → H) (ε : ℝ) :
    kCvx f x ε = sInf { k : ℕ | f (x k) - infValue f ≤ ε } := rfl

/-- When the suboptimality sublevel set is nonempty, `kCvx f x ε` attains `f (x k) - f_★ ≤ ε`. -/
theorem functionGap_kCvx_le {H : Type*} {f : H → ℝ} {x : ℕ → H} {ε : ℝ}
    (hne : { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty) :
    f (x (kCvx f x ε)) - infValue f ≤ ε :=
  Nat.sInf_mem hne

end Constants

section ConvexModelDecrease

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric distance to `minimizerSet f` equals `‖x - metricProj (minimizerSet f) x‖` when `f` is
continuous, convex, and attains its minimum. -/
theorem dist_minimizerSet_eq_norm_sub_metricProj {f : H → ℝ} (hcont : Continuous f)
    (hconv : ConvexOn ℝ univ f) (hne : (minimizerSet f).Nonempty) (x : H) :
    metricProj (minimizerSet f) x ∈ minimizerSet f ∧
      Metric.infDist x (minimizerSet f) = ‖x - metricProj (minimizerSet f) x‖ := by
  have hcl : IsClosed (minimizerSet f) := isClosed_minimizerSet hcont
  have hcv : Convex ℝ (minimizerSet f) := convex_minimizerSet hconv
  refine ⟨metricProj_mem hne hcl hcv x, ?_⟩
  rw [metricProj_eq_hilbertProjection hne hcl hcv x,
    GameTheory.norm_sub_hilbertProjection_eq_iInf (minimizerSet f) hne hcl.isComplete hcv x,
    Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

private lemma constCf_mul_constBeta_pow_le {ν Lν η₂ D F₀ βcvx : ℝ}
    (hLν : 0 < Lν) (hν : 0 ≤ ν) (hη₂ : η₂ < 1) (hD : 0 < D) (hβ0 : 0 ≤ βcvx)
    (hβ : βcvx ≤ constBeta ν Lν η₂ D F₀) :
    constCf ν Lν * D * βcvx ^ (1 + ν) ≤ (1 - η₂) / 2 := by
  have h1ν : 0 < 1 + ν := by linarith
  have h2ν : 0 < 2 + ν := by linarith
  have hCf : 0 < constCf ν Lν := by
    rw [constCf_def]
    exact div_pos hLν (mul_pos h1ν h2ν)
  have hbase : 0 < (1 - η₂) / (2 * constCf ν Lν * D) :=
    div_pos (sub_pos.mpr hη₂) (mul_pos (mul_pos two_pos hCf) hD)
  have hle_rpow : βcvx ≤ ((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν :=
    hβ.trans (constBeta_le_rpow _ _ _ _ _)
  have hpow : βcvx ^ (1 + ν) ≤
      (((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν) ^ (1 + ν) :=
    Real.rpow_le_rpow hβ0 hle_rpow h1ν.le
  have hpow_eq : (((1 - η₂) / (2 * constCf ν Lν * D)) ^ constAlpha ν) ^ (1 + ν) =
      (1 - η₂) / (2 * constCf ν Lν * D) := by
    rw [← Real.rpow_mul hbase.le, constAlpha_def, one_div_mul_cancel h1ν.ne', Real.rpow_one]
  have hCD : 0 ≤ constCf ν Lν * D := mul_nonneg hCf.le hD.le
  calc constCf ν Lν * D * βcvx ^ (1 + ν)
      ≤ constCf ν Lν * D * ((1 - η₂) / (2 * constCf ν Lν * D)) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hpow_eq) hCD
    _ = (1 - η₂) / 2 := by
          field_simp [hCf.ne', hD.ne']

/-- Function-gap model-decrease property: for any `x` in the initial sublevel set
`{ y | f y ≤ f x₀ }` and any global minimizer `sStar` of the quadratic trust-region model over
`closedBall 0 Δ` (`Δ > 0`),
`m(0) - m(sStar) ≥ ((1 + η₂) * F_k / (2 * D)) * min (β * F_k^α) Δ`. -/
theorem convex_model_decrease_alpha {f : H → ℝ} {x₀ x sStar : H} {ν Lν η₂ Δ : ℝ}
    (hcvx : ConvexAssumptions f x₀ ν Lν) (hF₀ : infValue f < f x₀)
    (hη₂_lt : η₂ < 1) (hx : f x ≤ f x₀) (hΔ : 0 < Δ)
    (hsStar : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) sStar) :
    ((1 + η₂) * (f x - infValue f) / (2 * levelSetDistBound f x₀)) *
        min (constBeta ν Lν η₂ (levelSetDistBound f x₀) (f x₀ - infValue f) *
          (f x - infValue f) ^ constAlpha ν) Δ ≤
      predDecrease f x sStar := by
  set D := levelSetDistBound f x₀
  set F₀ := f x₀ - infValue f
  set Fk := f x - infValue f
  set α := constAlpha ν
  set β := constBeta ν Lν η₂ D F₀
  have hD_pos : 0 < D := levelSetDistBound_pos hcvx hF₀
  have hF₀_pos : 0 < F₀ := sub_pos.mpr hF₀
  have hFk_nonneg : 0 ≤ Fk := sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow x)
  have hFk_le : Fk ≤ F₀ := sub_le_sub_right hx (infValue f)
  have hβ_pos : 0 < β :=
    constBeta_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt hD_pos hF₀_pos
  have hproj := dist_minimizerSet_eq_norm_sub_metricProj
    hcvx.nonconvex.contDiff.continuous hcvx.convex hcvx.nonconvex.nonempty_minimizers x
  set xStar := metricProj (minimizerSet f) x
  have hfxStar : f xStar = infValue f := (infValue_eq_of_mem_minimizerSet hproj.1).symm
  set d := xStar - x
  have hnorm_d : ‖d‖ ≤ D := by
    have h1 : ‖d‖ = ‖x - xStar‖ := norm_sub_rev xStar x
    rw [h1, ← hproj.2]
    exact infDist_minimizerSet_le_levelSetDistBound hcvx hx
  set t := min (β * Fk ^ α / D) (Δ / D)
  have ht_nonneg : 0 ≤ t :=
    le_min (div_nonneg (mul_nonneg hβ_pos.le (Real.rpow_nonneg hFk_nonneg _)) hD_pos.le)
      (div_nonneg hΔ.le hD_pos.le)
  have ht_le_one : t ≤ 1 := by
    have hrpow : Fk ^ α ≤ F₀ ^ α :=
      Real.rpow_le_rpow hFk_nonneg hFk_le hcvx.nonconvex.constAlpha_pos.le
    have hβF : β * Fk ^ α ≤ D := by
      calc β * Fk ^ α
          ≤ (D / F₀ ^ α) * F₀ ^ α :=
            mul_le_mul (constBeta_le_div _ _ _ _ _) hrpow (Real.rpow_nonneg hFk_nonneg _)
              (div_nonneg hD_pos.le (Real.rpow_nonneg hF₀_pos.le _))
        _ = D := div_mul_cancel₀ D (Real.rpow_pos_of_pos hF₀_pos _).ne'
    exact (min_le_left _ _).trans ((div_le_one hD_pos).mpr hβF)
  set sHat : H := t • d
  have hnorm_sHat : ‖sHat‖ ≤ t * D := by
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
    exact mul_le_mul_of_nonneg_left hnorm_d ht_nonneg
  have hsHat_mem : sHat ∈ Metric.closedBall (0 : H) Δ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htD : t * D ≤ Δ := by
      calc t * D ≤ (Δ / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
        _ = Δ := div_mul_cancel₀ Δ hD_pos.ne'
    exact hnorm_sHat.trans htD
  have hmin_le : predDecrease f x sHat ≤ predDecrease f x sStar := by
    have hle : trModel f x sStar ≤ trModel f x sHat := hsStar hsHat_mem
    rw [predDecrease_def, predDecrease_def]
    linarith
  have hxsHat : x + sHat = (1 - t) • x + t • xStar := by
    simp only [sHat, d]
    module
  have hconv_val : f (x + sHat) ≤ f x - t * Fk := by
    have hc := hcvx.convex.2 (mem_univ x) (mem_univ xStar) (sub_nonneg.mpr ht_le_one) ht_nonneg
      (by ring)
    rw [smul_eq_mul, smul_eq_mul, ← hxsHat, hfxStar] at hc
    calc f (x + sHat) ≤ (1 - t) * f x + t * infValue f := hc
      _ = f x - t * Fk := by simp only [Fk]; ring
  have hrem := model_approximation_func hcvx.nonconvex x sHat
  have hm_hat : t * Fk - constCf ν Lν * ‖sHat‖ ^ (2 + ν) ≤ predDecrease f x sHat := by
    have h1 := (abs_le.mp hrem).1
    rw [predDecrease_def, trModel_zero]
    linarith
  have hrem_bound : constCf ν Lν * ‖sHat‖ ^ (2 + ν) ≤ ((1 - η₂) / 2) * Fk * t := by
    rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
    · rw [← ht0, mul_zero]
      have hs0 : sHat = 0 := by simp [sHat, ← ht0]
      rw [hs0, norm_zero, Real.zero_rpow hcvx.nonconvex.two_add_nu_pos.ne', mul_zero]
    · have hFk_pos : 0 < Fk := by
        by_contra hle
        push Not at hle
        have hFk0 : Fk = 0 := le_antisymm hle hFk_nonneg
        have ht_le0 : t ≤ 0 := by
          calc t ≤ β * Fk ^ α / D := min_le_left _ _
            _ = 0 := by rw [hFk0, Real.zero_rpow hcvx.nonconvex.constAlpha_pos.ne', mul_zero,
                zero_div]
        linarith
      have htD_pos : 0 < t * D := mul_pos ht_pos hD_pos
      have htD_le : t * D ≤ β * Fk ^ α := by
        calc t * D ≤ (β * Fk ^ α / D) * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD_pos.le
          _ = β * Fk ^ α := div_mul_cancel₀ _ hD_pos.ne'
      have hs_pow : ‖sHat‖ ^ (2 + ν) ≤ (t * D) ^ (2 + ν) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_sHat hcvx.nonconvex.two_add_nu_pos.le
      have hrpow_split : (t * D) ^ (2 + ν) = (t * D) ^ (1 + ν) * (t * D) := by
        rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add htD_pos, Real.rpow_one]
      have htD_pow : (t * D) ^ (1 + ν) ≤ (β * Fk ^ α) ^ (1 + ν) :=
        Real.rpow_le_rpow htD_pos.le htD_le hcvx.nonconvex.one_add_nu_pos.le
      have hβF_pow : (β * Fk ^ α) ^ (1 + ν) = β ^ (1 + ν) * Fk := by
        rw [Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hFk_nonneg _),
          ← Real.rpow_mul hFk_nonneg, show α * (1 + ν) = 1 by
            exact hcvx.nonconvex.constAlpha_mul_one_add,
          Real.rpow_one]
      have hCβ := constCf_mul_constBeta_pow_le hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg
        hη₂_lt hD_pos hβ_pos.le le_rfl
      calc constCf ν Lν * ‖sHat‖ ^ (2 + ν)
          ≤ constCf ν Lν * ((t * D) ^ (1 + ν) * (t * D)) := by
            rw [← hrpow_split]
            exact mul_le_mul_of_nonneg_left hs_pow hcvx.nonconvex.constCf_pos.le
        _ ≤ constCf ν Lν * (β ^ (1 + ν) * Fk * (t * D)) := by
            gcongr
            · exact hcvx.nonconvex.constCf_pos.le
            · exact htD_pow.trans_eq hβF_pow
        _ = (constCf ν Lν * D * β ^ (1 + ν)) * (Fk * t) := by ring
        _ ≤ ((1 - η₂) / 2) * (Fk * t) :=
            mul_le_mul_of_nonneg_right hCβ (mul_nonneg hFk_nonneg ht_nonneg)
        _ = ((1 - η₂) / 2) * Fk * t := by ring
  have hcombine : ((1 + η₂) / 2) * Fk * t ≤ predDecrease f x sStar := by
    have hlin : ((1 + η₂) / 2) * Fk * t ≤ t * Fk - ((1 - η₂) / 2) * Fk * t := by
      apply le_of_eq
      ring
    exact hlin.trans ((sub_le_sub_left hrem_bound _).trans (hm_hat.trans hmin_le))
  have hrhs_eq : ((1 + η₂) * Fk / (2 * D)) * min (β * Fk ^ α) Δ = ((1 + η₂) / 2) * Fk * t := by
    have ht_eq : min (β * Fk ^ α) Δ / D = t := by
      simp only [t]
      rcases le_total (β * Fk ^ α) Δ with h | h
      · have hdiv : β * Fk ^ α / D ≤ Δ / D := div_le_div_of_nonneg_right h hD_pos.le
        rw [min_eq_left h, min_eq_left hdiv]
      · have hdiv : Δ / D ≤ β * Fk ^ α / D := div_le_div_of_nonneg_right h hD_pos.le
        rw [min_eq_right h, min_eq_right hdiv]
    rw [← ht_eq]
    ring
  rw [hrhs_eq]
  exact hcombine

/-- For a convex `C^2` function satisfying `ConvexAssumptions`, any `x` in the initial sublevel set
`{ y | f y ≤ f x₀ }` satisfies `f x - infValue f ≤ levelSetDistBound f x₀ * ‖gradient f x‖`. -/
theorem functionGap_le_dist_mul_norm_grad {f : H → ℝ} {x₀ x : H} {ν Lν : ℝ}
    (hcvx : ConvexAssumptions f x₀ ν Lν) (hx : f x ≤ f x₀) :
    f x - infValue f ≤ levelSetDistBound f x₀ * ‖gradient f x‖ := by
  have hproj := dist_minimizerSet_eq_norm_sub_metricProj
    hcvx.nonconvex.contDiff.continuous hcvx.convex hcvx.nonconvex.nonempty_minimizers x
  set xStar := metricProj (minimizerSet f) x
  have htan := hcvx.convex.add_inner_le_of_hasFDerivAt
    (hcvx.nonconvex.hasGradientAt x).hasFDerivAt xStar
  rw [← infValue_eq_of_mem_minimizerSet hproj.1] at htan
  have hgap : f x - infValue f ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
    have hneg : ⟪gradient f x, x - xStar⟫_ℝ = -⟪gradient f x, xStar - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hcs : ⟪gradient f x, x - xStar⟫_ℝ ≤ ‖gradient f x‖ * ‖x - xStar‖ :=
    real_inner_le_norm _ _
  have hdist : ‖x - xStar‖ ≤ levelSetDistBound f x₀ := by
    rw [← hproj.2]
    exact infDist_minimizerSet_le_levelSetDistBound hcvx hx
  calc f x - infValue f
      ≤ ‖gradient f x‖ * ‖x - xStar‖ := hgap.trans hcs
    _ ≤ ‖gradient f x‖ * levelSetDistBound f x₀ :=
        mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    _ = levelSetDistBound f x₀ * ‖gradient f x‖ := mul_comm _ _

end ConvexModelDecrease

section AbstractComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma antitone_of_fractional_decrease {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ κcvx : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ}
    (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hκ_pos : 0 < κcvx)
    (hfrac : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ κcvx * predDecrease f (x k) sStar) :
    Antitone (fun k ↦ f (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hg : gradient f (x k) = 0
  · rw [(htraj.terminated_branch k hg).2.1]
  · obtain ⟨sStar, hmin, hsk⟩ := hfrac k hg
    have hg_pos : 0 < ‖gradient f (x k)‖ := norm_pos_iff.mpr hg
    have hcd := predDecrease_min_ge_cauchy (htraj.delta_pos k).le hmin
    have hpStar_pos : 0 < predDecrease f (x k) sStar :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hg_pos)
        (lt_min (div_pos hg_pos (by linarith [norm_nonneg (gradHessian f (x k))]))
          (htraj.delta_pos k))) hcd
    have hp_pos : 0 < predDecrease f (x k) (s k) := lt_of_lt_of_le (mul_pos hκ_pos hpStar_pos) hsk
    have hden_pos : 0 < predDecrease f (x k) (s k) +
        (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖ := by
      linarith [mul_nonneg (mul_nonneg (div_nonneg htraj.params.1 zero_le_two)
        (psiGrad_nonneg f (x k) (s k))) (norm_nonneg (s k))]
    rw [htraj.iterate_update k hg]
    split_ifs with hs
    · rw [acceptRatio_def] at hs
      have hact := (le_div_iff₀ hden_pos).mp hs
      have hdrop := mul_pos htraj.params.2.1 hden_pos
      rw [actualDecrease_def] at hact
      linarith
    · exact le_rfl

/-- Inductive lower bound `Δ_k ≥ min (γ₁ * β_cvx) (Δ₀ / F₀^α) * F_k^α` on trust-region radii in the
convex regime, valid without requiring `β_cvx ≤ constBeta`. -/
theorem cvx_abstract_thm_lower_bound_radii {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ κcvx βcvx : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν) (hF₀ : infValue f < f (x 0))
    (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hκ_pos : 0 < κcvx)
    (hfrac : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ κcvx * predDecrease f (x k) sStar)
    (hβ_pos : 0 < βcvx)
    (hsmall : ∀ k : ℕ, Δ k ≤ βcvx * (f (x k) - infValue f) ^ constAlpha ν →
      η₂ ≤ acceptRatio f ϑ (x k) (s k)) (k : ℕ) :
    constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f) *
        (f (x k) - infValue f) ^ constAlpha ν ≤
      Δ k := by
  have hant := antitone_of_fractional_decrease htraj hκ_pos hfrac
  set α := constAlpha ν
  set μ := constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f)
  have hF₀_pos : 0 < f (x 0) - infValue f := sub_pos.mpr hF₀
  have hα_pos : 0 < α := hcvx.nonconvex.constAlpha_pos
  have hγ₁_pos : 0 < γ₁ := htraj.params.2.2.2.2.1
  have hμ_nonneg : 0 ≤ μ := (constMuCvx_pos hγ₁_pos hβ_pos htraj.delta_zero_pos hF₀_pos).le
  induction k with
  | zero =>
    calc μ * (f (x 0) - infValue f) ^ α
        ≤ (Δ 0 / (f (x 0) - infValue f) ^ α) * (f (x 0) - infValue f) ^ α :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg hF₀_pos.le _)
      _ = Δ 0 := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hF₀_pos _).ne'
  | succ k ih =>
    have hFk_nn : 0 ≤ f (x k) - infValue f :=
      sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow _)
    have hFk1_nn : 0 ≤ f (x (k + 1)) - infValue f :=
      sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow _)
    have hF_le : f (x (k + 1)) - infValue f ≤ f (x k) - infValue f :=
      sub_le_sub_right (hant (Nat.le_succ k)) _
    have hrpow_le : (f (x (k + 1)) - infValue f) ^ α ≤ (f (x k) - infValue f) ^ α :=
      Real.rpow_le_rpow hFk1_nn hF_le hα_pos.le
    by_cases hg : gradient f (x k) = 0
    · have hx_eq : x (k + 1) = x k := (htraj.terminated_branch k hg).2.1
      have hmin : IsMinOn f univ (x k) :=
        (isMinOn_iff_gradient_eq_zero_of_convexOn hcvx.convex
          (fun z ↦ hcvx.nonconvex.hasGradientAt z) (x k)).mpr hg
      have hFk0 : f (x k) - infValue f = 0 := by
        rw [← infValue_eq_of_mem_minimizerSet hmin, sub_self]
      rw [hx_eq, hFk0, Real.zero_rpow hα_pos.ne', mul_zero]
      exact (htraj.delta_pos (k + 1)).le
    · rcases lt_or_ge (acceptRatio f ϑ (x k) (s k)) η₂ with hlt | hge
      · have hΔk_gt : βcvx * (f (x k) - infValue f) ^ α < Δ k := by
          by_contra hle
          push Not at hle
          exact absurd (hsmall k hle) hlt.not_ge
        have hΔ_next : γ₁ * Δ k ≤ Δ (k + 1) := by
          rcases lt_or_ge (acceptRatio f ϑ (x k) (s k)) η₁ with h1 | h1
          · exact (htraj.radius_unsucc k hg h1).1
          · exact (mul_le_mul_of_nonneg_right htraj.params.2.2.2.2.2.1 (htraj.delta_pos k).le).trans
              (htraj.radius_succ_not_very k hg h1 hlt).1
        calc μ * (f (x (k + 1)) - infValue f) ^ α
            ≤ μ * (f (x k) - infValue f) ^ α := mul_le_mul_of_nonneg_left hrpow_le hμ_nonneg
          _ ≤ (γ₁ * βcvx) * (f (x k) - infValue f) ^ α :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hFk_nn _)
          _ = γ₁ * (βcvx * (f (x k) - infValue f) ^ α) := by ring
          _ ≤ γ₁ * Δ k := mul_le_mul_of_nonneg_left hΔk_gt.le hγ₁_pos.le
          _ ≤ Δ (k + 1) := hΔ_next
      · have hΔ_next : Δ k ≤ Δ (k + 1) := (htraj.radius_very_succ k hg hge).1
        calc μ * (f (x (k + 1)) - infValue f) ^ α
            ≤ μ * (f (x k) - infValue f) ^ α := mul_le_mul_of_nonneg_left hrpow_le hμ_nonneg
          _ ≤ Δ k := ih
          _ ≤ Δ (k + 1) := hΔ_next

private lemma rpow_sub_rpow_ge_mul {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    α * x ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hderiv : ∀ z ∈ Set.Icc y x,
        HasDerivAt (fun t : ℝ ↦ t ^ α) (α * z ^ (α - 1)) z := fun z hz ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hy hz.1).ne')
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc y x) :=
      fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
      (fun t ↦ α * t ^ (α - 1)) hlt hcont (fun z hz ↦ hderiv z (Set.Ioo_subset_Icc_self hz))
    have hc_pos : 0 < c := lt_trans hy hc.1
    have hx_pos : 0 < x := lt_trans hy hlt
    have hx_le_c : x ^ (α - 1) ≤ c ^ (α - 1) := by
      have hexp : α - 1 = -(1 - α) := by ring
      rw [hexp, Real.rpow_neg hx_pos.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
        (Real.rpow_le_rpow hc_pos.le hc.2.le (sub_nonneg.mpr hα_le))
    have hmul : α * x ^ (α - 1) ≤ (x ^ α - y ^ α) / (x - y) := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left hx_le_c hα_pos.le
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hmul

/-- Function-gap convergence rate on successful iterations:
`F_k ≤ (F₀^{-α} + α * C_cvx * |𝒮_{k-1}|)^{-1/α}` for every iteration `k : ℕ`. -/
theorem successful_rate_abstract {f : H → ℝ}
    {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ κcvx βcvx : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (hF₀ : infValue f < f (x 0))
    (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hκ_pos : 0 < κcvx)
    (hfrac : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ κcvx * predDecrease f (x k) sStar)
    (hβ_pos : 0 < βcvx)
    (hβ_le : βcvx ≤ constBeta ν Lν η₂ (levelSetDistBound f (x 0)) (f (x 0) - infValue f))
    (hsmall : ∀ k : ℕ, Δ k ≤ βcvx * (f (x k) - infValue f) ^ constAlpha ν →
      η₂ ≤ acceptRatio f ϑ (x k) (s k))
    (k : ℕ) :
    f (x k) - infValue f ≤
      1 / ((f (x 0) - infValue f) ^ (-constAlpha ν) +
          constAlpha ν *
            constCCvx η₁ η₂ κcvx (constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f))
              (levelSetDistBound f (x 0)) *
            ((succFinset f ϑ η₁ x s k).card : ℝ)) ^ (1 / constAlpha ν) := by
  classical
  have hant := antitone_of_fractional_decrease htraj hκ_pos hfrac
  set D := levelSetDistBound f (x 0)
  set α := constAlpha ν
  set μcvx := constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f)
  set Ccvx := constCCvx η₁ η₂ κcvx μcvx D
  have hD_pos : 0 < D := levelSetDistBound_pos hcvx hF₀
  have hF₀_pos : 0 < f (x 0) - infValue f := sub_pos.mpr hF₀
  have hα_pos : 0 < α := hcvx.nonconvex.constAlpha_pos
  have hα_le : α ≤ 1 := hcvx.nonconvex.constAlpha_le_one
  have hp := htraj.params
  have hη₁_pos : 0 < η₁ := hp.2.1
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le hη₁_pos hp.2.2.1
  have hη₂_lt : η₂ < 1 := hp.2.2.2.1
  have hγ₁_pos : 0 < γ₁ := hp.2.2.2.2.1
  have hγ₁_le : γ₁ ≤ 1 :=
    hp.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.1.le
  have hμ_pos : 0 < μcvx := constMuCvx_pos hγ₁_pos hβ_pos htraj.delta_zero_pos hF₀_pos
  have hCcvx_pos : 0 < Ccvx := constCCvx_pos hη₁_pos hη₂_pos hκ_pos hμ_pos hD_pos
  have hden_pos : 0 < (f (x 0) - infValue f) ^ (-α) +
      α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ) := by
    have h1 : 0 < (f (x 0) - infValue f) ^ (-α) := Real.rpow_pos_of_pos hF₀_pos _
    have h2 : 0 ≤ α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ) :=
      mul_nonneg (mul_nonneg hα_pos.le hCcvx_pos.le) (Nat.cast_nonneg _)
    linarith
  have hFk_nn : 0 ≤ f (x k) - infValue f :=
    sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow _)
  rcases eq_or_lt_of_le hFk_nn with hFk0 | hFk_pos
  · rw [← hFk0]
    exact div_nonneg zero_le_one (Real.rpow_nonneg hden_pos.le _)
  · have hFn_pos : ∀ n ≤ k, 0 < f (x n) - infValue f := fun n hn ↦
      lt_of_lt_of_le hFk_pos (sub_le_sub_right (hant hn) _)
    have hΔ_lb := fun n ↦
      cvx_abstract_thm_lower_bound_radii hcvx hF₀ htraj hκ_pos hfrac hβ_pos hsmall n
    have hstep : ∀ n < k,
        (if isSuccessful f ϑ η₁ x s n then α * Ccvx else 0) ≤
          (f (x (n + 1)) - infValue f) ^ (-α) - (f (x n) - infValue f) ^ (-α) := by
      intro n hnk
      have hFn : 0 < f (x n) - infValue f := hFn_pos n hnk.le
      have hFn1 : 0 < f (x (n + 1)) - infValue f := hFn_pos (n + 1) hnk
      have hFn1_le : f (x (n + 1)) - infValue f ≤ f (x n) - infValue f :=
        sub_le_sub_right (hant (Nat.le_succ n)) _
      by_cases hsn : isSuccessful f ϑ η₁ x s n
      · split_ifs
        obtain ⟨sStar, hsStar_min, hsStar_frac⟩ := hfrac n hsn.1
        have hxn_le : f (x n) ≤ f (x 0) := hant (Nat.zero_le n)
        have hmd := convex_model_decrease_alpha hcvx hF₀ hη₂_lt hxn_le
          (htraj.delta_pos n) hsStar_min
        have hmin_ge : μcvx * (f (x n) - infValue f) ^ α ≤
            min (constBeta ν Lν η₂ D (f (x 0) - infValue f) * (f (x n) - infValue f) ^ α)
              (Δ n) := by
          refine le_min ?_ (hΔ_lb n)
          have hμ_le_β : μcvx ≤ constBeta ν Lν η₂ D (f (x 0) - infValue f) :=
            (min_le_left _ _).trans ((mul_le_of_le_one_left hβ_pos.le hγ₁_le).trans hβ_le)
          exact mul_le_mul_of_nonneg_right hμ_le_β (Real.rpow_nonneg hFn.le _)
        have hpred_star : ((1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α) ≤
            predDecrease f (x n) sStar := by
          have hrpow1 : (f (x n) - infValue f) * (f (x n) - infValue f) ^ α =
              (f (x n) - infValue f) ^ (1 + α) := by
            rw [Real.rpow_add hFn, Real.rpow_one]
          have hc_nn : 0 ≤ (1 + η₂) * (f (x n) - infValue f) / (2 * D) :=
            div_nonneg (mul_nonneg (by linarith) hFn.le) (by linarith)
          calc ((1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α)
              = ((1 + η₂) * (f (x n) - infValue f) / (2 * D)) *
                  (μcvx * (f (x n) - infValue f) ^ α) := by
                  rw [← hrpow1]
                  ring
            _ ≤ ((1 + η₂) * (f (x n) - infValue f) / (2 * D)) *
                  min (constBeta ν Lν η₂ D (f (x 0) - infValue f) * (f (x n) - infValue f) ^ α)
                    (Δ n) := mul_le_mul_of_nonneg_left hmin_ge hc_nn
            _ ≤ predDecrease f (x n) sStar := hmd
        have hpred_sk : (κcvx * (1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α) ≤
            predDecrease f (x n) (s n) := by
          calc (κcvx * (1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α)
              = κcvx * (((1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α)) := by
                  ring
            _ ≤ κcvx * predDecrease f (x n) sStar :=
                mul_le_mul_of_nonneg_left hpred_star hκ_pos.le
            _ ≤ predDecrease f (x n) (s n) := hsStar_frac
        have hden_n_pos : 0 < predDecrease f (x n) (s n) +
            (ϑ / 2) * psiGrad f (x n) (s n) * ‖s n‖ := by
          have hpStar : 0 < predDecrease f (x n) sStar := by
            have hc1 : 0 < ((1 + η₂) * μcvx / (2 * D)) * (f (x n) - infValue f) ^ (1 + α) :=
              mul_pos (div_pos (mul_pos (by linarith) hμ_pos) (by linarith))
                (Real.rpow_pos_of_pos hFn _)
            exact lt_of_lt_of_le hc1 hpred_star
          have hp_n : 0 < predDecrease f (x n) (s n) :=
            lt_of_lt_of_le (mul_pos hκ_pos hpStar) hsStar_frac
          have hϑ2 : 0 ≤ (ϑ / 2) * psiGrad f (x n) (s n) * ‖s n‖ :=
            mul_nonneg (mul_nonneg (div_nonneg hp.1 zero_le_two) (psiGrad_nonneg _ _ _))
              (norm_nonneg _)
          linarith
        have hact : η₁ * (predDecrease f (x n) (s n) +
            (ϑ / 2) * psiGrad f (x n) (s n) * ‖s n‖) ≤
            actualDecrease f (x n) (s n) := by
          have hs_ratio := hsn.2
          rw [acceptRatio_def] at hs_ratio
          exact (le_div_iff₀ hden_n_pos).mp hs_ratio
        have hdrop : Ccvx * (f (x n) - infValue f) ^ (1 + α) ≤
            (f (x n) - infValue f) - (f (x (n + 1)) - infValue f) := by
          have hupd : x (n + 1) = x n + s n := by
            have h := htraj.iterate_update n hsn.1
            have hs2 := hsn.2
            rw [h]
            split_ifs
            rfl
          have hϑ2 : 0 ≤ (ϑ / 2) * psiGrad f (x n) (s n) * ‖s n‖ :=
            mul_nonneg (mul_nonneg (div_nonneg hp.1 zero_le_two) (psiGrad_nonneg _ _ _))
              (norm_nonneg _)
          rw [actualDecrease_def, ← hupd] at hact
          have hgap_drop : η₁ * predDecrease f (x n) (s n) ≤ f (x n) - f (x (n + 1)) := by
            nlinarith
          calc Ccvx * (f (x n) - infValue f) ^ (1 + α)
              = η₁ * ((κcvx * (1 + η₂) * μcvx / (2 * D)) *
                  (f (x n) - infValue f) ^ (1 + α)) := by
                  simp only [Ccvx, constCCvx_def]
                  ring
            _ ≤ η₁ * predDecrease f (x n) (s n) :=
                mul_le_mul_of_nonneg_left hpred_sk hη₁_pos.le
            _ ≤ f (x n) - f (x (n + 1)) := hgap_drop
            _ = (f (x n) - infValue f) - (f (x (n + 1)) - infValue f) := by ring
        have hconc := rpow_sub_rpow_ge_mul hFn1 hFn1_le hα_pos hα_le
        have hFn_alpha1 : (f (x n) - infValue f) ^ (α - 1) =
            (f (x n) - infValue f) ^ α / (f (x n) - infValue f) := by
          rw [show α - 1 = α + (-1) by ring, Real.rpow_add hFn, Real.rpow_neg_one, div_eq_mul_inv]
        have hFn_mul : (f (x n) - infValue f) ^ (1 + α) =
            (f (x n) - infValue f) * (f (x n) - infValue f) ^ α := by
          rw [Real.rpow_add hFn, Real.rpow_one]
        have hsub_inv :
            (f (x (n + 1)) - infValue f) ^ (-α) - (f (x n) - infValue f) ^ (-α) =
              ((f (x n) - infValue f) ^ α - (f (x (n + 1)) - infValue f) ^ α) /
                ((f (x n) - infValue f) ^ α * (f (x (n + 1)) - infValue f) ^ α) := by
          rw [Real.rpow_neg hFn.le, Real.rpow_neg hFn1.le]
          have h1p : 0 < (f (x n) - infValue f) ^ α := Real.rpow_pos_of_pos hFn _
          have h2p : 0 < (f (x (n + 1)) - infValue f) ^ α := Real.rpow_pos_of_pos hFn1 _
          field_simp [h1p.ne', h2p.ne']
        have h1p : 0 < (f (x n) - infValue f) ^ α := Real.rpow_pos_of_pos hFn _
        have h2p : 0 < (f (x (n + 1)) - infValue f) ^ α := Real.rpow_pos_of_pos hFn1 _
        have hrpow_mono : (f (x (n + 1)) - infValue f) ^ α ≤ (f (x n) - infValue f) ^ α :=
          Real.rpow_le_rpow hFn1.le hFn1_le hα_pos.le
        have hnum_ge : α * Ccvx * ((f (x n) - infValue f) ^ α * (f (x n) - infValue f) ^ α) ≤
            (f (x n) - infValue f) ^ α - (f (x (n + 1)) - infValue f) ^ α := by
          have hfac : α * Ccvx * ((f (x n) - infValue f) ^ α * (f (x n) - infValue f) ^ α) =
              α * (f (x n) - infValue f) ^ (α - 1) *
                (Ccvx * (f (x n) - infValue f) ^ (1 + α)) := by
            rw [hFn_alpha1, hFn_mul]
            field_simp [hFn.ne']
          have hm1 : α * (f (x n) - infValue f) ^ (α - 1) *
              (Ccvx * (f (x n) - infValue f) ^ (1 + α)) ≤
              α * (f (x n) - infValue f) ^ (α - 1) *
                ((f (x n) - infValue f) - (f (x (n + 1)) - infValue f)) :=
            mul_le_mul_of_nonneg_left hdrop
              (mul_nonneg hα_pos.le (Real.rpow_pos_of_pos hFn _).le)
          exact hfac.trans_le (hm1.trans hconc)
        rw [hsub_inv, le_div_iff₀ (mul_pos h1p h2p)]
        calc α * Ccvx * ((f (x n) - infValue f) ^ α * (f (x (n + 1)) - infValue f) ^ α)
            ≤ α * Ccvx * ((f (x n) - infValue f) ^ α * (f (x n) - infValue f) ^ α) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_mono h1p.le)
                  (mul_nonneg hα_pos.le hCcvx_pos.le)
          _ ≤ (f (x n) - infValue f) ^ α - (f (x (n + 1)) - infValue f) ^ α := hnum_ge
      · split_ifs
        have hx_eq : x (n + 1) = x n := by
          by_cases hg : gradient f (x n) = 0
          · exact (htraj.terminated_branch n hg).2.1
          · have hrho : acceptRatio f ϑ (x n) (s n) < η₁ := by
              rw [isSuccessful_iff] at hsn
              push Not at hsn
              exact hsn hg
            rw [htraj.iterate_update n hg]
            split_ifs with hcond
            · exact absurd hcond hrho.not_ge
            · rfl
        rw [hx_eq, sub_self]
    have hsum :
        ((succFinset f ϑ η₁ x s k).card : ℝ) * (α * Ccvx) ≤
          (f (x k) - infValue f) ^ (-α) - (f (x 0) - infValue f) ^ (-α) := by
      have htel :
          ∑ n ∈ Finset.range k,
              ((f (x (n + 1)) - infValue f) ^ (-α) - (f (x n) - infValue f) ^ (-α)) =
            (f (x k) - infValue f) ^ (-α) - (f (x 0) - infValue f) ^ (-α) :=
        Finset.sum_range_sub (fun n ↦ (f (x n) - infValue f) ^ (-α)) k
      have hite_sum :
          (∑ n ∈ Finset.range k, if isSuccessful f ϑ η₁ x s n then α * Ccvx else 0) =
            ((succFinset f ϑ η₁ x s k).card : ℝ) * (α * Ccvx) := by
        rw [← Finset.sum_filter]
        have heq : (Finset.range k).filter (fun n ↦ isSuccessful f ϑ η₁ x s n) =
            succFinset f ϑ η₁ x s k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, mem_succFinset_iff]
        rw [heq, Finset.sum_const, nsmul_eq_mul]
      rw [← hite_sum, ← htel]
      exact Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_range.mp hn)
    have hinv_le : (f (x 0) - infValue f) ^ (-α) +
        α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ) ≤ (f (x k) - infValue f) ^ (-α) := by
      linarith
    have hrpow_inv :
        ((f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ)) ^ (1 / α) ≤
          ((f (x k) - infValue f) ^ (-α)) ^ (1 / α) :=
      Real.rpow_le_rpow hden_pos.le hinv_le (one_div_nonneg.mpr hα_pos.le)
    have hrpow_fk : ((f (x k) - infValue f) ^ (-α)) ^ (1 / α) =
        1 / (f (x k) - infValue f) := by
      rw [← Real.rpow_mul hFk_pos.le, neg_mul, mul_one_div_cancel hα_pos.ne',
        Real.rpow_neg_one, one_div]
    rw [hrpow_fk] at hrpow_inv
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hden_pos _)).mpr
      (by
        calc (f (x k) - infValue f) * ((f (x 0) - infValue f) ^ (-α) +
                α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ)) ^ (1 / α)
            ≤ (f (x k) - infValue f) * (1 / (f (x k) - infValue f)) :=
              mul_le_mul_of_nonneg_left hrpow_inv hFk_pos.le
          _ = 1 := mul_one_div_cancel hFk_pos.ne')

private lemma radius_tendsto_zero_unsucc {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (K₀ : ℕ) (hactive : ∀ k ≥ K₀, gradient f (x k) ≠ 0)
    (hunsucc : ∀ k ≥ K₀, acceptRatio f ϑ (x k) (s k) < η₁) :
    Tendsto Δ atTop (𝓝 0) := by
  have hγ₂_nonneg : 0 ≤ γ₂ :=
    (lt_of_lt_of_le htraj.params.2.2.2.2.1 htraj.params.2.2.2.2.2.1).le
  have hpow : ∀ n : ℕ, Δ (n + K₀) ≤ γ₂ ^ n * Δ K₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := htraj.radius_unsucc (n + K₀) (hactive _ (Nat.le_add_left K₀ n))
        (hunsucc _ (Nat.le_add_left K₀ n))
      calc Δ (n + 1 + K₀) = Δ (n + K₀ + 1) := by ring_nf
        _ ≤ γ₂ * Δ (n + K₀) := hk.2
        _ ≤ γ₂ * (γ₂ ^ n * Δ K₀) := mul_le_mul_of_nonneg_left ih hγ₂_nonneg
        _ = γ₂ ^ (n + 1) * Δ K₀ := by ring
  have htend_shift : Tendsto (fun n ↦ Δ (n + K₀)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (htraj.delta_pos (n + K₀)).le) hpow ?_
    have hp : Tendsto (fun n : ℕ ↦ γ₂ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ₂_nonneg htraj.params.2.2.2.2.2.2.1
    simpa using hp.mul_const (Δ K₀)
  exact (tendsto_add_atTop_iff_nat K₀).mp htend_shift

/-- Abstract universal convex complexity theorem: under `ConvexAssumptions`, fractional
optimal-model decrease, and small-radius very successful acceptance, for every `ε > 0` the hitting
index `kCvx f x ε` is finite and satisfies the explicit `O(ε^{-1/(1+ν)})` iteration bound. -/
theorem main_abstract_convex_result {f : H → ℝ}
    {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ κcvx βcvx : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (hF₀ : infValue f < f (x 0))
    (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hκ_pos : 0 < κcvx)
    (hfrac : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ κcvx * predDecrease f (x k) sStar)
    (hβ_pos : 0 < βcvx)
    (hβ_le : βcvx ≤ constBeta ν Lν η₂ (levelSetDistBound f (x 0)) (f (x 0) - infValue f))
    (hsmall : ∀ k : ℕ, Δ k ≤ βcvx * (f (x k) - infValue f) ^ constAlpha ν →
      η₂ ≤ acceptRatio f ϑ (x k) (s k)) :
    (∀ ε > 0,
      { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty ∧
      (kCvx f x ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (1 / (constAlpha ν *
              constCCvx η₁ η₂ κcvx (constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f))
                (levelSetDistBound f (x 0)) *
              ε ^ constAlpha ν)) +
          (1 / |Real.log γ₂|) *
            logPos (Δ 0 /
              (constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f) * ε ^ constAlpha ν)) +
          1) ∧
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kCvx f x ε : ℝ) ≤ C * ε ^ (-constAlpha ν) := by
  have hant := antitone_of_fractional_decrease htraj hκ_pos hfrac
  set D := levelSetDistBound f (x 0)
  set α := constAlpha ν
  set μcvx := constMuCvx ν γ₁ βcvx (Δ 0) (f (x 0) - infValue f)
  set Ccvx := constCCvx η₁ η₂ κcvx μcvx D
  have hD_pos : 0 < D := levelSetDistBound_pos hcvx hF₀
  have hF₀_pos : 0 < f (x 0) - infValue f := sub_pos.mpr hF₀
  have hα_pos : 0 < α := hcvx.nonconvex.constAlpha_pos
  have hp := htraj.params
  have hη₁_pos : 0 < η₁ := hp.2.1
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le hη₁_pos hp.2.2.1
  have hγ₁_pos : 0 < γ₁ := hp.2.2.2.2.1
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hγ₁_pos hp.2.2.2.2.2.1
  have hγ₂_lt : γ₂ < 1 := hp.2.2.2.2.2.2.1
  have hγ₃_ge : 1 ≤ γ₃ := hp.2.2.2.2.2.2.2
  have hμ_pos : 0 < μcvx := constMuCvx_pos hγ₁_pos hβ_pos htraj.delta_zero_pos hF₀_pos
  have hCcvx_pos : 0 < Ccvx := constCCvx_pos hη₁_pos hη₂_pos hκ_pos hμ_pos hD_pos
  have hlogγ₂_neg : Real.log γ₂ < 0 := Real.log_neg hγ₂_pos hγ₂_lt
  have hlogγ₂_pos : 0 < |Real.log γ₂| := abs_pos.mpr hlogγ₂_neg.ne
  have hlogγ₃_nn : 0 ≤ Real.log γ₃ := Real.log_nonneg hγ₃_ge
  have hfac_nonneg : 0 ≤ 1 + Real.log γ₃ / |Real.log γ₂| := by
    linarith [div_nonneg hlogγ₃_nn hlogγ₂_pos.le]
  have hgrad_pos_of_gap : ∀ k : ℕ, 0 < f (x k) - infValue f → gradient f (x k) ≠ 0 := by
    intro k hfk hg
    have hmin : IsMinOn f univ (x k) :=
      (isMinOn_iff_gradient_eq_zero_of_convexOn hcvx.convex
        (fun z ↦ hcvx.nonconvex.hasGradientAt z) (x k)).mpr hg
    have hfeq := infValue_eq_of_mem_minimizerSet hmin
    linarith
  have hbound : ∀ ε > 0,
      { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty ∧
      (kCvx f x ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (1 / (α * Ccvx * ε ^ α)) +
          (1 / |Real.log γ₂|) * logPos (Δ 0 / (μcvx * ε ^ α)) + 1 := by
    intro ε hε
    have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε _
    have hne : { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hgt : ∀ k : ℕ, ε < f (x k) - infValue f := by
        intro k
        by_contra hle
        push Not at hle
        have : k ∈ (∅ : Set ℕ) := hempty ▸ hle
        exact this
      have hactive : ∀ k : ℕ, gradient f (x k) ≠ 0 :=
        fun k ↦ hgrad_pos_of_gap k (hε.trans (hgt k))
      by_cases hinf : { k : ℕ | isSuccessful f ϑ η₁ x s k }.Infinite
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (α * Ccvx * ε ^ α))
        obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq N
        set k := t.sup id + 1
        have ht_sub_s : t ⊆ succFinset f ϑ η₁ x s k := by
          intro j hj
          rw [mem_succFinset_iff]
          refine ⟨?_, ht_sub hj⟩
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
        have hcard_ge : (N : ℝ) ≤ (succFinset f ϑ η₁ x s k).card := by
          exact_mod_cast (ht_card ▸ Finset.card_le_card ht_sub_s)
        have hrate := successful_rate_abstract hcvx hF₀ htraj hκ_pos hfrac
          hβ_pos hβ_le hsmall k
        have hden_gt : (1 / ε ^ α) < (f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ) := by
          have hmul : 1 < (N : ℝ) * (α * Ccvx * ε ^ α) :=
            (div_lt_iff₀ (mul_pos (mul_pos hα_pos hCcvx_pos) hεα_pos)).mp hN
          have h1 : 1 / ε ^ α < α * Ccvx * N := by
            calc 1 / ε ^ α < ((N : ℝ) * (α * Ccvx * ε ^ α)) / ε ^ α :=
                  div_lt_div_of_pos_right hmul hεα_pos
              _ = α * Ccvx * N := by field_simp [hεα_pos.ne']
          have h2 : α * Ccvx * N ≤ α * Ccvx * (succFinset f ϑ η₁ x s k).card :=
            mul_le_mul_of_nonneg_left hcard_ge (mul_nonneg hα_pos.le hCcvx_pos.le)
          have h3 : 0 < (f (x 0) - infValue f) ^ (-α) := Real.rpow_pos_of_pos hF₀_pos _
          linarith
        have hpow_gt : (1 / ε) < ((f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ)) ^ (1 / α) := by
          have h1ε : (1 / ε ^ α) ^ (1 / α) = 1 / ε := by
            rw [one_div, Real.inv_rpow hεα_pos.le, ← Real.rpow_mul hε.le,
              mul_one_div_cancel hα_pos.ne', Real.rpow_one, one_div]
          rw [← h1ε]
          exact Real.rpow_lt_rpow (one_div_nonneg.mpr hεα_pos.le) hden_gt
            (one_div_pos.mpr hα_pos)
        have hFk_lt : f (x k) - infValue f < ε := by
          have h1 : 1 / ((f (x 0) - infValue f) ^ (-α) +
              α * Ccvx * ((succFinset f ϑ η₁ x s k).card : ℝ)) ^ (1 / α) < ε := by
            rw [one_div_lt (lt_trans (one_div_pos.mpr hε) hpow_gt) hε]
            exact hpow_gt
          exact lt_of_le_of_lt hrate h1
        linarith [hgt k]
      · have hfin : { k : ℕ | isSuccessful f ϑ η₁ x s k }.Finite := Set.not_infinite.mp hinf
        have hbdd : ∃ K₀ : ℕ, ∀ k ≥ K₀, ¬ isSuccessful f ϑ η₁ x s k := by
          by_cases hsne : { k : ℕ | isSuccessful f ϑ η₁ x s k }.Nonempty
          · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hsne) + 1, fun k hk hs ↦ ?_⟩
            have hle := Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr hs)
            omega
          · rw [Set.not_nonempty_iff_eq_empty] at hsne
            refine ⟨0, fun k _ hs ↦ ?_⟩
            have : k ∈ (∅ : Set ℕ) := hsne ▸ hs
            exact this
        obtain ⟨K₀, hK₀⟩ := hbdd
        have hunsucc : ∀ k ≥ K₀, acceptRatio f ϑ (x k) (s k) < η₁ := by
          intro k hk
          have hns := hK₀ k hk
          rw [isSuccessful_iff] at hns
          push Not at hns
          exact hns (hactive k)
        have hΔ0 := radius_tendsto_zero_unsucc htraj K₀ (fun k _ ↦ hactive k) hunsucc
        have hev_Δ : ∀ᶠ k in atTop, Δ k ≤ βcvx * ε ^ α :=
          hΔ0.eventually (eventually_le_nhds (mul_pos hβ_pos hεα_pos))
        obtain ⟨K₁, hK₁_ge, hK₁_Δ⟩ := ((eventually_ge_atTop K₀).and hev_Δ).exists
        have hF_le : βcvx * ε ^ α ≤ βcvx * (f (x K₁) - infValue f) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hε.le (hgt K₁).le hα_pos.le) hβ_pos.le
        have hρ_ge := hsmall K₁ (hK₁_Δ.trans hF_le)
        have hρ_lt := hunsucc K₁ hK₁_ge
        linarith [hp.2.2.1]
    refine ⟨hne, ?_⟩
    set kv := kCvx f x ε
    by_cases hkv : kv ≤ 1
    · have h1 : (kv : ℝ) ≤ 1 := by exact_mod_cast hkv
      have ht1 : 0 ≤ (1 + Real.log γ₃ / |Real.log γ₂|) * (1 / (α * Ccvx * ε ^ α)) :=
        mul_nonneg hfac_nonneg
          (div_nonneg zero_le_one (mul_pos (mul_pos hα_pos hCcvx_pos) hεα_pos).le)
      have ht2 : 0 ≤ (1 / |Real.log γ₂|) * logPos (Δ 0 / (μcvx * ε ^ α)) :=
        mul_nonneg (one_div_nonneg.mpr hlogγ₂_pos.le) (logPos_nonneg _)
      linarith
    · push Not at hkv
      set K := kv - 1
      have hK_lt : K < kv := by omega
      have hK_notMem : K ∉ { k : ℕ | f (x k) - infValue f ≤ ε } := Nat.notMem_of_lt_sInf hK_lt
      have hFK_gt : ε < f (x K) - infValue f := by
        by_contra hle
        exact hK_notMem (not_lt.mp hle)
      have hactive : ∀ i < K, gradient f (x i) ≠ 0 := by
        intro i hiK
        have hFi_gt : 0 < f (x i) - infValue f :=
          lt_of_lt_of_le (hε.trans hFK_gt) (sub_le_sub_right (hant hiK.le) _)
        exact hgrad_pos_of_gap i hFi_gt
      have hΔK : μcvx * ε ^ α ≤ Δ K := by
        have h1 := cvx_abstract_thm_lower_bound_radii hcvx hF₀ htraj hκ_pos hfrac hβ_pos hsmall K
        have h2 : μcvx * ε ^ α ≤ μcvx * (f (x K) - infValue f) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hε.le hFK_gt.le hα_pos.le) hμ_pos.le
        exact h2.trans h1
      have hrel := relation_successful_unsuccessful htraj (mul_pos hμ_pos hεα_pos) hΔK hactive
      have hrate := successful_rate_abstract hcvx hF₀ htraj hκ_pos hfrac
        hβ_pos hβ_le hsmall K
      have hS_le : ((succFinset f ϑ η₁ x s K).card : ℝ) ≤ 1 / (α * Ccvx * ε ^ α) := by
        have hden_K_pos : 0 < (f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ) := by
          have h1 : 0 < (f (x 0) - infValue f) ^ (-α) := Real.rpow_pos_of_pos hF₀_pos _
          have h2 : 0 ≤ α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ) :=
            mul_nonneg (mul_nonneg hα_pos.le hCcvx_pos.le) (Nat.cast_nonneg _)
          linarith
        have hrec_lt : ((f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ)) ^ (1 / α) < 1 / ε := by
          have htmp : ε < 1 / ((f (x 0) - infValue f) ^ (-α) +
              α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ)) ^ (1 / α) :=
            lt_of_lt_of_le hFK_gt hrate
          exact (lt_one_div hε (Real.rpow_pos_of_pos hden_K_pos _)).mp htmp
        have hpow_lt : (f (x 0) - infValue f) ^ (-α) +
            α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ) < (1 / ε) ^ α := by
          have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hden_K_pos.le _) hrec_lt hα_pos
          rwa [← Real.rpow_mul hden_K_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h1
        have h1ε_eq : (1 / ε) ^ α = 1 / ε ^ α := by
          rw [one_div, Real.inv_rpow hε.le, one_div]
        have hF0_inv_pos : 0 < (f (x 0) - infValue f) ^ (-α) := Real.rpow_pos_of_pos hF₀_pos _
        have hmul_lt : α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ) < 1 / ε ^ α := by
          linarith [h1ε_eq]
        rw [le_div_iff₀ (mul_pos (mul_pos hα_pos hCcvx_pos) hεα_pos)]
        calc ((succFinset f ϑ η₁ x s K).card : ℝ) * (α * Ccvx * ε ^ α)
            = (α * Ccvx * ((succFinset f ϑ η₁ x s K).card : ℝ)) * ε ^ α := by ring
          _ ≤ (1 / ε ^ α) * ε ^ α := mul_le_mul_of_nonneg_right hmul_lt.le hεα_pos.le
          _ = 1 := div_mul_cancel₀ 1 hεα_pos.ne'
      have hkv_real : (kv : ℝ) = (K : ℝ) + 1 := by
        have : kv = K + 1 := by omega
        exact_mod_cast this
      have hm_S := mul_le_mul_of_nonneg_left hS_le hfac_nonneg
      linarith
  refine ⟨hbound, ?_⟩
  set C1 : ℝ := (1 + Real.log γ₃ / |Real.log γ₂|) * (1 / (α * Ccvx))
  set C2 : ℝ := (1 / |Real.log γ₂|)
  set M0 : ℝ := Δ 0 / μcvx
  refine ⟨C1 + C2 * max M0 1 + 1, ?_, 1, zero_lt_one, ?_⟩
  · have hC1_nn : 0 ≤ C1 :=
      mul_nonneg hfac_nonneg (div_nonneg zero_le_one (mul_pos hα_pos hCcvx_pos).le)
    have hC2_nn : 0 ≤ C2 := one_div_nonneg.mpr hlogγ₂_pos.le
    have hM_nn : 0 ≤ max M0 1 := le_max_of_le_right zero_le_one
    linarith [mul_nonneg hC2_nn hM_nn]
  · intro ε hε hε1
    have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε _
    have h1_le_inv : 1 ≤ ε ^ (-α) := by
      rw [Real.rpow_neg hε.le]
      exact (one_le_inv₀ hεα_pos).mpr (Real.rpow_le_one hε.le hε1 hα_pos.le)
    have hlog_le : logPos (Δ 0 / (μcvx * ε ^ α)) ≤ max M0 1 * ε ^ (-α) := by
      have hpos_arg : 0 < Δ 0 / (μcvx * ε ^ α) :=
        div_pos htraj.delta_zero_pos (mul_pos hμ_pos hεα_pos)
      have hlog_upper : Real.log (Δ 0 / (μcvx * ε ^ α)) ≤ Δ 0 / (μcvx * ε ^ α) :=
        (Real.log_le_sub_one_of_pos hpos_arg).trans (sub_le_self _ zero_le_one)
      have harg_le : Δ 0 / (μcvx * ε ^ α) ≤ max M0 1 * ε ^ (-α) := by
        rw [Real.rpow_neg hε.le]
        have heq : Δ 0 / (μcvx * ε ^ α) = M0 * (ε ^ α)⁻¹ := by
          simp only [M0]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (le_max_left M0 1) (inv_nonneg.mpr hεα_pos.le)
      exact max_le (mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg hε.le _))
        (hlog_upper.trans harg_le)
    have hkb := (hbound ε hε).2
    have hC2_nn : 0 ≤ C2 := one_div_nonneg.mpr hlogγ₂_pos.le
    calc (kCvx f x ε : ℝ)
        ≤ C1 * ε ^ (-α) + C2 * logPos (Δ 0 / (μcvx * ε ^ α)) + 1 := by
          have heq : (1 + Real.log γ₃ / |Real.log γ₂|) * (1 / (α * Ccvx * ε ^ α)) =
              C1 * ε ^ (-α) := by
            rw [Real.rpow_neg hε.le]
            simp only [C1]
            ring
          simpa only [← heq] using hkb
      _ ≤ C1 * ε ^ (-α) + C2 * (max M0 1 * ε ^ (-α)) + 1 * ε ^ (-α) := by
          gcongr
          linarith [h1_le_inv]
      _ = (C1 + C2 * max M0 1 + 1) * ε ^ (-α) := by ring

end AbstractComplexity

end Papers.arxiv_2607_19647
