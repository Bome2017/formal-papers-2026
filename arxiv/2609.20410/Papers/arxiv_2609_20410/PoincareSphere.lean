module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.Entropy
public import Papers.arxiv_2609_20410.PoincareIntegral

/-!
# Poincaré Balls and MaxEnt Distributions on Real Spheres

This module formalizes Section 1 (the von Mises–Fisher density) and Section 2.2 (Poincaré ball
geometry, Möbius isometries, the Busemann function, maximum-entropy distributions on real spheres
`𝕊^{d-1}`, zero-temperature von Mises–Fisher asymptotics, and the canonical spherical Cauchy
family at inverse temperature `λ = d - 1`) of Vladimir Jaćimović, *Maximum entropy probability
distributions on spheres with fixed mean Busemann function and holomorphic-information-geometric
model of cognition* (`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.realSphereProbMeasure`,
  `Papers.arxiv_2609_20410.vonMisesFisherDensity`:
  normalized uniform probability measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and
  the von Mises–Fisher baseline density.
* `Papers.arxiv_2609_20410.poincareMetricFactor`, `Papers.arxiv_2609_20410.poincareDist`,
  `Papers.arxiv_2609_20410.poincareRho`, `Papers.arxiv_2609_20410.poincareMobius`:
  Poincaré ball conformal metric factor, hyperbolic geodesic distance, Möbius denominator `ρ(x, b)`,
  and orientation-preserving Möbius isometries.
* `Papers.arxiv_2609_20410.one_sub_norm_sq_poincareMobius`,
  `Papers.arxiv_2609_20410.poincareMobius_mem_ball`,
  `Papers.arxiv_2609_20410.poincareMobius_mem_sphere`,
  `Papers.arxiv_2609_20410.poincareMobius_involution`,
  `Papers.arxiv_2609_20410.poincareDist_poincareMobius`,
  `Papers.arxiv_2609_20410.poincareJacobian_eq`:
  ball/sphere invariance, involution law, geodesic distance invariance, and Jacobian identity.
* `Papers.arxiv_2609_20410.poincareBusemann`,
  `Papers.arxiv_2609_20410.poincareBusemann_linearIsometryEquiv`,
  `Papers.arxiv_2609_20410.poincareNormConst`,
  `Papers.arxiv_2609_20410.integral_exp_poincareBusemann`,
  `Papers.arxiv_2609_20410.poincareNormConst_pos`,
  `Papers.arxiv_2609_20410.poincareMaxEntDensity`,
  `Papers.arxiv_2609_20410.poincareMaxEnt_maximizes_entropy`:
  Busemann function on `𝕊^{d-1}`, orthogonal invariance, hypergeometric normalizing integral,
  MaxEnt density family, and unconditional global Shannon entropy maximization (Proposition 2).
* `Papers.arxiv_2609_20410.tendsto_poincareMaxEnt_kernel_vonMisesFisher`:
  zero-temperature asymptotic convergence to the von Mises–Fisher kernel (Remark 3).
* `Papers.arxiv_2609_20410.sphericalCauchyDensity`,
  `Papers.arxiv_2609_20410.integral_sphericalCauchyDensity`,
  `Papers.arxiv_2609_20410.poincareMaxEntDensity_canonical_eq_sphericalCauchy`,
  `Papers.arxiv_2609_20410.sphericalCauchyDensity_poincareMobius`,
  `Papers.arxiv_2609_20410.poincareCanonicalEnergy`,
  `Papers.arxiv_2609_20410.sphericalCauchy_is_canonical_maxEnt`,
  `Papers.arxiv_2609_20410.sphericalCauchyFisherFactor`:
  the spherical Cauchy distribution at `λ = d - 1`, unit probability mass on `𝕊^{d-1}`, Möbius
  transformation law, canonical energy level evaluations, and Fisher information factor
  (Proposition 3 and Remark 4).

## Source correspondence

* Section 1 (`arXiv:2609.20410v1`, line 121): `vonMisesFisherDensity`.
* Section 2.2.1 (`arXiv:2609.20410v1`, `\label{Poincare_metric}`–`\label{Poincare_Jacobian}`,
  lines 254–304): `poincareMetricFactor`, `poincareDist`, `poincareRho`, `poincareMobius`,
  `one_sub_norm_sq_poincareMobius`, `poincareMobius_involution`, `poincareDist_poincareMobius`,
  `poincareJacobian_eq`.
* Section 2.2.2 (`arXiv:2609.20410v1`, `\label{Busemann_Poincare}`–
  `\label{MaxEnt_Busemann_Poincare}`, Proposition 2, Remarks 2–3, lines 309–360):
  `poincareBusemann`, `poincareNormConst`, `integral_exp_poincareBusemann`,
  `poincareMaxEntDensity`, `poincareMaxEnt_maximizes_entropy`, `poincareMaxEntDensity_zero_w`,
  `poincareMaxEntDensity_zero_lam`, `tendsto_poincareMaxEnt_kernel_vonMisesFisher`.
* Section 2.2.3 (`arXiv:2609.20410v1`, `\label{hyp_Poin_d-1}`–`\label{energy_level_log_partition1}`,
  Proposition 3, Remark 4, lines 362–425): `sphericalCauchyDensity`,
  `integral_sphericalCauchyDensity`, `poincareMaxEntDensity_canonical_eq_sphericalCauchy`,
  `sphericalCauchyDensity_poincareMobius`, `poincareCanonicalEnergy`,
  `sphericalCauchy_is_canonical_maxEnt`, `sphericalCauchyFisherFactor`.

## Formalization Notes

1. In Section 2.2.1 (`\label{Poincare_Jacobian}`, line 298 of `arXiv:2609.20410v1`), the middle
   expression writes `(1 - ‖b‖^2) / ρ(x, b)^d`, omitting the exponent `d` on the numerator
   `1 - ‖b‖^2`; raising `1 - ‖h_b(x)‖^2 = (1 - ‖b‖^2)(1 - ‖x‖^2) / ρ(x, b)` to the `d`-th power
   yields `(1 - ‖b‖^2)^d / ρ(x, b)^d`.
2. In Section 2.2.3 (`\label{energy_level_log_partition1}`, lines 385–412 of `arXiv:2609.20410v1`),
   the canonical energy formula `log(1 - ‖w‖^2) - P_{d-3}(‖w‖^2)` inherits the sign/polynomial
   discrepancy in Appendix Proposition 2 for `d ≥ 3` (and line 411 writes `+ ‖w‖^4 / 2` instead of
   `- ‖w‖^4 / 2` from `-P_1(‖w‖^2)`), while Remark 4 (line 420) writes `4 / (1 - ‖w‖^2)` in place
   of the Poincaré metric factor `4 / (1 - ‖w‖^2)^2`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Pointwise

namespace Papers.arxiv_2609_20410

/-! ### MaxEnt Distributions on Real Spheres and Zero-Temperature Limit -/

section PoincareMaxEnt

variable {d : ℕ}

/-- MaxEnt probability density on `𝕊^{d-1}` with fixed expected Busemann distance to `w ∈ 𝔹^d`
at inverse temperature `lam` (equation `\label{MaxEnt_Busemann_Poincare}`). -/
noncomputable def poincareMaxEntDensity (d : ℕ) (lam : ℝ)
    (w y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (‖w‖ ^ 2) * ‖y - w‖ ^ (2 * lam))⁻¹

lemma poincareMaxEntDensity_def (d : ℕ) (lam : ℝ) (w y : EuclideanSpace ℝ (Fin d)) :
    poincareMaxEntDensity d lam w y =
      (₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (‖w‖ ^ 2) * ‖y - w‖ ^ (2 * lam))⁻¹ :=
  rfl

/-- Algebraic cancellation of `(1 - ‖w‖ ^ 2) ^ lam` between `exp (lam * poincareBusemann y w)` and
`poincareNormConst d lam (‖w‖ ^ 2)` for `‖w‖ < 1` and `y ≠ w`. -/
theorem exp_mul_poincareBusemann_div_poincareNormConst (d : ℕ) (lam : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) (hyw : y ≠ w) :
    Real.exp (lam * poincareBusemann y w) / poincareNormConst d lam (‖w‖ ^ 2) =
      poincareMaxEntDensity d lam w y := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnorm : 0 < ‖y - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyw))
  have hquot : 0 < (1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2 := div_pos h1w hnorm
  have hexp :
      Real.exp (lam * poincareBusemann y w) =
        (1 - ‖w‖ ^ 2) ^ lam / ‖y - w‖ ^ (2 * lam) := by
    rw [poincareBusemann_def, mul_comm lam, ← Real.rpow_def_of_pos hquot,
      Real.div_rpow h1w.le hnorm.le]
    congr 1
    rw [← Real.rpow_natCast ‖y - w‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm]
  have h1w_pow : (1 - ‖w‖ ^ 2) ^ lam ≠ 0 := (Real.rpow_pos_of_pos h1w lam).ne'
  rw [hexp, poincareNormConst_def, poincareMaxEntDensity_def, div_div,
    mul_comm (‖y - w‖ ^ (2 * lam)), mul_assoc, div_mul_eq_div_div,
    div_self h1w_pow, one_div]

/-- Identification of `poincareMaxEntDensity` on `Metric.sphere 0 1` with `gibbsExpDensity` for the
Poincaré Busemann potential `y ↦ poincareBusemann y w`. -/
theorem poincareMaxEntDensity_eq_gibbsExpDensity (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareMaxEntDensity d lam w (y : EuclideanSpace ℝ (Fin d)) =
      gibbsExpDensity (realSphereProbMeasure d)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w) lam y := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hyw : (y : EuclideanSpace ℝ (Fin d)) ≠ w := by
    intro heq
    rw [heq] at hy
    linarith
  rw [gibbsExpDensity_def, integral_exp_poincareBusemann d hd lam hw,
    exp_mul_poincareBusemann_div_poincareNormConst d lam hw hyw]

private lemma integrable_poincareBusemann_mul_maxEnt (d : ℕ) [NeZero d] (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d)))
      (realSphereProbMeasure d) := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  have hcont_norm :
      Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖(u : EuclideanSpace ℝ (Fin d)) - w‖ ^ (2 * lam) := by
    refine Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_
    have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have huw : (u : EuclideanSpace ℝ (Fin d)) ≠ w := by
      intro heq
      rw [heq] at hu
      linarith
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  have hcont_inv :
      Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (‖w‖ ^ 2) *
          ‖(u : EuclideanSpace ℝ (Fin d)) - w‖ ^ (2 * lam))⁻¹ := by
    by_cases hF : ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (‖w‖ ^ 2) = 0
    · simp only [hF, zero_mul, inv_zero]
      exact continuous_zero
    · refine (continuous_const.mul hcont_norm).inv₀ fun u ↦ ?_
      have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have huw : (u : EuclideanSpace ℝ (Fin d)) ≠ w := by
        intro heq
        rw [heq] at hu
        linarith
      exact mul_ne_zero hF
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huw)) _).ne'
  exact (continuous_poincareBusemann hw).mul hcont_inv

/-- **Proposition 2** (Section 2.2.2, line 340 of `arXiv:2609.20410v1`): among all probability
densities `p` on `𝕊^{d-1}` with the same expected Busemann function relative to `w ∈ 𝔹^d`,
`poincareMaxEntDensity d lam w` globally maximizes Shannon differential entropy. -/
theorem poincareMaxEnt_maximizes_entropy (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hp : IsProbDensity (realSphereProbMeasure d) p)
    (hp_log : Integrable (fun u ↦ p u * Real.log (p u)) (realSphereProbMeasure d))
    (hp_beta :
      Integrable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u)
        (realSphereProbMeasure d))
    (h_moment :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))
            ∂(realSphereProbMeasure d)) :
    shannonEntropy (realSphereProbMeasure d) p ≤
      shannonEntropy (realSphereProbMeasure d)
        (fun u ↦ poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))) := by
  have : NeZero d := ⟨by omega⟩
  have hZ_pos :
      0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.exp (lam * poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w)
          ∂(realSphereProbMeasure d) := by
    rw [integral_exp_poincareBusemann d hd lam hw]
    exact poincareNormConst_pos d hd lam hw
  have h_eq :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))) =
      gibbsExpDensity (realSphereProbMeasure d)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w) lam :=
    funext (poincareMaxEntDensity_eq_gibbsExpDensity d hd lam hw)
  have hm :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          gibbsExpDensity (realSphereProbMeasure d)
            (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              poincareBusemann (v : EuclideanSpace ℝ (Fin d)) w) lam u
            ∂(realSphereProbMeasure d) := by
    rw [h_moment]
    congr 1 with u
    exact congr_arg (poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * ·) (congr_fun h_eq u)
  rw [h_eq]
  exact shannonEntropy_le_gibbsExpDensity hZ_pos hp hp_log hp_beta
    (by rw [← h_eq]; exact integrable_poincareBusemann_mul_maxEnt d lam hw) hm

/-- Strict uniqueness in **Proposition 2**: any probability density `p` on `𝕊^{d-1}` with the same
expected Busemann function that is not almost everywhere equal to `poincareMaxEntDensity d lam w`
has strictly smaller Shannon differential entropy. -/
theorem poincareMaxEnt_maximizes_entropy_lt_of_ne (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hp : IsProbDensity (realSphereProbMeasure d) p)
    (hp_log : Integrable (fun u ↦ p u * Real.log (p u)) (realSphereProbMeasure d))
    (hp_beta :
      Integrable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u)
        (realSphereProbMeasure d))
    (h_moment :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))
            ∂(realSphereProbMeasure d))
    (hne :
      ¬ p =ᵐ[realSphereProbMeasure d]
        fun u ↦ poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))) :
    shannonEntropy (realSphereProbMeasure d) p <
      shannonEntropy (realSphereProbMeasure d)
        (fun u ↦ poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))) := by
  have : NeZero d := ⟨by omega⟩
  have hZ_pos :
      0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.exp (lam * poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w)
          ∂(realSphereProbMeasure d) := by
    rw [integral_exp_poincareBusemann d hd lam hw]
    exact poincareNormConst_pos d hd lam hw
  have h_eq :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        poincareMaxEntDensity d lam w (u : EuclideanSpace ℝ (Fin d))) =
      gibbsExpDensity (realSphereProbMeasure d)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w) lam :=
    funext (poincareMaxEntDensity_eq_gibbsExpDensity d hd lam hw)
  have hm :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          gibbsExpDensity (realSphereProbMeasure d)
            (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              poincareBusemann (v : EuclideanSpace ℝ (Fin d)) w) lam u
            ∂(realSphereProbMeasure d) := by
    rw [h_moment]
    congr 1 with u
    exact congr_arg (poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * ·) (congr_fun h_eq u)
  rw [h_eq] at hne ⊢
  exact shannonEntropy_lt_gibbsExpDensity_of_ne hZ_pos hp hp_log hp_beta
    (by rw [← h_eq]; exact integrable_poincareBusemann_mul_maxEnt d lam hw) hm hne

/-- **Remark 2** (center case `w = 0`): `poincareMaxEntDensity d lam 0 y = 1` on `‖y‖ = 1`,
recovering the uniform distribution on `𝕊^{d-1}`. -/
theorem poincareMaxEntDensity_zero_w (d : ℕ) (lam : ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ = 1) :
    poincareMaxEntDensity d lam 0 y = 1 := by
  simp [poincareMaxEntDensity_def, hy]

/-- **Remark 2** (infinite-temperature case `lam = 0`): `poincareMaxEntDensity d 0 w y = 1`,
recovering the uniform distribution on `𝕊^{d-1}`. -/
theorem poincareMaxEntDensity_zero_lam (d : ℕ) (w y : EuclideanSpace ℝ (Fin d)) :
    poincareMaxEntDensity d 0 w y = 1 := by
  rw [poincareMaxEntDensity_def, mul_zero, Real.rpow_zero, mul_one, twoF1_apply_eq_tsum,
    tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ m =>
      have hzero : (ascPochhammer ℝ (m + 1)).eval 0 = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨0, Nat.zero_lt_succ m, by simp⟩
      simp [hzero]

/-- **Remark 3** (zero-temperature asymptotic scaling, Section 2.2.2, line 356): as `lam → ∞` and
`lam • w → kappa • mu` (with `‖y‖ = 1`), the rescaled Poincaré kernel converges pointwise to the
unnormalized von Mises–Fisher kernel `exp (2 * kappa * ⟨mu, y⟩)`. -/
theorem tendsto_poincareMaxEnt_kernel_vonMisesFisher {ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} {w : ι → EuclideanSpace ℝ (Fin d)}
    {kappa : ℝ} {mu y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ = 1)
    (hlam : Tendsto lam l atTop)
    (hlim : Tendsto (fun i ↦ lam i • w i) l (𝓝 (kappa • mu))) :
    Tendsto (fun i ↦ ‖y - w i‖ ^ (-2 * lam i) * (1 + ‖w i‖ ^ 2) ^ lam i) l
      (𝓝 (Real.exp (2 * kappa * @inner ℝ _ _ mu y))) := by
  have hw_tendsto : Tendsto w l (𝓝 0) := by
    have hinv : Tendsto (fun i ↦ (lam i)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlam
    have hsmul : Tendsto (fun i ↦ (lam i)⁻¹ • (lam i • w i)) l (𝓝 ((0 : ℝ) • (kappa • mu))) :=
      hinv.smul hlim
    rw [zero_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [hlam.eventually_gt_atTop 0] with i hi
    rw [inv_smul_smul₀ hi.ne']
  have hnorm_w : Tendsto (fun i ↦ ‖w i‖) l (𝓝 0) := by
    simpa using hw_tendsto.norm
  have hdenom : Tendsto (fun i ↦ 1 + ‖w i‖ ^ 2) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hnorm_w.pow 2)
  have hinner_w : Tendsto (fun i ↦ @inner ℝ _ _ (w i) y) l (𝓝 0) := by
    simpa using (hw_tendsto.inner (tendsto_const_nhds (x := y)))
  let u : ι → ℝ := fun i ↦ -2 * @inner ℝ _ _ (w i) y / (1 + ‖w i‖ ^ 2)
  have hu : Tendsto u l (𝓝 0) := by
    have hnum : Tendsto (fun i ↦ -2 * @inner ℝ _ _ (w i) y) l (𝓝 0) := by
      simpa using hinner_w.const_mul (-2 : ℝ)
    have hdiv := hnum.div hdenom one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv.congr fun i ↦ Pi.div_apply _ _ i
  have h1u : Tendsto (fun i ↦ 1 + u i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add hu
  let C : ℝ := 2 * kappa * @inner ℝ _ _ mu y
  have hprod_u : Tendsto (fun i ↦ (-lam i) * u i) l (𝓝 C) := by
    have hinner_lim : Tendsto (fun i ↦ @inner ℝ _ _ (lam i • w i) y) l
        (𝓝 (kappa * @inner ℝ _ _ mu y)) := by
      have h : Tendsto (fun i ↦ @inner ℝ _ _ (lam i • w i) y) l
          (𝓝 (@inner ℝ _ _ (kappa • mu) y)) :=
        hlim.inner (tendsto_const_nhds (x := y))
      rwa [inner_smul_left, RCLike.conj_to_real] at h
    have hnum : Tendsto (fun i ↦ 2 * @inner ℝ _ _ (lam i • w i) y) l (𝓝 C) := by
      simpa [C, mul_assoc] using hinner_lim.const_mul (2 : ℝ)
    have hdiv0 := hnum.div hdenom one_ne_zero
    rw [div_one] at hdiv0
    have hdiv : Tendsto (fun i ↦ 2 * @inner ℝ _ _ (lam i • w i) y / (1 + ‖w i‖ ^ 2)) l (𝓝 C) :=
      hdiv0.congr fun i ↦ Pi.div_apply _ _ i
    refine hdiv.congr' ?_
    filter_upwards [hlam.eventually_gt_atTop 0] with i hi
    dsimp only [u]
    rw [inner_smul_left, RCLike.conj_to_real]
    ring
  have hupper : Tendsto (fun i ↦ ((-lam i) * u i) / (1 + u i)) l (𝓝 C) := by
    have h0 := hprod_u.div h1u one_ne_zero
    rw [div_one] at h0
    exact h0.congr fun i ↦ Pi.div_apply _ _ i
  have hexp_lim : Tendsto (fun i ↦ (-lam i) * Real.log (1 + u i)) l (𝓝 C) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_u hupper ?_ ?_
    · filter_upwards [hlam.eventually_gt_atTop 0, h1u.eventually (Ioi_mem_nhds zero_lt_one)]
        with i hli h1ui
      have hlog_le : Real.log (1 + u i) ≤ u i := by
        linarith [Real.log_le_sub_one_of_pos h1ui]
      exact mul_le_mul_of_nonpos_left hlog_le (by linarith)
    · filter_upwards [hlam.eventually_gt_atTop 0, h1u.eventually (Ioi_mem_nhds zero_lt_one)]
        with i hli h1ui
      have hinv_pos : 0 < (1 + u i)⁻¹ := inv_pos.mpr h1ui
      have hlog_ge : u i / (1 + u i) ≤ Real.log (1 + u i) := by
        have h := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv] at h
        have hdiff : (1 + u i)⁻¹ - 1 = -(u i / (1 + u i)) := by
          field_simp [h1ui.ne']
          ring
        linarith
      have hmul := mul_le_mul_of_nonpos_left hlog_ge (by linarith : -lam i ≤ 0)
      calc
        (-lam i) * Real.log (1 + u i) ≤ (-lam i) * (u i / (1 + u i)) := hmul
        _ = ((-lam i) * u i) / (1 + u i) := by ring
  have hrew :
      ∀ᶠ i in l,
        ‖y - w i‖ ^ (-2 * lam i) * (1 + ‖w i‖ ^ 2) ^ lam i =
          Real.exp ((-lam i) * Real.log (1 + u i)) := by
    have hyw_lim : Tendsto (fun i ↦ ‖y - w i‖) l (𝓝 1) := by
      have hsub : Tendsto (fun i ↦ y - w i) l (𝓝 y) := by
        simpa using tendsto_const_nhds.sub hw_tendsto
      simpa [hy] using hsub.norm
    filter_upwards [hyw_lim.eventually (Ioi_mem_nhds zero_lt_one)] with i hywi
    have h1w2 : 0 < 1 + ‖w i‖ ^ 2 := by positivity
    have h1u_eq : 1 + u i = ‖y - w i‖ ^ 2 / (1 + ‖w i‖ ^ 2) := by
      dsimp only [u]
      rw [norm_sub_sq_real, hy, real_inner_comm]
      field_simp [h1w2.ne']
      ring
    have h1u_pos : 0 < 1 + u i := by
      rw [h1u_eq]
      exact div_pos (sq_pos_of_pos hywi) h1w2
    have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [mul_comm (-lam i), ← Real.rpow_def_of_pos h1u_pos, h1u_eq,
      Real.div_rpow (sq_nonneg _) h1w2.le,
      ← Real.rpow_natCast ‖y - w i‖ 2, ← Real.rpow_mul hywi.le,
      Real.rpow_neg h1w2.le, div_inv_eq_mul, ← htwo]
    congr 2
    ring
  exact ((Real.continuous_exp.tendsto C).comp hexp_lim).congr' (EventuallyEq.symm hrew)

end PoincareMaxEnt

/-! ### Canonical Energy Level `λ = d - 1` and Spherical Cauchy Family -/

section SphericalCauchy

variable {d : ℕ}

/-- Spherical Cauchy density `p(y | w) = ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2) ^ (d - 1)` on `𝕊^{d-1}`
parametrized by `w ∈ 𝔹^d` (equation `\label{spherical_Cauchy}`). -/
noncomputable def sphericalCauchyDensity (d : ℕ) (w y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2) ^ (d - 1)

lemma sphericalCauchyDensity_def (d : ℕ) (w y : EuclideanSpace ℝ (Fin d)) :
    sphericalCauchyDensity d w y = ((1 - ‖w‖ ^ 2) / ‖y - w‖ ^ 2) ^ (d - 1) :=
  rfl

/-- Specialization of `poincareMaxEntDensity` at the canonical inverse temperature `lam = d - 1`
yields `sphericalCauchyDensity d w y` for `1 ≤ d` and `‖w‖ < 1`. -/
theorem poincareMaxEntDensity_canonical_eq_sphericalCauchy (d : ℕ) (hd : 1 ≤ d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) (y : EuclideanSpace ℝ (Fin d)) :
    poincareMaxEntDensity d ((d : ℝ) - 1) w y = sphericalCauchyDensity d w y := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hw2 : |‖w‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg w]
  have hparam : ((d : ℝ) - 1) - ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 := by ring
  have hF :
      ₂F₁ ((d : ℝ) - 1) (((d : ℝ) - 1) - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (‖w‖ ^ 2) =
        (1 - ‖w‖ ^ 2) ^ (-((d : ℝ) - 1)) := by
    rw [hparam]
    exact twoF1_poincare_canonical d hd (‖w‖ ^ 2) hw2
  have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hnorm_pow : ‖y - w‖ ^ (2 * ((d : ℝ) - 1)) = (‖y - w‖ ^ 2) ^ (d - 1) := by
    calc
      ‖y - w‖ ^ (2 * ((d : ℝ) - 1))
        = ‖y - w‖ ^ (((2 * (d - 1) : ℕ) : ℝ)) := by
          rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
      _ = ‖y - w‖ ^ (2 * (d - 1)) := Real.rpow_natCast _ _
      _ = (‖y - w‖ ^ 2) ^ (d - 1) := pow_mul _ 2 (d - 1)
  rw [poincareMaxEntDensity_def, sphericalCauchyDensity_def, hF,
    Real.rpow_neg h1w.le, hnorm_pow, hcast, Real.rpow_natCast,
    inv_mul_eq_div, inv_div, div_pow]

/-- Evaluation of `poincareNormConst` at `lam = d - 1`: `poincareNormConst d (d - 1) rSq = 1`
for `1 ≤ d` and `|rSq| < 1`. -/
theorem poincareNormConst_canonical (d : ℕ) (hd : 1 ≤ d) {rSq : ℝ} (hr : |rSq| < 1) :
    poincareNormConst d ((d : ℝ) - 1) rSq = 1 := by
  have h1r : 0 < 1 - rSq := by linarith [(abs_lt.mp hr).2]
  have hparam : ((d : ℝ) - 1) - ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 := by ring
  rw [poincareNormConst_def, hparam, twoF1_poincare_canonical d hd rSq hr,
    Real.rpow_neg h1r.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h1r _).ne']

/-- **Möbius transformation law of `𝒮𝒞(w)`** (Section 2.2.3, line 375 of `arXiv:2609.20410v1`):
pulling back `sphericalCauchyDensity d (poincareMobius Q b w)` along `poincareMobius Q b` on
`𝕊^{d-1}` multiplies by the boundary Jacobian `((1 - ‖b‖ ^ 2) / ρ(y, b)) ^ (d - 1)` to recover
`sphericalCauchyDensity d w y`. -/
theorem sphericalCauchyDensity_poincareMobius (d : ℕ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {b w y : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphericalCauchyDensity d (poincareMobius Q b w) (poincareMobius Q b y) *
        ((1 - ‖b‖ ^ 2) / poincareRho y b) ^ (d - 1) =
      sphericalCauchyDensity d w y := by
  rw [Metric.mem_ball, dist_zero_right] at hb hw
  rw [Metric.mem_sphere, dist_zero_right] at hy
  have hrhow : poincareRho w b ≠ 0 := (poincareRho_pos hb hw.le).ne'
  have hrhoy : poincareRho y b ≠ 0 := (poincareRho_pos hb hy.le).ne'
  have h1b : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
  rw [sphericalCauchyDensity_def, sphericalCauchyDensity_def, ← mul_pow,
    one_sub_norm_sq_poincareMobius Q hrhow, norm_sub_sq_poincareMobius Q hrhoy hrhow]
  congr 1
  field_simp [hrhow, hrhoy, h1b]

/-- Canonical Busemann energy expression `log(1 - r^2) - P_{d-3}(r^2)` stated in equation
`\label{energy_level_log_partition1}` of `arXiv:2609.20410v1`. -/
noncomputable def poincareCanonicalEnergy (d : ℕ) (rSq : ℝ) : ℝ :=
  Real.log (1 - rSq) - canonicalEnergyPoly d rSq

lemma poincareCanonicalEnergy_def (d : ℕ) (rSq : ℝ) :
    poincareCanonicalEnergy d rSq = Real.log (1 - rSq) - canonicalEnergyPoly d rSq :=
  rfl

/-- Derivative link between `poincareNormConst` at `lam = d - 1` and `hasDerivAt_twoF1_poincare`:
differentiating `lam ↦ poincareNormConst d lam (r ^ 2)` at `lam = d - 1` cancels the logarithmic
term `Real.log (1 - r ^ 2)` and isolates the harmonic Pochhammer series. -/
theorem hasDerivAt_poincareNormConst (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ poincareNormConst d lam (r ^ 2))
      ((1 - r ^ 2) ^ (d - 1) *
        ∑' n : ℕ,
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1) *
            ∑ k ∈ Finset.range n, ((d : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n)
      ((d : ℝ) - 1) := by
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hr_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact hr
  have hpow :
      HasDerivAt (fun lam : ℝ ↦ (1 - r ^ 2) ^ lam)
        (Real.log (1 - r ^ 2) * (1 - r ^ 2) ^ ((d : ℝ) - 1)) ((d : ℝ) - 1) := by
    simpa [mul_comm] using (hasDerivAt_id ((d : ℝ) - 1)).const_rpow h1r
  have hF := hasDerivAt_twoF1_poincare d hd r hr
  have hprod := hpow.mul hF
  have hparam : ((d : ℝ) - 1) - ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 := by ring
  have hF0 :
      ₂F₁ ((d : ℝ) - 1) (((d : ℝ) - 1) - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (r ^ 2) =
        (1 - r ^ 2) ^ (-((d : ℝ) - 1)) := by
    rw [hparam]
    exact twoF1_poincare_canonical d (by omega) (r ^ 2) hr_abs
  have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  refine hprod.congr_deriv ?_
  have h1r_pow : (1 - r ^ 2) ^ (d - 1) ≠ 0 := pow_ne_zero _ h1r.ne'
  rw [hF0, Real.rpow_neg h1r.le,
    mul_inv_cancel_right₀ (Real.rpow_pos_of_pos h1r _).ne',
    hcast, Real.rpow_natCast, mul_add, mul_div_cancel₀ _ h1r_pow]
  ring

/-- In dimension `d = 2` (Poincaré disc), the derivative of `lam ↦ poincareNormConst 2 lam (r ^ 2)`
at `lam = 1` equals `-poincareCanonicalEnergy 2 (r ^ 2) = -Real.log (1 - r ^ 2)`. -/
theorem hasDerivAt_poincareNormConst_two (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ poincareNormConst 2 lam (r ^ 2))
      (-poincareCanonicalEnergy 2 (r ^ 2)) ((2 : ℕ) - 1) := by
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hr_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact hr
  have hpow :
      HasDerivAt (fun lam : ℝ ↦ (1 - r ^ 2) ^ lam)
        (Real.log (1 - r ^ 2) * (1 - r ^ 2) ^ ((2 : ℕ) - 1 : ℝ)) ((2 : ℕ) - 1) := by
    simpa [mul_comm] using (hasDerivAt_id ((2 : ℕ) - 1 : ℝ)).const_rpow h1r
  have hF := hasDerivAt_twoF1_poincare_two r hr
  have hprod := hpow.mul hF
  have hparam : ((2 : ℝ) - 1) - ((2 : ℝ) - 2) / 2 = (2 : ℝ) / 2 := by norm_num
  have hF0 :
      ₂F₁ ((2 : ℝ) - 1) (((2 : ℝ) - 1) - ((2 : ℝ) - 2) / 2) ((2 : ℝ) / 2) (r ^ 2) =
        (1 - r ^ 2) ^ (-((2 : ℝ) - 1)) := by
    rw [hparam]
    exact twoF1_poincare_canonical 2 (by omega) (r ^ 2) hr_abs
  refine hprod.congr_deriv ?_
  simp only [Nat.cast_ofNat] at hF0 ⊢
  rw [hF0, Real.rpow_neg h1r.le,
    mul_inv_cancel_right₀ (Real.rpow_pos_of_pos h1r _).ne',
    canonicalEnergyPoly_two, poincareCanonicalEnergy_def, canonicalEnergyPoly_two]
  have hpow1 : (1 - r ^ 2) ^ ((2 : ℝ) - 1) = (1 - r ^ 2) ^ (2 - 1) := by
    norm_num
  rw [hpow1]
  field_simp [h1r.ne']
  ring

/-- Canonical energy evaluation in dimension `d = 2` (Poincaré disc): `log(1 - r^2)`. -/
theorem poincareCanonicalEnergy_two (rSq : ℝ) :
    poincareCanonicalEnergy 2 rSq = Real.log (1 - rSq) := by
  rw [poincareCanonicalEnergy_def, canonicalEnergyPoly_two, sub_zero]

/-- Canonical energy evaluation in dimension `d = 3` (Poincaré 3-ball): `log(1 - r^2) + r^2`. -/
theorem poincareCanonicalEnergy_three (rSq : ℝ) :
    poincareCanonicalEnergy 3 rSq = Real.log (1 - rSq) + rSq := by
  rw [poincareCanonicalEnergy_def, canonicalEnergyPoly_three, sub_neg_eq_add]

/-- Canonical energy evaluation in dimension `d = 4`: `log(1 - r^2) + 2 r^2 - r^4 / 2`. -/
theorem poincareCanonicalEnergy_four (rSq : ℝ) :
    poincareCanonicalEnergy 4 rSq = Real.log (1 - rSq) + 2 * rSq - rSq ^ 2 / 2 := by
  rw [poincareCanonicalEnergy_def, canonicalEnergyPoly_four]
  ring

/-- Normalization of `sphericalCauchyDensity d w` to unit probability mass on `𝕊^{d-1}`
for `2 ≤ d` and `‖w‖ < 1`. -/
theorem integral_sphericalCauchyDensity (d : ℕ) (hd : 2 ≤ d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        sphericalCauchyDensity d w y.1 ∂(realSphereProbMeasure d) = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hw2 : |‖w‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg w]
  have h_eq :
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        sphericalCauchyDensity d w y.1) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp (((d : ℝ) - 1) * poincareBusemann y.1 w) := by
    ext y
    have hy : ‖y.1‖ = 1 := by simp
    have hyw : y.1 ≠ w := by
      intro heq
      rw [heq] at hy
      linarith
    have h1 := exp_mul_poincareBusemann_div_poincareNormConst d ((d : ℝ) - 1) hw hyw
    rw [poincareNormConst_canonical d hd1 hw2, div_one,
      poincareMaxEntDensity_canonical_eq_sphericalCauchy d hd1 hw y.1] at h1
    exact h1.symm
  rw [h_eq, integral_exp_poincareBusemann d hd ((d : ℝ) - 1) hw,
    poincareNormConst_canonical d hd1 hw2]

/-- **Proposition 3** (Section 2.2.3, line 399 of `arXiv:2609.20410v1`): at canonical inverse
temperature `λ = d - 1`, the spherical Cauchy distribution `sphericalCauchyDensity d w` maximizes
Shannon differential entropy on `𝕊^{d-1}` subject to fixed expected Busemann function. -/
theorem sphericalCauchy_is_canonical_maxEnt (d : ℕ) (hd : 2 ≤ d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hp : IsProbDensity (realSphereProbMeasure d) p)
    (hp_log : Integrable (fun u ↦ p u * Real.log (p u)) (realSphereProbMeasure d))
    (hp_beta :
      Integrable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u)
        (realSphereProbMeasure d))
    (h_moment :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          sphericalCauchyDensity d w (u : EuclideanSpace ℝ (Fin d))
            ∂(realSphereProbMeasure d)) :
    shannonEntropy (realSphereProbMeasure d) p ≤
      shannonEntropy (realSphereProbMeasure d)
        (fun u ↦ sphericalCauchyDensity d w (u : EuclideanSpace ℝ (Fin d))) := by
  have hd1 : 1 ≤ d := by omega
  have hsc :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        sphericalCauchyDensity d w (u : EuclideanSpace ℝ (Fin d))) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        poincareMaxEntDensity d ((d : ℝ) - 1) w (u : EuclideanSpace ℝ (Fin d)) :=
    funext fun u ↦ (poincareMaxEntDensity_canonical_eq_sphericalCauchy d hd1 hw u).symm
  have hm :
      ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * p u ∂(realSphereProbMeasure d) =
        ∫ u, poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w *
          poincareMaxEntDensity d ((d : ℝ) - 1) w (u : EuclideanSpace ℝ (Fin d))
            ∂(realSphereProbMeasure d) := by
    rw [h_moment]
    congr 1 with u
    exact congr_arg (poincareBusemann (u : EuclideanSpace ℝ (Fin d)) w * ·) (congr_fun hsc u)
  rw [hsc]
  exact poincareMaxEnt_maximizes_entropy d hd ((d : ℝ) - 1) hw hp hp_log hp_beta hm

/-- Dimension-rescaled Fisher information factor `((d - 1)^2 / d) * poincareMetricFactor w` for
the spherical Cauchy family `𝒮𝒞(w)` on `𝕊^{d-1}` (Remark 4 in `arXiv:2609.20410v1`). -/
noncomputable def sphericalCauchyFisherFactor (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d - 1 : ℝ) ^ 2 / d) * poincareMetricFactor w

lemma sphericalCauchyFisherFactor_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    sphericalCauchyFisherFactor d w = ((d - 1 : ℝ) ^ 2 / d) * poincareMetricFactor w :=
  rfl

/-- Expanded conformal expression `((d - 1)^2 / d) * (4 / (1 - ‖w‖^2)^2)` for the spherical Cauchy
Fisher information factor. -/
theorem sphericalCauchyFisherFactor_eq (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    sphericalCauchyFisherFactor d w = ((d - 1 : ℝ) ^ 2 / d) * (4 / (1 - ‖w‖ ^ 2) ^ 2) :=
  rfl

/-- For `2 ≤ d` and `w ∈ Metric.ball 0 1`, the spherical Cauchy Fisher information factor is a
strictly positive constant multiple of `poincareMetricFactor w`. -/
theorem sphericalCauchyFisherFactor_pos (d : ℕ) (hd : 2 ≤ d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < sphericalCauchyFisherFactor d w := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  rw [sphericalCauchyFisherFactor_def]
  exact mul_pos (div_pos (sq_pos_of_pos hd1_pos) hd_pos) (poincareMetricFactor_pos hw)

end SphericalCauchy

end Papers.arxiv_2609_20410
