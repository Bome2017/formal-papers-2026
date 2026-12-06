module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.BouquetHagel
public import Papers.arxiv_2601_10736.PerturbativeExpansion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2601_10736.CubicCriterion

/-!
# Invariant Tube Geometry, Momentum Branches, and the Cubic Bridge Criterion

Formalization of Section 3 and Section 3.1 of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`,
`paper4.tex`, lines 314--316 and 369--531), connecting the
perturbative invariant to the Bouquet--Hagel framework, establishing quadratic momentum branch
solvability, proving the cubic discriminant bridge criterion, classifying phase-space cross-section
topology in open bridge windows and closed barrier regimes, and constructing the triple-root
boundary counterexample on the paper's benchmark parameter set.

## Main declarations

- **Bouquet--Hagel compatibility, near-invariant residual, and non-periodicity**:
  `Papers.arxiv_2601_10736.Dynamics.pertAuxResidual_eq_bouquetHagelAuxResidual`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom_eq_bouquetHagelInvariant`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantRel_eq_zero_iff`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom_sub_eq_quad`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_approxInvariantHom_along_sol`,
  `Papers.arxiv_2601_10736.Dynamics.deriv_approxInvariantHom_benchmark_ne_zero`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_approxInvariantHom_yExpPert`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_approxInvariantHom_yExpPertPaper`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_bouquetHagelAccel_yExpPert`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_bouquetHagelAccel_yExpPertPaper`.
- **Quadratic momentum solvability and two-branched formula**:
  `Papers.arxiv_2601_10736.Dynamics.momentumDisc_eq_discrim`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom_eq_iff_momentumBranch`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom_momentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom_momentumBranchNeg`,
  `Papers.arxiv_2601_10736.Dynamics.exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg`,
  `Papers.arxiv_2601_10736.Dynamics.momentumBranchNeg_lt_momentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.momentumBranchNeg_le_momentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.momentumBranchPos_eq_momentumBranchNeg_of_zero`.
- **Cubic momentum discriminant and bridge criterion**:
  `Papers.arxiv_2601_10736.Dynamics.natDegree_toPoly_momentumDiscCubic`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeDiscriminant_eq_remark_formula`,
  `Papers.arxiv_2601_10736.Dynamics.HasUniqueRealDiscRoot`,
  `Papers.arxiv_2601_10736.Dynamics.hasUniqueRealDiscRoot_def`,
  `Papers.arxiv_2601_10736.Dynamics.hasUniqueRealDiscRoot_iff`,
  `Papers.arxiv_2601_10736.Dynamics.uniqueDiscRoot`,
  `Papers.arxiv_2601_10736.Dynamics.uniqueDiscRoot_spec`,
  `Papers.arxiv_2601_10736.Dynamics.eq_uniqueDiscRoot_of_momentumDisc_eq_zero`,
  `Papers.arxiv_2601_10736.Dynamics.IsBridgeTime`,
  `Papers.arxiv_2601_10736.Dynamics.isBridgeTime_def`,
  `Papers.arxiv_2601_10736.Dynamics.isBridgeTime_iff`,
  `Papers.arxiv_2601_10736.Dynamics.tubeCrossSection`,
  `Papers.arxiv_2601_10736.Dynamics.tubeCrossSection_def`,
  `Papers.arxiv_2601_10736.Dynamics.mem_tubeCrossSection_iff`,
  `Papers.arxiv_2601_10736.Dynamics.mem_tubeCrossSection_iff_mem_invariantTube`,
  `Papers.arxiv_2601_10736.Dynamics.fst_image_tubeCrossSection`,
  `Papers.arxiv_2601_10736.Dynamics.isBridgeTime_iff_bridgeDiscriminant_neg`,
  `Papers.arxiv_2601_10736.Dynamics.hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_of_ne_zero`,
  `Papers.arxiv_2601_10736.Dynamics.hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_or_triple`.
- **Phase-space cross-section topology and benchmark boundary counterexample**:
  `Papers.arxiv_2601_10736.Dynamics.bridgeCrossSectionHomeomorph`,
  `Papers.arxiv_2601_10736.Dynamics.coe_bridgeCrossSectionHomeomorph_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeCrossSectionHomeomorph_symm_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bridge_tubeCrossSection_homeomorph_real`,
  `Papers.arxiv_2601_10736.Dynamics.bridge_tubeCrossSection_homeomorph_real_of_neg`,
  `Papers.arxiv_2601_10736.Dynamics.bridge_tubeCrossSection_smooth_regular`,
  `Papers.arxiv_2601_10736.Dynamics.closed_tubeCrossSection_compact_component`,
  `Papers.arxiv_2601_10736.Dynamics.closed_tubeCrossSection_curve_confined`,
  `Papers.arxiv_2601_10736.Dynamics.exists_triple_root_counterexample_benchmark`,
  `Papers.arxiv_2601_10736.Dynamics.exists_triple_root_counterexample_benchmark_paper`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3 and Section 3.1):
- Truncation non-exactness and near-invariant time derivative along trajectories (lines 314--316):
  `pertAuxResidual_eq_bouquetHagelAuxResidual`, `approxInvariantHom_eq_bouquetHagelInvariant`,
  `hasDerivAt_approxInvariantHom_along_sol`, `deriv_approxInvariantHom_benchmark_ne_zero`.
- General invariant form Eq. (11) and coefficients
  Eqs. (12)--(17) (lines 369--400):
  `approxInvariantHom_eq_bouquetHagelInvariant`, `approxInvariantRel_eq_zero_iff`.
- Quadratic momentum equation Eq. (18) and two-branched momentum solution
  Eq. (19) (lines 402--409, 443--453): `approxInvariantHom_sub_eq_quad`,
  `momentumDisc_eq_discrim`, `exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg`,
  `approxInvariantHom_eq_iff_momentumBranch`, `momentumBranchNeg_lt_momentumBranchPos`,
  `momentumBranchPos_eq_momentumBranchNeg_of_zero`.
- Secular aperiodicity of the perturbative invariant and acceleration (line 410):
  `not_isTimePeriodic_approxInvariantHom_yExpPert`,
  `not_isTimePeriodic_approxInvariantHom_yExpPertPaper`,
  `not_isTimePeriodic_bouquetHagelAccel_yExpPert`,
  `not_isTimePeriodic_bouquetHagelAccel_yExpPertPaper`.
- Cubic degree in $z$, bridge window definition, and cubic discriminant criterion
  Eq. (23) with Remark 3.1, Eq. (24) (lines 457--520):
  `natDegree_toPoly_momentumDiscCubic`, `bridgeDiscriminant_eq_remark_formula`,
  `HasUniqueRealDiscRoot`, `IsBridgeTime`, `isBridgeTime_iff_bridgeDiscriminant_neg`,
  `hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_of_ne_zero`,
  `hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_or_triple`.
- Open-bridge vs. closed-barrier topology of the phase-space cross section (lines 460--485):
  `tubeCrossSection`, `fst_image_tubeCrossSection`, `bridgeCrossSectionHomeomorph`,
  `bridge_tubeCrossSection_homeomorph_real`, `bridge_tubeCrossSection_homeomorph_real_of_neg`,
  `bridge_tubeCrossSection_smooth_regular`, `closed_tubeCrossSection_compact_component`,
  `closed_tubeCrossSection_curve_confined`.

## Source notes

In `arXiv:2601.10736v1` (Section 3.1, lines 471--500), a bridge window is defined by the existence
of *exactly one real root* of $\mathrm{Disc}(z, t) = 0$ (`HasUniqueRealDiscRoot`), and
Eq. (23) equates this condition to $\Delta_z[\mathrm{Disc}(z, t)] < 0$.
At a triple real root (`bridgeDiscriminant = 0` together with vanishing quadratic covariant
$b^2 - 3ac = 0$), the cubic possesses a unique real root (and the phase-space cross section is
still homeomorphic to $\mathbb{R}$ by `bridge_tubeCrossSection_homeomorph_real`) while
$\Delta_z[\mathrm{Disc}(z, t)] = 0$. Moreover, this triple-root boundary occurs on the paper's own
benchmark parameter family $y_0 = 1$, $\varepsilon = 8 / 100$:
`exists_triple_root_counterexample_benchmark` constructs $t > 0$ and $z_0 \in \mathbb{R}$ at which
`HasUniqueRealDiscRoot` holds for $K = I(z_0, 0, 0)$ while `¬ bridgeDiscriminant < 0`. Requiring in
addition that the unique real root be simple (`IsBridgeTime`) or excluding the discriminant
boundary `bridgeDiscriminant ≠ 0` recovers the exact equivalence with `bridgeDiscriminant < 0`
(`isBridgeTime_iff_bridgeDiscriminant_neg`,
`hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

/-! ### 1. Bouquet--Hagel Compatibility, Near-Invariant Residual, and Non-Periodicity -/

/-- The normalized auxiliary residual `pertAuxResidual ε y t` agrees with the general
Bouquet--Hagel auxiliary residual at `ω = 1`, `C₁ = ε`, `C₂ = 0`. -/
theorem pertAuxResidual_eq_bouquetHagelAuxResidual (ε : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    pertAuxResidual ε y t = bouquetHagelAuxResidual 1 ε 0 y t := by
  rw [pertAuxResidual_apply, bouquetHagelAuxResidual_apply]
  simp

/-- The homogeneous perturbative invariant `approxInvariantHom ε y z p t` agrees with
`bouquetHagelInvariant` at `ω = 1`, `α₁ = bouquetHagelAlpha1 1 ε 0`, `α₂ = y`, and coupling
`g = bouquetHagelCoupling y`. -/
theorem approxInvariantHom_eq_bouquetHagelInvariant (ε : ℝ) (y : ℝ → ℝ) (z p t : ℝ) :
    approxInvariantHom ε y z p t =
      bouquetHagelInvariant 1 (bouquetHagelAlpha1 1 ε 0) y (bouquetHagelCoupling y) (z, p, t) := by
  rw [approxInvariantHom_apply, bouquetHagelInvariant_apply, deriv_bouquetHagelAlpha1,
    bouquetHagelAlpha1_apply, bouquetHagelCoupling_apply, invariantCoeffA1_apply,
    invariantCoeffA2_apply, invariantCoeffA3_apply, invariantCoeffA4_apply,
    invariantCoeffA5_apply, invariantCoeffA6_apply, one_mul]
  ring

/-- Vanishing of `approxInvariantRel` is equivalent to the level-set equation
`approxInvariantHom ε y z p t = initialLevelK ε y z₀`. -/
@[grind =]
theorem approxInvariantRel_eq_zero_iff (ε : ℝ) (y : ℝ → ℝ) (z₀ z p t : ℝ) :
    approxInvariantRel ε y z₀ z p t = 0 ↔
      approxInvariantHom ε y z p t = initialLevelK ε y z₀ := by
  rw [approxInvariantRel_apply, sub_eq_zero]

/-- Quadratic-in-momentum rearrangement of `approxInvariantHom ε y z p t - K`. -/
theorem approxInvariantHom_sub_eq_quad (ε : ℝ) (y : ℝ → ℝ) (K z p t : ℝ) :
    approxInvariantHom ε y z p t - K =
      invariantCoeffA5 y t * p ^ 2 +
        (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) * p +
        (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
          invariantCoeffA1 ε t * z - K) := by
  rw [approxInvariantHom_apply]
  ring

/-- Along any local solution of `z'' + z + y(t)^(-5/2) z² = 0` with `y ∈ C³` and `0 < y(t)`, the
time derivative of `approxInvariantHom ε y (z s) (z' s) s` equals
`(1 / 2) * pertAuxResidual ε y t * z(t)²`. -/
theorem hasDerivAt_approxInvariantHom_along_sol (ε : ℝ) {t : ℝ} {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hpos : 0 < y t)
    (hz : DifferentiableAt ℝ z t) (hz' : DifferentiableAt ℝ (deriv z) t)
    (hode : deriv (deriv z) t = bouquetHagelAccel 1 (bouquetHagelCoupling y) (z t, deriv z t, t)) :
    HasDerivAt (fun s ↦ approxInvariantHom ε y (z s) (deriv z s) s)
      ((1 / 2 : ℝ) * pertAuxResidual ε y t * (z t) ^ 2) t := by
  have hode' : deriv (deriv z) t = -(1 ^ 2 * z t + bouquetHagelCoupling y t * (z t) ^ 2) := by
    rwa [bouquetHagelAccel_apply] at hode
  have hd := hasDerivAt_bouquetHagelInvariant_coupling 1 ε 0 t hy hpos hz hz' hode'
  have hfun : (fun s ↦ approxInvariantHom ε y (z s) (deriv z s) s) =
      fun s ↦ bouquetHagelInvariant 1 (bouquetHagelAlpha1 1 ε 0) y
        (bouquetHagelCoupling y) (z s, deriv z s, s) :=
    funext fun s ↦ approxInvariantHom_eq_bouquetHagelInvariant ε y (z s) (deriv z s) s
  rw [hfun, pertAuxResidual_eq_bouquetHagelAuxResidual]
  exact hd

/-- At the benchmark parameters `y₀ = 1`, `ε = 8 / 100`, and `t = π / 2`, any solution of the
physical oscillator with `z(π / 2) ≠ 0` has nonzero instantaneous drift of `approxInvariantHom`,
confirming weak non-integrability under finite-order perturbative truncation. -/
theorem deriv_approxInvariantHom_benchmark_ne_zero {z : ℝ → ℝ}
    (hz : DifferentiableAt ℝ z (Real.pi / 2))
    (hz' : DifferentiableAt ℝ (deriv z) (Real.pi / 2))
    (hode : deriv (deriv z) (Real.pi / 2) =
      bouquetHagelAccel 1 (bouquetHagelCoupling (yExpPert 1 (8 / 100)))
        (z (Real.pi / 2), deriv z (Real.pi / 2), Real.pi / 2))
    (hznz : z (Real.pi / 2) ≠ 0) :
    deriv (fun s ↦ approxInvariantHom (8 / 100) (yExpPert 1 (8 / 100)) (z s) (deriv z s) s)
      (Real.pi / 2) ≠ 0 := by
  have hd := hasDerivAt_approxInvariantHom_along_sol (8 / 100)
    ((contDiff_yExpPert 1 (8 / 100)).of_le le_top)
    (yExpPert_pos zero_lt_one (8 / 100) (Real.pi / 2)) hz hz' hode
  rw [hd.deriv]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) pertAuxResidual_benchmark_ne_zero) (pow_ne_zero 2 hznz)

private lemma rho1Core_abs_le_half (t : ℝ) : |rho1Core t| ≤ (1 / 2 : ℝ) := by
  rw [rho1Core_def]
  have hsub : |(1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)| ≤
      |(1 / 3 : ℝ) * Real.sin t| + |(1 / 6 : ℝ) * Real.sin (2 * t)| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  calc
    |(1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)|
      ≤ |(1 / 3 : ℝ) * Real.sin t| + |(1 / 6 : ℝ) * Real.sin (2 * t)| := hsub
    _ = (1 / 3 : ℝ) * |Real.sin t| + (1 / 6 : ℝ) * |Real.sin (2 * t)| := by simp [abs_mul]
    _ ≤ (1 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by gcongr <;> exact Real.abs_sin_le_one _
    _ = (1 / 2 : ℝ) := by norm_num

private lemma rho2Core_secular_lower_pos_phase (k : ℕ) :
    let t := 2 * (k : ℝ) * Real.pi + Real.pi / 4
    (5 / 96 : ℝ) * t - 1 ≤ rho2Core t := by
  intro t
  have hsin : Real.sin (2 * t) = 1 := by
    have ht2 : 2 * t = Real.pi / 2 + (2 * k : ℕ) * (2 * Real.pi) := by
      dsimp [t]; push_cast; ring
    rw [ht2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [rho2Core_def, hsin]
  linarith [Real.neg_one_le_cos t, Real.cos_le_one t,
    Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t),
    Real.neg_one_le_cos (3 * t), Real.cos_le_one (3 * t),
    Real.neg_one_le_cos (4 * t), Real.cos_le_one (4 * t)]

private lemma rho2Core_secular_upper_neg_phase (k : ℕ) :
    let t := 2 * (k : ℝ) * Real.pi - Real.pi / 4
    rho2Core t ≤ 1 - (5 / 96 : ℝ) * t := by
  intro t
  have hsin : Real.sin (2 * t) = -1 := by
    have ht2 : 2 * t = -Real.pi / 2 + (2 * k : ℕ) * (2 * Real.pi) := by
      dsimp [t]; push_cast; ring
    rw [ht2, Real.sin_add_nat_mul_two_pi]
    simp [neg_div]
  rw [rho2Core_def, hsin]
  linarith [Real.neg_one_le_cos t, Real.cos_le_one t,
    Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t),
    Real.neg_one_le_cos (3 * t), Real.cos_le_one (3 * t),
    Real.neg_one_le_cos (4 * t), Real.cos_le_one (4 * t)]

private lemma exists_secular_exponent_gt {y₀ ε p : ℝ} (hy₀ : 0 < y₀) (hp : 0 < p) (hε : ε ≠ 0)
    (U : ℝ) : ∃ t : ℝ, U < ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t) := by
  set c₁ := y₀ ^ (-(7 / 2 : ℝ))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hy₀ _
  have hc₂ : 0 < ε ^ 2 * p := mul_pos (sq_pos_of_ne_zero hε) hp
  set D := (5 / 96 : ℝ) * (ε ^ 2 * p) * (2 * Real.pi)
  have hD : 0 < D := by have := Real.pi_pos; positivity
  set B := |U| + |ε| * c₁ * (1 / 2 : ℝ) + ε ^ 2 * p
  obtain ⟨k, hk⟩ := exists_nat_gt (B / D + 1)
  set t := 2 * (k : ℝ) * Real.pi + Real.pi / 4
  refine ⟨t, ?_⟩
  have hr1 : -(|ε| * c₁ * (1 / 2 : ℝ)) ≤ ε * rho1 y₀ t := by
    have habs : |ε * rho1 y₀ t| ≤ |ε| * c₁ * (1 / 2 : ℝ) := by
      rw [rho1_def, abs_mul, abs_mul, abs_of_pos hc₁]
      calc
        |ε| * (c₁ * |rho1Core t|) ≤ |ε| * (c₁ * (1 / 2 : ℝ)) := by
          gcongr; exact rho1Core_abs_le_half t
        _ = |ε| * c₁ * (1 / 2 : ℝ) := by ring
    exact neg_le_of_abs_le habs
  have hr2 : ε ^ 2 * (p * ((5 / 96 : ℝ) * t - 1)) ≤ ε ^ 2 * (p * rho2Core t) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rho2Core_secular_lower_pos_phase k) hp.le) (sq_nonneg ε)
  have ht_ge : (k : ℝ) * (2 * Real.pi) ≤ t := by dsimp [t]; linarith [Real.pi_pos]
  have hBk : B < (k : ℝ) * D := by
    have hk' : B / D < (k : ℝ) := by linarith
    exact (div_lt_iff₀ hD).mp hk'
  have hmain : B < (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by
    calc
      B < (k : ℝ) * D := hBk
      _ = ((5 / 96 : ℝ) * (ε ^ 2 * p)) * ((k : ℝ) * (2 * Real.pi)) := by dsimp [D]; ring
      _ ≤ ((5 / 96 : ℝ) * (ε ^ 2 * p)) * t := by gcongr
      _ = (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by ring
  have hU : U ≤ |U| := le_abs_self U
  dsimp [B] at hmain
  linarith

private lemma exists_secular_exponent_lt {y₀ ε p : ℝ} (hy₀ : 0 < y₀) (hp : 0 < p) (hε : ε ≠ 0)
    (L : ℝ) : ∃ t : ℝ, ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t) < L := by
  set c₁ := y₀ ^ (-(7 / 2 : ℝ))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hy₀ _
  have hc₂ : 0 < ε ^ 2 * p := mul_pos (sq_pos_of_ne_zero hε) hp
  set D := (5 / 96 : ℝ) * (ε ^ 2 * p) * (2 * Real.pi)
  have hD : 0 < D := by have := Real.pi_pos; positivity
  set B := |L| + |ε| * c₁ * (1 / 2 : ℝ) + ε ^ 2 * p
  obtain ⟨k, hk⟩ := exists_nat_gt (B / D + 2)
  set t := 2 * (k : ℝ) * Real.pi - Real.pi / 4
  refine ⟨t, ?_⟩
  have hr1 : ε * rho1 y₀ t ≤ |ε| * c₁ * (1 / 2 : ℝ) := by
    calc
      ε * rho1 y₀ t ≤ |ε * rho1 y₀ t| := le_abs_self _
      _ = |ε| * (c₁ * |rho1Core t|) := by rw [rho1_def, abs_mul, abs_mul, abs_of_pos hc₁]
      _ ≤ |ε| * (c₁ * (1 / 2 : ℝ)) := by gcongr; exact rho1Core_abs_le_half t
      _ = |ε| * c₁ * (1 / 2 : ℝ) := by ring
  have hr2 : ε ^ 2 * (p * rho2Core t) ≤ ε ^ 2 * (p * (1 - (5 / 96 : ℝ) * t)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rho2Core_secular_upper_neg_phase k) hp.le) (sq_nonneg ε)
  have ht_ge : ((k : ℝ) - 1) * (2 * Real.pi) ≤ t := by dsimp [t]; linarith [Real.pi_pos]
  have hBk : B < ((k : ℝ) - 1) * D := by
    have hk' : B / D < (k : ℝ) - 1 := by linarith
    exact (div_lt_iff₀ hD).mp hk'
  have hmain : B < (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by
    calc
      B < ((k : ℝ) - 1) * D := hBk
      _ = ((5 / 96 : ℝ) * (ε ^ 2 * p)) * (((k : ℝ) - 1) * (2 * Real.pi)) := by dsimp [D]; ring
      _ ≤ ((5 / 96 : ℝ) * (ε ^ 2 * p)) * t := by gcongr
      _ = (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by ring
  have hL : -|L| ≤ L := neg_abs_le L
  dsimp [B] at hmain
  linarith

private lemma not_isTimePeriodic_approxInvariantHom_of_secular {y : ℝ → ℝ} {y₀ ε p : ℝ}
    (hy₀ : 0 < y₀) (hp : 0 < p) (hε : ε ≠ 0) (hy_cont : Continuous y)
    (hy_eq : ∀ t, y t = y₀ * Real.exp (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t))) :
    ¬ IsTimePeriodic (fun q ↦ approxInvariantHom ε y q.1 q.2.1 q.2.2) := by
  apply not_isTimePeriodic_of_unbounded 0 1
  · have hcont : Continuous (fun t : ℝ ↦ (ε / 2) * Real.cos t + y t) :=
      (continuous_const.mul Real.continuous_cos).add hy_cont
    convert hcont using 1
    ext t
    simp [approxInvariantHom_apply]
  · intro M
    obtain ⟨t, ht⟩ := exists_secular_exponent_gt hy₀ hp hε ((|M| + |ε| / 2 + 1) / y₀)
    refine ⟨t, ?_⟩
    have hval : approxInvariantHom ε y 0 1 t = (ε / 2) * Real.cos t + y t := by
      simp [approxInvariantHom_apply]
    have hcos : -(|ε| / 2) ≤ (ε / 2) * Real.cos t := by
      have habs : |(ε / 2) * Real.cos t| ≤ |ε| / 2 := by
        rw [abs_mul, abs_div, Nat.abs_ofNat]
        calc
          |ε| / 2 * |Real.cos t| ≤ |ε| / 2 * 1 := by gcongr; exact Real.abs_cos_le_one t
          _ = |ε| / 2 := mul_one _
      exact neg_le_of_abs_le habs
    have hexp : (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t)) + 1 ≤
        Real.exp (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t)) :=
      Real.add_one_le_exp _
    have hy_gt : |M| + |ε| / 2 + 1 < y t := by
      have hmul := (div_lt_iff₀ hy₀).mp ht
      rw [hy_eq t]
      nlinarith [mul_le_mul_of_nonneg_left hexp hy₀.le]
    have hgt : M < approxInvariantHom ε y 0 1 t := by
      have hM : M ≤ |M| := le_abs_self M
      linarith
    exact hgt.trans_le (le_abs_self _)

private lemma not_isTimePeriodic_bouquetHagelAccel_of_secular {y : ℝ → ℝ} {y₀ ε p : ℝ}
    (hy₀ : 0 < y₀) (hp : 0 < p) (hε : ε ≠ 0)
    (hy_eq : ∀ t, y t = y₀ * Real.exp (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t))) :
    ¬ IsTimePeriodic (bouquetHagelAccel 1 (bouquetHagelCoupling y)) := by
  have hrpow : ∀ t, (y t) ^ (-(5 / 2 : ℝ)) =
      y₀ ^ (-(5 / 2 : ℝ)) *
        Real.exp (-(5 / 2 : ℝ) * (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t))) := by
    intro t
    set u := ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t)
    rw [hy_eq t, Real.mul_rpow hy₀.le (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u]
  apply not_isTimePeriodic_of_unbounded 1 0
  · have hu_cont : Continuous (fun t ↦ ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t)) :=
      (continuous_const.mul (contDiff_rho1 y₀).continuous).add
        (continuous_const.mul (continuous_const.mul contDiff_rho2Core.continuous))
    have hcont : Continuous (fun t : ℝ ↦
        -(1 + y₀ ^ (-(5 / 2 : ℝ)) *
          Real.exp (-(5 / 2 : ℝ) * (ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t))))) :=
      (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hu_cont)))).neg
    convert hcont using 1
    ext t
    simp [bouquetHagelAccel_apply, bouquetHagelCoupling_apply, hrpow t]
  · intro M
    have hc : 0 < y₀ ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hy₀ _
    obtain ⟨t, ht⟩ := exists_secular_exponent_lt hy₀ hp hε
      (-(2 / 5 : ℝ) * ((|M| + 1) / y₀ ^ (-(5 / 2 : ℝ))))
    refine ⟨t, ?_⟩
    set u := ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t)
    have hu_gt : (|M| + 1) / y₀ ^ (-(5 / 2 : ℝ)) < -(5 / 2 : ℝ) * u := by
      dsimp only [u]; linarith
    have hexp : (-(5 / 2 : ℝ) * u) + 1 ≤ Real.exp (-(5 / 2 : ℝ) * u) := Real.add_one_le_exp _
    have hpow_gt : |M| + 1 < (y t) ^ (-(5 / 2 : ℝ)) := by
      have hmul := (div_lt_iff₀ hc).mp hu_gt
      rw [hrpow t]
      nlinarith [mul_le_mul_of_nonneg_left hexp hc.le]
    have hval : |bouquetHagelAccel 1 (bouquetHagelCoupling y) (1, 0, t)| =
        1 + (y t) ^ (-(5 / 2 : ℝ)) := by
      rw [bouquetHagelAccel_apply, bouquetHagelCoupling_apply]
      have hpos : 0 < 1 ^ 2 * 1 + (y t) ^ (-(5 / 2 : ℝ)) * 1 ^ 2 := by linarith [abs_nonneg M]
      rw [abs_neg, abs_of_pos hpos]
      ring
    rw [hval]
    linarith [le_abs_self M]

/-- For every `y₀ > 0` and `ε ≠ 0`, the perturbative invariant constructed from `yExpPert y₀ ε` is
not periodic in time. -/
theorem not_isTimePeriodic_approxInvariantHom_yExpPert {y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0) :
    ¬ IsTimePeriodic (fun q ↦ approxInvariantHom ε (yExpPert y₀ ε) q.1 q.2.1 q.2.2) :=
  not_isTimePeriodic_approxInvariantHom_of_secular hy₀ (Real.rpow_pos_of_pos hy₀ (-7 : ℝ)) hε
    (contDiff_yExpPert y₀ ε).continuous
    (fun t ↦ by rw [yExpPert_def, pertExponent_def, rho2_def])

/-- For every `y₀ > 0` and `ε ≠ 0`, the perturbative invariant constructed from
`yExpPertPaper y₀ ε` is not periodic in time. -/
theorem not_isTimePeriodic_approxInvariantHom_yExpPertPaper {y₀ ε : ℝ} (hy₀ : 0 < y₀)
    (hε : ε ≠ 0) :
    ¬ IsTimePeriodic (fun q ↦ approxInvariantHom ε (yExpPertPaper y₀ ε) q.1 q.2.1 q.2.2) :=
  not_isTimePeriodic_approxInvariantHom_of_secular hy₀ (Real.rpow_pos_of_pos hy₀ (-(7 / 2 : ℝ))) hε
    (contDiff_yExpPertPaper y₀ ε).continuous
    (fun t ↦ by rw [yExpPertPaper_def, pertExponentPaper_def, rho2Paper_def])

/-- For every `y₀ > 0` and `ε ≠ 0`, the physical oscillator acceleration driven by
`yExpPert y₀ ε` is not periodic in time. -/
theorem not_isTimePeriodic_bouquetHagelAccel_yExpPert {y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0) :
    ¬ IsTimePeriodic (bouquetHagelAccel 1 (bouquetHagelCoupling (yExpPert y₀ ε))) :=
  not_isTimePeriodic_bouquetHagelAccel_of_secular hy₀ (Real.rpow_pos_of_pos hy₀ (-7 : ℝ)) hε
    (fun t ↦ by rw [yExpPert_def, pertExponent_def, rho2_def])

/-- For every `y₀ > 0` and `ε ≠ 0`, the physical oscillator acceleration driven by
`yExpPertPaper y₀ ε` is not periodic in time. -/
theorem not_isTimePeriodic_bouquetHagelAccel_yExpPertPaper {y₀ ε : ℝ} (hy₀ : 0 < y₀)
    (hε : ε ≠ 0) :
    ¬ IsTimePeriodic (bouquetHagelAccel 1 (bouquetHagelCoupling (yExpPertPaper y₀ ε))) :=
  not_isTimePeriodic_bouquetHagelAccel_of_secular hy₀ (Real.rpow_pos_of_pos hy₀ (-(7 / 2 : ℝ))) hε
    (fun t ↦ by rw [yExpPertPaper_def, pertExponentPaper_def, rho2Paper_def])

/-! ### 2. Quadratic Momentum Solvability and Two-Branched Formula -/

/-- `momentumDisc ε y K z t` agrees with Mathlib's quadratic discriminant `discrim` of the
quadratic-in-`p` level relation `approxInvariantHom ε y z p t - K = 0`. -/
theorem momentumDisc_eq_discrim (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    momentumDisc ε y K z t =
      discrim (invariantCoeffA5 y t)
        (invariantCoeffA2 ε t + invariantCoeffA4 y t * z)
        (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
          invariantCoeffA1 ε t * z - K) := by
  rw [momentumDisc_apply, discrim]

/-- Two-branched momentum characterization: when `0 < y t` and `0 ≤ momentumDisc ε y K z t`, the
level equation `approxInvariantHom ε y z p t = K` holds if and only if `p` lies on either
`momentumBranchPos` or `momentumBranchNeg`. -/
theorem approxInvariantHom_eq_iff_momentumBranch {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K z : ℝ} (hD : 0 ≤ momentumDisc ε y K z t) (p : ℝ) :
    approxInvariantHom ε y z p t = K ↔
      p = momentumBranchPos ε y K z t ∨ p = momentumBranchNeg ε y K z t := by
  have hA5 : 0 < invariantCoeffA5 y t := by rwa [invariantCoeffA5_apply]
  have h4A5 : 4 * invariantCoeffA5 y t ≠ 0 := mul_ne_zero (by norm_num) hA5.ne'
  have h2A5 : 2 * invariantCoeffA5 y t ≠ 0 := mul_ne_zero two_ne_zero hA5.ne'
  have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4A5, hquad, sub_eq_zero, ← Real.sq_sqrt hD,
    sq_eq_sq_iff_eq_or_eq_neg, momentumBranchPos_apply, momentumBranchNeg_apply]
  constructor
  · rintro (hpos | hneg)
    · left
      rw [eq_div_iff h2A5]
      linarith
    · right
      rw [eq_div_iff h2A5]
      linarith
  · rintro (rfl | rfl)
    · left
      field_simp [h2A5]
      ring
    · right
      field_simp [h2A5]
      ring

/-- Evaluation of `approxInvariantHom` along the upper momentum branch `momentumBranchPos`. -/
theorem approxInvariantHom_momentumBranchPos {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K z : ℝ} (hD : 0 ≤ momentumDisc ε y K z t) :
    approxInvariantHom ε y z (momentumBranchPos ε y K z t) t = K :=
  (approxInvariantHom_eq_iff_momentumBranch hy hD _).mpr (Or.inl rfl)

/-- Evaluation of `approxInvariantHom` along the lower momentum branch `momentumBranchNeg`. -/
theorem approxInvariantHom_momentumBranchNeg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K z : ℝ} (hD : 0 ≤ momentumDisc ε y K z t) :
    approxInvariantHom ε y z (momentumBranchNeg ε y K z t) t = K :=
  (approxInvariantHom_eq_iff_momentumBranch hy hD _).mpr (Or.inr rfl)

/-- Real momentum solvability criterion: when `0 < y t`, there exists a real momentum `p` with
`approxInvariantHom ε y z p t = K` if and only if `0 ≤ momentumDisc ε y K z t`. -/
theorem exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg {y : ℝ → ℝ} {t : ℝ}
    (hy : 0 < y t) (ε K z : ℝ) :
    (∃ p : ℝ, approxInvariantHom ε y z p t = K) ↔ 0 ≤ momentumDisc ε y K z t := by
  constructor
  · rintro ⟨p, hp⟩
    have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
    rw [hp, sub_self, mul_zero] at hquad
    nlinarith [sq_nonneg
      (2 * invariantCoeffA5 y t * p + (invariantCoeffA2 ε t + invariantCoeffA4 y t * z))]
  · intro hD
    exact ⟨momentumBranchPos ε y K z t, approxInvariantHom_momentumBranchPos hy hD⟩

/-- Strict separation of the two momentum branches wherever `0 < y t` and
`0 < momentumDisc ε y K z t`. -/
theorem momentumBranchNeg_lt_momentumBranchPos {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K z : ℝ} (hD : 0 < momentumDisc ε y K z t) :
    momentumBranchNeg ε y K z t < momentumBranchPos ε y K z t := by
  rw [momentumBranchNeg_apply, momentumBranchPos_apply]
  have h2A5 : 0 < 2 * invariantCoeffA5 y t := by
    rw [invariantCoeffA5_apply]
    linarith
  have hsqrt : 0 < Real.sqrt (momentumDisc ε y K z t) := Real.sqrt_pos.mpr hD
  exact div_lt_div_of_pos_right (by linarith) h2A5

/-- Non-strict ordering `momentumBranchNeg ≤ momentumBranchPos` wherever `0 < y t`. -/
theorem momentumBranchNeg_le_momentumBranchPos {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (ε K z : ℝ) :
    momentumBranchNeg ε y K z t ≤ momentumBranchPos ε y K z t := by
  rw [momentumBranchNeg_apply, momentumBranchPos_apply]
  have h2A5 : 0 < 2 * invariantCoeffA5 y t := by
    rw [invariantCoeffA5_apply]
    linarith
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (momentumDisc ε y K z t)]) h2A5.le

/-- Coalescence of the two momentum branches at zeros of `momentumDisc`. -/
theorem momentumBranchPos_eq_momentumBranchNeg_of_zero {ε : ℝ} {y : ℝ → ℝ} {K z t : ℝ}
    (hD : momentumDisc ε y K z t = 0) :
    momentumBranchPos ε y K z t = momentumBranchNeg ε y K z t := by
  rw [momentumBranchPos_apply, momentumBranchNeg_apply, hD, Real.sqrt_zero]
  ring

/-! ### 3. Cubic Momentum Discriminant and Bridge Criterion -/

/-- Whenever `0 < y t`, the polynomial `(momentumDiscCubic ε y K t).toPoly` in `z` has exact
degree `3`. -/
theorem natDegree_toPoly_momentumDiscCubic {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t) (ε K : ℝ) :
    (momentumDiscCubic ε y K t).toPoly.natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero (momentumDiscCubic_a_neg hy).ne

/-- Explicit polynomial formula `18abcd - 4b³d + b²c² - 4ac³ - 27a²d²` for
`bridgeDiscriminant ε y K t` in terms of the coefficients of `momentumDiscCubic ε y K t`. -/
theorem bridgeDiscriminant_eq_remark_formula (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    let P := momentumDiscCubic ε y K t
    bridgeDiscriminant ε y K t =
      18 * P.a * P.b * P.c * P.d - 4 * P.b ^ 3 * P.d + P.b ^ 2 * P.c ^ 2 -
        4 * P.a * P.c ^ 3 - 27 * P.a ^ 2 * P.d ^ 2 := by
  dsimp only
  rw [bridgeDiscriminant_apply]
  exact Cubic.discr_eq_remark_formula _

/-- Predicate asserting that the cubic momentum discriminant `z ↦ momentumDisc ε y K z t` has a
unique real root at time `t`. -/
def HasUniqueRealDiscRoot (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : Prop :=
  ∃! z : ℝ, momentumDisc ε y K z t = 0

/-- Explicit defining formula for `Dynamics.HasUniqueRealDiscRoot`. -/
theorem hasUniqueRealDiscRoot_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    HasUniqueRealDiscRoot ε y K t = (∃! z : ℝ, momentumDisc ε y K z t = 0) := by rfl

@[simp, grind =]
theorem hasUniqueRealDiscRoot_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    HasUniqueRealDiscRoot ε y K t ↔ ∃! z : ℝ, momentumDisc ε y K z t = 0 := by rfl

/-- The distinguished real root of `z ↦ momentumDisc ε y K z t` when `HasUniqueRealDiscRoot`
holds. -/
noncomputable def uniqueDiscRoot {ε : ℝ} {y : ℝ → ℝ} {K t : ℝ}
    (h : HasUniqueRealDiscRoot ε y K t) : ℝ := h.choose

/-- `uniqueDiscRoot h` is a zero of `z ↦ momentumDisc ε y K z t`. -/
theorem uniqueDiscRoot_spec {ε : ℝ} {y : ℝ → ℝ} {K t : ℝ}
    (h : HasUniqueRealDiscRoot ε y K t) :
    momentumDisc ε y K (uniqueDiscRoot h) t = 0 := h.choose_spec.1

/-- Uniqueness of `uniqueDiscRoot h`: any real zero of `momentumDisc ε y K · t` equals
`uniqueDiscRoot h`. -/
theorem eq_uniqueDiscRoot_of_momentumDisc_eq_zero {ε : ℝ} {y : ℝ → ℝ} {K t z : ℝ}
    (h : HasUniqueRealDiscRoot ε y K t) (hz : momentumDisc ε y K z t = 0) :
    z = uniqueDiscRoot h := h.choose_spec.2 z hz

/-- Non-degenerate bridge-window predicate: `z ↦ momentumDisc ε y K z t` possesses a unique real
root and every real root is simple. -/
def IsBridgeTime (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : Prop :=
  HasUniqueRealDiscRoot ε y K t ∧
    ∀ z : ℝ, momentumDisc ε y K z t = 0 → deriv (fun z' ↦ momentumDisc ε y K z' t) z ≠ 0

/-- Explicit defining formula for `Dynamics.IsBridgeTime`. -/
theorem isBridgeTime_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    IsBridgeTime ε y K t =
      (HasUniqueRealDiscRoot ε y K t ∧
        ∀ z : ℝ, momentumDisc ε y K z t = 0 →
          deriv (fun z' ↦ momentumDisc ε y K z' t) z ≠ 0) := by rfl

@[simp, grind =]
theorem isBridgeTime_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    IsBridgeTime ε y K t ↔
      HasUniqueRealDiscRoot ε y K t ∧
        ∀ z : ℝ, momentumDisc ε y K z t = 0 →
          deriv (fun z' ↦ momentumDisc ε y K z' t) z ≠ 0 := by rfl

/-- Instantaneous phase-space cross section `{(z, p) ∈ ℝ² | approxInvariantHom ε y z p t = K}` of
the invariant tube at time `t`. -/
def tubeCrossSection (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : Set (ℝ × ℝ) :=
  {zp | approxInvariantHom ε y zp.1 zp.2 t = K}

/-- Explicit defining formula for `Dynamics.tubeCrossSection`. -/
theorem tubeCrossSection_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    tubeCrossSection ε y K t = {zp | approxInvariantHom ε y zp.1 zp.2 t = K} := by rfl

@[simp, grind =]
theorem mem_tubeCrossSection_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) (zp : ℝ × ℝ) :
    zp ∈ tubeCrossSection ε y K t ↔ approxInvariantHom ε y zp.1 zp.2 t = K := by rfl

/-- Compatibility between the instantaneous cross section `tubeCrossSection` and the extended
phase-space `invariantTube`. -/
theorem mem_tubeCrossSection_iff_mem_invariantTube (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) (z p : ℝ) :
    (z, p) ∈ tubeCrossSection ε y K t ↔
      (z, p, t) ∈ invariantTube (fun q ↦ approxInvariantHom ε y q.1 q.2.1 q.2.2) K := by
  rw [mem_tubeCrossSection_iff, mem_invariantTube_iff]

/-- Whenever `0 < y t`, projecting `tubeCrossSection ε y K t` onto the configuration coordinate `z`
yields the superlevel set `{z : ℝ | 0 ≤ momentumDisc ε y K z t}`. -/
theorem fst_image_tubeCrossSection {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t) (ε K : ℝ) :
    Prod.fst '' tubeCrossSection ε y K t = {z : ℝ | 0 ≤ momentumDisc ε y K z t} := by
  ext z
  constructor
  · rintro ⟨⟨z', p⟩, hzp, rfl⟩
    rw [mem_tubeCrossSection_iff] at hzp
    exact (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg hy ε K z').mp ⟨p, hzp⟩
  · intro hD
    obtain ⟨p, hp⟩ := (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg hy ε K z).mpr hD
    exact ⟨(z, p), (mem_tubeCrossSection_iff ε y K t (z, p)).mpr hp, rfl⟩

private lemma isRoot_momentumDiscCubic_iff (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    (momentumDiscCubic ε y K t).toPoly.IsRoot z ↔ momentumDisc ε y K z t = 0 := by
  rw [Polynomial.IsRoot.def, eval_toPoly_momentumDiscCubic]

private lemma hasUniqueRealDiscRoot_iff_isRoot (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    HasUniqueRealDiscRoot ε y K t ↔
      ∃! z : ℝ, (momentumDiscCubic ε y K t).toPoly.IsRoot z := by
  rw [hasUniqueRealDiscRoot_iff]
  simp_rw [isRoot_momentumDiscCubic_iff]

/-- **Cubic Discriminant Bridge Criterion**: when `0 < y t`, `IsBridgeTime ε y K t` holds if and
only if `bridgeDiscriminant ε y K t < 0`. -/
theorem isBridgeTime_iff_bridgeDiscriminant_neg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (ε K : ℝ) :
    IsBridgeTime ε y K t ↔ bridgeDiscriminant ε y K t < 0 := by
  rw [isBridgeTime_iff, hasUniqueRealDiscRoot_iff_isRoot, bridgeDiscriminant_apply,
    Cubic.discr_lt_zero_iff_existsUnique_simple_root (momentumDiscCubic_a_neg hy).ne]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [isRoot_momentumDiscCubic_iff, deriv_momentumDisc_eq_eval_derivative]

/-- Outside the discriminant boundary `bridgeDiscriminant ε y K t = 0`, having a unique real root
of `z ↦ momentumDisc ε y K z t` is equivalent to `bridgeDiscriminant ε y K t < 0`. -/
theorem hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_of_ne_zero {y : ℝ → ℝ} {t : ℝ}
    (hy : 0 < y t) {ε K : ℝ} (hne : bridgeDiscriminant ε y K t ≠ 0) :
    HasUniqueRealDiscRoot ε y K t ↔ bridgeDiscriminant ε y K t < 0 := by
  have hne' : (momentumDiscCubic ε y K t).discr ≠ 0 := by
    rwa [← bridgeDiscriminant_apply]
  rw [hasUniqueRealDiscRoot_iff_isRoot, bridgeDiscriminant_apply,
    Cubic.discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero (momentumDiscCubic_a_neg hy).ne]
  exact ⟨fun h ↦ ⟨h, hne'⟩, fun h ↦ h.1⟩

/-- Sharp algebraic characterization of `HasUniqueRealDiscRoot`: when `0 < y t`, the cubic
`z ↦ momentumDisc ε y K z t` has a unique real root if and only if either
`bridgeDiscriminant ε y K t < 0` or a triple real root occurs
(`bridgeDiscriminant = 0` and `b² - 3ac = 0`). -/
theorem hasUniqueRealDiscRoot_iff_bridgeDiscriminant_neg_or_triple {y : ℝ → ℝ} {t : ℝ}
    (hy : 0 < y t) (ε K : ℝ) :
    HasUniqueRealDiscRoot ε y K t ↔
      bridgeDiscriminant ε y K t < 0 ∨
        (bridgeDiscriminant ε y K t = 0 ∧
          (momentumDiscCubic ε y K t).b ^ 2 -
            3 * (momentumDiscCubic ε y K t).a * (momentumDiscCubic ε y K t).c = 0) := by
  rw [hasUniqueRealDiscRoot_iff_isRoot, bridgeDiscriminant_apply,
    Cubic.existsUnique_real_root_iff_discr_lt_zero_or_triple (momentumDiscCubic_a_neg hy).ne]

/-! ### 4. Phase-Space Cross-Section Topology in Open Bridge and Closed Barrier Regimes -/

private lemma continuous_momentumDisc_z (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    Continuous (fun z ↦ momentumDisc ε y K z t) := by
  have hcont : Continuous (fun z ↦
      (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) ^ 2 -
        4 * invariantCoeffA5 y t *
          (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
            invariantCoeffA1 ε t * z - K)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).sub
      (continuous_const.mul
        ((((continuous_const.mul (continuous_id.pow 3)).add
          (continuous_const.mul (continuous_id.pow 2))).add
          (continuous_const.mul continuous_id)).sub continuous_const))
  convert hcont using 1
  ext z
  exact momentumDisc_apply ε y K z t

private lemma continuous_momentumBranchPos_z (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    Continuous (fun z ↦ momentumBranchPos ε y K z t) := by
  have hcont : Continuous (fun z ↦
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) +
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t)) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).neg.add
      (Real.continuous_sqrt.comp (continuous_momentumDisc_z ε y K t))).div_const _)
  convert hcont using 1
  ext z
  exact momentumBranchPos_apply ε y K z t

private lemma continuous_momentumBranchNeg_z (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    Continuous (fun z ↦ momentumBranchNeg ε y K z t) := by
  have hcont : Continuous (fun z ↦
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) -
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t)) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).neg.sub
      (Real.continuous_sqrt.comp (continuous_momentumDisc_z ε y K t))).div_const _)
  convert hcont using 1
  ext z
  exact momentumBranchNeg_apply ε y K z t

private lemma superlevel_momentumDisc_of_unique {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) :
    {z : ℝ | 0 ≤ momentumDisc ε y K z t} = Set.Iic (uniqueDiscRoot huniq) ∧
      {z : ℝ | 0 < momentumDisc ε y K z t} = Set.Iio (uniqueDiscRoot huniq) := by
  have hr : (momentumDiscCubic ε y K t).toPoly.IsRoot (uniqueDiscRoot huniq) := by
    rw [isRoot_momentumDiscCubic_iff]
    exact uniqueDiscRoot_spec huniq
  have hu : ∀ z : ℝ, (momentumDiscCubic ε y K t).toPoly.IsRoot z → z = uniqueDiscRoot huniq := by
    intro z hz
    exact eq_uniqueDiscRoot_of_momentumDisc_eq_zero huniq
      ((isRoot_momentumDiscCubic_iff ε y K z t).mp hz)
  obtain ⟨hge, hgt, _⟩ := Cubic.superlevel_eq_Iic_of_a_neg_of_existsUnique_root
    (momentumDiscCubic_a_neg hy) hr hu
  simp_rw [eval_toPoly_momentumDiscCubic] at hge hgt
  exact ⟨hge, hgt⟩

/-- Explicit gluing homeomorphism `ℝ ≃ₜ tubeCrossSection ε y K t` whenever `0 < y t` and
`HasUniqueRealDiscRoot ε y K t`, parametrizing the upper momentum branch by `[0, ∞)` and the lower
momentum branch by `(-∞, 0)` joined at the unique turning point `uniqueDiscRoot huniq`. -/
noncomputable def bridgeCrossSectionHomeomorph {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) :
    ℝ ≃ₜ tubeCrossSection ε y K t where
  toFun s :=
    ⟨if 0 ≤ s then
        (uniqueDiscRoot huniq - s, momentumBranchPos ε y K (uniqueDiscRoot huniq - s) t)
      else
        (uniqueDiscRoot huniq + s, momentumBranchNeg ε y K (uniqueDiscRoot huniq + s) t), by
      obtain ⟨hge, _⟩ := superlevel_momentumDisc_of_unique hy huniq
      rw [mem_tubeCrossSection_iff]
      split_ifs with hs
      · have hD : 0 ≤ momentumDisc ε y K (uniqueDiscRoot huniq - s) t := by
          have hmem : uniqueDiscRoot huniq - s ∈ Set.Iic (uniqueDiscRoot huniq) := by
            rw [Set.mem_Iic]; linarith
          rwa [← hge] at hmem
        exact approxInvariantHom_momentumBranchPos hy hD
      · have hD : 0 ≤ momentumDisc ε y K (uniqueDiscRoot huniq + s) t := by
          have hmem : uniqueDiscRoot huniq + s ∈ Set.Iic (uniqueDiscRoot huniq) := by
            rw [Set.mem_Iic]; linarith
          rwa [← hge] at hmem
        exact approxInvariantHom_momentumBranchNeg hy hD⟩
  invFun zp :=
    if 0 ≤ 2 * invariantCoeffA5 y t * zp.1.2 +
        (invariantCoeffA2 ε t + invariantCoeffA4 y t * zp.1.1) then
      uniqueDiscRoot huniq - zp.1.1
    else
      zp.1.1 - uniqueDiscRoot huniq
  left_inv s := by
    have hA5 : invariantCoeffA5 y t ≠ 0 := by
      rw [invariantCoeffA5_apply]; linarith
    obtain ⟨_, hgt⟩ := superlevel_momentumDisc_of_unique hy huniq
    by_cases hs : 0 ≤ s
    · simp only [hs, ↓reduceIte, momentumBranchPos_apply]
      have hsimp : 2 * invariantCoeffA5 y t *
          ((-(invariantCoeffA2 ε t + invariantCoeffA4 y t * (uniqueDiscRoot huniq - s)) +
              Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq - s) t)) /
            (2 * invariantCoeffA5 y t)) +
          (invariantCoeffA2 ε t + invariantCoeffA4 y t * (uniqueDiscRoot huniq - s)) =
          Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq - s) t) := by
        field_simp [hA5]
        ring
      have hnn : 0 ≤ Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq - s) t) :=
        Real.sqrt_nonneg _
      simp only [hsimp, hnn, ↓reduceIte]
      ring
    · simp only [hs, ↓reduceIte, momentumBranchNeg_apply]
      have hs_neg : s < 0 := lt_of_not_ge hs
      have hD_pos : 0 < momentumDisc ε y K (uniqueDiscRoot huniq + s) t := by
        have hmem : uniqueDiscRoot huniq + s ∈ Set.Iio (uniqueDiscRoot huniq) := by
          rw [Set.mem_Iio]; linarith
        rwa [← hgt] at hmem
      have hsimp : 2 * invariantCoeffA5 y t *
          ((-(invariantCoeffA2 ε t + invariantCoeffA4 y t * (uniqueDiscRoot huniq + s)) -
              Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq + s) t)) /
            (2 * invariantCoeffA5 y t)) +
          (invariantCoeffA2 ε t + invariantCoeffA4 y t * (uniqueDiscRoot huniq + s)) =
          -Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq + s) t) := by
        field_simp [hA5]
        ring
      have hnot : ¬ (0 ≤ -Real.sqrt (momentumDisc ε y K (uniqueDiscRoot huniq + s) t)) :=
        not_le.mpr (neg_neg_of_pos (Real.sqrt_pos.mpr hD_pos))
      simp only [hsimp, hnot, ↓reduceIte]
      ring
  right_inv := by
    rintro ⟨⟨z, p⟩, hzp⟩
    rw [mem_tubeCrossSection_iff] at hzp
    have hA5 : invariantCoeffA5 y t ≠ 0 := by
      rw [invariantCoeffA5_apply]; linarith
    obtain ⟨hge, _⟩ := superlevel_momentumDisc_of_unique hy huniq
    have hD_nonneg : 0 ≤ momentumDisc ε y K z t :=
      (exists_p_approxInvariantHom_eq_iff_momentumDisc_nonneg hy ε K z).mp ⟨p, hzp⟩
    have hz_le : z ≤ uniqueDiscRoot huniq := by
      have hmem : z ∈ {z' : ℝ | 0 ≤ momentumDisc ε y K z' t} := hD_nonneg
      rwa [hge, Set.mem_Iic] at hmem
    set σ := 2 * invariantCoeffA5 y t * p + (invariantCoeffA2 ε t + invariantCoeffA4 y t * z)
    have hsq : σ ^ 2 = momentumDisc ε y K z t := by
      have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
      rw [hzp, sub_self, mul_zero] at hquad
      dsimp only [σ]
      linarith
    have hsqrt : Real.sqrt (momentumDisc ε y K z t) = |σ| := by
      rw [← hsq, Real.sqrt_sq_eq_abs]
    apply Subtype.ext
    change (if 0 ≤ if 0 ≤ σ then uniqueDiscRoot huniq - z else z - uniqueDiscRoot huniq then
        (uniqueDiscRoot huniq -
          (if 0 ≤ σ then uniqueDiscRoot huniq - z else z - uniqueDiscRoot huniq),
         momentumBranchPos ε y K
          (uniqueDiscRoot huniq -
            (if 0 ≤ σ then uniqueDiscRoot huniq - z else z - uniqueDiscRoot huniq)) t)
      else
        (uniqueDiscRoot huniq +
          (if 0 ≤ σ then uniqueDiscRoot huniq - z else z - uniqueDiscRoot huniq),
         momentumBranchNeg ε y K
          (uniqueDiscRoot huniq +
            (if 0 ≤ σ then uniqueDiscRoot huniq - z else z - uniqueDiscRoot huniq)) t)) = (z, p)
    by_cases hσ : 0 ≤ σ
    · have hr_nonneg : 0 ≤ uniqueDiscRoot huniq - z := sub_nonneg.mpr hz_le
      simp only [hσ, ↓reduceIte, hr_nonneg]
      apply Prod.ext
      · ring
      · rw [show uniqueDiscRoot huniq - (uniqueDiscRoot huniq - z) = z by ring,
          momentumBranchPos_apply, hsqrt, abs_of_nonneg hσ]
        dsimp only [σ]
        field_simp [hA5]
        ring
    · have hσ_neg : σ < 0 := lt_of_not_ge hσ
      have hzr : z ≠ uniqueDiscRoot huniq := by
        rintro rfl
        rw [uniqueDiscRoot_spec huniq] at hsq
        have hσ0 : σ = 0 := eq_zero_of_pow_eq_zero hsq
        linarith
      have hz_lt : z < uniqueDiscRoot huniq := lt_of_le_of_ne hz_le hzr
      have hnot : ¬ (0 ≤ z - uniqueDiscRoot huniq) := not_le.mpr (sub_neg.mpr hz_lt)
      simp only [hσ, ↓reduceIte, hnot]
      apply Prod.ext
      · ring
      · rw [show uniqueDiscRoot huniq + (z - uniqueDiscRoot huniq) = z by ring,
          momentumBranchNeg_apply, hsqrt, abs_of_neg hσ_neg]
        dsimp only [σ]
        field_simp [hA5]
        ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.if_le
      ((continuous_const.sub continuous_id).prodMk
        ((continuous_momentumBranchPos_z ε y K t).comp (continuous_const.sub continuous_id)))
      ((continuous_const.add continuous_id).prodMk
        ((continuous_momentumBranchNeg_z ε y K t).comp (continuous_const.add continuous_id)))
      continuous_const continuous_id ?_
    intro s hs
    subst hs
    simp only [sub_zero, add_zero,
      momentumBranchPos_eq_momentumBranchNeg_of_zero (uniqueDiscRoot_spec huniq)]
  continuous_invFun := by
    have hz_cont : Continuous (fun zp : tubeCrossSection ε y K t ↦ zp.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hp_cont : Continuous (fun zp : tubeCrossSection ε y K t ↦ zp.1.2) :=
      continuous_snd.comp continuous_subtype_val
    refine Continuous.if_le (continuous_const.sub hz_cont) (hz_cont.sub continuous_const)
      continuous_const
      ((continuous_const.mul hp_cont).add (continuous_const.add (continuous_const.mul hz_cont))) ?_
    rintro ⟨⟨z, p⟩, hzp⟩ h0
    rw [mem_tubeCrossSection_iff] at hzp
    have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
    rw [hzp, sub_self, mul_zero, ← h0, zero_pow two_ne_zero] at hquad
    have hD0 : momentumDisc ε y K z t = 0 := by linarith
    have hzr : z = uniqueDiscRoot huniq := eq_uniqueDiscRoot_of_momentumDisc_eq_zero huniq hD0
    dsimp only
    rw [hzr, sub_self]

@[simp]
theorem coe_bridgeCrossSectionHomeomorph_apply {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) (s : ℝ) :
    (bridgeCrossSectionHomeomorph hy huniq s : ℝ × ℝ) =
      if 0 ≤ s then
        (uniqueDiscRoot huniq - s, momentumBranchPos ε y K (uniqueDiscRoot huniq - s) t)
      else
        (uniqueDiscRoot huniq + s, momentumBranchNeg ε y K (uniqueDiscRoot huniq + s) t) := by
  rfl

theorem bridgeCrossSectionHomeomorph_apply {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) (s : ℝ) :
    bridgeCrossSectionHomeomorph hy huniq s =
      ⟨if 0 ≤ s then
          (uniqueDiscRoot huniq - s, momentumBranchPos ε y K (uniqueDiscRoot huniq - s) t)
        else
          (uniqueDiscRoot huniq + s, momentumBranchNeg ε y K (uniqueDiscRoot huniq + s) t),
        (coe_bridgeCrossSectionHomeomorph_apply hy huniq s ▸
          (bridgeCrossSectionHomeomorph hy huniq s).2)⟩ :=
  Subtype.ext (coe_bridgeCrossSectionHomeomorph_apply hy huniq s)

@[simp]
theorem bridgeCrossSectionHomeomorph_symm_apply {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) (zp : tubeCrossSection ε y K t) :
    (bridgeCrossSectionHomeomorph hy huniq).symm zp =
      if 0 ≤ 2 * invariantCoeffA5 y t * zp.1.2 +
          (invariantCoeffA2 ε t + invariantCoeffA4 y t * zp.1.1) then
        uniqueDiscRoot huniq - zp.1.1
      else
        zp.1.1 - uniqueDiscRoot huniq := by
  rfl

/-- **Open-Bridge Cross-Section Topology**: whenever `0 < y t` and `HasUniqueRealDiscRoot ε y K t`,
the phase-space cross section `tubeCrossSection ε y K t` is homeomorphic to `ℝ`, connected,
unbounded in the negative `z`-direction, and contains no nonempty compact clopen subsets. -/
theorem bridge_tubeCrossSection_homeomorph_real {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (huniq : HasUniqueRealDiscRoot ε y K t) :
    Nonempty (ℝ ≃ₜ tubeCrossSection ε y K t) ∧
      IsConnected (tubeCrossSection ε y K t) ∧
      (∀ M : ℝ, ∃ zp ∈ tubeCrossSection ε y K t, zp.1 ≤ M) ∧
      ∀ C : Set (tubeCrossSection ε y K t), C.Nonempty → IsCompact C → ¬ IsClopen C := by
  let Φ := bridgeCrossSectionHomeomorph hy huniq
  have hconn : IsConnected (tubeCrossSection ε y K t) := by
    have himg : (fun s : ℝ ↦ (Φ s : ℝ × ℝ)) '' Set.univ = tubeCrossSection ε y K t := by
      ext zp
      constructor
      · rintro ⟨s, -, rfl⟩
        exact (Φ s).2
      · intro hzp
        exact ⟨Φ.symm ⟨zp, hzp⟩, Set.mem_univ _,
          congrArg Subtype.val (Φ.apply_symm_apply ⟨zp, hzp⟩)⟩
    rw [← himg]
    exact isConnected_univ.image _ (continuous_subtype_val.comp Φ.continuous).continuousOn
  have hunbdd : ∀ M : ℝ, ∃ zp ∈ tubeCrossSection ε y K t, zp.1 ≤ M := by
    intro M
    let s := max 0 (uniqueDiscRoot huniq - M)
    have hs0 : 0 ≤ s := le_max_left _ _
    refine ⟨(Φ s : ℝ × ℝ), (Φ s).2, ?_⟩
    change (bridgeCrossSectionHomeomorph hy huniq s : ℝ × ℝ).1 ≤ M
    simp only [coe_bridgeCrossSectionHomeomorph_apply, hs0, ↓reduceIte]
    linarith [le_max_right 0 (uniqueDiscRoot huniq - M)]
  have hnoclopen :
      ∀ C : Set (tubeCrossSection ε y K t), C.Nonempty → IsCompact C → ¬ IsClopen C := by
    intro C ⟨x₀, hx₀⟩ hcomp hclopen
    have hS_ne : (Φ ⁻¹' C).Nonempty := ⟨Φ.symm x₀, by simp [hx₀]⟩
    have hS_clopen : IsClopen (Φ ⁻¹' C) := hclopen.preimage Φ.continuous
    have hS_univ : Φ ⁻¹' C = Set.univ := hS_clopen.eq_univ hS_ne
    have hS_img : Φ.symm '' C = Φ ⁻¹' C := by
      ext s
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨y, hyC, rfl⟩; simpa using hyC,
        fun hs ↦ ⟨Φ s, hs, Φ.symm_apply_apply s⟩⟩
    have hcomp_univ : IsCompact (Set.univ : Set ℝ) := by
      rw [← hS_univ, ← hS_img]
      exact hcomp.image Φ.symm.continuous
    obtain ⟨m, -, hm⟩ := hcomp_univ.exists_isMaxOn Set.univ_nonempty continuousOn_id
    have hle : m + 1 ≤ m := hm (Set.mem_univ (m + 1))
    linarith
  exact ⟨⟨Φ⟩, hconn, hunbdd, hnoclopen⟩

/-- Specialization of `Dynamics.bridge_tubeCrossSection_homeomorph_real` to open bridge windows
satisfying `bridgeDiscriminant ε y K t < 0`. -/
theorem bridge_tubeCrossSection_homeomorph_real_of_neg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hneg : bridgeDiscriminant ε y K t < 0) :
    Nonempty (ℝ ≃ₜ tubeCrossSection ε y K t) ∧
      IsConnected (tubeCrossSection ε y K t) ∧
      (∀ M : ℝ, ∃ zp ∈ tubeCrossSection ε y K t, zp.1 ≤ M) ∧
      ∀ C : Set (tubeCrossSection ε y K t), C.Nonempty → IsCompact C → ¬ IsClopen C :=
  bridge_tubeCrossSection_homeomorph_real hy
    ((isBridgeTime_iff_bridgeDiscriminant_neg hy ε K).mpr hneg).1

private lemma hasDerivAt_approxInvariantHom_p (ε : ℝ) (y : ℝ → ℝ) (z p t : ℝ) :
    HasDerivAt (fun p' ↦ approxInvariantHom ε y z p' t)
      (invariantCoeffA2 ε t + invariantCoeffA4 y t * z + 2 * invariantCoeffA5 y t * p) p := by
  have hfun : (fun p' ↦ approxInvariantHom ε y z p' t) =
      fun p' ↦ (invariantCoeffA1 ε t * z + invariantCoeffA3 y t * z ^ 2 +
          invariantCoeffA6 y t * z ^ 3) +
        (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) * p' +
        invariantCoeffA5 y t * p' ^ 2 := by
    ext p'; rw [approxInvariantHom_apply]; ring
  rw [hfun]
  have h1 := hasDerivAt_const p
    (invariantCoeffA1 ε t * z + invariantCoeffA3 y t * z ^ 2 + invariantCoeffA6 y t * z ^ 3)
  have h2 := (hasDerivAt_id' p).const_mul (invariantCoeffA2 ε t + invariantCoeffA4 y t * z)
  have h3 := ((hasDerivAt_id' p).pow 2).const_mul (invariantCoeffA5 y t)
  exact ((h1.add h2).add h3).congr_deriv (by ring)

private lemma hasDerivAt_approxInvariantHom_z (ε : ℝ) (y : ℝ → ℝ) (z p t : ℝ) :
    HasDerivAt (fun z' ↦ approxInvariantHom ε y z' p t)
      (invariantCoeffA1 ε t + 2 * invariantCoeffA3 y t * z +
        invariantCoeffA4 y t * p + 3 * invariantCoeffA6 y t * z ^ 2) z := by
  have hfun : (fun z' ↦ approxInvariantHom ε y z' p t) =
      fun z' ↦ (invariantCoeffA2 ε t * p + invariantCoeffA5 y t * p ^ 2) +
        (invariantCoeffA1 ε t + invariantCoeffA4 y t * p) * z' +
        invariantCoeffA3 y t * z' ^ 2 + invariantCoeffA6 y t * z' ^ 3 := by
    ext z'; rw [approxInvariantHom_apply]; ring
  rw [hfun]
  have h0 := hasDerivAt_const z (invariantCoeffA2 ε t * p + invariantCoeffA5 y t * p ^ 2)
  have h1 := (hasDerivAt_id' z).const_mul (invariantCoeffA1 ε t + invariantCoeffA4 y t * p)
  have h2 := ((hasDerivAt_id' z).pow 2).const_mul (invariantCoeffA3 y t)
  have h3 := ((hasDerivAt_id' z).pow 3).const_mul (invariantCoeffA6 y t)
  exact (((h0.add h1).add h2).add h3).congr_deriv (by ring)

private lemma deriv_momentumDisc_explicit (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    deriv (fun z' ↦ momentumDisc ε y K z' t) z =
      2 * (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) * invariantCoeffA4 y t -
        4 * invariantCoeffA5 y t *
          (3 * invariantCoeffA6 y t * z ^ 2 + 2 * invariantCoeffA3 y t * z +
            invariantCoeffA1 ε t) := by
  have hfun : (fun z' ↦ momentumDisc ε y K z' t) =
      fun z' ↦ (invariantCoeffA2 ε t + invariantCoeffA4 y t * z') ^ 2 -
        4 * invariantCoeffA5 y t *
          (invariantCoeffA6 y t * z' ^ 3 + invariantCoeffA3 y t * z' ^ 2 +
            invariantCoeffA1 ε t * z' - K) :=
    funext fun z' ↦ momentumDisc_apply ε y K z' t
  rw [hfun]
  have hlin : HasDerivAt (fun z' ↦ invariantCoeffA2 ε t + invariantCoeffA4 y t * z')
      (invariantCoeffA4 y t) z :=
    ((hasDerivAt_const z (invariantCoeffA2 ε t)).add
      ((hasDerivAt_id' z).const_mul (invariantCoeffA4 y t))).congr_deriv (by ring)
  have hcub : HasDerivAt
      (fun z' ↦ invariantCoeffA6 y t * z' ^ 3 + invariantCoeffA3 y t * z' ^ 2 +
        invariantCoeffA1 ε t * z' - K)
      (3 * invariantCoeffA6 y t * z ^ 2 + 2 * invariantCoeffA3 y t * z +
        invariantCoeffA1 ε t) z :=
    (((((hasDerivAt_id' z).pow 3).const_mul (invariantCoeffA6 y t)).add
      (((hasDerivAt_id' z).pow 2).const_mul (invariantCoeffA3 y t))).add
      ((hasDerivAt_id' z).const_mul (invariantCoeffA1 ε t)) |>.sub
      (hasDerivAt_const z K)).congr_deriv (by ring)
  exact (((hlin.pow 2).sub (hcub.const_mul (4 * invariantCoeffA5 y t))).congr_deriv
    (by ring)).deriv

/-- **Smooth Regularity of Open-Bridge Cross Sections**: when `0 < y t` and
`bridgeDiscriminant ε y K t < 0`, the phase-space gradient `(∂I/∂z, ∂I/∂p)` vanishes nowhere on
`tubeCrossSection ε y K t`. -/
theorem bridge_tubeCrossSection_smooth_regular {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hneg : bridgeDiscriminant ε y K t < 0)
    {zp : ℝ × ℝ} (hzp : zp ∈ tubeCrossSection ε y K t) :
    (deriv (fun z' ↦ approxInvariantHom ε y z' zp.2 t) zp.1,
        deriv (fun p' ↦ approxInvariantHom ε y zp.1 p' t) zp.2) ≠ (0, 0) := by
  rcases zp with ⟨z, p⟩
  rw [mem_tubeCrossSection_iff] at hzp
  intro hzero
  rw [Prod.mk.injEq, (hasDerivAt_approxInvariantHom_z ε y z p t).deriv,
    (hasDerivAt_approxInvariantHom_p ε y z p t).deriv] at hzero
  rcases hzero with ⟨hdz, hdp⟩
  have hD0 : momentumDisc ε y K z t = 0 := by
    have hquad := four_mul_invariantCoeffA5_mul_approxInvariantHom_sub ε y K z p t
    rw [hzp, sub_self, mul_zero] at hquad
    have hlin : 2 * invariantCoeffA5 y t * p +
        (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) = 0 := by linarith
    rw [hlin, zero_pow two_ne_zero] at hquad
    linarith
  have hdD0 : deriv (fun z' ↦ momentumDisc ε y K z' t) z = 0 := by
    rw [deriv_momentumDisc_explicit]
    linear_combination 2 * invariantCoeffA4 y t * hdp - 4 * invariantCoeffA5 y t * hdz
  have hbridge := (isBridgeTime_iff_bridgeDiscriminant_neg hy ε K).mpr hneg
  exact hbridge.2 z hD0 hdD0

/-- **Closed-Regime Confinement and Compact Central Oval**: when `0 < y t` and
`0 < bridgeDiscriminant ε y K t`, the cubic `momentumDisc ε y K · t` possesses three strictly
ordered real roots `r₁ < r₂ < r₃`, the cross section splits into the central oval over `[r₂, r₃]`
and an outer branch over `(-∞, r₁]`, and the central oval is nonempty, compact, connected, disjoint
from `{zp ∈ tubeCrossSection ε y K t | zp.1 ≤ r₁}`, and forms the full connected component in
`tubeCrossSection ε y K t` of each of its points. -/
theorem closed_tubeCrossSection_compact_component {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hpos : 0 < bridgeDiscriminant ε y K t) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      momentumDisc ε y K r₁ t = 0 ∧
      momentumDisc ε y K r₂ t = 0 ∧
      momentumDisc ε y K r₃ t = 0 ∧
      let centralTubeOval := {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}
      centralTubeOval.Nonempty ∧
      IsCompact centralTubeOval ∧
      IsConnected centralTubeOval ∧
      Disjoint centralTubeOval {zp ∈ tubeCrossSection ε y K t | zp.1 ≤ r₁} ∧
      (∀ zp₀ ∈ centralTubeOval,
        connectedComponentIn (tubeCrossSection ε y K t) zp₀ = centralTubeOval) := by
  have hd : 0 < (momentumDiscCubic ε y K t).discr := by
    rwa [← bridgeDiscriminant_apply]
  have ha : (momentumDiscCubic ε y K t).a < 0 := momentumDiscCubic_a_neg hy
  obtain ⟨r₁, r₂, r₃, h12, h23, hfac⟩ :=
    (Cubic.discr_pos_iff_exists_three_strict_roots ha.ne).mp hd
  have heval : ∀ z : ℝ, momentumDisc ε y K z t =
      (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃) := by
    intro z
    rw [← eval_toPoly_momentumDiscCubic, hfac]
    simp
  have hr₁ : momentumDisc ε y K r₁ t = 0 := by rw [heval]; ring
  have hr₂ : momentumDisc ε y K r₂ t = 0 := by rw [heval]; ring
  have hr₃ : momentumDisc ε y K r₃ t = 0 := by rw [heval]; ring
  have hsuper : {z : ℝ | 0 ≤ momentumDisc ε y K z t} = Set.Iic r₁ ∪ Set.Icc r₂ r₃ := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Icc, heval]
    rcases le_or_gt z r₁ with hz1 | hz1
    · have h1 : z - r₁ ≤ 0 := sub_nonpos.mpr hz1
      have h2 : z - r₂ < 0 := sub_neg.mpr (hz1.trans_lt h12)
      have h3 : z - r₃ < 0 := sub_neg.mpr ((hz1.trans_lt h12).trans h23)
      exact iff_of_true
        (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos ha.le h1) h2.le) h3.le)
        (Or.inl hz1)
    · rcases lt_or_ge z r₂ with hz2 | hz2
      · have hneg : (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃) < 0 :=
          mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha (sub_pos.mpr hz1))
              (sub_neg.mpr hz2)) (sub_neg.mpr (hz2.trans h23))
        exact iff_of_false hneg.not_ge (by rintro (h | ⟨h, _⟩) <;> linarith)
      · rcases le_or_gt z r₃ with hz3 | hz3
        · exact iff_of_true
            (mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg
                (mul_neg_of_neg_of_pos ha (sub_pos.mpr (h12.trans_le hz2))).le
                (sub_nonneg.mpr hz2)) (sub_nonpos.mpr hz3))
            (Or.inr ⟨hz2, hz3⟩)
        · have hneg : (momentumDiscCubic ε y K t).a * (z - r₁) * (z - r₂) * (z - r₃) < 0 :=
            mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos
                (mul_neg_of_neg_of_pos ha (sub_pos.mpr ((h12.trans h23).trans hz3)))
                (sub_pos.mpr (h23.trans hz3))) (sub_pos.mpr hz3)
          exact iff_of_false hneg.not_ge (by rintro (h | ⟨_, h⟩) <;> linarith)
  let centralTubeOval : Set (ℝ × ℝ) := {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}
  let γpos : ℝ → ℝ × ℝ := fun z ↦ (z, momentumBranchPos ε y K z t)
  let γneg : ℝ → ℝ × ℝ := fun z ↦ (z, momentumBranchNeg ε y K z t)
  have hγpos_cont : Continuous γpos := continuous_id.prodMk (continuous_momentumBranchPos_z ε y K t)
  have hγneg_cont : Continuous γneg := continuous_id.prodMk (continuous_momentumBranchNeg_z ε y K t)
  have hoval_eq : centralTubeOval = γpos '' Set.Icc r₂ r₃ ∪ γneg '' Set.Icc r₂ r₃ := by
    ext ⟨z, p⟩
    simp only [centralTubeOval, γpos, γneg, Set.mem_ofPred_eq, mem_tubeCrossSection_iff,
      Set.mem_union, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hzp, hzIcc⟩
      have hD : 0 ≤ momentumDisc ε y K z t := by
        have hmem : z ∈ Set.Iic r₁ ∪ Set.Icc r₂ r₃ := Or.inr hzIcc
        rwa [← hsuper] at hmem
      rcases (approxInvariantHom_eq_iff_momentumBranch hy hD p).mp hzp with rfl | rfl
      · exact Or.inl ⟨z, hzIcc, rfl, rfl⟩
      · exact Or.inr ⟨z, hzIcc, rfl, rfl⟩
    · rintro (⟨z', hz', rfl, rfl⟩ | ⟨z', hz', rfl, rfl⟩)
      · have hD : 0 ≤ momentumDisc ε y K z' t := by
          have hmem : z' ∈ Set.Iic r₁ ∪ Set.Icc r₂ r₃ := Or.inr hz'
          rwa [← hsuper] at hmem
        exact ⟨approxInvariantHom_momentumBranchPos hy hD, hz'⟩
      · have hD : 0 ≤ momentumDisc ε y K z' t := by
          have hmem : z' ∈ Set.Iic r₁ ∪ Set.Icc r₂ r₃ := Or.inr hz'
          rwa [← hsuper] at hmem
        exact ⟨approxInvariantHom_momentumBranchNeg hy hD, hz'⟩
  have hr₂_Icc : r₂ ∈ Set.Icc r₂ r₃ := ⟨le_rfl, h23.le⟩
  have hoval_ne : centralTubeOval.Nonempty := by
    rw [hoval_eq]
    exact ⟨γpos r₂, Or.inl ⟨r₂, hr₂_Icc, rfl⟩⟩
  have hoval_comp : IsCompact centralTubeOval := by
    rw [hoval_eq]
    exact (isCompact_Icc.image hγpos_cont).union (isCompact_Icc.image hγneg_cont)
  have hoval_conn : IsConnected centralTubeOval := by
    refine ⟨hoval_ne, ?_⟩
    rw [hoval_eq]
    have hc1 : IsPreconnected (γpos '' Set.Icc r₂ r₃) :=
      (isConnected_Icc h23.le).isPreconnected.image γpos hγpos_cont.continuousOn
    have hc2 : IsPreconnected (γneg '' Set.Icc r₂ r₃) :=
      (isConnected_Icc h23.le).isPreconnected.image γneg hγneg_cont.continuousOn
    have hmeet : (γpos '' Set.Icc r₂ r₃ ∩ γneg '' Set.Icc r₂ r₃).Nonempty := by
      refine ⟨γpos r₂, ⟨r₂, hr₂_Icc, rfl⟩, ⟨r₂, hr₂_Icc, ?_⟩⟩
      simp only [γpos, γneg, momentumBranchPos_eq_momentumBranchNeg_of_zero hr₂]
    exact hc1.union' hmeet hc2
  have hdisj : Disjoint centralTubeOval {zp ∈ tubeCrossSection ε y K t | zp.1 ≤ r₁} := by
    rw [Set.disjoint_left]
    intro zp ⟨_, hz2, _⟩ ⟨_, hz1⟩
    linarith
  have hcomp_eq : ∀ zp₀ ∈ centralTubeOval,
      connectedComponentIn (tubeCrossSection ε y K t) zp₀ = centralTubeOval := by
    intro zp₀ hzp₀
    apply Set.Subset.antisymm
    · intro zp hzp
      have hzp_mem : zp ∈ tubeCrossSection ε y K t := connectedComponentIn_subset _ _ hzp
      have hfst_mem : zp.1 ∈ Set.Iic r₁ ∪ Set.Icc r₂ r₃ := by
        rw [← hsuper, ← fst_image_tubeCrossSection hy]
        exact ⟨zp, hzp_mem, rfl⟩
      rcases hfst_mem with hz1 | hz23
      · exfalso
        have hz1' : zp.1 ≤ r₁ := Set.mem_Iic.mp hz1
        have hzp₀_comp : zp₀ ∈ connectedComponentIn (tubeCrossSection ε y K t) zp₀ :=
          mem_connectedComponentIn hzp₀.1
        have hproj_pre :
            IsPreconnected (Prod.fst '' connectedComponentIn (tubeCrossSection ε y K t) zp₀) :=
          isPreconnected_connectedComponentIn.image Prod.fst continuous_fst.continuousOn
        have hm_Icc : (r₁ + r₂) / 2 ∈ Set.Icc zp.1 zp₀.1 :=
          ⟨by linarith, by linarith [hzp₀.2.1]⟩
        have hm_proj :
            (r₁ + r₂) / 2 ∈ Prod.fst '' connectedComponentIn (tubeCrossSection ε y K t) zp₀ :=
          hproj_pre.ordConnected.out ⟨zp, hzp, rfl⟩ ⟨zp₀, hzp₀_comp, rfl⟩ hm_Icc
        rcases hm_proj with ⟨q, hq_comp, hq_fst⟩
        have hq_tube : q ∈ tubeCrossSection ε y K t := connectedComponentIn_subset _ _ hq_comp
        have hq_super : q.1 ∈ Set.Iic r₁ ∪ Set.Icc r₂ r₃ := by
          rw [← hsuper, ← fst_image_tubeCrossSection hy]
          exact ⟨q, hq_tube, rfl⟩
        rw [hq_fst] at hq_super
        rcases hq_super with hle1 | ⟨hge2, _⟩
        · linarith [Set.mem_Iic.mp hle1]
        · linarith
      · exact ⟨hzp_mem, hz23⟩
    · exact hoval_conn.isPreconnected.subset_connectedComponentIn hzp₀ fun _ h ↦ h.1
  exact ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃, hoval_ne, hoval_comp, hoval_conn, hdisj, hcomp_eq⟩

/-- **Curve Confinement in Closed Regimes**: when `0 < y t` and `0 < bridgeDiscriminant ε y K t`,
every continuous curve in `tubeCrossSection ε y K t` defined on a preconnected parameter set `U`
that meets the central oval remains inside `[r₂, r₃]` in configuration space throughout `U`. -/
theorem closed_tubeCrossSection_curve_confined {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    {ε K : ℝ} (hpos : 0 < bridgeDiscriminant ε y K t) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      momentumDisc ε y K r₁ t = 0 ∧
      momentumDisc ε y K r₂ t = 0 ∧
      momentumDisc ε y K r₃ t = 0 ∧
      {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃}.Nonempty ∧
      ∀ {U : Set ℝ}, IsPreconnected U → ∀ {γ : ℝ → ℝ × ℝ}, ContinuousOn γ U →
        (∀ s ∈ U, γ s ∈ tubeCrossSection ε y K t) →
        ∀ {s₀ : ℝ}, s₀ ∈ U → (γ s₀).1 ∈ Set.Icc r₂ r₃ →
          ∀ s ∈ U, (γ s).1 ∈ Set.Icc r₂ r₃ := by
  obtain ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃, hoval_ne, -, -, -, hcomp_eq⟩ :=
    closed_tubeCrossSection_compact_component hy hpos
  refine ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃, hoval_ne, ?_⟩
  intro U hU γ hγ htube s₀ hs₀ hγs₀ s hs
  have himg_pre : IsPreconnected (γ '' U) := hU.image γ hγ
  have hsub : γ '' U ⊆ connectedComponentIn (tubeCrossSection ε y K t) (γ s₀) :=
    himg_pre.subset_connectedComponentIn ⟨s₀, hs₀, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact htube u hu)
  have hmem : γ s ∈ {zp ∈ tubeCrossSection ε y K t | zp.1 ∈ Set.Icc r₂ r₃} := by
    rw [← hcomp_eq (γ s₀) ⟨htube s₀ hs₀, hγs₀⟩]
    exact hsub ⟨s, hs, rfl⟩
  exact hmem.2

/-! ### 5. Triple-Root Benchmark Counterexample -/

private lemma sqrt_three_bounds : (17320 / 10000 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < (17321 / 10000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma trig_at_benchmark_time :
    let T : ℝ := (620 + 1 / 6 : ℝ) * Real.pi
    Real.sin T = 1 / 2 ∧
      Real.cos T = Real.sqrt 3 / 2 ∧
      Real.sin (2 * T) = Real.sqrt 3 / 2 ∧
      Real.cos (2 * T) = 1 / 2 ∧
      Real.sin (3 * T) = 1 ∧
      Real.cos (3 * T) = 0 ∧
      Real.sin (4 * T) = Real.sqrt 3 / 2 ∧
      Real.cos (4 * T) = -(1 / 2 : ℝ) := by
  intro T
  have hT1 : T = Real.pi / 6 + (310 : ℕ) * (2 * Real.pi) := by dsimp only [T]; ring
  have hT2 : 2 * T = Real.pi / 3 + (620 : ℕ) * (2 * Real.pi) := by dsimp only [T]; ring
  have hT3 : 3 * T = Real.pi / 2 + (930 : ℕ) * (2 * Real.pi) := by dsimp only [T]; ring
  have hT4 : 4 * T = (Real.pi - Real.pi / 3) + (1240 : ℕ) * (2 * Real.pi) := by
    dsimp only [T]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_six]
  · rw [hT1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_six]
  · rw [hT2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three]
  · rw [hT2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_three]
  · rw [hT3, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [hT3, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  · rw [hT4, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [hT4, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma benchmark_covariant_neg_at_T :
    let ε₀ : ℝ := 8 / 100
    let y : ℝ → ℝ := yExpPert 1 ε₀
    let T : ℝ := (620 + 1 / 6 : ℝ) * Real.pi
    (momentumDiscCubic ε₀ y 0 T).b ^ 2 -
      3 * (momentumDiscCubic ε₀ y 0 T).a * (momentumDiscCubic ε₀ y 0 T).c < 0 := by
  intro ε₀ y T
  let u : ℝ → ℝ := pertExponent 1 ε₀
  have hy_exp : y = fun s ↦ (1 : ℝ) * Real.exp (u s) := funext fun s ↦ yExpPert_def 1 ε₀ s
  have hu2 : ContDiff ℝ 2 u := (contDiff_pertExponent 1 ε₀).of_le le_top
  obtain ⟨hsin1, hcos1, hsin2, hcos2, hsin3, hcos3, hsin4, hcos4⟩ := trig_at_benchmark_time
  change Real.sin T = _ at hsin1
  change Real.cos T = _ at hcos1
  obtain ⟨hr3_gt, hr3_lt⟩ := sqrt_three_bounds
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  set pr : ℝ := Real.pi * Real.sqrt 3
  have hpr_gt : (31415 / 10000 : ℝ) * (17320 / 10000) < pr :=
    mul_lt_mul'' hpi_gt hr3_gt (by norm_num) (by norm_num)
  have hpr_lt : pr < (31416 / 10000 : ℝ) * (17321 / 10000) :=
    mul_lt_mul'' hpi_lt hr3_lt (by positivity) (by positivity)
  have huT_lt : u T < 1 := by
    have huT_eq : u T = (3721 / 36000 : ℝ) * pr - (17 / 2500 : ℝ) * Real.sqrt 3 +
        (1207 / 90000 : ℝ) := by
      dsimp only [u, ε₀]
      rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
        hsin1, hsin2, hcos1, hcos2, hcos3, hcos4]
      dsimp only [T, pr]
      ring
    rw [huT_eq]; linarith
  have hduT : deriv u T =
      (3721 / 18000 : ℝ) * Real.pi + (1169 / 90000 : ℝ) * Real.sqrt 3 - (97 / 7500 : ℝ) := by
    dsimp only [u, ε₀]
    rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hsin1, hsin2, hsin3, hsin4, hcos1, hcos2]
    dsimp only [T]; ring
  have hd2uT : deriv^[2] u T =
      -(3721 / 9000 : ℝ) * pr + (201 / 7500 : ℝ) * Real.sqrt 3 - (74 / 5625 : ℝ) := by
    dsimp only [u, ε₀]
    rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hsin1, hsin2, hcos1, hcos2, hcos3, hcos4]
    dsimp only [T, pr]; ring
  have hdu_gt : (658 / 1000 : ℝ) < deriv u T := by rw [hduT]; linarith
  have hdu_lt : deriv u T < (660 / 1000 : ℝ) := by rw [hduT]; linarith
  have hdu2_gt : (658 / 1000 : ℝ) ^ 2 < (deriv u T) ^ 2 :=
    pow_lt_pow_left₀ hdu_gt (by norm_num) (by decide)
  have hdu2_lt : (deriv u T) ^ 2 < (660 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hdu_lt (by linarith) (by decide)
  set B₀ : ℝ := (deriv u T) ^ 2 + 2 * deriv^[2] u T + 4
  set C₀ : ℝ := -ε₀ * (deriv u T * Real.cos T + 2 * Real.sin T)
  set s : ℝ := Real.exp (u T / 2)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_lt_two : s < 2 := by
    have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(u T / 2)) := by
      linarith [Real.add_one_le_exp (-(u T / 2))]
    have hprod : s * Real.exp (-(u T / 2)) = 1 := by
      dsimp only [s]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_left hexp_neg hs_pos
    linarith
  have hs7_lt : s ^ 7 < 128 := by
    have hpow : s ^ 7 < (2 : ℝ) ^ 7 := pow_lt_pow_left₀ hs_lt_two hs_pos.le (by decide)
    norm_num at hpow; exact hpow
  have hB0_sq : B₀ ^ 2 < (1 / 50 : ℝ) ^ 2 := by
    have hB0_gt : -(1 / 50 : ℝ) < B₀ := by dsimp only [B₀]; rw [hd2uT]; linarith
    have hB0_lt : B₀ < (1 / 50 : ℝ) := by dsimp only [B₀]; rw [hd2uT]; linarith
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
      exact abs_lt.mpr ⟨hB0_gt, hB0_lt⟩)
  have h8C0 : 8 * C₀ < -(9 / 10 : ℝ) := by
    have hmul_r3 : (658 / 1000 : ℝ) * (17320 / 10000) < deriv u T * Real.sqrt 3 :=
      mul_lt_mul'' hdu_gt hr3_gt (by norm_num) (by norm_num)
    dsimp only [C₀, ε₀]; rw [hcos1, hsin1]; linarith
  have hyT : y T = s ^ 2 := by
    rw [hy_exp]; dsimp only [s]; rw [one_mul, sq, ← Real.exp_add, add_halves]
  have hexp_mul : Real.exp (-u T / 2) * y T = s := by
    rw [hyT]; dsimp only [s]
    rw [show -u T / 2 = -(u T / 2) by ring, Real.exp_neg]
    field_simp [hs_pos.ne']
  have hfT_fac : (momentumDiscCubic ε₀ y 0 T).b ^ 2 -
      3 * (momentumDiscCubic ε₀ y 0 T).a * (momentumDiscCubic ε₀ y 0 T).c =
      s * (B₀ ^ 2 * s ^ 7 + 8 * C₀) := by
    rw [momentumDiscCubic_a_of_exp hy_exp zero_lt_one 0 T,
      momentumDiscCubic_b_of_exp hy_exp hu2 0 T,
      momentumDiscCubic_c_of_exp hy_exp hu2 0 T, Real.one_rpow, mul_one]
    calc
      (-(y T) ^ 2 * ((deriv u T) ^ 2 + 2 * deriv^[2] u T + 4)) ^ 2 -
          3 * (-(8 / 3 : ℝ) * Real.exp (-u T / 2)) *
            (-ε₀ * y T * (deriv u T * Real.cos T + 2 * Real.sin T))
        = (-(s ^ 2) ^ 2 * B₀) ^ 2 + 8 * (Real.exp (-u T / 2) * y T) * C₀ := by
          rw [hyT]; dsimp only [B₀, C₀]; ring
      _ = (-(s ^ 2) ^ 2 * B₀) ^ 2 + 8 * s * C₀ := by rw [hexp_mul]
      _ = s * (B₀ ^ 2 * s ^ 7 + 8 * C₀) := by ring
  have hinner_neg : B₀ ^ 2 * s ^ 7 + 8 * C₀ < 0 := by
    have hprod : B₀ ^ 2 * s ^ 7 < (1 / 50 : ℝ) ^ 2 * 128 :=
      mul_lt_mul'' hB0_sq hs7_lt (sq_nonneg B₀) (pow_nonneg hs_pos.le 7)
    linarith
  rw [hfT_fac]
  exact mul_neg_of_pos_of_neg hs_pos hinner_neg

/-- **Triple-Root Boundary Counterexample on the Benchmark Parameters**: for `y₀ = 1` and
`ε = 8 / 100`, there exist `z₀ : ℝ` and `t > 0` such that at the physical initial level
`K = initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) z₀`, the momentum discriminant cubic possesses
a unique real root (`HasUniqueRealDiscRoot`) while `bridgeDiscriminant` vanishes (`¬ < 0`). -/
theorem exists_triple_root_counterexample_benchmark :
    ∃ z₀ t : ℝ, 0 < t ∧
      HasUniqueRealDiscRoot (8 / 100) (yExpPert 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) z₀) t ∧
      ¬ bridgeDiscriminant (8 / 100) (yExpPert 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) z₀) t < 0 := by
  let ε₀ : ℝ := 8 / 100
  let u : ℝ → ℝ := pertExponent 1 ε₀
  let y : ℝ → ℝ := yExpPert 1 ε₀
  have hy_exp : y = fun s ↦ (1 : ℝ) * Real.exp (u s) := funext fun s ↦ yExpPert_def 1 ε₀ s
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_pertExponent 1 ε₀
  have hu2 : ContDiff ℝ 2 u := hu_smooth.of_le le_top
  have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le le_top
  let f : ℝ → ℝ := fun t ↦
    (momentumDiscCubic ε₀ y 0 t).b ^ 2 -
      3 * (momentumDiscCubic ε₀ y 0 t).a * (momentumDiscCubic ε₀ y 0 t).c
  have hf_eq : ∀ t : ℝ, f t =
      (-(y t) ^ 2 * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4)) ^ 2 -
        3 * (-(8 / 3 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u t / 2)) *
          (-ε₀ * y t * (deriv u t * Real.cos t + 2 * Real.sin t)) := by
    intro t; dsimp only [f]
    rw [momentumDiscCubic_a_of_exp hy_exp zero_lt_one 0 t,
      momentumDiscCubic_b_of_exp hy_exp hu2 0 t, momentumDiscCubic_c_of_exp hy_exp hu2 0 t]
  have hf_cont : Continuous f := by
    have hu_c : Continuous u := hu_smooth.continuous
    have hdu_c : Continuous (deriv u) := hu2.differentiable_deriv_two.continuous
    have hd2u_c : Continuous (deriv^[2] u) := hu3.deriv'.differentiable_deriv_two.continuous
    have hy_c : Continuous y := (contDiff_yExpPert 1 ε₀).continuous
    have h1 : Continuous (fun t ↦ -(y t) ^ 2 * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4)) :=
      (hy_c.pow 2).neg.mul ((hdu_c.pow 2).add (continuous_const.mul hd2u_c) |>.add continuous_const)
    have h2 : Continuous
        (fun t ↦ -(8 / 3 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u t / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (hu_c.neg.div_const 2))
    have h3 : Continuous (fun t ↦ -ε₀ * y t * (deriv u t * Real.cos t + 2 * Real.sin t)) :=
      (continuous_const.mul hy_c).mul
        ((hdu_c.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))
    rw [funext hf_eq]
    exact (h1.pow 2).sub ((continuous_const.mul h2).mul h3)
  have hf0 : f 0 = 16 := by
    rw [hf_eq 0]; dsimp only [y, u]
    rw [yExpPert_zero 1 ε₀, pertExponent_zero 1 ε₀,
      deriv_pertExponent_zero 1 ε₀, deriv2_pertExponent_zero 1 ε₀, Real.sin_zero]
    norm_num
  let T : ℝ := (620 + 1 / 6 : ℝ) * Real.pi
  have hT_pos : 0 < T := by dsimp only [T]; positivity [Real.pi_pos]
  have hfT_neg : f T < 0 := benchmark_covariant_neg_at_T
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f T) (f 0) := ⟨hfT_neg.le, by rw [hf0]; norm_num⟩
  obtain ⟨t₀, ht_mem, hft₀⟩ := intermediate_value_Icc' hT_pos.le hf_cont.continuousOn h0_mem
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht_mem.1 fun h0 ↦ ?_
    rw [← h0, hf0] at hft₀; norm_num at hft₀
  let a := (momentumDiscCubic ε₀ y 0 t₀).a
  let b := (momentumDiscCubic ε₀ y 0 t₀).b
  let c := (momentumDiscCubic ε₀ y 0 t₀).c
  have hyt_pos : 0 < y t₀ := yExpPert_pos zero_lt_one ε₀ t₀
  have ha_ne : a ≠ 0 := (momentumDiscCubic_a_neg hyt_pos).ne
  let r : ℝ := -b / (3 * a)
  have hb_eq : b = -3 * a * r := by dsimp only [r]; field_simp [ha_ne]
  have hc_eq : c = 3 * a * r ^ 2 := by
    have hcov : b ^ 2 - 3 * a * c = 0 := hft₀
    dsimp only [r]; field_simp [ha_ne]; linear_combination -hcov
  let K₀ : ℝ := (-a * r ^ 3 - (ε₀ ^ 2 / 4) * (Real.cos t₀) ^ 2) / (4 * y t₀)
  let Q : Cubic ℝ := ⟨2 / 3, 1, 0, -K₀⟩
  obtain ⟨z₀, hz₀⟩ := Cubic.exists_real_root (P := Q) (by norm_num : Q.a ≠ 0)
  have hK_eq : initialLevelK ε₀ y z₀ = K₀ := by
    dsimp only [y]
    rw [initialLevelK_yExpPert zero_lt_one ε₀ z₀, Real.one_rpow, mul_one, one_mul]
    rw [Polynomial.IsRoot.def] at hz₀
    simp only [Q, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hz₀
    linarith
  have hP_eq : momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀ =
      ⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ := by
    have haK : (momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀).a = a := by
      simp only [momentumDiscCubic_a, a]
    have hbK : (momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀).b = b := by
      simp only [momentumDiscCubic_b, b]
    have hcK : (momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀).c = c := by
      simp only [momentumDiscCubic_c, c]
    have hdK : (momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀).d = -a * r ^ 3 := by
      rw [momentumDiscCubic_d_eq, hK_eq]; dsimp only [K₀]; field_simp [hyt_pos.ne']; ring
    cases hP : momentumDiscCubic ε₀ y (initialLevelK ε₀ y z₀) t₀
    rw [hP] at haK hbK hcK hdK
    dsimp only at haK hbK hcK hdK
    rw [haK, hbK, hcK, hdK, hb_eq, hc_eq]
  obtain ⟨huniq_root, -, hnot_lt⟩ := Cubic.triple_root_unique_real_root_not_discr_lt_zero ha_ne r
  refine ⟨z₀, t₀, ht₀_pos, ?_, ?_⟩
  · rw [hasUniqueRealDiscRoot_iff_isRoot, hP_eq]; exact huniq_root
  · rw [bridgeDiscriminant_apply, hP_eq]; exact hnot_lt

/-- Companion to `Dynamics.exists_triple_root_counterexample_benchmark` for `yExpPertPaper`
at `y₀ = 1` and `ε = 8 / 100`. -/
theorem exists_triple_root_counterexample_benchmark_paper :
    ∃ z₀ t : ℝ, 0 < t ∧
      HasUniqueRealDiscRoot (8 / 100) (yExpPertPaper 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPertPaper 1 (8 / 100)) z₀) t ∧
      ¬ bridgeDiscriminant (8 / 100) (yExpPertPaper 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPertPaper 1 (8 / 100)) z₀) t < 0 := by
  have hy : yExpPertPaper 1 (8 / 100) = yExpPert 1 (8 / 100) :=
    (funext (yExpPert_one_eq_paper (8 / 100))).symm
  rw [hy]
  exact exists_triple_root_counterexample_benchmark

end Papers.arxiv_2601_10736.Dynamics

end
