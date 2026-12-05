module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.SDPAdriftGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# SDP with Non-Closed Cone Image: Diverging Arc and Second-Order Vanishing Modulus

Second half of the $2 \times 2$ positive semidefinite operator-perturbation gallery example under
unit-step ADMM ($\sigma = \tau = 1$) from `arXiv:2609.09449v1`, proved under standard Lean axioms:

- **Diverging arc $\mathcal{S}_\varepsilon = \{Y_t \mid c_0 \varepsilon^{-1/2} \le t \le c_1
  \varepsilon^{-1/2}\}$ ($0 < c_0 < c_1$) and exact second-order cancellation**:
  residual formula $|g_\varepsilon(t)| / \sqrt{1 + \varepsilon^2}$ with $g_\varepsilon(t) = 1 +
  1/t - \varepsilon t$ ($g_\varepsilon(\varepsilon^{-1/2}) = 1$), arc divergence at rate
  $\varepsilon^{-1/2}$, petal drift defect $\mu_\varepsilon = \sqrt{\varepsilon} / c_0$, uniform
  residual rise $| \|\delta_c(z)\|_F - 1 | = O(\sqrt{\varepsilon})$, exact nearest-point projection
  onto the tip $X_{r_\varepsilon}$, exact cancellation of $(r_\varepsilon - t)$ in the ratio
  $\|\delta_c(Y_t)\|_F / \mathrm{dist}(Y_t, V_\varepsilon^{\mathrm{c}})$, elementary monotonicity
  placing the supremum at $t = c_0 \varepsilon^{-1/2}$, `IsAfterimageSlowRegionFamily`, exact
  second-order asymptotic $\rho_\varepsilon = \varepsilon(1 + \mu_\varepsilon + O(\varepsilon))$,
  $\Theta(\varepsilon^{-1})$ persistence steps, and escape-to-horizon (`escapeRegion`) instantiation
  and containment for $\gamma \in (1/2, 1)$.

## Main declarations

- Diverging arc, cancellation & asymptotics: `sdpAdriftG`, `sdpAdriftG_inv_sqrt`,
  `norm_residualMap_sdpAdriftCenterParam_bdryCurve`, `sdpAdriftArc`, `sdpAdriftArc_norm_ge`,
  `sSup_petalDriftDefect_sdpAdriftArc`, `isBigO_sSup_abs_norm_residualMap_sub_one_sdpAdriftArc`,
  `infDist_bdryCurve_sdpAdriftCenterRay_eq`, `sdpAdriftG_eq_factor`, `ratio_sdpAdriftBdryCurve_eq`,
  `vanishingModulus_sdpAdriftArc_eq`, `isAfterimageSlowRegionFamily_sdpAdriftArc`,
  `vanishingModulus_sdpAdriftArc_sub_isBigO`, `tendsto_vanishingModulus_sdpAdriftArc_div`,
  `isTheta_vanishingModulus_sdpAdriftArc`, `isTheta_persistenceSteps_sdpAdriftArc`,
  `isAfterimageSlowRegionFamily_sdpAdrift_escapeRegion`, `sdpAdriftArc_subset_escapeRegion`.

## Source correspondence

Anchored to `sections/appendix.tex` and
`figs/exp7/adrift_unattained.tex`.

## Formalization Notes

None.
-/

public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

private lemma eventually_pos_nhdsGT_adrift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
  Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h

private lemma tendsto_rpow_nhdsGT_zero_adrift {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    tendsto_nhdsWithin_of_tendsto_nhds (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto

private lemma tendsto_inv_sqrt_nhdsGT_atTop_adrift :
    Tendsto (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_nhdsGT_zero_adrift (by norm_num),
      eventually_pos_nhdsGT_adrift.mono fun _ hε ↦ Real.rpow_pos_of_pos hε _⟩
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr'
    (eventually_pos_nhdsGT_adrift.mono fun _ hε ↦ (Real.rpow_neg hε.le (1 / 2)).symm)

private lemma inv_rpow_neg_half_adrift {ε : ℝ} (hε : 0 < ε) :
    1 / ε ^ (-(1 / 2 : ℝ)) = √ε := by
  rw [Real.rpow_neg hε.le, one_div, inv_inv, ← Real.sqrt_eq_rpow]

private lemma mul_rpow_neg_half_adrift {ε : ℝ} (hε : 0 < ε) :
    ε * ε ^ (-(1 / 2 : ℝ)) = √ε := by
  rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.div_sqrt]

private lemma inv_mul_rpow_neg_half_adrift {c ε : ℝ} (hc : c ≠ 0) (hε : 0 < ε) :
    1 / (c * ε ^ (-(1 / 2 : ℝ))) = √ε / c := by
  rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]; field_simp [hc, (Real.sqrt_pos.mpr hε).ne']

/-! ### Diverging Arc $\mathcal{S}_\varepsilon$, Exact Cancellation, and $\Theta(\varepsilon)$
Vanishing Modulus -/

section DivergingArcAndModulus

/-- Scalar infeasibility function $g_\varepsilon(t) = 1 + 1 / t - \varepsilon t$. -/
noncomputable def sdpAdriftG (ε t : ℝ) : ℝ := 1 + 1 / t - ε * t

/-- Definitional formula for `sdpAdriftG`. -/
theorem sdpAdriftG_def (ε t : ℝ) : sdpAdriftG ε t = 1 + 1 / t - ε * t := by rfl

/-- Exact cancellation $g_\varepsilon(\varepsilon^{-1/2}) = 1$ for $\varepsilon > 0$. -/
theorem sdpAdriftG_inv_sqrt {ε : ℝ} (hε : 0 < ε) :
    sdpAdriftG ε (ε ^ (-(1 / 2 : ℝ))) = 1 := by
  rw [sdpAdriftG_def, inv_rpow_neg_half_adrift hε, mul_rpow_neg_half_adrift hε]; ring

/-- Exact center residual norm along the boundary curve: for $t > 0$,
$\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(Y_t)\|_F = |g_\varepsilon(t)| /
\sqrt{1 + \varepsilon^2}$. -/
theorem norm_residualMap_sdpAdriftCenterParam_bdryCurve (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam ε)
        (sdpAdriftBdryCurve t)‖ = |sdpAdriftG ε t| / √(1 + ε ^ 2) := by
  rw [residualMap_admmMap_sdpAdriftBdryCurve (sdpAdriftCenterParam ε)
    (by rw [sdpAdriftCenterParam_def]; exact isRowCoercive_sdpAdriftOp ε)
    (by simp [sdpAdriftCenterParam_def]) ht]
  have hdiff : (sdpAdriftCenterParam ε).op (sdpAdriftBdryCurve t) - (sdpAdriftCenterParam ε).rhs =
      WithLp.toLp 2 ![0, sdpAdriftG ε t] := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [sdpAdriftCenterParam_def, sdpAdriftRhs_def, sdpAdriftBdryCurve_def]
    · simp [sdpAdriftCenterParam_def, sdpAdriftRhs_def, sdpAdriftBdryCurve_def, sdpAdriftG_def]
      ring
  rw [hdiff, sdpAdriftCenterParam_def, norm_neg, norm_moorePenrose_sdpAdriftOp_zero_snd]

/-- Diverging boundary arc $\mathcal{S}_\varepsilon = \{Y_t \mid c_0 \varepsilon^{-1/2} \le t
\le c_1 \varepsilon^{-1/2}\}$. -/
noncomputable def sdpAdriftArc (c₀ c₁ ε : ℝ) : Set (Matrix.SymmFrobenius (Fin 2)) :=
  sdpAdriftBdryCurve '' Set.Icc (c₀ * ε ^ (-(1 / 2 : ℝ))) (c₁ * ε ^ (-(1 / 2 : ℝ)))

/-- Definitional formula for `sdpAdriftArc`. -/
theorem sdpAdriftArc_def (c₀ c₁ ε : ℝ) : sdpAdriftArc c₀ c₁ ε =
    sdpAdriftBdryCurve '' Set.Icc (c₀ * ε ^ (-(1 / 2 : ℝ))) (c₁ * ε ^ (-(1 / 2 : ℝ))) := by rfl

/-- Divergence of the carrier at rate $\varepsilon^{-1/2}$: every $z \in \mathcal{S}_\varepsilon$
satisfies $c_0 \varepsilon^{-1/2} \le \|z\|_F$ and hence $\inf_{z \in \mathcal{S}_\varepsilon}
\|z\|_F \to \infty$ as $\varepsilon \downarrow 0$. -/
theorem sdpAdriftArc_norm_ge {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ sdpAdriftArc c₀ c₁ ε,
      c₀ * ε ^ (-(1 / 2 : ℝ)) ≤ ‖z‖ ∧
        ‖z‖ ≤ c₁ * ε ^ (-(1 / 2 : ℝ)) + (c₀ * ε ^ (-(1 / 2 : ℝ)))⁻¹ := by
  filter_upwards [eventually_pos_nhdsGT_adrift] with ε hε z hz
  rw [sdpAdriftArc_def] at hz; obtain ⟨t, ht, rfl⟩ := hz
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1
  rw [norm_sdpAdriftBdryCurve ht_pos]
  exact ⟨ht.1.trans (by linarith [inv_nonneg.mpr ht_pos.le]),
    add_le_add ht.2 (inv_anti₀ (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1)⟩

/-- Exact petal drift defect on `sdpAdriftBdryCurve t` ($t > 0$) and on `sdpAdriftArc c₀ c₁ ε`:
$\|\delta_{\bar{\theta}}(Y_t) - v_{\bar{\theta}}\|_F = 1 / t$ and
$\sup_{z \in \mathcal{S}_\varepsilon} \|\delta_{\bar{\theta}}(z) - v_{\bar{\theta}}\|_F =
\sqrt{\varepsilon} / c_0$. -/
theorem sSup_petalDriftDefect_sdpAdriftArc {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ t : ℝ, 0 < t →
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam
          (sdpAdriftBdryCurve t) -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam‖ = 1 / t) ∧
    sSup ((fun z ↦ ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam z -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam‖) '' sdpAdriftArc c₀ c₁ ε) = √ε / c₀ := by
  have hpt : ∀ t : ℝ, 0 < t →
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam
          (sdpAdriftBdryCurve t) -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam‖ = 1 / t := fun t ht ↦ by
    rw [residualMap_sdpAdriftLimitParam_bdryCurve ht, forwardDrift_sdpAdriftLimitParam,
      sub_neg_eq_add, show -(1 + 1 / t) • sdpE22 + sdpE22 = -(1 / t) • sdpE22 by module,
      norm_smul, norm_sdpE22, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr ht)]
  refine ⟨hpt, ?_⟩
  let t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
  have ht₀_pos : 0 < t₀ := mul_pos hc₀ (Real.rpow_pos_of_pos hε _)
  have ht₀_mem : sdpAdriftBdryCurve t₀ ∈ sdpAdriftArc c₀ c₁ ε :=
    ⟨t₀, ⟨le_rfl, mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg hε.le _)⟩, rfl⟩
  have hinv_t₀ : 1 / t₀ = √ε / c₀ := inv_mul_rpow_neg_half_adrift hc₀.ne' hε
  have hup : ∀ r ∈ (fun z ↦
      ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam z -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam‖) '' sdpAdriftArc c₀ c₁ ε, r ≤ √ε / c₀ := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    dsimp only; rw [hpt t (lt_of_lt_of_le ht₀_pos ht.1), ← hinv_t₀]
    exact one_div_le_one_div_of_le ht₀_pos ht.1
  exact le_antisymm (csSup_le ⟨_, _, ht₀_mem, rfl⟩ hup)
    (le_csSup ⟨√ε / c₀, hup⟩ ⟨sdpAdriftBdryCurve t₀, ht₀_mem, by
      dsimp only; rw [hpt t₀ ht₀_pos, hinv_t₀]⟩)

/-- Uniform convergence
$\sup_{z \in \mathcal{S}_\varepsilon} |\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\|_F - 1|
= O(\sqrt{\varepsilon})$ as $\varepsilon \downarrow 0$. -/
theorem isBigO_sSup_abs_norm_residualMap_sub_one_sdpAdriftArc {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    (fun ε ↦ sSup ((fun z ↦ |‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        (sdpAdriftCenterParam ε) z‖ - 1|) '' sdpAdriftArc c₀ c₁ ε))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ (1 / 2 : ℝ)) := by
  let K : ℝ := 1 / c₀ + c₁ + 1; refine IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1; have hs_pos : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hsqrt_le1 : √ε ≤ 1 := (Real.sqrt_le_sqrt hε.2.le).trans_eq Real.sqrt_one
  have hden_ge1 : 1 ≤ √(1 + ε ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ε])
  have hden_inv : 1 - 1 / √(1 + ε ^ 2) ≤ ε ^ 2 := by
    have h1 : √(1 + ε ^ 2) ≤ 1 + ε ^ 2 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])).trans_eq (Real.sqrt_sq (by positivity))
    rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hpt : ∀ z ∈ sdpAdriftArc c₀ c₁ ε,
      |‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam ε) z‖ - 1| ≤
        K * √ε := by
    rintro z ⟨t, ht, rfl⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε0 _)) ht.1
    rw [norm_residualMap_sdpAdriftCenterParam_bdryCurve ε ht_pos]
    have hinv_t : 1 / t ≤ √ε / c₀ := by
      rw [← inv_mul_rpow_neg_half_adrift hc₀.ne' hε0]
      exact one_div_le_one_div_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε0 _)) ht.1
    have het : ε * t ≤ c₁ * √ε := by
      calc ε * t ≤ ε * (c₁ * ε ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left ht.2 hε0.le
        _ = c₁ * √ε := by rw [← mul_rpow_neg_half_adrift hε0]; ring
    have hg_diff : |sdpAdriftG ε t - 1| ≤ (1 / c₀ + c₁) * √ε := by
      rw [sdpAdriftG_def, show 1 + 1 / t - ε * t - 1 = 1 / t - ε * t by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (one_div_pos.mpr ht_pos), abs_of_pos (mul_pos hε0 ht_pos)]
      calc 1 / t + ε * t ≤ √ε / c₀ + c₁ * √ε := add_le_add hinv_t het
        _ = (1 / c₀ + c₁) * √ε := by ring
    have hdecomp : |sdpAdriftG ε t| / √(1 + ε ^ 2) - 1 =
        (|sdpAdriftG ε t| - 1) / √(1 + ε ^ 2) + (1 / √(1 + ε ^ 2) - 1) := by ring
    have hstep2 : |(|sdpAdriftG ε t| - 1) / √(1 + ε ^ 2)| ≤ (1 / c₀ + c₁) * √ε := by
      rw [abs_div, abs_of_pos (by positivity : 0 < √(1 + ε ^ 2))]
      refine (div_le_self (abs_nonneg _) hden_ge1).trans ?_
      have htri := abs_abs_sub_abs_le_abs_sub (sdpAdriftG ε t) 1
      rw [abs_one] at htri
      exact htri.trans hg_diff
    have hstep3 : |1 / √(1 + ε ^ 2) - 1| ≤ √ε := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [div_le_one_of_le₀ hden_ge1 (by positivity)])]
      have he2 : ε ^ 2 ≤ √ε := calc ε ^ 2 ≤ ε := by nlinarith [hε.2]
        _ = √ε * √ε := (Real.mul_self_sqrt hε0.le).symm
        _ ≤ 1 * √ε := mul_le_mul_of_nonneg_right hsqrt_le1 hs_pos.le
        _ = √ε := one_mul _
      exact hden_inv.trans he2
    have hsum : (1 / c₀ + c₁) * √ε + √ε = K * √ε := by dsimp only [K]; ring
    linarith [hdecomp ▸ abs_add_le ((|sdpAdriftG ε t| - 1) / √(1 + ε ^ 2))
      (1 / √(1 + ε ^ 2) - 1)]
  have hne : ((fun z ↦ |‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpAdriftCenterParam ε) z‖ - 1|) '' sdpAdriftArc c₀ c₁ ε).Nonempty :=
    ⟨_, ⟨_, ⟨c₀ * ε ^ (-(1 / 2 : ℝ)), ⟨le_rfl, mul_le_mul_of_nonneg_right hc.le
      (Real.rpow_nonneg hε0.le _)⟩, rfl⟩, rfl⟩⟩
  rw [Real.norm_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _), ← Real.sqrt_eq_rpow]
  exact csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz)

private lemma norm_sq_rayMat_sub_bdryCurve_eq {ε t p : ℝ} (hε : 0 < ε) (ht : t ≠ 0) :
    ‖sdpAdriftRayMat ε p - sdpAdriftBdryCurve t‖ ^ 2 -
        ‖sdpAdriftBdryCurve (sdpAdriftTip ε) - sdpAdriftBdryCurve t‖ ^ 2 =
      (1 + ε ^ 2) * (p - sdpAdriftTip ε) ^ 2 +
        2 * (p - sdpAdriftTip ε) * (sdpAdriftTip ε - t) * (1 - ε / (t * sdpAdriftTip ε)) := by
  have hr := (sdpAdriftTip_pos hε).ne'
  rw [← sdpAdriftRayMat_tip_eq_bdryCurve hε, sdpAdriftRayMat_def, sdpAdriftRayMat_def,
    sdpAdriftBdryCurve_def, sub_symm2, sub_symm2, norm_symm2_sq, norm_symm2_sq]
  have hmul_r := sdpAdriftTip_mul_sub_one hε
  calc (p - t) ^ 2 + 2 * (1 - 1) ^ 2 + (ε * p - 1 - 1 / t) ^ 2 -
          ((sdpAdriftTip ε - t) ^ 2 + 2 * (1 - 1) ^ 2 + (ε * sdpAdriftTip ε - 1 - 1 / t) ^ 2)
      = (1 + ε ^ 2) * (p - sdpAdriftTip ε) ^ 2 + 2 * (p - sdpAdriftTip ε) *
          ((sdpAdriftTip ε - t) + ε * (ε * sdpAdriftTip ε - 1 - 1 / t)) := by ring
    _ = (1 + ε ^ 2) * (p - sdpAdriftTip ε) ^ 2 + 2 * (p - sdpAdriftTip ε) *
          ((sdpAdriftTip ε - t) + ε * (1 / sdpAdriftTip ε - 1 / t)) := by rw [hmul_r]
    _ = (1 + ε ^ 2) * (p - sdpAdriftTip ε) ^ 2 +
          2 * (p - sdpAdriftTip ε) * (sdpAdriftTip ε - t) * (1 - ε / (t * sdpAdriftTip ε)) := by
          field_simp [ht, hr]; ring

private lemma norm_sq_bdryCurve_tip_sub {t r : ℝ} (ht : t ≠ 0) (hr : r ≠ 0) :
    ‖sdpAdriftBdryCurve r - sdpAdriftBdryCurve t‖ ^ 2 =
      (r - t) ^ 2 * (1 + 1 / (t ^ 2 * r ^ 2)) := by
  rw [sdpAdriftBdryCurve_def, sdpAdriftBdryCurve_def, sub_symm2, norm_symm2_sq]
  field_simp [ht, hr]; ring

/-- **Exact tip projection on `sdpAdriftCenterRay ε`**: whenever $\varepsilon > 0$, $0 < t \le
r_\varepsilon$, and $\varepsilon \le t r_\varepsilon$, the nearest point of
$V_\varepsilon^{\mathrm{c}}$ to $Y_t$ is the tip $Y_{r_\varepsilon}$, with exact distance
$\mathrm{dist}(Y_t, V_\varepsilon^{\mathrm{c}}) = |r_\varepsilon - t| \sqrt{1 + 1 / (t^2
r_\varepsilon^2)}$. -/
theorem infDist_bdryCurve_sdpAdriftCenterRay_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (htr : t ≤ sdpAdriftTip ε) (htr_prod : ε ≤ t * sdpAdriftTip ε) :
    Metric.infDist (sdpAdriftBdryCurve t) (sdpAdriftCenterRay ε) =
      (sdpAdriftTip ε - t) * √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2)) := by
  have hr_pos : 0 < sdpAdriftTip ε := sdpAdriftTip_pos hε
  have htip_mem : sdpAdriftBdryCurve (sdpAdriftTip ε) ∈ sdpAdriftCenterRay ε :=
    mem_sdpAdriftCenterRay_iff.mpr ⟨sdpAdriftTip ε, le_rfl, sdpAdriftRayMat_tip_eq_bdryCurve hε⟩
  have htip_norm : ‖sdpAdriftBdryCurve t - sdpAdriftBdryCurve (sdpAdriftTip ε)‖ =
      (sdpAdriftTip ε - t) * √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2)) := by
    have hsq : ‖sdpAdriftBdryCurve t - sdpAdriftBdryCurve (sdpAdriftTip ε)‖ ^ 2 =
        ((sdpAdriftTip ε - t) * √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2))) ^ 2 := by
      rw [norm_sub_rev, norm_sq_bdryCurve_tip_sub ht.ne' hr_pos.ne', mul_pow,
        Real.sq_sqrt (by positivity)]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr htr) (Real.sqrt_nonneg _))).mp hsq
  rw [← htip_norm]
  refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem htip_mem)
    ((Metric.le_infDist ⟨_, htip_mem⟩).mpr fun _ hmem ↦ ?_)
  rcases mem_sdpAdriftCenterRay_iff.mp hmem with ⟨p, hp, hp_eq⟩
  subst hp_eq; rw [dist_eq_norm, norm_sub_rev, norm_sub_rev (sdpAdriftBdryCurve t)]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdiff := norm_sq_rayMat_sub_bdryCurve_eq (p := p) hε ht.ne'
  have h1_prod : 0 ≤ 1 - ε / (t * sdpAdriftTip ε) :=
    sub_nonneg.mpr ((div_le_one (mul_pos ht hr_pos)).mpr htr_prod)
  have h1 : 0 ≤ (1 + ε ^ 2) * (p - sdpAdriftTip ε) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * (p - sdpAdriftTip ε) * (sdpAdriftTip ε - t) *
      (1 - ε / (t * sdpAdriftTip ε)) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (sub_nonneg.mpr hp)) (sub_nonneg.mpr htr)) h1_prod
  linarith

/-- Exact algebraic factorization (`1 = ε * r_ε - 1 / r_ε`):
$g_\varepsilon(t) = (r_\varepsilon - t) (\varepsilon + 1 / (t r_\varepsilon))$ for $\varepsilon > 0$
and $t \ne 0$. -/
theorem sdpAdriftG_eq_factor {ε t : ℝ} (hε : 0 < ε) (ht : t ≠ 0) :
    sdpAdriftG ε t = (sdpAdriftTip ε - t) * (ε + 1 / (t * sdpAdriftTip ε)) := by
  have hr := (sdpAdriftTip_pos hε).ne'
  have htip : 1 = ε * sdpAdriftTip ε - 1 / sdpAdriftTip ε := by
    linarith [sdpAdriftTip_mul_sub_one hε]
  rw [sdpAdriftG_def]
  calc 1 + 1 / t - ε * t = (ε * sdpAdriftTip ε - 1 / sdpAdriftTip ε) + 1 / t - ε * t := by
        nth_rw 1 [htip]
    _ = (sdpAdriftTip ε - t) * (ε + 1 / (t * sdpAdriftTip ε)) := by
        field_simp [ht, hr]; ring

/-- **Exact $(r_\varepsilon - t)$ cancellation identity**: whenever $\varepsilon > 0$,
$0 < t < r_\varepsilon$, and $\varepsilon \le t r_\varepsilon$,
$\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(Y_t)\|_F /
\mathrm{dist}(Y_t, V_\varepsilon^{\mathrm{c}}) = (\varepsilon + 1 / (t r_\varepsilon)) /
(\sqrt{1 + \varepsilon^2} \sqrt{1 + 1 / (t^2 r_\varepsilon^2)})$. -/
theorem ratio_sdpAdriftBdryCurve_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (htr : t < sdpAdriftTip ε) (htr_prod : ε ≤ t * sdpAdriftTip ε) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam ε)
        (sdpAdriftBdryCurve t)‖ /
      Metric.infDist (sdpAdriftBdryCurve t)
        (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpAdriftCenterParam ε))) =
      (ε + 1 / (t * sdpAdriftTip ε)) /
        (√(1 + ε ^ 2) * √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2))) := by
  have hr_pos : 0 < sdpAdriftTip ε := sdpAdriftTip_pos hε
  have hdiff_pos : 0 < sdpAdriftTip ε - t := sub_pos.mpr htr
  have hfac_pos : 0 < ε + 1 / (t * sdpAdriftTip ε) := by positivity
  rw [fixedPoints_sdpAdriftCenterParam hε, norm_residualMap_sdpAdriftCenterParam_bdryCurve ε ht,
    infDist_bdryCurve_sdpAdriftCenterRay_eq hε ht htr.le htr_prod,
    sdpAdriftG_eq_factor hε ht.ne', abs_of_pos (mul_pos hdiff_pos hfac_pos)]
  have hden1 : √(1 + ε ^ 2) ≠ 0 := (by positivity : 0 < √(1 + ε ^ 2)).ne'
  have hden2 : √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2)) ≠ 0 :=
    (by positivity : 0 < √(1 + 1 / (t ^ 2 * (sdpAdriftTip ε) ^ 2))).ne'
  field_simp [hdiff_pos.ne', hden1, hden2]

private lemma mono_add_div_sqrt_one_add_sq {ε u₁ u₂ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hu1 : 0 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu2 : u₂ ≤ 1) :
    (ε + u₁) / √(1 + u₁ ^ 2) ≤ (ε + u₂) / √(1 + u₂ ^ 2) := by
  have hu2_nn : 0 ≤ u₂ := hu1.trans hu12
  have heu1 : 0 ≤ ε + u₁ := add_nonneg hε0 hu1
  have hsq : ((ε + u₁) / √(1 + u₁ ^ 2)) ^ 2 ≤ ((ε + u₂) / √(1 + u₂ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (ε + u₂) ^ 2 * (1 + u₁ ^ 2) - (ε + u₁) ^ 2 * (1 + u₂ ^ 2) =
        (u₂ - u₁) * ((u₁ + u₂) * (1 - ε ^ 2) + 2 * ε * (1 - u₁ * u₂)) := by ring
    have h1 : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hu12; have h2 : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - u₁ * u₂ := by nlinarith
    have h4 : 0 ≤ (u₁ + u₂) * (1 - ε ^ 2) + 2 * ε * (1 - u₁ * u₂) := by positivity
    linarith [mul_nonneg h1 h4]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma eventually_arc_bounds {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ c₁ * ε ^ (-(1 / 2 : ℝ)) < sdpAdriftTip ε ∧
        1 ≤ c₀ * ε ^ (-(1 / 2 : ℝ)) ∧
        ε ≤ (c₀ * ε ^ (-(1 / 2 : ℝ))) * sdpAdriftTip ε := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₁ * ε ^ (-(1 / 2 : ℝ)) < sdpAdriftTip ε := by
    have ht0 : Tendsto (fun ε : ℝ ↦ c₁ * √ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto).const_mul c₁
    have hlt := ((tendsto_order.mp ht0).2 (1 / 2) (by norm_num)).and
      ((tendsto_order.mp tendsto_mul_sdpAdriftTip).1 (1 / 2) (by norm_num))
    filter_upwards [eventually_pos_nhdsGT_adrift, hlt] with ε hε ⟨hc1, _⟩
    have h2 : c₁ * ε ^ (-(1 / 2 : ℝ)) < 1 / (2 * ε) := by
      rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.sqrt_pos.mpr hε) (by positivity)]
      have hsq : ε = √ε * √ε := (Real.mul_self_sqrt hε.le).symm
      nlinarith [Real.sqrt_pos.mpr hε]
    have h3 : 1 / (2 * ε) < sdpAdriftTip ε := by
      have := inv_lt_sdpAdriftTip hε
      linarith [show 1 / (2 * ε) < 1 / ε by rw [div_lt_div_iff₀ (by positivity) hε]; linarith]
    exact h2.trans h3
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ c₀ * ε ^ (-(1 / 2 : ℝ)) :=
    (tendsto_inv_sqrt_nhdsGT_atTop_adrift.const_mul_atTop hc₀).eventually (eventually_ge_atTop 1)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h1, h2] with ε hε htip hge1
  refine ⟨hε, htip, hge1, ?_⟩
  have h11 : 1 < sdpAdriftTip ε := by
    have h1e : 1 < 1 / ε := (one_lt_div hε.1).mpr hε.2; linarith [inv_lt_sdpAdriftTip hε.1]
  have ht_pos : 0 < c₀ * ε ^ (-(1 / 2 : ℝ)) := by linarith
  have htr_gt : 1 < (c₀ * ε ^ (-(1 / 2 : ℝ))) * sdpAdriftTip ε := by nlinarith
  exact hε.2.le.trans htr_gt.le

private lemma sdpAdriftArc_ratio_le {c₀ c₁ ε t : ℝ} (hc₀ : 0 < c₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (htip : c₁ * ε ^ (-(1 / 2 : ℝ)) < sdpAdriftTip ε) (ht0_ge1 : 1 ≤ c₀ * ε ^ (-(1 / 2 : ℝ)))
    (hprod : ε ≤ (c₀ * ε ^ (-(1 / 2 : ℝ))) * sdpAdriftTip ε)
    (ht : t ∈ Set.Icc (c₀ * ε ^ (-(1 / 2 : ℝ))) (c₁ * ε ^ (-(1 / 2 : ℝ)))) :
    let t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpAdriftCenterParam ε)
        (sdpAdriftBdryCurve t)‖ /
      Metric.infDist (sdpAdriftBdryCurve t)
        (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpAdriftCenterParam ε))) ≤
      (ε + 1 / (t₀ * sdpAdriftTip ε)) /
        (√(1 + ε ^ 2) * √(1 + 1 / (t₀ ^ 2 * (sdpAdriftTip ε) ^ 2))) := by
  intro t₀
  have hr_pos : 0 < sdpAdriftTip ε := sdpAdriftTip_pos hε0
  have ht₀_pos : 0 < t₀ := mul_pos hc₀ (Real.rpow_pos_of_pos hε0 _)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
  have ht_lt : t < sdpAdriftTip ε := lt_of_le_of_lt ht.2 htip
  have ht_prod : ε ≤ t * sdpAdriftTip ε := hprod.trans (mul_le_mul_of_nonneg_right ht.1 hr_pos.le)
  have hu0_le1 : 1 / (t₀ * sdpAdriftTip ε) ≤ 1 := by
    rw [div_le_one (mul_pos ht₀_pos hr_pos)]
    have hr1 : 1 ≤ sdpAdriftTip ε :=
      ((one_le_div hε0).mpr hε1).trans (inv_lt_sdpAdriftTip hε0).le
    nlinarith
  rw [ratio_sdpAdriftBdryCurve_eq hε0 ht_pos ht_lt ht_prod]
  have h12 : 1 / (t * sdpAdriftTip ε) ≤ 1 / (t₀ * sdpAdriftTip ε) :=
    one_div_le_one_div_of_le (mul_pos ht₀_pos hr_pos) (mul_le_mul_of_nonneg_right ht.1 hr_pos.le)
  have hmono := mono_add_div_sqrt_one_add_sq hε0.le hε1
    (by positivity : 0 ≤ 1 / (t * sdpAdriftTip ε)) h12 hu0_le1
  have hle_sqrt := div_le_div_of_nonneg_right hmono (Real.sqrt_nonneg (1 + ε ^ 2))
  convert hle_sqrt using 1 <;> rw [div_div, mul_comm _ (√(1 + ε ^ 2))] <;> congr 3 <;> ring

/-- **Exact vanishing modulus on `sdpAdriftArc c₀ c₁`**: for $0 < c_0 < c_1$, eventually as
$\varepsilon \downarrow 0$ the supremum is attained at the near endpoint $t_0 = c_0
\varepsilon^{-1/2}$, giving
$\rho_\varepsilon = (\varepsilon + 1 / (t_0 r_\varepsilon)) /
(\sqrt{1 + \varepsilon^2}\sqrt{1 + 1 / (t_0^2 r_\varepsilon^2)})$. -/
theorem vanishingModulus_sdpAdriftArc_eq {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
      vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
          (sdpAdriftArc c₀ c₁) ε =
        (ε + 1 / (t₀ * sdpAdriftTip ε)) /
          (√(1 + ε ^ 2) * √(1 + 1 / (t₀ ^ 2 * (sdpAdriftTip ε) ^ 2))) := by
  filter_upwards [eventually_arc_bounds (c₁ := c₁) hc₀] with ε ⟨hε, htip, ht0_ge1, hprod⟩
  intro t₀
  have hε0 : 0 < ε := hε.1; have ht₀_pos : 0 < t₀ := mul_pos hc₀ (Real.rpow_pos_of_pos hε0 _)
  have ht₀_lt : t₀ < sdpAdriftTip ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg hε0.le _)) htip
  let M : ℝ := (ε + 1 / (t₀ * sdpAdriftTip ε)) /
    (√(1 + ε ^ 2) * √(1 + 1 / (t₀ ^ 2 * (sdpAdriftTip ε) ^ 2)))
  have hM_mem : M ∈ srRatioSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpAdriftCenterParam ε) (sdpAdriftArc c₀ c₁ ε) :=
    ⟨sdpAdriftBdryCurve t₀, ⟨t₀, ⟨le_rfl, mul_le_mul_of_nonneg_right hc.le
      (Real.rpow_nonneg hε0.le _)⟩, rfl⟩, ratio_sdpAdriftBdryCurve_eq hε0 ht₀_pos ht₀_lt hprod⟩
  have hup : ∀ r ∈ srRatioSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpAdriftCenterParam ε) (sdpAdriftArc c₀ c₁ ε), r ≤ M := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact sdpAdriftArc_ratio_le hc₀ hε0 hε.2.le htip ht0_ge1 hprod ht
  rw [vanishingModulus_apply]
  exact le_antisymm (csSup_le ⟨M, hM_mem⟩ hup) (le_csSup ⟨M, hup⟩ hM_mem)

private lemma tendsto_adrift_factor_ratio_sub_one_div (c₀ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun ε ↦
      (1 / (√(1 + ε ^ 2) *
        √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2))) - 1) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hlim_e : Tendsto (fun ε : ℝ ↦ √(1 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc_e : Continuous fun ε : ℝ ↦ √(1 + ε ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc_e.tendsto 0)
  have hlim_s : Tendsto (fun ε : ℝ ↦
      √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hden : Tendsto (fun ε : ℝ ↦ c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2)
        (𝓝[>] 0) (𝓝 (c₀ ^ 2)) := by
      simpa using (tendsto_const_nhds (x := c₀ ^ 2)).mul (tendsto_mul_sdpAdriftTip.pow 2)
    have hfrac : Tendsto (fun ε : ℝ ↦ ε ^ 3 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.pow_def, Pi.div_def] using
        (hid.pow 3).div hden (pow_ne_zero 2 hc₀.ne')
    have hadd : Tendsto (fun ε : ℝ ↦ 1 + ε ^ 3 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
    have hroot : Tendsto (fun ε : ℝ ↦
        √(1 + ε ^ 3 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hadd
    refine hroot.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
    dsimp only
    have hsqt : (ε ^ (-(1 / 2 : ℝ))) ^ 2 = ε⁻¹ := by
      rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hε.le]
    rw [mul_pow c₀, hsqt]; congr 2; field_simp [hε.ne', hc₀.ne', (sdpAdriftTip_pos hε).ne']
  have hnum : Tendsto (fun ε ↦
      -(ε + (1 + ε ^ 2) * ε ^ 2 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 + ε ^ 2) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.pow_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hid.pow 2)).mul (hid.pow 2)
    have h2 : Tendsto (fun ε : ℝ ↦ c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2) (𝓝[>] 0) (𝓝 (c₀ ^ 2)) := by
      simpa using (tendsto_const_nhds (x := c₀ ^ 2)).mul (tendsto_mul_sdpAdriftTip.pow 2)
    have hdiv : Tendsto (fun ε : ℝ ↦ (1 + ε ^ 2) * ε ^ 2 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.div_def] using h1.div h2 (by positivity)
    simpa using (hid.add hdiv).neg
  have hden : Tendsto (fun ε ↦
      √(1 + ε ^ 2) *
        √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2)) *
        (1 + √(1 + ε ^ 2) *
          √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2))))
      (𝓝[>] 0) (𝓝 2) := by
    have hAB := hlim_e.mul hlim_s
    have h := hAB.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hAB)
    simpa [one_add_one_eq_two] using h
  have hq : Tendsto (fun ε ↦
      -(ε + (1 + ε ^ 2) * ε ^ 2 / (c₀ ^ 2 * (ε * sdpAdriftTip ε) ^ 2)) /
        (√(1 + ε ^ 2) *
          √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2)) *
          (1 + √(1 + ε ^ 2) *
            √(1 + 1 / ((c₀ * ε ^ (-(1 / 2 : ℝ))) ^ 2 * (sdpAdriftTip ε) ^ 2)))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.div_def] using hnum.div hden two_ne_zero
  refine hq.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
  dsimp only
  set A := √(1 + ε ^ 2); set t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
  set r := sdpAdriftTip ε; set B := √(1 + 1 / (t₀ ^ 2 * r ^ 2))
  have hr_pos : 0 < r := sdpAdriftTip_pos hε
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hAB1_pos : 0 < 1 + A * B := by positivity
  have ht₀_sq : t₀ ^ 2 = c₀ ^ 2 / ε := by
    dsimp only [t₀]; rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, mul_pow, inv_pow,
      Real.sq_sqrt hε.le, div_eq_mul_inv]
  have hAB_diff : 1 - (A * B) ^ 2 =
      -(ε ^ 2 + (1 + ε ^ 2) * ε ^ 3 / (c₀ ^ 2 * (ε * r) ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ht₀_sq]
    field_simp [hε.ne', hc₀.ne', hr_pos.ne']; ring
  have hdiff_id : 1 / (A * B) - 1 = (1 - (A * B) ^ 2) / (A * B * (1 + A * B)) := by
    field_simp [hA_pos.ne', hB_pos.ne', hAB1_pos.ne']; ring
  rw [hdiff_id, hAB_diff]
  field_simp [hε.ne', hc₀.ne', hr_pos.ne', hA_pos.ne', hB_pos.ne', hAB1_pos.ne']

/-- Exact second-order vanishing-modulus asymptotic on `sdpAdriftArc c₀ c₁`:
$\rho_\varepsilon = \varepsilon(1 + \mu_\varepsilon + O(\varepsilon)) =
\varepsilon(1 + \sqrt{\varepsilon} / c_0) + O(\varepsilon^2)$ as $\varepsilon \downarrow 0$. -/
theorem vanishingModulus_sdpAdriftArc_sub_isBigO {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    (fun ε ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftCenterParam (sdpAdriftArc c₀ c₁) ε - ε * (1 + √ε / c₀))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  have hsqrt : Tendsto (fun ε : ℝ ↦ √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
  have hlim_tip : Tendsto (fun ε : ℝ ↦ 1 / (ε * sdpAdriftTip ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_mul_sdpAdriftTip.inv₀ one_ne_zero
  have hfac1 : Tendsto (fun ε ↦
      (ε + 1 / (c₀ * ε ^ (-(1 / 2 : ℝ)) * sdpAdriftTip ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε ↦ 1 + (√ε / c₀) * (1 / (ε * sdpAdriftTip ε))) (𝓝[>] 0) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((hsqrt.div_const c₀).mul hlim_tip)
      simpa only [zero_div, zero_mul, add_zero] using h
    refine h0.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
    dsimp only
    have hinv : 1 / (c₀ * ε ^ (-(1 / 2 : ℝ)) * sdpAdriftTip ε) =
        √ε / c₀ * (1 / (ε * sdpAdriftTip ε)) * ε := by
      rw [← div_div, inv_mul_rpow_neg_half_adrift hc₀.ne' hε]
      field_simp [hc₀.ne', (sdpAdriftTip_pos hε).ne', hε.ne']
    rw [hinv]; field_simp [hε.ne']
  have hpart2 : Tendsto
      (fun ε : ℝ ↦ -((√ε / c₀) * ((sdpAdriftTip ε - 1 / ε) / (ε * sdpAdriftTip ε))))
      (𝓝[>] 0) (𝓝 0) := by
    have hq_tip : Tendsto (fun ε : ℝ ↦ (sdpAdriftTip ε - 1 / ε) / (ε * sdpAdriftTip ε))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [Pi.div_def] using
        tendsto_sdpAdriftTip_sub_inv.div tendsto_mul_sdpAdriftTip one_ne_zero
    simpa using ((hsqrt.div_const c₀).mul hq_tip).neg
  have hlim_comb : Tendsto (fun ε ↦
      (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
          (sdpAdriftArc c₀ c₁) ε - ε * (1 + √ε / c₀)) / ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (hfac1.mul (tendsto_adrift_factor_ratio_sub_one_div c₀ hc₀)).add hpart2
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_pos_nhdsGT_adrift, vanishingModulus_sdpAdriftArc_eq hc₀ hc] with
      ε hε hvm
    dsimp only at hvm ⊢; rw [hvm]
    set t₀ := c₀ * ε ^ (-(1 / 2 : ℝ)); set r := sdpAdriftTip ε
    set A := √(1 + ε ^ 2); set B := √(1 + 1 / (t₀ ^ 2 * r ^ 2))
    have hr_pos : 0 < r := sdpAdriftTip_pos hε
    have h1_t0r : 1 / (t₀ * r) = √ε / (c₀ * r) := by
      dsimp only [t₀]; rw [← div_div, inv_mul_rpow_neg_half_adrift hc₀.ne' hε, div_div]
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    rw [h1_t0r]
    field_simp [hε.ne', hc₀.ne', hr_pos.ne', hA_pos.ne', hB_pos.ne']
    ring
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_pos_nhdsGT_adrift,
    (tendsto_order.mp hlim_comb).1 (-1) (by norm_num),
    (tendsto_order.mp hlim_comb).2 1 zero_lt_one] with ε hε hlo hhi
  have habs : |vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftCenterParam (sdpAdriftArc c₀ c₁) ε - ε * (1 + √ε / c₀)| / ε ^ 2 ≤ 1 := by
    rw [← abs_of_pos (pow_pos hε 2), ← abs_div]; exact abs_le.mpr ⟨hlo.le, hhi.le⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε), one_mul]
  exact (div_le_one (pow_pos hε 2)).mp habs

/-- Exact leading-order ratio $\rho_\varepsilon / \varepsilon \to 1$ on `sdpAdriftArc c₀ c₁` for
$0 < c_0 < c_1$. -/
theorem tendsto_vanishingModulus_sdpAdriftArc_div {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    Tendsto (fun ε ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftCenterParam (sdpAdriftArc c₀ c₁) ε / ε)
      (𝓝[>] 0) (𝓝 1) := by
  have hsub : Tendsto (fun ε ↦ (vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftCenterParam (sdpAdriftArc c₀ c₁) ε - ε * (1 + √ε / c₀)) / ε) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (vanishingModulus_sdpAdriftArc_sub_isBigO hc₀ hc)
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖(vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
          (sdpAdriftArc c₀ c₁) ε - ε * (1 + √ε / c₀)) / ε‖ ≤ C * ε := by
      filter_upwards [eventually_pos_nhdsGT_adrift, hC] with ε hε hle
      simp only [Real.norm_eq_abs, abs_sq] at hle
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hε, div_le_iff₀ hε]; nlinarith [abs_nonneg ε]
    have hc_lim : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.const_mul C
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hc_lim)
  have h1 : Tendsto (fun ε : ℝ ↦ 1 + √ε / c₀) (𝓝[>] 0) (𝓝 1) := by
    have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hs.div_const c₀)
    simpa only [zero_div, add_zero] using h
  have hsum := hsub.add h1; rw [zero_add] at hsum
  exact hsum.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ by
    dsimp only; field_simp [hε.ne']; ring)

/-- Exact linear vanishing modulus $\rho_\varepsilon = \Theta(\varepsilon)$ on `sdpAdriftArc c₀ c₁`
for $0 < c_0 < c_1$. -/
theorem isTheta_vanishingModulus_sdpAdriftArc {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
        (sdpAdriftArc c₀ c₁) =Θ[𝓝[>] 0] id :=
  sdpIsTheta_of_tendsto_div one_ne_zero
    (eventually_pos_nhdsGT_adrift.mono fun _ hε ↦ hε.ne')
    (tendsto_vanishingModulus_sdpAdriftArc_div hc₀ hc)

/-- **`sdpAdriftArc c₀ c₁` is an afterimage slow region family** for `sdpAdriftCenterParam` with
respect to the frozen petal `fun _ ↦ sdpAdriftLimitParam`, with drift defect modulus
$\mu_\varepsilon = \sqrt{\varepsilon} / c_0 \to 0$. -/
theorem isAfterimageSlowRegionFamily_sdpAdriftArc {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftCenterParam (fun _ ↦ sdpAdriftLimitParam) (sdpAdriftArc c₀ c₁) := by
  let K : ProperCone ℝ (Matrix.SymmFrobenius (Fin 2)) := ProperCone.psdCone (Fin 2)
  let T : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) (EuclideanSpace ℝ (Fin 2)) →
      Matrix.SymmFrobenius (Fin 2) → Matrix.SymmFrobenius (Fin 2) := admmMap K 1 1
  have hSR : IsSlowRegionFamily T sdpAdriftCenterParam (sdpAdriftArc c₀ c₁) := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [eventually_arc_bounds (c₁ := c₁) hc₀] with ε ⟨hε, htip, _, _⟩
      let t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
      refine ⟨⟨sdpAdriftBdryCurve t₀, ⟨t₀, ⟨le_rfl, mul_le_mul_of_nonneg_right hc.le
        (Real.rpow_nonneg hε.1.le _)⟩, rfl⟩⟩, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨t, ht, rfl⟩ hzV
      rw [fixedPoints_sdpAdriftCenterParam hε.1, mem_sdpAdriftCenterRay_iff] at hzV
      obtain ⟨p, hp, hp_eq⟩ := hzV
      have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hp_eq
      simp only [sdpAdriftRayMat_def, sdpAdriftBdryCurve_def, toMatrix_symm2_00] at h00
      linarith [ht.2]
    · filter_upwards [eventually_arc_bounds (c₁ := c₁) hc₀] with ε ⟨hε, htip, ht0_ge1, hprod⟩
      let t₀ := c₀ * ε ^ (-(1 / 2 : ℝ))
      refine ⟨(ε + 1 / (t₀ * sdpAdriftTip ε)) /
          (√(1 + ε ^ 2) * √(1 + 1 / (t₀ ^ 2 * (sdpAdriftTip ε) ^ 2))), ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact sdpAdriftArc_ratio_le hc₀ hε.1 hε.2.le htip ht0_ge1 hprod ht
    · have hmul := (tendsto_vanishingModulus_sdpAdriftArc_div hc₀ hc).mul
        continuousWithinAt_id.tendsto
      rw [one_mul] at hmul
      exact hmul.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ div_mul_cancel₀ _ hε.ne')
  refine ⟨hSR, fun ε ↦ √ε / c₀, eventually_pos_nhdsGT_adrift.mono fun _ _ ↦ by positivity, ?_, ?_⟩
  · have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto).div_const c₀
    simpa only [Real.sqrt_zero, zero_div] using h
  · filter_upwards [eventually_pos_nhdsGT_adrift] with ε hε z hz
    obtain ⟨hpt, -⟩ := sSup_petalDriftDefect_sdpAdriftArc hc₀ hc hε
    obtain ⟨t, ht, rfl⟩ := hz
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1
    rw [hpt t ht_pos, ← inv_mul_rpow_neg_half_adrift hc₀.ne' hε]
    exact one_div_le_one_div_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1

/-- Persistence horizon scaling $N_\varepsilon = \Theta(\varepsilon^{-1})$ on `sdpAdriftArc c₀ c₁`
for $0 < c_0 < c_1$ and $\beta \in (0, 1)$. -/
theorem isTheta_persistenceSteps_sdpAdriftArc {c₀ c₁ β : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ρ := vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftCenterParam (sdpAdriftArc c₀ c₁)
    Tendsto (persistenceSteps 1 1 β ρ) (𝓝[>] 0) atTop ∧
      (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ)) =Θ[𝓝[>] 0] (fun ε ↦ ε ^ (-1 : ℝ)) := by
  intro ρ; obtain ⟨L_U, hAss⟩ := standingAssumptions_sdpAdrift
  have hASR := isAfterimageSlowRegionFamily_sdpAdriftArc hc₀ hc
  refine ⟨tendsto_persistenceSteps_atTop hAss isCenterFamily_sdpAdrift hASR.isSlowRegionFamily hβ,
    ?_⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let u : ℝ → ℝ := fun ε ↦ (1 - β) * √((1 : ℝ) / 1) * (ρ ε)⁻¹
  have hu_ratio : Tendsto (fun ε ↦ u ε / ε ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (1 - β)) := by
    have hdiv : Tendsto (fun ε ↦ (1 - β) / (ρ ε / ε)) (𝓝[>] 0) (𝓝 (1 - β)) := by
      simpa [Pi.div_def, div_one] using
        (tendsto_const_nhds (x := 1 - β)).div
          (tendsto_vanishingModulus_sdpAdriftArc_div hc₀ hc) one_ne_zero
    refine hdiv.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
    dsimp only [u, ρ]; rw [div_self one_ne_zero, Real.sqrt_one, mul_one, Real.rpow_neg_one]
    field_simp [hε.ne']
  have hu_atTop : Tendsto u (𝓝[>] 0) atTop :=
    (Filter.Tendsto.pos_mul_atTop h1β hu_ratio (tendsto_inv_nhdsGT_zero.congr'
      (eventually_pos_nhdsGT_adrift.mono fun _ _ ↦ (Real.rpow_neg_one _).symm))).congr'
      (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε (-1)).ne')
  have hlow : Tendsto (fun ε ↦ 1 - (u ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hu_atTop)
    rwa [sub_zero] at h
  have hfloor_ratio : Tendsto (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ) / u ε)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hu_atTop.eventually (eventually_gt_atTop 1)] with ε hu1
      have hu0 : 0 < u ε := zero_lt_one.trans hu1
      have hlt := (Nat.lt_floor_add_one (u ε)).le; rw [persistenceSteps_apply]
      calc 1 - (u ε)⁻¹ = (u ε - 1) / u ε := by field_simp [hu0.ne']
        _ ≤ (⌊u ε⌋₊ : ℝ) / u ε := div_le_div_of_nonneg_right (by linarith) hu0.le
    · filter_upwards [hu_atTop.eventually (eventually_gt_atTop 0)] with ε hu0
      rw [persistenceSteps_apply]; exact (div_le_one hu0).mpr (Nat.floor_le hu0.le)
  have hlim : Tendsto (fun ε ↦ (persistenceSteps 1 1 β ρ ε : ℝ) / ε ^ (-1 : ℝ))
      (𝓝[>] 0) (𝓝 (1 - β)) := by
    have hprod := hfloor_ratio.mul hu_ratio; rw [one_mul] at hprod
    exact hprod.congr' (hu_atTop.eventually (eventually_gt_atTop 0) |>.mono fun ε hu0 ↦ by
      dsimp only; field_simp [hu0.ne'])
  exact sdpIsTheta_of_tendsto_div h1β.ne'
    (eventually_pos_nhdsGT_adrift.mono fun _ hε ↦ (Real.rpow_pos_of_pos hε (-1)).ne') hlim

/-- **Escape-to-horizon (`escapeRegion`) instantiation**: for any $\gamma \in (0, 1)$ and
nonnegative tolerance $\nu_\varepsilon \to 0$, `escapeRegion` is an afterimage slow region family
for `sdpAdriftCenterParam` with respect to `fun _ ↦ sdpAdriftLimitParam`, with vanishing modulus
$O(D_\varepsilon^{-1} + D_\varepsilon^{\gamma - 1} \|\theta_\varepsilon^{\mathrm{c}} -
\bar{\theta}\|_{\mathcal{D}}) = O(\varepsilon)$. -/
theorem isAfterimageSlowRegionFamily_sdpAdrift_escapeRegion {γ : ℝ} {ν : ℝ → ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hν_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ν ε)
    (hν_tend : Tendsto ν (𝓝[>] 0) (𝓝 0)) :
    let S_esc := escapeRegion (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      sdpAdriftLimitParam sdpAdriftCenterParam γ ν
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftCenterParam (fun _ ↦ sdpAdriftLimitParam) S_esc ∧
      vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam S_esc
        =O[𝓝[>] 0] id := by
  intro S_esc; obtain ⟨L_U, hAss⟩ := standingAssumptions_sdpAdrift
  obtain ⟨hASR, hBigO⟩ := isAfterimageSlowRegionFamily_escapeToHorizon hAss
    isCenterFamily_sdpAdrift tendsto_mul_horizonNormInf_sdpAdriftCenterParam.1 hγ hν_nn hν_tend
  refine ⟨hASR, hBigO.trans ?_⟩
  set D := horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
  have h1 : Tendsto (fun ε : ℝ ↦ (D ε)⁻¹ / ε) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_mul_horizonNormInf_sdpAdriftCenterParam.2.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ by
      dsimp only [D]; field_simp [hε.ne'])
  have h2 : Tendsto (fun ε : ℝ ↦
      (D ε ^ (γ - 1) * ‖sdpAdriftCenterParam ε - sdpAdriftLimitParam‖) / ε) (𝓝[>] 0) (𝓝 0) := by
    have hD_zero : Tendsto (fun ε : ℝ ↦ D ε ^ (γ - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ.2)).comp
        tendsto_mul_horizonNormInf_sdpAdriftCenterParam.1
      simpa only [Function.comp_def, neg_sub] using h
    refine hD_zero.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
    dsimp only [D]; rw [norm_sdpAdriftCenterParam_sub_limit, abs_of_pos hε]; field_simp [hε.ne']
  have hsum := h1.add h2; rw [add_zero] at hsum
  exact (sdpIsTheta_of_tendsto_div one_ne_zero
    (eventually_pos_nhdsGT_adrift.mono fun _ hε ↦ hε.ne')
    (hsum.congr fun _ ↦ (add_div _ _ _).symm)).1

/-- **Ball containment inside `escapeRegion`**: for $0 < c_0 < c_1$ and any $\gamma \in (1/2, 1)$,
eventually as $\varepsilon \downarrow 0$ the diverging arc `sdpAdriftArc c₀ c₁ ε` is contained in
`escapeRegion ... γ (fun ε ↦ √ε / c₀) ε`. -/
theorem sdpAdriftArc_subset_escapeRegion {c₀ c₁ γ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ < c₁)
    (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      sdpAdriftArc c₀ c₁ ε ⊆
        escapeRegion (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          sdpAdriftLimitParam sdpAdriftCenterParam γ (fun ε ↦ √ε / c₀) ε := by
  set D := horizonNormInf (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftCenterParam
  have hball : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      c₁ * ε ^ (-(1 / 2 : ℝ)) + (c₀ * ε ^ (-(1 / 2 : ℝ)))⁻¹ ≤ D ε ^ γ := by
    have hmul_D : Tendsto (fun ε : ℝ ↦ (ε * D ε) ^ γ) (𝓝[>] 0) (𝓝 1) := by
      have h := tendsto_mul_horizonNormInf_sdpAdriftCenterParam.2.rpow_const (p := γ)
        (Or.inl one_ne_zero)
      simpa only [Real.one_rpow] using h
    have hscale : Tendsto (fun ε : ℝ ↦
        (c₁ * ε ^ (-(1 / 2 : ℝ)) + (c₀ * ε ^ (-(1 / 2 : ℝ)))⁻¹) / (ε ^ (-γ)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ c₁ * ε ^ (γ - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_rpow_nhdsGT_zero_adrift (sub_pos.mpr hγ.1)).const_mul c₁
        simpa only [mul_zero] using h
      have h2 : Tendsto (fun ε : ℝ ↦ c₀⁻¹ * ε ^ (γ + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_nhdsGT_zero_adrift
          (by linarith [hγ.1] : 0 < γ + 1 / 2)).const_mul c₀⁻¹
      have hsum := h1.add h2; rw [add_zero] at hsum
      refine hsum.congr' (eventually_pos_nhdsGT_adrift.mono fun ε hε ↦ ?_)
      dsimp only
      have ha1 : ε ^ (-(1 / 2 : ℝ)) * ε ^ γ = ε ^ (γ - 1 / 2) := by
        rw [← Real.rpow_add hε]; congr 1; ring
      have ha2 : (ε ^ (-(1 / 2 : ℝ)))⁻¹ * ε ^ γ = ε ^ (γ + 1 / 2) := by
        rw [← Real.rpow_neg hε.le, neg_neg, ← Real.rpow_add hε]; congr 1; ring
      rw [Real.rpow_neg hε.le γ, div_inv_eq_mul, add_mul, mul_inv, mul_assoc, ha1,
        mul_assoc, ha2]
    have hrat : Tendsto (fun ε : ℝ ↦
        (c₁ * ε ^ (-(1 / 2 : ℝ)) + (c₀ * ε ^ (-(1 / 2 : ℝ)))⁻¹) / (D ε ^ γ)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε : ℝ ↦
          ((c₁ * ε ^ (-(1 / 2 : ℝ)) + (c₀ * ε ^ (-(1 / 2 : ℝ)))⁻¹) / ε ^ (-γ)) / (ε * D ε) ^ γ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Pi.div_def] using hscale.div hmul_D one_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [eventually_pos_nhdsGT_adrift,
        tendsto_mul_horizonNormInf_sdpAdriftCenterParam.1.eventually (eventually_gt_atTop 0)] with
        ε hε hD_pos
      dsimp only [D]
      rw [Real.mul_rpow hε.le hD_pos.le, Real.rpow_neg hε.le γ]
      field_simp [(Real.rpow_pos_of_pos hε γ).ne', (Real.rpow_pos_of_pos hD_pos γ).ne']
    filter_upwards [tendsto_mul_horizonNormInf_sdpAdriftCenterParam.1.eventually
        (eventually_gt_atTop 0),
      (tendsto_order.mp hrat).2 1 zero_lt_one] with ε hD_pos hlt
    exact ((div_lt_one (Real.rpow_pos_of_pos hD_pos γ)).mp hlt).le
  filter_upwards [eventually_pos_nhdsGT_adrift, sdpAdriftArc_norm_ge hc₀, hball] with
    ε hε hnorm hb z hz
  rw [mem_escapeRegion_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨(hnorm z hz).2.trans hb, ?_⟩
  obtain ⟨hpt, -⟩ := sSup_petalDriftDefect_sdpAdriftArc hc₀ hc hε
  obtain ⟨t, ht, rfl⟩ := hz
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1
  have hle_mu : ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpAdriftLimitParam
      (sdpAdriftBdryCurve t) -
      forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        sdpAdriftLimitParam‖ ≤ √ε / c₀ := by
    rw [hpt t ht_pos, ← inv_mul_rpow_neg_half_adrift hc₀.ne' hε]
    exact one_div_le_one_div_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)) ht.1
  linarith [horizonGap_nonneg (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
    sdpAdriftLimitParam (D ε ^ γ)]

end DivergingArcAndModulus

end Papers.arxiv_2609_09449
