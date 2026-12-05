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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_09449.DriftAndSetLimits
public import Papers.arxiv_2609_09449.Setup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Slow Region Calculus: Persistence, Finite Unions, and Metric Thickening

Dynamical and structural calculus of slow region families for parameterized first-order fixed-point
methods on linear conic programming (`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Fixed-point convexity and iterate/residual Lipschitz bounds**: convexity of
   $\mathrm{Fix}(T_\theta)$ under `StandingAssumptions`, Euclidean Lipschitz continuity of the
   spatial residual field $\delta_\theta$, and dynamic-metric Picard displacement bounds.
2. **Persistence away from the fixed-point set**: definition of `persistenceSteps`
   $N_\varepsilon = \lfloor (1 - \beta)\sqrt{m_U / M_U}\,\rho_\varepsilon^{-1} \rfloor$,
   divergence $N_\varepsilon \to \infty$ as $\varepsilon \downarrow 0$, and uniform distance
   persistence over $0 \le k \le N_\varepsilon$ starting from any slow region family.
3. **Finite unions and countable non-extension**: closure of `IsSlowRegionFamily` under arbitrary
   nonempty finite unions with exact supremum vanishing modulus (both general `[Finite ι]` and
   interval `Finset.Icc 1 r` formulations), and explicit counterexample showing failure of
   pointwise-to-supremum vanishing for countable families $\rho_\varepsilon^i = \varepsilon^{1/i}$.
4. **Metric thickening of slow region families**: relative-distance neighborhoods
   `thickenedRegion` around a slow region family preserve `IsSlowRegionFamily` with explicit
   vanishing-modulus upper bound $(\rho_\varepsilon + 2\sqrt{M_U / m_U}\,a_\varepsilon) /
   (1 - a_\varepsilon)$.
5. **Intended-domain conic-LP witness**: concrete 1D nonnegative-orthant projected-gradient family
   jointly inhabiting `StandingAssumptions`, `IsCenterFamily`, and `IsSlowRegionFamily`.

## Main declarations

- Fixed-point convexity & residual bounds: `StandingAssumptions.convex_fixedPoints`,
  `StandingAssumptions.norm_residualMap_lipschitz`,
  `StandingAssumptions.metricNorm_iterate_sub_le`.
- Persistence away from fixed points: `persistenceSteps`, `persistenceSteps_def`,
  `persistenceSteps_apply`, `tendsto_persistenceSteps_atTop`,
  `infDist_iterate_ge_of_isSlowRegionFamily`.
- Finite unions & countable non-extension: `srRatioSet_iUnion`,
  `vanishingModulus_iUnion_eq_ciSup`, `isSlowRegionFamily_iUnion`,
  `isSlowRegionFamily_biUnion_Icc`, `vanishingModulus_biUnion_Icc_eq_sup'`,
  `tendsto_rpow_one_div_succ_nhdsGT_zero`, `iSup_rpow_one_div_succ_eq_one`,
  `exists_countable_moduli_not_tendsto_iSup_zero`.
- Metric thickening: `thickenedRegion`, `thickenedRegion_def`, `mem_thickenedRegion_iff`,
  `subset_thickenedRegion`, `isSlowRegionFamily_thickenedRegion`.
- Intended-domain witness: `exists_conicLP_slowRegionFamily_witness`.

## Source correspondence

Anchored to `sections/afterimage.tex` (Section 2.2) and
`sections/appendix.tex` (Appendix A.2):
- `\label{lem:app:asr:fix-cc}`: `StandingAssumptions.convex_fixedPoints`.
- `\label{prop:asr:sr}`, `\label{eq:asr:dyn-slow}`: `persistenceSteps`,
  `tendsto_persistenceSteps_atTop`, `infDist_iterate_ge_of_isSlowRegionFamily`.
- `\label{prop:asr:finite-union}` and countable non-extension remark:
  `isSlowRegionFamily_iUnion`, `vanishingModulus_iUnion_eq_ciSup`,
  `isSlowRegionFamily_biUnion_Icc`, `vanishingModulus_biUnion_Icc_eq_sup'`,
  `iSup_rpow_one_div_succ_eq_one`, `exists_countable_moduli_not_tendsto_iSup_zero`.
- `\label{prop:asr:thickening}`: `thickenedRegion`, `isSlowRegionFamily_thickenedRegion`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Fixed-Point Set Convexity and Residual State-Lipschitz Bounds -/

section FixedPointsAndResidualBounds

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `StandingAssumptions`, the fixed-point set $\mathrm{Fix}(T_\theta)$ is convex for every
$\theta \in U$. -/
theorem StandingAssumptions.convex_fixedPoints {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U) :
    Convex ℝ (fixedPoints (T θ)) :=
  convex_fixedPoints_of_isMetricNonexpansive (h.metric_op θ hθ) (h.metricNorm_map_sub_le hθ)

/-- Under `StandingAssumptions`, for every $\theta \in U$ the residual map $\delta_\theta$ is
$2\sqrt{M_U / m_U}$-Lipschitz in the Euclidean norm on $H$. -/
theorem StandingAssumptions.norm_residualMap_lipschitz {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (z q : H) :
    ‖residualMap T θ z - residualMap T θ q‖ ≤ 2 * √(M_U / m_U) * ‖z - q‖ := by
  have hG := h.metric_op θ hθ
  have hsp : 0 < √m_U := Real.sqrt_pos.mpr h.pos_m_U
  have hsub : residualMap T θ z - residualMap T θ q = (T θ z - T θ q) + -(z - q) := by
    rw [residualMap_apply, residualMap_apply]; abel
  have hm : √m_U * ‖residualMap T θ z - residualMap T θ q‖ ≤ 2 * √M_U * ‖z - q‖ := by
    calc √m_U * ‖residualMap T θ z - residualMap T θ q‖
        ≤ metricNorm (G θ) (residualMap T θ z - residualMap T θ q) :=
          sqrt_lower_mul_norm_le_metricNorm hG _
      _ ≤ metricNorm (G θ) (T θ z - T θ q) + metricNorm (G θ) (-(z - q)) := by
          rw [hsub]; exact metricNorm_add_le hG _ _
      _ ≤ metricNorm (G θ) (z - q) + metricNorm (G θ) (z - q) := by
          rw [metricNorm_neg]; exact add_le_add_left (h.metricNorm_map_sub_le hθ z q) _
      _ ≤ √M_U * ‖z - q‖ + √M_U * ‖z - q‖ := by
          have hu := metricNorm_le_sqrt_upper_mul_norm hG (z - q)
          exact add_le_add hu hu
      _ = 2 * √M_U * ‖z - q‖ := by ring
  rw [Real.sqrt_div h.pos_M_U.le m_U, show 2 * (√M_U / √m_U) * ‖z - q‖ =
    (2 * √M_U * ‖z - q‖) / √m_U by ring, le_div_iff₀' hsp]
  exact hm

/-- Under `StandingAssumptions`, the $k$-step Picard displacement $(T_\theta)^k(z) - z$ in the
dynamic $G_\theta$-norm is bounded by $k \|\delta_\theta(z)\|_{G_\theta}$ for every $\theta \in U$
and $k \in \mathbb{N}$. -/
theorem StandingAssumptions.metricNorm_iterate_sub_le {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (z : H) (k : ℕ) :
    metricNorm (G θ) ((T θ)^[k] z - z) ≤ (k : ℝ) * metricNorm (G θ) (residualMap T θ z) := by
  have hG := h.metric_op θ hθ
  have hT := h.metric_averaged θ hθ
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : metricNorm (G θ) (T θ ((T θ)^[k] z) - (T θ)^[k] z) ≤
        metricNorm (G θ) (residualMap T θ z) := by
      simpa only [Function.iterate_zero_apply, residualMap_apply] using
        antitone_metricNorm_displacement_iterate hG hT z (Nat.zero_le k)
    have hsplit : (T θ)^[k + 1] z - z =
        (T θ ((T θ)^[k] z) - (T θ)^[k] z) + ((T θ)^[k] z - z) := by
      rw [Function.iterate_succ_apply']; abel
    calc metricNorm (G θ) ((T θ)^[k + 1] z - z)
        ≤ metricNorm (G θ) (T θ ((T θ)^[k] z) - (T θ)^[k] z) +
            metricNorm (G θ) ((T θ)^[k] z - z) := by
          rw [hsplit]; exact metricNorm_add_le hG _ _
      _ ≤ metricNorm (G θ) (residualMap T θ z) +
            (k : ℝ) * metricNorm (G θ) (residualMap T θ z) := add_le_add hstep ih
      _ = ((k + 1 : ℕ) : ℝ) * metricNorm (G θ) (residualMap T θ z) := by push_cast; ring

end FixedPointsAndResidualBounds

/-! ### 2. Persistence Away from the Fixed-Point Set -/

section Persistence

/-- Number of Picard steps
$N_\varepsilon = \lfloor (1 - \beta)\sqrt{m_U / M_U}\,\rho_\varepsilon^{-1} \rfloor$
during which orbits initialized in a slow region remain at least a fixed fraction away from the
fixed-point set. -/
noncomputable def persistenceSteps (m_U M_U β : ℝ) (ρ : ℝ → ℝ) (ε : ℝ) : ℕ :=
  ⌊(1 - β) * √(m_U / M_U) * (ρ ε)⁻¹⌋₊

/-- Definitional equality for `persistenceSteps`. -/
theorem persistenceSteps_def (m_U M_U β : ℝ) (ρ : ℝ → ℝ) :
    persistenceSteps m_U M_U β ρ = fun ε ↦ ⌊(1 - β) * √(m_U / M_U) * (ρ ε)⁻¹⌋₊ := rfl

/-- Pointwise evaluation formula for `persistenceSteps`. -/
theorem persistenceSteps_apply (m_U M_U β : ℝ) (ρ : ℝ → ℝ) (ε : ℝ) :
    persistenceSteps m_U M_U β ρ ε = ⌊(1 - β) * √(m_U / M_U) * (ρ ε)⁻¹⌋₊ := rfl

section PersistenceStanding

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Along any slow region family under `StandingAssumptions` and `IsCenterFamily`, the persistence
horizon $N_\varepsilon$ diverges to $+\infty$ as $\varepsilon \downarrow 0$ for every
$\beta \in (0, 1)$. -/
theorem tendsto_persistenceSteps_atTop {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {S : ℝ → Set H} {β : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (hSR : IsSlowRegionFamily T θc S)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (persistenceSteps m_U M_U β (vanishingModulus T θc S)) (𝓝[>] (0 : ℝ)) atTop := by
  have hc_pos : 0 < (1 - β) * √(m_U / M_U) :=
    mul_pos (sub_pos.mpr hβ.2) (Real.sqrt_pos.mpr (div_pos hAss.pos_m_U hAss.pos_M_U))
  have hρ_nhdsGT : Tendsto (vanishingModulus T θc S) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hSR.tendsto_vanishingModulus, hSR.eventually_vanishingModulus_pos hAss hCenter⟩
  have hreal_atTop : Tendsto (fun ε ↦ (1 - β) * √(m_U / M_U) * (vanishingModulus T θc S ε)⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp hρ_nhdsGT)
  exact tendsto_atTop.mpr fun N ↦
    (tendsto_atTop.mp hreal_atTop (N : ℝ)).mono fun _ hε ↦ Nat.le_floor hε

/-- **Persistence away from the fixed-point set**: for any slow region family
$\{\mathcal{S}_\varepsilon\}$ of $\{\theta_\varepsilon^{\mathrm{c}}\}$ and any $\beta \in (0, 1)$,
eventually as $\varepsilon \downarrow 0$, every $z \in \mathcal{S}_\varepsilon$ and every step
$0 \le k \le N_\varepsilon$ satisfy
$\mathrm{dist}((T_{\theta_\varepsilon^{\mathrm{c}}})^k(z),
  \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))
\ge \sqrt{m_U / M_U}\,\beta\,\mathrm{dist}(z,
  \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$. -/
theorem infDist_iterate_ge_of_isSlowRegionFamily {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {S : ℝ → Set H} {β : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (hSR : IsSlowRegionFamily T θc S)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
      ∀ k ≤ persistenceSteps m_U M_U β (vanishingModulus T θc S) ε,
        √(m_U / M_U) * β * Metric.infDist z (fixedPoints (T (θc ε))) ≤
          Metric.infDist ((T (θc ε))^[k] z) (fixedPoints (T (θc ε))) := by
  filter_upwards [hCenter.eventually_mem, hSR.eventually_nonempty_disjoint,
    hSR.eventually_bddAbove, hSR.eventually_vanishingModulus_pos hAss hCenter] with
    ε ⟨hθU, hθK⟩ ⟨_, hdisj⟩ hbdd hρ_pos z hz k hk
  set V : Set H := fixedPoints (T (θc ε))
  have hG := hAss.metric_op (θc ε) hθU
  have hV_ne : V.Nonempty := (hAss.fix_nonempty_iff (θc ε) hθU).mpr hθK
  have hz_not_V : z ∉ V := hdisj.notMem_of_mem_left hz
  have hd_pos : 0 < Metric.infDist z V := hAss.infDist_fixedPoints_pos hθU hθK hz_not_V
  have hspM : 0 < √M_U := Real.sqrt_pos.mpr hAss.pos_M_U
  have htri : metricInfDist (G (θc ε)) z V ≤
      metricNorm (G (θc ε)) ((T (θc ε))^[k] z - z) +
        metricInfDist (G (θc ε)) ((T (θc ε))^[k] z) V := by
    have h1 := metricInfDist_triangle hG hV_ne z ((T (θc ε))^[k] z)
    rwa [show z - (T (θc ε))^[k] z = -((T (θc ε))^[k] z - z) by abel, metricNorm_neg] at h1
  have hiter_bd : metricNorm (G (θc ε)) ((T (θc ε))^[k] z - z) ≤
      (k : ℝ) * √M_U * ‖residualMap T (θc ε) z‖ := by
    calc metricNorm (G (θc ε)) ((T (θc ε))^[k] z - z)
        ≤ (k : ℝ) * metricNorm (G (θc ε)) (residualMap T (θc ε) z) :=
          hAss.metricNorm_iterate_sub_le hθU z k
      _ ≤ (k : ℝ) * (√M_U * ‖residualMap T (θc ε) z‖) :=
          mul_le_mul_of_nonneg_left (metricNorm_le_sqrt_upper_mul_norm hG _) (Nat.cast_nonneg k)
      _ = (k : ℝ) * √M_U * ‖residualMap T (θc ε) z‖ := by ring
  have hscale : √m_U * Metric.infDist z V ≤
      (k : ℝ) * √M_U * ‖residualMap T (θc ε) z‖ +
        √M_U * Metric.infDist ((T (θc ε))^[k] z) V :=
    (sqrt_lower_mul_infDist_le_metricInfDist hG hV_ne z).trans <|
      htri.trans (add_le_add hiter_bd (metricInfDist_le_sqrt_upper_mul_infDist hG hV_ne _))
  have hdiv : √(m_U / M_U) * Metric.infDist z V - (k : ℝ) * ‖residualMap T (θc ε) z‖ ≤
      Metric.infDist ((T (θc ε))^[k] z) V := by
    rw [Real.sqrt_div hAss.pos_m_U.le M_U]
    have hmul : √m_U / √M_U * Metric.infDist z V - (k : ℝ) * ‖residualMap T (θc ε) z‖ =
        (√m_U * Metric.infDist z V - (k : ℝ) * √M_U * ‖residualMap T (θc ε) z‖) / √M_U := by
      field_simp [hspM.ne']
    rw [hmul, div_le_iff₀ hspM]
    linarith
  have hres_bd : ‖residualMap T (θc ε) z‖ ≤ vanishingModulus T θc S ε * Metric.infDist z V :=
    norm_residualMap_le_vanishingModulus_mul_infDist hbdd hz hd_pos
  have hk_real : (k : ℝ) ≤
      (1 - β) * √(m_U / M_U) * (vanishingModulus T θc S ε)⁻¹ := by
    have hnn : 0 ≤ (1 - β) * √(m_U / M_U) * (vanishingModulus T θc S ε)⁻¹ :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hβ.2).le (Real.sqrt_nonneg _))
        (inv_nonneg.mpr hρ_pos.le)
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hnn)
  have hkρ : (k : ℝ) * vanishingModulus T θc S ε ≤ (1 - β) * √(m_U / M_U) := by
    have hmul := mul_le_mul_of_nonneg_right hk_real hρ_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hρ_pos.ne', mul_one] at hmul
  have hstep1 : (√(m_U / M_U) - (k : ℝ) * vanishingModulus T θc S ε) * Metric.infDist z V ≤
      √(m_U / M_U) * Metric.infDist z V - (k : ℝ) * ‖residualMap T (θc ε) z‖ := by
    have hmul := mul_le_mul_of_nonneg_left hres_bd (Nat.cast_nonneg k)
    linarith
  have hstep2 : √(m_U / M_U) * β * Metric.infDist z V ≤
      (√(m_U / M_U) - (k : ℝ) * vanishingModulus T θc S ε) * Metric.infDist z V := by
    refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
    linarith [hβ.1]
  exact hstep2.trans (hstep1.trans hdiv)

end PersistenceStanding

end Persistence

/-! ### 3. Finite Unions of Slow Region Families and Countable Non-Extension -/

section FiniteUnionsAndCountableCounterexample

section FiniteUnions

variable {D H ι : Type*} [NormedAddCommGroup H]

/-- Compatibility of `srRatioSet` with arbitrary indexed unions of state sets. -/
theorem srRatioSet_iUnion (T : D → H → H) (θ : D) (S : ι → Set H) :
    srRatioSet T θ (⋃ i : ι, S i) = ⋃ i : ι, srRatioSet T θ (S i) := by
  simp only [srRatioSet_def, image_iUnion]

/-- **Vanishing modulus of a nonempty finite union**: if each $\{\mathcal{S}_\varepsilon^i\}$
($i \in \iota$) is a slow region family for $\{\theta_\varepsilon^{\mathrm{c}}\}$ over a nonempty
finite index type $\iota$, then eventually as $\varepsilon \downarrow 0$ the vanishing modulus of
$\bigcup_i \mathcal{S}_\varepsilon^i$ equals $\sup_i \rho_\varepsilon^i$. -/
theorem vanishingModulus_iUnion_eq_ciSup [Finite ι] [Nonempty ι]
    {T : D → H → H} {θc : ℝ → D} {S : ι → ℝ → Set H}
    (hSR : ∀ i : ι, IsSlowRegionFamily T θc (S i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      vanishingModulus T θc (fun ε ↦ ⋃ i : ι, S i ε) ε =
        ⨆ i : ι, vanishingModulus T θc (S i) ε := by
  have hev_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i : ι, (S i ε).Nonempty ∧ Disjoint (S i ε) (fixedPoints (T (θc ε))) :=
    Filter.eventually_all.mpr fun i ↦ (hSR i).eventually_nonempty_disjoint
  have hev_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι, BddAbove (srRatioSet T (θc ε) (S i ε)) :=
    Filter.eventually_all.mpr fun i ↦ (hSR i).eventually_bddAbove
  filter_upwards [hev_ne, hev_bdd] with ε hne hbdd
  have hrange_bdd : BddAbove (Set.range fun i : ι ↦ vanishingModulus T θc (S i) ε) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hunion_ne : (srRatioSet T (θc ε) (⋃ i : ι, S i ε)).Nonempty := by
    let i₀ : ι := Classical.arbitrary ι
    rw [srRatioSet_def]
    exact ((hne i₀).1.mono (subset_iUnion (fun i ↦ S i ε) i₀)).image _
  have hunion_le : ∀ r ∈ srRatioSet T (θc ε) (⋃ i : ι, S i ε),
      r ≤ ⨆ i : ι, vanishingModulus T θc (S i) ε := by
    rw [srRatioSet_iUnion]
    intro r hr
    obtain ⟨i, hri⟩ := mem_iUnion.mp hr
    have hri' : r ≤ vanishingModulus T θc (S i) ε := by
      rw [vanishingModulus_apply]; exact le_csSup (hbdd i) hri
    exact hri'.trans (le_ciSup (f := fun j : ι ↦ vanishingModulus T θc (S j) ε) hrange_bdd i)
  rw [vanishingModulus_apply]
  refine le_antisymm (csSup_le hunion_ne hunion_le) ?_
  refine ciSup_le fun i ↦ ?_
  rw [vanishingModulus_apply]
  have hi_ne : (srRatioSet T (θc ε) (S i ε)).Nonempty := by
    rw [srRatioSet_def]; exact (hne i).1.image _
  have hi_sub : srRatioSet T (θc ε) (S i ε) ⊆ srRatioSet T (θc ε) (⋃ j : ι, S j ε) := by
    rw [srRatioSet_iUnion]
    exact subset_iUnion (fun j : ι ↦ srRatioSet T (θc ε) (S j ε)) i
  exact csSup_le_csSup ⟨_, hunion_le⟩ hi_ne hi_sub

/-- **Closure of slow region families under nonempty finite unions**: if each
$\{\mathcal{S}_\varepsilon^i\}$ ($i \in \iota$) is a slow region family for
$\{\theta_\varepsilon^{\mathrm{c}}\}$ over a nonempty finite index type $\iota$, then
$\{\bigcup_{i \in \iota} \mathcal{S}_\varepsilon^i\}$ is also a slow region family for
$\{\theta_\varepsilon^{\mathrm{c}}\}$. -/
theorem isSlowRegionFamily_iUnion [Finite ι] [Nonempty ι]
    {T : D → H → H} {θc : ℝ → D} {S : ι → ℝ → Set H}
    (hSR : ∀ i : ι, IsSlowRegionFamily T θc (S i)) :
    IsSlowRegionFamily T θc (fun ε ↦ ⋃ i : ι, S i ε) := by
  have hev_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i : ι, (S i ε).Nonempty ∧ Disjoint (S i ε) (fixedPoints (T (θc ε))) :=
    Filter.eventually_all.mpr fun i ↦ (hSR i).eventually_nonempty_disjoint
  have hev_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι, BddAbove (srRatioSet T (θc ε) (S i ε)) :=
    Filter.eventually_all.mpr fun i ↦ (hSR i).eventually_bddAbove
  refine ⟨hev_ne.mono fun ε h ↦ ?_, hev_bdd.mono fun ε hbdd ↦ ?_, ?_⟩
  · let i₀ : ι := Classical.arbitrary ι
    exact ⟨(h i₀).1.mono (subset_iUnion (fun i ↦ S i ε) i₀),
      Set.disjoint_iUnion_left.mpr fun i ↦ (h i).2⟩
  · have hrange_bdd : BddAbove (Set.range fun j : ι ↦ vanishingModulus T θc (S j) ε) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine ⟨⨆ i : ι, vanishingModulus T θc (S i) ε, ?_⟩
    rw [srRatioSet_iUnion]
    intro r hr
    obtain ⟨i, hri⟩ := mem_iUnion.mp hr
    have hri' : r ≤ vanishingModulus T θc (S i) ε := by
      rw [vanishingModulus_apply]; exact le_csSup (hbdd i) hri
    exact hri'.trans (le_ciSup (f := fun j : ι ↦ vanishingModulus T θc (S j) ε) hrange_bdd i)
  · have htend_sup : Tendsto (fun ε ↦ ⨆ i : ι, vanishingModulus T θc (S i) ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun ε ↦ ?_, fun b hb ↦ ?_⟩
      · let i₀ : ι := Classical.arbitrary ι
        have hrange_bdd : BddAbove (Set.range fun j : ι ↦ vanishingModulus T θc (S j) ε) :=
          Set.Finite.bddAbove (Set.finite_range _)
        exact ha.trans_le ((vanishingModulus_nonneg T θc (S i₀) ε).trans
          (le_ciSup (f := fun j : ι ↦ vanishingModulus T θc (S j) ε) hrange_bdd i₀))
      · have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι, vanishingModulus T θc (S i) ε < b / 2 :=
          Filter.eventually_all.mpr fun i ↦
            (tendsto_order.mp (hSR i).tendsto_vanishingModulus).2 (b / 2) (half_pos hb)
        exact hall.mono fun ε hε ↦ (ciSup_le fun i ↦ (hε i).le).trans_lt (half_lt_self hb)
    exact htend_sup.congr' (Filter.EventuallyEq.symm (vanishingModulus_iUnion_eq_ciSup hSR))

/-- Explicit `[r]` interval formulation ($r \ge 2$) of finite-union closure for slow region
families over $i \in \{1, \dots, r\}$. -/
theorem isSlowRegionFamily_biUnion_Icc {T : D → H → H} {θc : ℝ → D} {S : ℕ → ℝ → Set H}
    {r : ℕ} (hr : 2 ≤ r) (hSR : ∀ i ∈ Finset.Icc 1 r, IsSlowRegionFamily T θc (S i)) :
    IsSlowRegionFamily T θc (fun ε ↦ ⋃ i ∈ Finset.Icc 1 r, S i ε) := by
  have : Nonempty {i : ℕ // i ∈ Finset.Icc 1 r} :=
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_of_lt hr⟩⟩⟩
  have h := isSlowRegionFamily_iUnion (ι := {i : ℕ // i ∈ Finset.Icc 1 r})
    (S := fun i ↦ S i.1) fun i ↦ hSR i.1 i.2
  have hunion : (fun ε ↦ ⋃ i ∈ Finset.Icc 1 r, S i ε) =
      fun ε ↦ ⋃ i : {i : ℕ // i ∈ Finset.Icc 1 r}, S i.1 ε := by
    funext ε; ext z; simp only [mem_iUnion, Subtype.exists, exists_prop]
  rwa [hunion]

/-- Explicit `[r]` interval formulation ($r \ge 2$) of the exact vanishing-modulus maximum
$\rho_\varepsilon = \max_{i \in \{1, \dots, r\}} \rho_\varepsilon^i$ over a finite union of slow
region families. -/
theorem vanishingModulus_biUnion_Icc_eq_sup' {T : D → H → H} {θc : ℝ → D} {S : ℕ → ℝ → Set H}
    {r : ℕ} (hr : 2 ≤ r) (hSR : ∀ i ∈ Finset.Icc 1 r, IsSlowRegionFamily T θc (S i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      vanishingModulus T θc (fun ε ↦ ⋃ i ∈ Finset.Icc 1 r, S i ε) ε =
        (Finset.Icc 1 r).sup'
          (Finset.nonempty_Icc.mpr (Nat.one_le_of_lt hr))
          (fun i ↦ vanishingModulus T θc (S i) ε) := by
  have hne : (Finset.Icc 1 r).Nonempty := Finset.nonempty_Icc.mpr (Nat.one_le_of_lt hr)
  have : Nonempty {i : ℕ // i ∈ Finset.Icc 1 r} := hne.coe_sort
  filter_upwards [vanishingModulus_iUnion_eq_ciSup
    (ι := {i : ℕ // i ∈ Finset.Icc 1 r}) (S := fun i ↦ S i.1) (fun i ↦ hSR i.1 i.2)] with ε hε
  have hunion : (fun ε' ↦ ⋃ i ∈ Finset.Icc 1 r, S i ε') =
      fun ε' ↦ ⋃ i : {i : ℕ // i ∈ Finset.Icc 1 r}, S i.1 ε' := by
    funext ε'; ext z; simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [hunion, hε]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ vanishingModulus T θc (S j) ε) i.2
  · have hrange_bdd : BddAbove
        (Set.range fun j : {j : ℕ // j ∈ Finset.Icc 1 r} ↦ vanishingModulus T θc (S j.1) ε) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine Finset.sup'_le hne _ fun i hi ↦ ?_
    exact le_ciSup
      (f := fun j : {j : ℕ // j ∈ Finset.Icc 1 r} ↦ vanishingModulus T θc (S j.1) ε)
      hrange_bdd ⟨i, hi⟩

end FiniteUnions

section CountableCounterexample

/-- For every $i \in \mathbb{N}$, the fractional-power modulus
$\varepsilon \mapsto \varepsilon^{1 / (i + 1)}$ tends to $0$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_rpow_one_div_succ_nhdsGT_zero (i : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε ^ (1 / ((i + 1 : ℕ) : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <|
    tendsto_id.rpow_const_nhds_zero (one_div_pos.mpr (by positivity))

/-- On $(0, 1)$, the countable supremum $\sup_{i \in \mathbb{N}} \varepsilon^{1 / (i + 1)}$ is
identically equal to $1$. -/
theorem iSup_rpow_one_div_succ_eq_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (⨆ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ))) = 1 := by
  have hle_one : ∀ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ)) ≤ 1 := fun i ↦
    Real.rpow_le_one hε.1.le hε.2.le (one_div_nonneg.mpr (by positivity))
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ ε ^ (1 / ((i + 1 : ℕ) : ℝ))) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact hle_one i⟩
  refine le_antisymm (ciSup_le hle_one) ?_
  have hexp_zero : Tendsto (fun i : ℕ ↦ 1 / ((i + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ ↦ (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr fun i ↦ by
      dsimp only [Function.comp_def]; push_cast; rw [one_div]
  have hrpow_one : Tendsto (fun i : ℕ ↦ ε ^ (1 / ((i + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow (a := ε) (b := 0) hε.1.ne').tendsto.comp hexp_zero
    rwa [Real.rpow_zero] at h
  exact le_of_tendsto hrpow_one (Eventually.of_forall fun i ↦ le_ciSup hbdd i)

/-- **Failure of countable supremum vanishing**: the family
$\rho_i(\varepsilon) = \varepsilon^{1 / (i + 1)}$ ($i \in \mathbb{N}$) satisfies
$\rho_i(\varepsilon) \to 0$ as $\varepsilon \downarrow 0$ for each individual $i$, whereas
$\sup_i \rho_i(\varepsilon) = 1$ for all $\varepsilon \in (0, 1)$, so
$\sup_i \rho_i(\varepsilon) \not\to 0$ as $\varepsilon \downarrow 0$. -/
theorem exists_countable_moduli_not_tendsto_iSup_zero :
    (∀ i : ℕ, Tendsto (fun ε : ℝ ↦ ε ^ (1 / ((i + 1 : ℕ) : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, (⨆ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ))) = 1) ∧
      ¬ Tendsto (fun ε : ℝ ↦ ⨆ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨tendsto_rpow_one_div_succ_nhdsGT_zero, fun _ hε ↦ iSup_rpow_one_div_succ_eq_one hε, ?_⟩
  intro htend0
  have heq1 : (fun ε : ℝ ↦ ⨆ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦
      iSup_rpow_one_div_succ_eq_one hε
  have htend1 : Tendsto (fun ε : ℝ ↦ ⨆ i : ℕ, ε ^ (1 / ((i + 1 : ℕ) : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' heq1.symm
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

end CountableCounterexample

end FiniteUnionsAndCountableCounterexample

/-! ### 4. Metric Thickening of Slow Region Families -/

section Thickening

/-- Relative-distance thickening $\tilde{\mathcal{S}}_\varepsilon = \{z \in H \mid \exists q \in
\mathcal{S}_\varepsilon,\ \|z - q\| \le a_\varepsilon \,
\mathrm{dist}(q, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))\}$ of a state-set family
$\{\mathcal{S}_\varepsilon\}$. -/
def thickenedRegion {D H : Type*} [NormedAddCommGroup H]
    (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) (a : ℝ → ℝ) (ε : ℝ) : Set H :=
  {z : H | ∃ q ∈ S ε, ‖z - q‖ ≤ a ε * Metric.infDist q (fixedPoints (T (θc ε)))}

/-- Definitional equality for `thickenedRegion`. -/
theorem thickenedRegion_def {D H : Type*} [NormedAddCommGroup H]
    (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) (a : ℝ → ℝ) (ε : ℝ) :
    thickenedRegion T θc S a ε =
      {z : H | ∃ q ∈ S ε, ‖z - q‖ ≤ a ε * Metric.infDist q (fixedPoints (T (θc ε)))} := rfl

/-- Membership characterization for `thickenedRegion`. -/
@[simp, grind =]
theorem mem_thickenedRegion_iff {D H : Type*} [NormedAddCommGroup H]
    {T : D → H → H} {θc : ℝ → D} {S : ℝ → Set H} {a : ℝ → ℝ} {ε : ℝ} {z : H} :
    z ∈ thickenedRegion T θc S a ε ↔
      ∃ q ∈ S ε, ‖z - q‖ ≤ a ε * Metric.infDist q (fixedPoints (T (θc ε))) := Iff.rfl

/-- Whenever $a_\varepsilon \ge 0$, the base set $\mathcal{S}_\varepsilon$ is contained in
`thickenedRegion T θc S a ε`. -/
theorem subset_thickenedRegion {D H : Type*} [NormedAddCommGroup H]
    {T : D → H → H} {θc : ℝ → D} {S : ℝ → Set H} {a : ℝ → ℝ} {ε : ℝ} (ha : 0 ≤ a ε) :
    S ε ⊆ thickenedRegion T θc S a ε := fun z hz ↦
  ⟨z, hz, by simp [mul_nonneg ha Metric.infDist_nonneg]⟩

section ThickeningStanding

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Stability of slow region families under relative-distance thickening**: if
$\{\mathcal{S}_\varepsilon\}$ is a slow region family of $\{\theta_\varepsilon^{\mathrm{c}}\}$ and
$0 \le a_\varepsilon < 1$ with $a_\varepsilon \to 0$ as $\varepsilon \downarrow 0$, then
`thickenedRegion T θc S a` is also a slow region family of $\{\theta_\varepsilon^{\mathrm{c}}\}$
with vanishing modulus bounded eventually by
$(\rho_\varepsilon + 2\sqrt{M_U / m_U}\,a_\varepsilon) / (1 - a_\varepsilon)$. -/
theorem isSlowRegionFamily_thickenedRegion {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {S : ℝ → Set H} {a : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (hSR : IsSlowRegionFamily T θc S)
    (ha_bounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ a ε ∧ a ε < 1)
    (ha_tendsto : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsSlowRegionFamily T θc (thickenedRegion T θc S a) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        vanishingModulus T θc (thickenedRegion T θc S a) ε ≤
          (vanishingModulus T θc S ε + 2 * √(M_U / m_U) * a ε) / (1 - a ε) := by
  let ρ_hat : ℝ → ℝ := fun ε ↦
    (vanishingModulus T θc S ε + 2 * √(M_U / m_U) * a ε) / (1 - a ε)
  have hdist_lower : ∀ {ε : ℝ}, θc ε ∈ U → θc ε ∈ kktDomain K →
      Disjoint (S ε) (fixedPoints (T (θc ε))) → a ε < 1 →
      ∀ {q z : H}, q ∈ S ε → ‖z - q‖ ≤ a ε * Metric.infDist q (fixedPoints (T (θc ε))) →
        0 < Metric.infDist q (fixedPoints (T (θc ε))) ∧
          (1 - a ε) * Metric.infDist q (fixedPoints (T (θc ε))) ≤
            Metric.infDist z (fixedPoints (T (θc ε))) := by
    intro ε hθU hθK hdisj ha1 q z hq hzq
    have hdq : 0 < Metric.infDist q (fixedPoints (T (θc ε))) :=
      hAss.infDist_fixedPoints_pos hθU hθK (hdisj.notMem_of_mem_left hq)
    have hlip :=
      Metric.infDist_le_infDist_add_dist (x := q) (y := z) (s := fixedPoints (T (θc ε)))
    rw [dist_comm, dist_eq_norm] at hlip
    exact ⟨hdq, by linarith⟩
  have hS_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (thickenedRegion T θc S a ε).Nonempty ∧
        Disjoint (thickenedRegion T θc S a ε) (fixedPoints (T (θc ε))) := by
    filter_upwards [hCenter.eventually_mem, hSR.eventually_nonempty_disjoint, ha_bounds] with
      ε ⟨hθU, hθK⟩ ⟨hne, hdisj⟩ ⟨ha0, ha1⟩
    refine ⟨hne.mono (subset_thickenedRegion ha0), Set.disjoint_left.mpr fun z hz hzV ↦ ?_⟩
    obtain ⟨q, hq, hzq⟩ := hz
    obtain ⟨hdq, hdz⟩ := hdist_lower hθU hθK hdisj ha1 hq hzq
    have hpos : 0 < Metric.infDist z (fixedPoints (T (θc ε))) :=
      (mul_pos (sub_pos.mpr ha1) hdq).trans_le hdz
    exact hpos.ne' (Metric.infDist_zero_of_mem hzV)
  have hρ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ_hat ε := by
    filter_upwards [ha_bounds] with ε ⟨ha0, ha1⟩
    exact div_nonneg (add_nonneg (vanishingModulus_nonneg T θc S ε)
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ha0)) (sub_pos.mpr ha1).le
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ thickenedRegion T θc S a ε,
      ‖residualMap T (θc ε) z‖ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) := by
    filter_upwards [hCenter.eventually_mem, hSR.eventually_nonempty_disjoint,
      hSR.eventually_bddAbove, ha_bounds] with ε ⟨hθU, hθK⟩ ⟨_, hdisj⟩ hbdd ⟨ha0, ha1⟩ z hz
    obtain ⟨q, hq, hzq⟩ := hz
    obtain ⟨hdq, hdz⟩ := hdist_lower hθU hθK hdisj ha1 hq hzq
    have h1a : 0 < 1 - a ε := sub_pos.mpr ha1
    have hnum_nn : 0 ≤ vanishingModulus T θc S ε + 2 * √(M_U / m_U) * a ε :=
      add_nonneg (vanishingModulus_nonneg T θc S ε)
        (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ha0)
    calc ‖residualMap T (θc ε) z‖
        ≤ ‖residualMap T (θc ε) q‖ + ‖residualMap T (θc ε) z - residualMap T (θc ε) q‖ := by
          simpa only [add_sub_cancel] using
            norm_add_le (residualMap T (θc ε) q) (residualMap T (θc ε) z - residualMap T (θc ε) q)
      _ ≤ vanishingModulus T θc S ε * Metric.infDist q (fixedPoints (T (θc ε))) +
            2 * √(M_U / m_U) * (a ε * Metric.infDist q (fixedPoints (T (θc ε)))) :=
          add_le_add (norm_residualMap_le_vanishingModulus_mul_infDist hbdd hq hdq)
            ((hAss.norm_residualMap_lipschitz hθU z q).trans
              (mul_le_mul_of_nonneg_left hzq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))
      _ = (ρ_hat ε) * ((1 - a ε) * Metric.infDist q (fixedPoints (T (θc ε)))) := by
          dsimp only [ρ_hat]; field_simp [h1a.ne']
      _ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) :=
          mul_le_mul_of_nonneg_left hdz (div_nonneg hnum_nn h1a.le)
  have htend : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun ε ↦ vanishingModulus T θc S ε + 2 * √(M_U / m_U) * a ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hSR.tendsto_vanishingModulus.add (ha_tendsto.const_mul (2 * √(M_U / m_U)))
    have hden : Tendsto (fun ε ↦ 1 - a ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ha_tendsto
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  exact isSlowRegionFamily_of_majorant hS_ev hρ_nonneg hbound htend

end ThickeningStanding

end Thickening

/-! ### 5. Intended-Domain Conic-LP Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete 1D nonnegative-orthant conic-LP witness ($\min_{x \ge 0} c x$ with $1/2$-averaged
projected-gradient update $T_\theta(z) = \tfrac{1}{2} z + \tfrac{1}{2}\max(0, z - c)$) jointly
inhabiting `StandingAssumptions`, `IsCenterFamily`, and `IsSlowRegionFamily` with positive
vanishing modulus $\rho_\varepsilon = \varepsilon / 2 \to 0$. -/
theorem exists_conicLP_slowRegionFamily_witness :
    ∃ (U : Set (ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (T : ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ → ℝ)
      (G : ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ →L[ℝ] ℝ)
      (α : ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) → ℝ)
      (θbar : ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (θc : ℝ → ConicLPParam (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (S : ℝ → Set ℝ),
      StandingAssumptions (ProperCone.nonnegOrthant (Fin 1)) U T G α 1 1 (fun _ ↦ 1 / 2) ∧
      IsCenterFamily (ProperCone.nonnegOrthant (Fin 1)) U θbar θc ∧
      IsSlowRegionFamily T θc S := by
  let E := EuclideanSpace ℝ (Fin 1)
  let K : ProperCone ℝ E := ProperCone.nonnegOrthant (Fin 1)
  let U : Set (ConicLPParam E E) :=
    {θ | θ.op = 0 ∧ θ.rhs = 0 ∧ 0 ≤ θ.cost.ofLp 0}
  let T : ConicLPParam E E → ℝ → ℝ :=
    fun θ z ↦ (1 / 2 : ℝ) * z + (1 / 2 : ℝ) * max 0 (z - θ.cost.ofLp 0)
  let G : ConicLPParam E E → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let α : ConicLPParam E E → ℝ := fun _ ↦ 1 / 2
  let θbar : ConicLPParam E E := 0
  let θc : ℝ → ConicLPParam E E :=
    fun ε ↦ ⟨0, 0, EuclideanSpace.single 0 (max ε 0)⟩
  let S : ℝ → Set ℝ := fun _ ↦ {1}
  have hmetricNorm_id : ∀ x : ℝ, metricNorm (ContinuousLinearMap.id ℝ ℝ) x = |x| := fun x ↦ by
    rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]
  have hmax_lip : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, *] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hK_kkt : ∀ θ ∈ U, θ ∈ kktDomain K := by
    rintro θ ⟨hop, hrhs, hcost⟩
    refine ⟨(0, 0, θ.cost), ?_⟩
    rw [mem_kktSet_iff, isKKTPoint_iff, hop, hrhs,
      (ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq]
    refine ⟨by simp, by simp, by simp, K.zero_mem, ?_⟩
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i; exact hcost
  have hAss : StandingAssumptions K U T G α 1 1 (fun _ ↦ 1 / 2) := by
    refine
      { fix_nonempty_iff := fun θ hθ ↦ ⟨fun _ ↦ hK_kkt θ hθ, fun _ ↦ ⟨0, ?_⟩⟩
        metric_averaged := fun θ _ ↦ ?_
        pos_m_U := zero_lt_one
        le_metric_bounds := le_rfl
        metric_op := fun _ _ ↦ isMetricOperator_id
        affine_modulus := ⟨1 / 2, by positivity, 0, le_rfl, fun _ ↦ by ring⟩
        param_lipschitz := fun θ _ θ' _ z ↦ ?_ }
    · rw [Function.mem_fixedPoints_iff]; dsimp only [T]
      have hle : (0 : ℝ) - θ.cost.ofLp 0 ≤ 0 := by linarith [hθ.2.2]
      rw [max_eq_left hle]; ring
    · refine ⟨⟨by norm_num, by norm_num⟩, fun z ↦ max 0 (z - θ.cost.ofLp 0), fun x y ↦ ?_,
        fun x ↦ ?_⟩
      · dsimp only [G]; rw [hmetricNorm_id, hmetricNorm_id]
        exact (hmax_lip (x - θ.cost.ofLp 0) (y - θ.cost.ofLp 0)).trans_eq (by congr 1; ring)
      · dsimp only [T, α]; simp only [smul_eq_mul]; ring
    · dsimp only [T]
      have hdiff : ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) * max 0 (z - θ.cost.ofLp 0)) -
          ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) * max 0 (z - θ'.cost.ofLp 0)) =
          (1 / 2 : ℝ) * (max 0 (z - θ.cost.ofLp 0) - max 0 (z - θ'.cost.ofLp 0)) := by ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hmax : |max (0 : ℝ) (z - θ.cost.ofLp 0) - max (0 : ℝ) (z - θ'.cost.ofLp 0)| ≤
          |θ.cost.ofLp 0 - θ'.cost.ofLp 0| :=
        (hmax_lip _ _).trans_eq (by rw [← abs_neg]; congr 1; ring)
      have hcoord : |θ.cost.ofLp 0 - θ'.cost.ofLp 0| ≤ ‖θ.cost - θ'.cost‖ := by
        have hsub_lp : θ.cost.ofLp 0 - θ'.cost.ofLp 0 = (θ.cost - θ'.cost).ofLp 0 := rfl
        rw [hsub_lp, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (θ.cost - θ'.cost) (0 : Fin 1)
      exact mul_le_mul_of_nonneg_left
        (hmax.trans (hcoord.trans (ConicLPParam.norm_cost_le_norm (θ - θ')))) (by norm_num)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hθc_tend : Tendsto θc (𝓝[>] (0 : ℝ)) (𝓝 θbar) := by
    rw [ConicLPParam.tendsto_iff]
    refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    have hmax0 : Tendsto (fun ε : ℝ ↦ max ε (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hid.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
        (max_eq_left hε.le).symm)
    let e : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hcont : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
      have heq : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) = fun r : ℝ ↦ r • e := by
        funext r; apply PiLp.ext; intro i; fin_cases i
        change (EuclideanSpace.single (0 : Fin 1) r).ofLp 0 = r * e.ofLp 0
        simp [e]
      rw [heq]; exact continuous_id.smul continuous_const
    have he0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = (0 : E) := by
      apply PiLp.ext; intro i; fin_cases i; simp
    have hcomp : Tendsto (fun ε : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (max ε 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (EuclideanSpace.single (0 : Fin 1) (0 : ℝ))) :=
      (hcont.tendsto (0 : ℝ)).comp hmax0
    rw [he0] at hcomp
    exact hcomp
  have hθc_U : ∀ ε : ℝ, θc ε ∈ U := fun ε ↦ ⟨rfl, rfl, by simp [θc]⟩
  have hCenter : IsCenterFamily K U θbar θc :=
    { mem_limit := ⟨rfl, rfl, by simp [θbar]⟩
      mem_closure_kkt := subset_closure (hK_kkt θbar ⟨rfl, rfl, by simp [θbar]⟩)
      eventually_mem := Eventually.of_forall fun ε ↦ ⟨hθc_U ε, hK_kkt (θc ε) (hθc_U ε)⟩
      tendsto_limit := hθc_tend }
  have hfix_ε : ∀ {ε : ℝ}, 0 < ε → fixedPoints (T (θc ε)) = {0} := by
    intro ε hε; ext z; simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff]
    have hc : (θc ε).cost.ofLp 0 = ε := by simp [θc, max_eq_left hε.le]
    dsimp only [T]; rw [hc]
    constructor
    · intro hz
      have hz' : max 0 (z - ε) = z := by linarith
      rcases le_or_gt (z - ε) 0 with hle | hgt
      · rw [max_eq_left hle] at hz'; exact hz'.symm
      · rw [max_eq_right hgt.le] at hz'; linarith
    · rintro rfl; rw [max_eq_left (by linarith : (0 : ℝ) - ε ≤ 0)]; ring
  have hSR_pair : IsSlowRegionFamily T θc S ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), vanishingModulus T θc S ε ≤ ε / 2 := by
    refine isSlowRegionFamily_of_majorant (ρ_hat := fun ε ↦ ε / 2) ?_ ?_ ?_ ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
      rw [hfix_ε hε]
      exact ⟨Set.singleton_nonempty 1, Set.disjoint_singleton.mpr one_ne_zero⟩
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by positivity
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε ⟨hε0, hε1⟩ z hz ↦ ?_
      rw [Set.mem_singleton_iff.mp hz, hfix_ε hε0, Metric.infDist_singleton, Real.dist_eq,
        sub_zero, abs_one, mul_one, residualMap_apply]
      have hc : (θc ε).cost.ofLp 0 = ε := by simp [θc, max_eq_left hε0.le]
      dsimp only [T]; rw [hc, max_eq_right (by linarith : 0 ≤ 1 - ε), Real.norm_eq_abs]
      rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * (1 - ε) - 1 = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε0)]
    · simpa only [zero_div] using hid.div_const 2
  exact ⟨U, T, G, α, θbar, θc, S, hAss, hCenter, hSR_pair.1⟩

end NonVacuityWitness

end Papers.arxiv_2609_09449
