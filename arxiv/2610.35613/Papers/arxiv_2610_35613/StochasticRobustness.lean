module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2610_35613.SlidingSurface

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Robustness, Filippov Reaching, and High-Probability Stabilization

This module formalizes the stochastic robustness analysis of the Unified Flexible Terminal
Sliding-Mode Controller (UFT-SMC) under random matched perturbations from
`paper.tex` (arXiv:2610.35613v1, Section 4) under standard Lean
axioms:

1. **Residual perturbation term, Filippov reaching inclusion, and global pathwise existence**:
   `UftSmcParams.residualTerm`, `UftSmcParams.stochasticSlidingRHS`, two-selector Minkowski
   equivalence, zero-inclusion criterion on $\{s_i = 0\}$, and global forward Filippov existence
   (`UftSmcParams.exists_stochasticSliding_trajectory`).
2. **Almost-sure bounded disturbances, robustness margin, and hitting time**:
   `UftSmcParams.robustnessMargin`, `channelHittingTime`, `IsAlmostSureBoundedDisturbance`, and
   `isAlmostSureBoundedDisturbance_iff_ae`.
3. **Pathwise and almost-sure finite-time reaching**: `UftSmcParams.pathwise_finite_time_reaching`,
   `UftSmcParams.almost_sure_channel_finite_time_reaching`, and
   `UftSmcParams.almost_sure_finite_time_reaching`.
4. **Almost-sure total state stabilization**: `UftSmcParams.pathwise_total_state_stabilization`,
   `UftSmcParams.almost_sure_total_state_stabilization`, and
   `UftSmcParams.almost_sure_state_origin_stabilization`.
5. **High-probability disturbance bounds and concrete stochastic witnesses**:
   `UftSmcParams.detReachingBound`, `sSup_ennreal_image_abs_le_iff`, `csSup_image_abs_le_iff`,
   `UftSmcParams.pathwise_finite_time_reaching_on_Icc`,
   `UftSmcParams.prob_hitting_time_le_of_high_prob_disturbance`,
   `UftSmcParams.prob_hitting_time_le_of_high_prob_disturbance_ennreal`,
   `sectionSix_almost_sure_reaching_witness`, and `sectionSix_high_prob_reaching_witness`.

## Main declarations

- `UftSmcParams.residualTerm`, `UftSmcParams.stochasticSlidingRHS`,
  `UftSmcParams.stochasticSlidingRHS_eq_two_selector`,
  `UftSmcParams.exists_stochasticSliding_trajectory`
- `UftSmcParams.robustnessMargin`, `channelHittingTime`, `IsAlmostSureBoundedDisturbance`,
  `isAlmostSureBoundedDisturbance_iff_ae`
- `UftSmcParams.pathwise_finite_time_reaching`, `UftSmcParams.almost_sure_finite_time_reaching`,
  `UftSmcParams.almost_sure_total_state_stabilization`,
  `UftSmcParams.prob_hitting_time_le_of_high_prob_disturbance`,
  `sectionSix_almost_sure_reaching_witness`, `sectionSix_high_prob_reaching_witness`

## Source correspondence

- Section 4 preamble (`\eqref{eq:residual_term}`, `\eqref{eq:stochastic_sliding_dynamics}`):
  `residualTerm`, `abs_residualTerm_le`, `stochasticSlidingRHS`,
  `stochasticSlidingRHS_eq_two_selector`, `exists_stochasticSliding_trajectory`.
- Section 4.1 (`\label{ass:2}`, `\eqref{eq:as_stochastic_bound}`): `robustnessMargin`,
  `IsAlmostSureBoundedDisturbance`, `isAlmostSureBoundedDisturbance_iff_ae`.
- Section 4.2 (`\label{thm:3}`, `\eqref{eq:hitting_time}`, `\eqref{eq:stochastic_settling_time}`,
  `\eqref{eq:Vdot_final}`, `\eqref{eq:filippov_at_zero}`): `channelHittingTime`,
  `stochasticSlidingRHS_at_zero`, `zero_mem_stochasticSlidingRHS_at_zero`,
  `pathwise_finite_time_reaching`, `almost_sure_finite_time_reaching`.
- Section 4.3: `pathwise_total_state_stabilization`, `almost_sure_total_state_stabilization`,
  `almost_sure_state_origin_stabilization`.
- Section 4.4 (`\eqref{eq:high_prob_bound}`): `detReachingBound`,
  `sSup_ennreal_image_abs_le_iff`, `csSup_image_abs_le_iff`,
  `prob_hitting_time_le_of_high_prob_disturbance`,
  `prob_hitting_time_le_of_high_prob_disturbance_ennreal`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_35613

/-! ## 1. Residual Term, Perturbed Filippov Sliding Inclusion, and Global Pathwise Existence -/

/-- Helper: Borel measurability of `ODE.scalarSgn`. -/
private theorem measurable_scalarSgn' : Measurable ODE.scalarSgn := by
  rw [funext ODE.scalarSgn_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

namespace UftSmcParams

/-- Matched closed-loop residual term
$(\mathrm{sgn}(x_i) + \mu_i)(g_i + \eta_i + \Delta u_i)$ entering the sliding-surface dynamics. -/
noncomputable def residualTerm (P : UftSmcParams) (i : Fin 3)
    (xi gVal etaVal deltaUVal : ℝ) : ℝ :=
  (ODE.scalarSgn xi + P.mu i) * (gVal + etaVal + deltaUVal)

/-- Definitional formula for `residualTerm`. -/
theorem residualTerm_def (P : UftSmcParams) (i : Fin 3) (xi gVal etaVal deltaUVal : ℝ) :
    P.residualTerm i xi gVal etaVal deltaUVal =
      (ODE.scalarSgn xi + P.mu i) * (gVal + etaVal + deltaUVal) := by rfl

/-- `residualTerm` vanishes when the drift, uncertainty, and saturation mismatch are zero. -/
@[simp, grind =]
theorem residualTerm_zero (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    P.residualTerm i xi 0 0 0 = 0 := by simp [residualTerm_def]

/-- Magnitude bound on `P.residualTerm` under `|gVal| + |etaVal| ≤ sigma i` and
`|deltaUVal| ≤ lam i`. -/
theorem abs_residualTerm_le (P : UftSmcParams) {i : Fin 3} {xi gVal etaVal deltaUVal : ℝ}
    {sigma lam : Fin 3 → ℝ}
    (hsys : |gVal| + |etaVal| ≤ sigma i) (hsat : |deltaUVal| ≤ lam i) :
    |P.residualTerm i xi gVal etaVal deltaUVal| ≤
      (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) := by
  have hden : 0 < ODE.scalarSgn xi + P.mu i := P.scalarSgn_add_mu_pos i xi
  rw [residualTerm_def, abs_mul, abs_of_pos hden]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans hsys) hsat)) hden.le

/-- Magnitude bound on `P.residualTerm` along bounded Chua circuit states and saturated inputs. -/
theorem abs_residualTerm_chua_le (P : UftSmcParams) (c : ChuaCircuit)
    {x : EuclideanSpace ℝ (Fin 3)} {R etaVal uL uR M uVal : ℝ} {sigma lam : Fin 3 → ℝ}
    {i : Fin 3} (hx : ∀ j : Fin 3, |x j| ≤ R)
    (hsys : c.chuaCoordBound R i + |etaVal| ≤ sigma i)
    (huL : uL ≤ -M) (huR : M ≤ uR) (hlam : 0 ≤ lam i) (hu : |uVal| ≤ M + lam i) :
    |P.residualTerm i (x i) (c.chuaDrift x i) etaVal (satMismatch uL uR uVal)| ≤
      (ODE.scalarSgn (x i) + P.mu i) * (sigma i + lam i) :=
  P.abs_residualTerm_le
    ((add_le_add_left (c.abs_chuaDrift_apply_le_of_abs_le hx i) |etaVal|).trans hsys)
    (abs_satMismatch_le huL huR hlam hu)

/-- Perturbed Filippov right-hand side of channel `i` of the closed-loop sliding dynamics:
$\{r_i - [(\mathrm{sgn}(x_i) + \mu_i)(\sigma_i + \lambda_i) +
(\gamma_4 |s_i|^\beta + \gamma_5 \Psi_q(s_i) + \gamma_6)] \nu + \zeta_i \mid
\nu \in \mathrm{Sgn}(s_i)\}$. -/
noncomputable def stochasticSlidingRHS (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3)
    (xi rVal zetaVal si : ℝ) : Set ℝ :=
  {v | ∃ ν ∈ ODE.setValuedSgn si, v = rVal - ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
    (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6)) * ν + zetaVal}

/-- Definitional formula for `stochasticSlidingRHS`. -/
theorem stochasticSlidingRHS_def (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3)
    (xi rVal zetaVal si : ℝ) : P.stochasticSlidingRHS sigma lam i xi rVal zetaVal si =
      {v | ∃ ν ∈ ODE.setValuedSgn si, v = rVal - ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
        (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6)) * ν + zetaVal} := by
  rfl

/-- Membership characterization for `stochasticSlidingRHS`. -/
@[simp, grind =]
theorem mem_stochasticSlidingRHS_iff {P : UftSmcParams} {sigma lam : Fin 3 → ℝ} {i : Fin 3}
    {xi rVal zetaVal si v : ℝ} : v ∈ P.stochasticSlidingRHS sigma lam i xi rVal zetaVal si ↔
      ∃ ν ∈ ODE.setValuedSgn si, v = rVal - ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
        (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6)) * ν + zetaVal :=
  Iff.rfl

/-- Positive-branch evaluation of `stochasticSlidingRHS` when `0 < si`. -/
theorem stochasticSlidingRHS_of_pos (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3)
    (xi rVal zetaVal : ℝ) {si : ℝ} (hsi : 0 < si) :
    P.stochasticSlidingRHS sigma lam i xi rVal zetaVal si =
      {rVal - ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
        (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6)) + zetaVal} := by
  ext v; simp [stochasticSlidingRHS_def, ODE.setValuedSgn_of_pos hsi]

/-- Negative-branch evaluation of `stochasticSlidingRHS` when `si < 0`. -/
theorem stochasticSlidingRHS_of_neg (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3)
    (xi rVal zetaVal : ℝ) {si : ℝ} (hsi : si < 0) :
    P.stochasticSlidingRHS sigma lam i xi rVal zetaVal si =
      {rVal + ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
        (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6)) + zetaVal} := by
  ext v
  simp only [stochasticSlidingRHS_def, ODE.setValuedSgn_of_neg hsi, mem_ofPred_eq,
    mem_singleton_iff, exists_eq_left]
  exact eq_iff_eq_cancel_left.mpr (by ring)

/-- Evaluation of `stochasticSlidingRHS` on `si = 0`, where $\Psi_q(0) = 0$ and
$\mathrm{Sgn}(0) = [-1, 1]$. -/
theorem stochasticSlidingRHS_at_zero (P : UftSmcParams) (sigma lam : Fin 3 → ℝ) (i : Fin 3)
    (xi rVal zetaVal : ℝ) : P.stochasticSlidingRHS sigma lam i xi rVal zetaVal 0 =
      {v | ∃ ν ∈ Set.Icc (-1) 1,
        v = rVal - ((ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) + P.gamma6) * ν + zetaVal} := by
  ext v; simp [stochasticSlidingRHS_def, Real.zero_rpow P.beta_pos.ne']

/-- Whenever `0 ≤ sigma i + lam i`, `P.stochasticSlidingRHS` equals the two-selector Minkowski form
with independent selections `ν₁, ν₂ ∈ ODE.setValuedSgn si`. -/
theorem stochasticSlidingRHS_eq_two_selector (P : UftSmcParams) {sigma lam : Fin 3 → ℝ}
    {i : Fin 3} (hsl : 0 ≤ sigma i + lam i) (xi rVal zetaVal si : ℝ) :
    P.stochasticSlidingRHS sigma lam i xi rVal zetaVal si =
      {v | ∃ ν₁ ∈ ODE.setValuedSgn si, ∃ ν₂ ∈ ODE.setValuedSgn si,
        v = rVal - (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) * ν₁ -
          (P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6) * ν₂ + zetaVal} := by
  let A : ℝ := (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i)
  let B : ℝ := P.gamma4 * |si| ^ P.beta + P.gamma5 * statePower P.q si + P.gamma6
  have hA : 0 ≤ A := mul_nonneg (P.scalarSgn_add_mu_pos i xi).le hsl
  have hB : 0 < B := by
    have h1 := mul_nonneg P.gamma4_pos.le (Real.rpow_nonneg (abs_nonneg si) P.beta)
    have h2 := mul_nonneg P.gamma5_pos.le (statePower_nonneg P.q si)
    dsimp only [B]; linarith [P.gamma6_pos]
  have hAB : 0 < A + B := add_pos_of_nonneg_of_pos hA hB
  ext v; constructor
  · rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, ν, hν, by ring⟩
  · rintro ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
    refine ⟨(A / (A + B)) * ν₁ + (B / (A + B)) * ν₂,
      ODE.convex_setValuedSgn si hν₁ hν₂ (div_nonneg hA hAB.le) (div_nonneg hB.le hAB.le)
        (by rw [← add_div, div_self hAB.ne']), ?_⟩
    dsimp only [A, B] at hAB ⊢; field_simp [hAB.ne']; ring

/-- Zero belongs to `P.stochasticSlidingRHS sigma lam i xi rVal zetaVal 0` whenever
`0 ≤ sigma i + lam i` and `|rVal + zetaVal| ≤ (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) +
P.gamma6`. -/
theorem zero_mem_stochasticSlidingRHS_at_zero (P : UftSmcParams) {sigma lam : Fin 3 → ℝ}
    {i : Fin 3} (hsl : 0 ≤ sigma i + lam i) {xi rVal zetaVal : ℝ}
    (hbdd : |rVal + zetaVal| ≤ (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) + P.gamma6) :
    (0 : ℝ) ∈ P.stochasticSlidingRHS sigma lam i xi rVal zetaVal 0 := by
  rw [P.stochasticSlidingRHS_at_zero]
  let M : ℝ := (ODE.scalarSgn xi + P.mu i) * (sigma i + lam i) + P.gamma6
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg (P.scalarSgn_add_mu_pos i xi).le hsl) P.gamma6_pos
  refine ⟨(rVal + zetaVal) / M, abs_le.mp (by rwa [abs_div, abs_of_pos hM, div_le_one hM]), ?_⟩
  dsimp only [M] at hM ⊢; field_simp [hM.ne']; ring

/-- Helper: the identically zero function solves `P.stochasticSlidingRHS` from `ts ≥ t0`. -/
private theorem zero_isNonautDiffInclusionSolFrom_stochasticSlidingRHS (P : UftSmcParams)
    {sigma lam : Fin 3 → ℝ} {i : Fin 3} (hsl : 0 ≤ sigma i + lam i)
    {t0 ts zetaBar : ℝ} (hts : t0 ≤ ts) (hzeta_lt : zetaBar < P.gamma6) {xi r zeta : ℝ → ℝ}
    (hr_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), |zeta t| ≤ zetaBar) :
    ODE.IsNonautDiffInclusionSolFrom
      (fun t s ↦ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) s) ts (fun _ ↦ 0) := by
  refine ⟨continuousOn_const, fun T hT ↦ ⟨fun _ ↦ 0, intervalIntegrable_const,
    fun _ _ ↦ by simp, ?_⟩⟩
  have hsub : Set.Icc ts T ⊆ Set.Icc t0 T := Set.Icc_subset_Icc_left hts
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hr_bdd T (hts.trans_lt hT)),
    ae_restrict_of_ae_restrict_of_subset hsub (hzeta_bdd T (hts.trans_lt hT))] with t hrt hzt
  exact P.zero_mem_stochasticSlidingRHS_at_zero hsl ((abs_add_le _ _).trans (by linarith))

/-- Helper: glues a finite-horizon non-autonomous solution on `[t0, ts]` (`t0 < ts`) with a global
non-autonomous solution from `ts` matching at `ts`. -/
private theorem isNonautDiffInclusionSolFrom_of_solOn_and_solFrom
    {F : ℝ → ℝ → Set ℝ} {t0 ts : ℝ} {y z : ℝ → ℝ} (hts : t0 < ts)
    (h₁ : ODE.IsNonautDiffInclusionSolOn F t0 ts y)
    (h₂ : ODE.IsNonautDiffInclusionSolFrom F ts z) (hmatch : z ts = y ts) :
    ODE.IsNonautDiffInclusionSolFrom F t0 (fun t ↦ if t ≤ ts then y t else z t) := by
  set γ : ℝ → ℝ := fun t ↦ if t ≤ ts then y t else z t
  have hγ_le : ∀ t ≤ ts, γ t = y t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ ts, γ t = z t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hunion : Set.Ici t0 = Set.Icc t0 ts ∪ Set.Ici ts := by
    ext t; simp only [mem_Ici, mem_union, mem_Icc]
    exact ⟨fun ht ↦ (le_total t ts).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left hts.le.trans⟩
  refine ⟨hunion ▸ ContinuousOn.union_of_isClosed
    ((h₁.isAbsolutelyContinuousOn.continuousOn hts.le).congr fun t ht ↦ hγ_le t ht.2)
    (h₂.1.congr fun t ht ↦ hγ_ge t ht) isClosed_Icc isClosed_Ici, fun T hT ↦ ?_⟩
  rcases le_or_gt T ts with hT_le | hT_gt
  · obtain ⟨v, hv, hrep, hae⟩ := h₁.mono le_rfl hT.le hT_le
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_le t (ht.2.trans hT_le), hγ_le t0 hts.le]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hγ_le t (htmem.2.trans hT_le)]
  · exact h₁.concat hts.le hT_gt.le (h₂.2 T hT_gt) hmatch

/-- Helper: positive-quadrant Carathéodory existence up to first zero hitting time for
`u' = g t - φ u` with `u t0 = u0 > 0`, `g t ≤ zetaBar < P.gamma6`, and `P.gamma6 ≤ φ u`. -/
private theorem exists_pos_hitting_sol (P : UftSmcParams) {t0 u0 zetaBar : ℝ}
    (hu0 : 0 < u0) (hzeta_lt : zetaBar < P.gamma6)
    {φ g : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_ge : ∀ u, P.gamma6 ≤ φ u)
    {Mφ : ℝ} (hφ_bdd : ∀ u, |u| ≤ u0 + 1 → |φ u| ≤ Mφ)
    (hg_meas : ∀ T > t0, AEStronglyMeasurable g (volume.restrict (Set.Icc t0 T)))
    (hg_bdd : ∀ T > t0, ∃ Mg ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), ‖g t‖ ≤ Mg)
    (hg_upper : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), g t ≤ zetaBar) :
    ∃ (y : ℝ → ℝ) (ts : ℝ), t0 < ts ∧ y t0 = u0 ∧ y ts = 0 ∧
      (∀ t ∈ Set.Ico t0 ts, 0 < y t) ∧
      ODE.IsNonautDiffInclusionSolOn (fun t z ↦ {g t - φ z}) t0 ts y := by
  let R : ℝ := u0 + 1
  let clampR : ℝ → ℝ := fun z ↦ max (-R) (min z R)
  have hclamp_cont : Continuous clampR :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_abs : ∀ z, |clampR z| ≤ R := fun z ↦
    abs_le.mpr ⟨le_max_left (-R) (min z R), max_le (by dsimp [R]; linarith) (min_le_right z R)⟩
  have hclamp_eq : ∀ {z : ℝ}, |z| ≤ R → clampR z = z := fun {z} hz ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hz; simp [clampR, min_eq_left hhi, max_eq_right hlo]
  let fR : ℝ → ℝ := fun z ↦ -φ (clampR z)
  have hK_marchaud : ODE.IsMarchaudMap (fun z ↦ {fR z}) :=
    ODE.isMarchaudMap_singleton_of_continuous ((hφ_cont.comp hclamp_cont).neg)
  have hK_bdd : ∀ z : ℝ, ∀ w ∈ ({fR z} : Set ℝ), ‖w‖ ≤ max 0 Mφ := fun z w hw ↦ by
    rw [Set.mem_singleton_iff] at hw; subst hw; rw [Real.norm_eq_abs, abs_neg]
    exact (hφ_bdd (clampR z) (hclamp_abs z)).trans (le_max_right 0 Mφ)
  obtain ⟨y, hy_init, hy_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : ℝ →L[ℝ] ℝ) hK_marchaud (le_max_left 0 Mφ) hK_bdd hg_meas hg_bdd u0
  let δ : ℝ := P.gamma6 - zetaBar
  have hδ_pos : 0 < δ := sub_pos.mpr hzeta_lt
  have hy_decay : ∀ T > t0, y T ≤ u0 - δ * (T - t0) ∧
      ∀ s₁ ∈ Set.Icc t0 T, ∀ s₂ ∈ Set.Icc t0 T, s₁ ≤ s₂ → y s₂ ≤ y s₁ := fun T hT ↦ by
    obtain ⟨v, hv, hrep, hae⟩ := hy_sol.2 T hT
    have hv_le : ∀ᵐ s ∂volume.restrict (Set.Icc t0 T), v s ≤ -δ := by
      filter_upwards [hae, hg_upper T hT] with s ⟨w, hw, hvw⟩ hgs
      rw [Set.mem_singleton_iff] at hw; subst hw; simp only [zero_apply, zero_add] at hvw
      have hφs : P.gamma6 ≤ φ (clampR (y s)) := hφ_ge _
      dsimp only [fR, δ] at hvw ⊢; linarith
    have hint_T : ∫ s in t0..T, v s ≤ -δ * (T - t0) := by
      have hconst : ∫ _s in t0..T, (-δ) = -δ * (T - t0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict hT.le hv intervalIntegrable_const hv_le
    refine ⟨by linarith [hrep T (right_mem_Icc.mpr hT.le), hy_init], fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
    have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc t0 T := Set.Icc_subset_Icc hs₁.1 hs₂.2
    have hv1 := hv.mono_set (by
      rw [uIcc_of_le hs₁.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hs₁.2)
    have hv2 := hv.mono_set (by rw [uIcc_of_le h12, uIcc_of_le hT.le]; exact hsub)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hv1 hv2
    have hv_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc s₁ s₂), v s ≤ 0 :=
      (ae_restrict_of_ae_restrict_of_subset hsub hv_le).mono fun _ hs ↦ by linarith
    have hint_12 : ∫ s in s₁..s₂, v s ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := s₁) (b := s₂)]
      exact intervalIntegral.integral_mono_ae_restrict h12 hv2 intervalIntegrable_const hv_nonpos
    linarith [hrep s₁ hs₁, hrep s₂ hs₂]
  let Tend : ℝ := t0 + u0 / δ
  have hTend_gt : t0 < Tend := lt_add_of_pos_right t0 (div_pos hu0 hδ_pos)
  have hy_Tend : y Tend ≤ 0 := by
    have hcancel : δ * (Tend - t0) = u0 := by dsimp [Tend]; field_simp [hδ_pos.ne']; ring
    linarith [(hy_decay Tend hTend_gt).1]
  obtain ⟨τ0, hτ0_mem, hy_τ0⟩ := intermediate_value_Icc' hTend_gt.le
    (hy_sol.1.mono Set.Icc_subset_Ici_self) ⟨hy_Tend, hy_init ▸ hu0.le⟩
  let S : Set ℝ := {t : ℝ | t0 ≤ t ∧ y t = 0}
  have hS_bdd : BddBelow S := ⟨t0, fun _ h ↦ h.1⟩
  have hS_closed : IsClosed S :=
    hy_sol.1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  let ts : ℝ := sInf S
  have hts_mem : ts ∈ S := by
    rw [← hS_closed.closure_eq]; exact csInf_mem_closure ⟨τ0, hτ0_mem.1, hy_τ0⟩ hS_bdd
  have hts_gt : t0 < ts := lt_of_le_of_ne hts_mem.1 fun hEq ↦ by
    have h0 : y t0 = 0 := hEq ▸ hts_mem.2; linarith
  have hy_pos : ∀ t ∈ Set.Ico t0 ts, 0 < y t := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨s, hs_mem, hys⟩ := intermediate_value_Icc' ht.1
      (hy_sol.1.mono Set.Icc_subset_Ici_self) ⟨hle, hy_init ▸ hu0.le⟩
    linarith [csInf_le hS_bdd ⟨hs_mem.1, hys⟩, hs_mem.2, ht.2]
  obtain ⟨v, hv, hrep, hae⟩ := hy_sol.2 ts hts_gt
  refine ⟨y, ts, hts_gt, hy_init, hts_mem.2, hy_pos, v, hv, hrep, ?_⟩
  have hae_ne : ∀ᵐ t : ℝ, t ≠ ts := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_ne, hae]
    with t ht hne ⟨w, hw, hvw⟩
  rw [Set.mem_singleton_iff] at hw; subst hw; simp only [zero_apply, zero_add] at hvw
  have ht_ico : t ∈ Set.Ico t0 ts := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hy_le_u0 : y t ≤ u0 :=
    hy_init ▸ (hy_decay ts hts_gt).2 t0 (left_mem_Icc.mpr hts_gt.le) t ht ht.1
  have habs_R : |y t| ≤ R := by rw [abs_of_pos (hy_pos t ht_ico)]; dsimp [R]; linarith
  rw [Set.mem_singleton_iff, hvw]; dsimp only [fR]; rw [hclamp_eq habs_R, sub_eq_add_neg]

/-- **Global forward existence of perturbed Filippov sliding trajectories**: for any channel `i`
with `0 ≤ sigma i + lam i`, initial instant `t0`, initial value `s0`, measurable state coordinate
`xi`, and locally measurable `r, zeta` satisfying `|r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) *
(sigma i + lam i)` and `|zeta t| ≤ zetaBar < P.gamma6` almost everywhere on `[t0, ∞)`, there exists
a global forward trajectory `si : ℝ → ℝ` with `si t0 = s0` solving the Filippov differential
inclusion `deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t)` on
`[t0, ∞)`. -/
theorem exists_stochasticSliding_trajectory (P : UftSmcParams) {sigma lam : Fin 3 → ℝ}
    {i : Fin 3} (hsl : 0 ≤ sigma i + lam i) (t0 s0 : ℝ) {zetaBar : ℝ}
    (hzeta_lt : zetaBar < P.gamma6) {xi r zeta : ℝ → ℝ}
    (hxi_meas : ∀ T > t0, AEMeasurable xi (volume.restrict (Set.Icc t0 T)))
    (hr_meas : ∀ T > t0, AEStronglyMeasurable r (volume.restrict (Set.Icc t0 T)))
    (hzeta_meas : ∀ T > t0, AEStronglyMeasurable zeta (volume.restrict (Set.Icc t0 T)))
    (hr_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), |zeta t| ≤ zetaBar) :
    ∃ si : ℝ → ℝ, si t0 = s0 ∧
      ODE.IsNonautDiffInclusionSolFrom
        (fun t s ↦ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) s) t0 si ∧
      (∀ T > t0, ODE.IsAbsolutelyContinuousOn si t0 T) ∧
      (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t)) := by
  let F : ℝ → ℝ → Set ℝ := fun t s ↦ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) s
  suffices hsol_ex : ∃ si : ℝ → ℝ, si t0 = s0 ∧ ODE.IsNonautDiffInclusionSolFrom F t0 si by
    obtain ⟨si, hinit, hsol⟩ := hsol_ex
    refine ⟨si, hinit, hsol, fun T hT ↦ hsol.isAbsolutelyContinuousOn hT.le, fun T hT ↦ ?_⟩
    filter_upwards [hsol.ae_hasDerivAt_mem hT.le] with t ⟨_, hmem⟩; exact hmem
  by_cases hs0 : s0 = 0
  · subst hs0
    exact ⟨fun _ ↦ 0, rfl, P.zero_isNonautDiffInclusionSolFrom_stochasticSlidingRHS hsl le_rfl
      hzeta_lt hr_bdd hzeta_bdd⟩
  · let sgn0 : ℝ := ODE.scalarSgn s0
    have hsgn_sq : sgn0 * sgn0 = 1 := by
      rcases lt_or_gt_of_ne hs0 with hn | hp <;> simp [sgn0, ODE.scalarSgn_of_neg,
        ODE.scalarSgn_of_pos, *]
    have hsgn_abs : |sgn0| = 1 := by
      rcases lt_or_gt_of_ne hs0 with hn | hp <;> simp [sgn0, ODE.scalarSgn_of_neg,
        ODE.scalarSgn_of_pos, *]
    let u0 : ℝ := |s0|
    have hu0 : 0 < u0 := abs_pos.mpr hs0
    let φ : ℝ → ℝ := fun u ↦
      P.gamma4 * |u| ^ P.beta + P.gamma5 * statePower P.q (sgn0 * u) + P.gamma6
    have hφ_cont : Continuous φ :=
      ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr P.beta_pos.le)).add
        (continuous_const.mul ((continuous_statePower P.one_lt_q).comp
          (continuous_const.mul continuous_id)))).add continuous_const
    have hφ_ge : ∀ u, P.gamma6 ≤ φ u := fun u ↦ by
      have h1 : 0 ≤ P.gamma4 * |u| ^ P.beta :=
        mul_nonneg P.gamma4_pos.le (Real.rpow_nonneg (abs_nonneg u) P.beta)
      have h2 : 0 ≤ P.gamma5 * statePower P.q (sgn0 * u) :=
        mul_nonneg P.gamma5_pos.le (statePower_nonneg P.q (sgn0 * u))
      dsimp [φ]; linarith
    let R0 : ℝ := u0 + 1
    let Mφ : ℝ := P.gamma4 * R0 ^ P.beta + P.gamma5 * (R0 ^ (P.q + 1) + R0 ^ (P.q - 1)) + P.gamma6
    have hφ_bdd : ∀ u, |u| ≤ u0 + 1 → |φ u| ≤ Mφ := fun u hu ↦ by
      rw [abs_of_pos (P.gamma6_pos.trans_le (hφ_ge u))]
      have h1 := Real.rpow_le_rpow (abs_nonneg u) hu P.beta_pos.le
      have h2 := statePower_le_of_abs_le P.one_lt_q.le (s := sgn0 * u) (R := R0)
        (by rwa [abs_mul, hsgn_abs, one_mul])
      dsimp [φ, Mφ, R0] at *; nlinarith [P.gamma4_pos, P.gamma5_pos]
    let g : ℝ → ℝ := fun t ↦
      sgn0 * r t - (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) + sgn0 * zeta t
    have hsgn_meas : ∀ T > t0, AEStronglyMeasurable
        (fun t ↦ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
        (volume.restrict (Set.Icc t0 T)) := fun T hT ↦
      (((measurable_scalarSgn'.comp_aemeasurable (hxi_meas T hT)).aestronglyMeasurable.add
        aestronglyMeasurable_const).mul aestronglyMeasurable_const)
    have hg_meas : ∀ T > t0, AEStronglyMeasurable g (volume.restrict (Set.Icc t0 T)) :=
      fun T hT ↦ ((((hr_meas T hT).const_mul sgn0).sub (hsgn_meas T hT)).add
        ((hzeta_meas T hT).const_mul sgn0))
    have hg_bdd : ∀ T > t0, ∃ Mg ≥ (0 : ℝ),
        ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), ‖g t‖ ≤ Mg := fun T hT ↦ by
      refine ⟨2 * ((P.mu i + 1) * (sigma i + lam i)) + max 0 zetaBar,
        add_nonneg (mul_nonneg zero_le_two (mul_nonneg (by linarith [P.one_lt_mu i]) hsl))
          (le_max_left 0 zetaBar), ?_⟩
      filter_upwards [hr_bdd T hT, hzeta_bdd T hT] with t hrt hzt
      rw [Real.norm_eq_abs]
      have hsgn_le : |(ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i)| ≤
          (P.mu i + 1) * (sigma i + lam i) := by
        rw [abs_of_nonneg (mul_nonneg (P.scalarSgn_add_mu_pos i (xi t)).le hsl)]
        exact mul_le_mul_of_nonneg_right (P.scalarSgn_add_mu_le_mu_add_one i (xi t)) hsl
      have hr_max : |sgn0 * r t| ≤ (P.mu i + 1) * (sigma i + lam i) := by
        rw [abs_mul, hsgn_abs, one_mul]
        exact hrt.trans (mul_le_mul_of_nonneg_right
          (P.scalarSgn_add_mu_le_mu_add_one i (xi t)) hsl)
      have hz_max : |sgn0 * zeta t| ≤ max 0 zetaBar := by
        rw [abs_mul, hsgn_abs, one_mul]; exact hzt.trans (le_max_right 0 zetaBar)
      linarith [(abs_add_le (sgn0 * r t - (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
        (sgn0 * zeta t)).trans (add_le_add_left (abs_sub _ _) _)]
    have hg_upper : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), g t ≤ zetaBar := fun T hT ↦ by
      filter_upwards [hr_bdd T hT, hzeta_bdd T hT] with t hrt hzt
      have h1 : sgn0 * r t ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) :=
        (le_abs_self _).trans (by rwa [abs_mul, hsgn_abs, one_mul])
      have h2 : sgn0 * zeta t ≤ zetaBar :=
        (le_abs_self _).trans (by rwa [abs_mul, hsgn_abs, one_mul])
      dsimp [g]; linarith
    obtain ⟨y, ts, hts_gt, hy_init, hy_ts, hy_pos, v, hv, hrep, hae⟩ :=
      P.exists_pos_hitting_sol hu0 hzeta_lt hφ_cont hφ_ge hφ_bdd hg_meas hg_bdd hg_upper
    have hsgn_sol : ODE.IsNonautDiffInclusionSolOn F t0 ts (fun t ↦ sgn0 * y t) := by
      refine ⟨fun t ↦ sgn0 * v t, hv.const_mul sgn0, fun t ht ↦ ?_, ?_⟩
      · dsimp only; rw [intervalIntegral.integral_const_mul, hrep t ht]; ring
      · have hae_ne : ∀ᵐ t : ℝ, t ≠ ts := by simp [ae_iff, measure_singleton]
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_ne, hae]
          with t ht hne hvt
        rw [Set.mem_singleton_iff] at hvt
        have hyt_pos : 0 < y t := hy_pos t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
        have hmem_sgn : sgn0 ∈ ODE.setValuedSgn (sgn0 * y t) :=
          ODE.mem_setValuedSgn_iff.mpr ⟨hsgn_abs.le, by
            rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hyt_pos]
            calc sgn0 * y t * sgn0 = (sgn0 * sgn0) * y t := by ring
              _ = y t := by rw [hsgn_sq, one_mul]⟩
        refine ⟨sgn0, hmem_sgn, ?_⟩
        rw [hvt]; dsimp only [g, φ]; rw [abs_mul, hsgn_abs, one_mul]
        calc sgn0 * (sgn0 * r t - (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) +
              sgn0 * zeta t -
              (P.gamma4 * |y t| ^ P.beta + P.gamma5 * statePower P.q (sgn0 * y t) + P.gamma6))
            = (sgn0 * sgn0) * r t -
              ((ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) +
                (P.gamma4 * |y t| ^ P.beta + P.gamma5 * statePower P.q (sgn0 * y t) +
                  P.gamma6)) * sgn0 + (sgn0 * sgn0) * zeta t := by ring
          _ = r t -
              ((ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) +
                (P.gamma4 * |y t| ^ P.beta + P.gamma5 * statePower P.q (sgn0 * y t) +
                  P.gamma6)) * sgn0 + zeta t := by rw [hsgn_sq, one_mul, one_mul]
    have hzero_sol := P.zero_isNonautDiffInclusionSolFrom_stochasticSlidingRHS hsl hts_gt.le
      hzeta_lt hr_bdd hzeta_bdd
    refine ⟨fun t ↦ if t ≤ ts then sgn0 * y t else 0, ?_,
      isNonautDiffInclusionSolFrom_of_solOn_and_solFrom hts_gt hsgn_sol hzero_sol
        (by simp [hy_ts])⟩
    dsimp only; rw [ite_eq_left hts_gt.le, hy_init]; dsimp [sgn0, u0]
    rw [← ODE.mul_scalarSgn_eq_abs s0]
    calc ODE.scalarSgn s0 * (s0 * ODE.scalarSgn s0)
        = (ODE.scalarSgn s0 * ODE.scalarSgn s0) * s0 := by ring
      _ = s0 := by rw [hsgn_sq, one_mul]

end UftSmcParams

/-! ## 2. Almost-Sure Bounded Disturbances, Robustness Margin, and Channel Hitting Time -/

namespace UftSmcParams

/-- Positive robustness margin $\delta_i = \gamma_6 - \bar{\zeta}_i$ of channel $i$. -/
def robustnessMargin (P : UftSmcParams) (zetaBar : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  P.gamma6 - zetaBar i

/-- Definitional formula for `robustnessMargin`. -/
theorem robustnessMargin_def (P : UftSmcParams) (zetaBar : Fin 3 → ℝ) (i : Fin 3) :
    P.robustnessMargin zetaBar i = P.gamma6 - zetaBar i := by rfl

/-- At zero disturbance bound, `robustnessMargin` equals `P.gamma6`. -/
@[simp, grind =]
theorem robustnessMargin_zero (P : UftSmcParams) (i : Fin 3) :
    P.robustnessMargin 0 i = P.gamma6 := by simp [robustnessMargin_def]

/-- Strict positivity `0 < P.robustnessMargin zetaBar i` whenever `zetaBar i < P.gamma6`. -/
theorem robustnessMargin_pos (P : UftSmcParams) {zetaBar : Fin 3 → ℝ} {i : Fin 3}
    (h : zetaBar i < P.gamma6) : 0 < P.robustnessMargin zetaBar i := sub_pos.mpr h

end UftSmcParams

/-- First hitting time $\inf \{t \ge t_0 \mid z(t) = 0\}$ of `z : ℝ → ℝ` after `t0`. -/
noncomputable def channelHittingTime (t0 : ℝ) (z : ℝ → ℝ) : ℝ := sInf {t : ℝ | t0 ≤ t ∧ z t = 0}

/-- Definitional formula for `channelHittingTime`. -/
theorem channelHittingTime_def (t0 : ℝ) (z : ℝ → ℝ) :
    channelHittingTime t0 z = sInf {t : ℝ | t0 ≤ t ∧ z t = 0} := by rfl

/-- `channelHittingTime t0 z` coincides with `hittingTimeZero t0 (fun t ↦ |z t|)`. -/
@[simp, grind =]
theorem channelHittingTime_eq_hittingTimeZero_abs (t0 : ℝ) (z : ℝ → ℝ) :
    channelHittingTime t0 z = hittingTimeZero t0 (fun t ↦ |z t|) := by
  rw [channelHittingTime_def, hittingTimeZero_def]; congr 1; ext t; simp

/-- If `z t0 = 0`, then `channelHittingTime t0 z = t0`. -/
theorem channelHittingTime_of_eq_zero {t0 : ℝ} {z : ℝ → ℝ} (h0 : z t0 = 0) :
    channelHittingTime t0 z = t0 := by
  rw [channelHittingTime_eq_hittingTimeZero_abs, hittingTimeZero_of_eq_zero (by simp [h0])]

/-- Helper: any almost-sure predicate on a probability space has probability `1`. -/
private theorem prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : μ {ω | p ω} = 1 :=
  (mem_ae_iff_prob_eq_one₀ (.of_compl (.of_null (mem_ae_iff.mp hp)))).mp hp

/-- Almost-sure boundedness condition for a 3-channel stochastic disturbance `zeta` relative to
deterministic upper bounds `zetaBar`: for every channel `i`, `0 ≤ zetaBar i < P.gamma6` and the
sample-path bound `∀ᵐ t ≥ 0, |zeta i t ω| ≤ zetaBar i` forms a null-measurable probability-one
event. -/
def IsAlmostSureBoundedDisturbance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : UftSmcParams) (zeta : Fin 3 → ℝ → Ω → ℝ) (zetaBar : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, 0 ≤ zetaBar i ∧ zetaBar i < P.gamma6 ∧
    NullMeasurableSet {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} μ ∧
    μ {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1

/-- Definitional formula for `IsAlmostSureBoundedDisturbance`. -/
theorem isAlmostSureBoundedDisturbance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : UftSmcParams) (zeta : Fin 3 → ℝ → Ω → ℝ) (zetaBar : Fin 3 → ℝ) :
    IsAlmostSureBoundedDisturbance μ P zeta zetaBar =
      (∀ i : Fin 3, 0 ≤ zetaBar i ∧ zetaBar i < P.gamma6 ∧
        NullMeasurableSet {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} μ ∧
        μ {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1) := by rfl

/-- Characterization of `IsAlmostSureBoundedDisturbance`. -/
@[simp, grind =]
theorem isAlmostSureBoundedDisturbance_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ} {zetaBar : Fin 3 → ℝ} :
    IsAlmostSureBoundedDisturbance μ P zeta zetaBar ↔
      ∀ i : Fin 3, 0 ≤ zetaBar i ∧ zetaBar i < P.gamma6 ∧
        NullMeasurableSet {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} μ ∧
        μ {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1 := Iff.rfl

/-- Nonnegativity projection `0 ≤ zetaBar i` from `IsAlmostSureBoundedDisturbance`. -/
theorem IsAlmostSureBoundedDisturbance.zetaBar_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ} {zetaBar : Fin 3 → ℝ}
    (h : IsAlmostSureBoundedDisturbance μ P zeta zetaBar) (i : Fin 3) : 0 ≤ zetaBar i := (h i).1

/-- Gain dominance projection `zetaBar i < P.gamma6` from `IsAlmostSureBoundedDisturbance`. -/
theorem IsAlmostSureBoundedDisturbance.zetaBar_lt_gamma6 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ} {zetaBar : Fin 3 → ℝ}
    (h : IsAlmostSureBoundedDisturbance μ P zeta zetaBar) (i : Fin 3) :
    zetaBar i < P.gamma6 := (h i).2.1

/-- Probability-one projection `μ {ω | ∀ᵐ t ≥ 0, |zeta i t ω| ≤ zetaBar i} = 1`. -/
theorem IsAlmostSureBoundedDisturbance.prob_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ} {zetaBar : Fin 3 → ℝ}
    (h : IsAlmostSureBoundedDisturbance μ P zeta zetaBar) (i : Fin 3) :
    μ {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1 := (h i).2.2.2

/-- Real-probability projection `μ.real {ω | ∀ᵐ t ≥ 0, |zeta i t ω| ≤ zetaBar i} = 1`. -/
theorem IsAlmostSureBoundedDisturbance.probReal_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ} {zetaBar : Fin 3 → ℝ}
    (h : IsAlmostSureBoundedDisturbance μ P zeta zetaBar) (i : Fin 3) :
    μ.real {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1 := by
  rw [Measure.real_def, h.prob_eq_one i, ENNReal.toReal_one]

/-- On any probability space, `IsAlmostSureBoundedDisturbance` is equivalent to the almost-sure
sample-path bound `∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i` together
with `0 ≤ zetaBar i < P.gamma6`. -/
theorem isAlmostSureBoundedDisturbance_iff_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ}
    {zetaBar : Fin 3 → ℝ} :
    IsAlmostSureBoundedDisturbance μ P zeta zetaBar ↔
      ∀ i : Fin 3, 0 ≤ zetaBar i ∧ zetaBar i < P.gamma6 ∧
        ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i := by
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨hn, h1⟩ ↦ (mem_ae_iff_prob_eq_one₀ hn).mpr h1,
    fun hae ↦ ⟨.of_compl (.of_null (mem_ae_iff.mp hae)), prob_eq_one_of_ae μ hae⟩⟩

/-- For any jointly measurable process `f : ℝ → Ω → ℝ`, the sample-path boundedness event
`{ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |f t ω| ≤ c}` is measurable in `Ω`. -/
theorem measurableSet_ae_abs_le_of_measurable_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f)) (c : ℝ) :
    MeasurableSet {ω : Ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |f t ω| ≤ c} := by
  let ν : Measure ℝ := volume.restrict (Set.Ici 0)
  let E : Set (ℝ × Ω) := {p : ℝ × Ω | c < |f p.1 p.2|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hint_meas : Measurable (fun ω : Ω ↦ ∫⁻ t, E.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω) ∂ν) :=
    ((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator hE).lintegral_prod_left'
  have heq : {ω : Ω | ∀ᵐ t ∂ν, |f t ω| ≤ c} =
      (fun ω : Ω ↦ ∫⁻ t, E.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω) ∂ν) ⁻¹' {0} := by
    ext ω
    have hω_set : MeasurableSet {t : ℝ | c < |f t ω|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hf.comp (measurable_id.prodMk measurable_const)))
    have hind_ω : (fun t ↦ E.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω)) =
        {t : ℝ | c < |f t ω|}.indicator (1 : ℝ → ℝ≥0∞) := by
      ext t; by_cases ht : c < |f t ω| <;> simp [E, ht]
    change (∀ᵐ t ∂ν, |f t ω| ≤ c) ↔
      lintegral ν (fun t ↦ E.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω)) = 0
    rw [hind_ω, lintegral_indicator_one hω_set, ae_iff]; simp only [not_le]
  rw [heq]; exact hint_meas (measurableSet_singleton 0)

/-- For jointly measurable disturbance processes `zeta i`, `IsAlmostSureBoundedDisturbance` reduces
to `0 ≤ zetaBar i`, `zetaBar i < P.gamma6`, and `μ {ω | ∀ᵐ t ≥ 0, |zeta i t ω| ≤ zetaBar i} = 1`. -/
theorem isAlmostSureBoundedDisturbance_iff_prob_eq_one_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {P : UftSmcParams} {zeta : Fin 3 → ℝ → Ω → ℝ}
    {zetaBar : Fin 3 → ℝ} (hmeas : ∀ i, Measurable (Function.uncurry (zeta i))) :
    IsAlmostSureBoundedDisturbance μ P zeta zetaBar ↔
      ∀ i : Fin 3, 0 ≤ zetaBar i ∧ zetaBar i < P.gamma6 ∧
        μ {ω | ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i} = 1 := by
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨And.right, fun h1 ↦ ⟨(measurableSet_ae_abs_le_of_measurable_uncurry (hmeas i)
    (zetaBar i)).nullMeasurableSet, h1⟩⟩

/-! ## 3. Pathwise and Almost-Sure Finite-Time Reaching of the Sliding Manifold -/

namespace UftSmcParams

/-- Helper: nonsmooth Lyapunov dissipation estimate on `[a, b]` (`a ≤ b`) along any absolutely
continuous Filippov solution of `P.stochasticSlidingRHS`. -/
private theorem ae_deriv_abs_le_of_stochasticSlidingRHS (P : UftSmcParams)
    {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3} {xi r zeta si : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsi_ac : ODE.IsAbsolutelyContinuousOn si a b)
    (hsi_inc : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t))
    (hr_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      |r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc a b), |zeta t| ≤ zetaBar i) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), si t ≠ 0 →
      deriv (fun τ ↦ |si τ|) t ≤ -P.gamma4 * |si t| ^ P.beta -
        P.gamma5 * statePower P.q (si t) - P.robustnessMargin zetaBar i := by
  filter_upwards [ae_deriv_abs_eq_scalarSgn_mul hab hsi_ac, hsi_inc, hr_bdd, hzeta_bdd]
    with t ⟨_, _, hd_eq⟩ ⟨ν, hν, hv_eq⟩ hrt hzt hne
  have hsgn_mul : ODE.scalarSgn (si t) * ν = 1 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [ODE.setValuedSgn_of_neg hneg, Set.mem_singleton_iff] at hν
      rw [hν, ODE.scalarSgn_of_neg hneg]; ring
    · rw [ODE.setValuedSgn_of_pos hpos, Set.mem_singleton_iff] at hν
      rw [hν, ODE.scalarSgn_of_pos hpos]; ring
  have hr_pair : ODE.scalarSgn (si t) * r t ≤
      (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one _)).trans hrt))
  have hz_pair : ODE.scalarSgn (si t) * zeta t ≤ zetaBar i :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one _)).trans hzt))
  rw [hd_eq, hv_eq, P.robustnessMargin_def]
  have hexpand : ODE.scalarSgn (si t) * (r t - ((ODE.scalarSgn (xi t) + P.mu i) *
      (sigma i + lam i) + (P.gamma4 * |si t| ^ P.beta + P.gamma5 * statePower P.q (si t) +
        P.gamma6)) * ν + zeta t) = ODE.scalarSgn (si t) * r t -
      ((ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i) +
        (P.gamma4 * |si t| ^ P.beta + P.gamma5 * statePower P.q (si t) + P.gamma6)) *
        (ODE.scalarSgn (si t) * ν) + ODE.scalarSgn (si t) * zeta t := by ring
  rw [hexpand, hsgn_mul, mul_one]; linarith

/-- **Deterministic pathwise finite-time reaching**: along any single realization `si : ℝ → ℝ`
solving `deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t)` on `[t0, ∞)`
under `0 ≤ sigma i + lam i`, `|r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i)`, and
`|zeta t| ≤ zetaBar i < P.gamma6`, `|si|` satisfies the strict nonsmooth Lyapunov decay away from
zero, `si` hits zero at `channelHittingTime t0 si` within
`|si t0| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))`, `0` belongs a.e. to the Filippov sliding set
at `si = 0`, and `si` stays zero for all `t ≥ channelHittingTime t0 si`. -/
theorem pathwise_finite_time_reaching (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ}
    {i : Fin 3} (hsl : 0 ≤ sigma i + lam i) (hzeta_lt : zetaBar i < P.gamma6)
    {xi r zeta si : ℝ → ℝ} {t0 : ℝ}
    (hsi_ac : ∀ T > t0, ODE.IsAbsolutelyContinuousOn si t0 T)
    (hsi_inc : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t))
    (hr_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), |zeta t| ≤ zetaBar i) :
    {t : ℝ | t0 ≤ t ∧ si t = 0}.Nonempty ∧
      (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), si t ≠ 0 →
        deriv (fun τ ↦ |si τ|) t ≤ -P.gamma4 * |si t| ^ P.beta -
          P.gamma5 * statePower P.q (si t) - P.robustnessMargin zetaBar i) ∧
      t0 ≤ channelHittingTime t0 si ∧
      channelHittingTime t0 si - t0 ≤ |si t0| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) ∧
      si (channelHittingTime t0 si) = 0 ∧
      (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        (0 : ℝ) ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) 0) ∧
      (∀ t ≥ channelHittingTime t0 si, si t = 0) := by
  have hmargin : 0 < P.robustnessMargin zetaBar i := P.robustnessMargin_pos hzeta_lt
  have hV_final := fun T (hT : T > t0) ↦
    P.ae_deriv_abs_le_of_stochasticSlidingRHS hT.le (hsi_ac T hT) (hsi_inc T hT)
      (hr_bdd T hT) (hzeta_bdd T hT)
  have hV_sub : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      0 < |si t| → deriv (fun τ ↦ |si τ|) t ≤ -P.gamma4 * |si t| ^ P.beta := fun T hT ↦ by
    filter_upwards [hV_final T hT] with t ht hpos
    have hpsi := mul_nonneg P.gamma5_pos.le (statePower_nonneg P.q (si t))
    linarith [ht (abs_pos.mp hpos)]
  obtain ⟨_, _, ⟨τ0, hτ0_ge, hτ0_abs⟩, hth_ge, hth_le, hth_zero, hstay, _⟩ :=
    finite_time_zero_of_ac_deriv_le (V := fun t ↦ |si t|) P.gamma4_pos P.beta_pos P.beta_lt_one
      (fun t _ ↦ abs_nonneg (si t))
      (fun T hT ↦ isAbsolutelyContinuousOn_abs hT.le (hsi_ac T hT)) hV_sub
  rw [← channelHittingTime_eq_hittingTimeZero_abs] at hth_ge hth_le hth_zero hstay
  rw [finiteTimeSettlingBound_def] at hth_le
  have hfil_zero : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      (0 : ℝ) ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) 0 := fun T hT ↦ by
    filter_upwards [hr_bdd T hT, hzeta_bdd T hT] with t hrt hzt
    exact P.zero_mem_stochasticSlidingRHS_at_zero hsl ((abs_add_le _ _).trans (by linarith))
  exact ⟨⟨τ0, hτ0_ge, abs_eq_zero.mp hτ0_abs⟩, hV_final, hth_ge, by linarith,
    abs_eq_zero.mp hth_zero, hfil_zero, fun t ht ↦ abs_eq_zero.mp (hstay t ht)⟩

/-- **Channelwise almost-sure finite-time reaching**: under `0 ≤ t0`, `0 ≤ sigma i + lam i`,
`zetaBar i < P.gamma6`, and the almost-sure disturbance, residual, and Filippov dynamics conditions
on `[t0, ∞)`, channel `i` reaches `{s_i = 0}` in finite time almost surely (`∀ᵐ ω ∂μ` and
probability `1`), obeys the Lyapunov decay and settling bound, and remains at zero thereafter. -/
theorem almost_sure_channel_finite_time_reaching {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3}
    {xi r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 : ℝ}
    (ht0 : 0 ≤ t0) (hsl : 0 ≤ sigma i + lam i) (hzeta_lt : zetaBar i < P.gamma6)
    (hzeta_ae : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zeta i t ω| ≤ zetaBar i)
    (hr : ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i))
    (hs_ac : ∀ᵐ ω ∂μ, ∀ T > t0, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T)
    (hs_inc : ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω)) :
    (∀ᵐ ω ∂μ, {t : ℝ | t0 ≤ t ∧ s i t ω = 0}.Nonempty) ∧
      μ {ω | {t : ℝ | t0 ≤ t ∧ s i t ω = 0}.Nonempty} = 1 ∧
      (∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), s i t ω ≠ 0 →
        deriv (fun τ ↦ |s i τ ω|) t ≤ -P.gamma4 * |s i t ω| ^ P.beta -
          P.gamma5 * statePower P.q (s i t ω) - P.robustnessMargin zetaBar i) ∧
      (∀ᵐ ω ∂μ, t0 ≤ channelHittingTime t0 (fun t ↦ s i t ω) ∧
        channelHittingTime t0 (fun t ↦ s i t ω) - t0 ≤
          |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))) ∧
      μ {ω | channelHittingTime t0 (fun t ↦ s i t ω) - t0 ≤
          |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))} = 1 ∧
      (∀ᵐ ω ∂μ,
        (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
          (0 : ℝ) ∈ P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) 0) ∧
        (∀ t ≥ channelHittingTime t0 (fun τ ↦ s i τ ω), s i t ω = 0)) := by
  have hall := (hzeta_ae.and (hr.and (hs_ac.and hs_inc))).mono
    fun ω ⟨hzω, hrω, hacω, hincω⟩ ↦ P.pathwise_finite_time_reaching hsl hzeta_lt hacω hincω hrω
      fun T _ ↦ ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht0.trans ht.1) hzω
  exact ⟨hall.mono fun _ h ↦ h.1, prob_eq_one_of_ae μ (hall.mono fun _ h ↦ h.1),
    hall.mono fun _ h ↦ h.2.1, hall.mono fun _ h ↦ ⟨h.2.2.1, h.2.2.2.1⟩,
    prob_eq_one_of_ae μ (hall.mono fun _ h ↦ h.2.2.2.1),
    hall.mono fun _ h ↦ ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- **Almost-sure finite-time reaching of the sliding manifold**: under
`IsAlmostSureBoundedDisturbance μ P zeta zetaBar`, `0 ≤ t0`, `0 ≤ sigma i + lam i`, and the
almost-sure residual bound and Filippov reaching inclusion on `[t0, ∞)`, every channel `i` reaches
`{s_i = 0}` in finite time almost surely and remains on the sliding manifold thereafter. -/
theorem almost_sure_finite_time_reaching {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ}
    {xi r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 : ℝ}
    (ht0 : 0 ≤ t0) (hsl : ∀ i, 0 ≤ sigma i + lam i)
    (hAss : IsAlmostSureBoundedDisturbance μ P zeta zetaBar)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i))
    (hs_ac : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T)
    (hs_inc : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω))
    (i : Fin 3) :
    (∀ᵐ ω ∂μ, {t : ℝ | t0 ≤ t ∧ s i t ω = 0}.Nonempty) ∧
      μ {ω | {t : ℝ | t0 ≤ t ∧ s i t ω = 0}.Nonempty} = 1 ∧
      (∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), s i t ω ≠ 0 →
        deriv (fun τ ↦ |s i τ ω|) t ≤ -P.gamma4 * |s i t ω| ^ P.beta -
          P.gamma5 * statePower P.q (s i t ω) - P.robustnessMargin zetaBar i) ∧
      (∀ᵐ ω ∂μ, t0 ≤ channelHittingTime t0 (fun t ↦ s i t ω) ∧
        channelHittingTime t0 (fun t ↦ s i t ω) - t0 ≤
          |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))) ∧
      μ {ω | channelHittingTime t0 (fun t ↦ s i t ω) - t0 ≤
          |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))} = 1 ∧
      (∀ᵐ ω ∂μ,
        (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
          (0 : ℝ) ∈ P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) 0) ∧
        (∀ t ≥ channelHittingTime t0 (fun τ ↦ s i τ ω), s i t ω = 0)) :=
  P.almost_sure_channel_finite_time_reaching μ ht0 (hsl i) (hAss.zetaBar_lt_gamma6 i)
    (((isAlmostSureBoundedDisturbance_iff_ae μ).mp hAss i).2.2) (hr i) (hs_ac i) (hs_inc i)

/-! ## 4. Almost-Sure Total Finite-Time Stabilization of the State Variables -/

/-- **Pathwise total state stabilization**: along `x : ℝ → EuclideanSpace ℝ (Fin 3)` with locally
AC `i`-th coordinate and `si t = P.slidingSurface x i t` (`t ≥ t0 ≥ 0`) solving the perturbed
Filippov inclusion, `x t i` reaches zero in finite time within the combined reaching + sliding
bound and remains zero thereafter. -/
theorem pathwise_total_state_stabilization (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ}
    {i : Fin 3} (hsl : 0 ≤ sigma i + lam i) (hzeta_lt : zetaBar i < P.gamma6)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {r zeta si : ℝ → ℝ} {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hx_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hsurf_eq : ∀ t ≥ t0, si t = P.slidingSurface x i t)
    (hsi_inc : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv si t ∈ P.stochasticSlidingRHS sigma lam i (x t i) (r t) (zeta t) (si t))
    (hr_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r t| ≤ (ODE.scalarSgn (x t i) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), |zeta t| ≤ zetaBar i) :
    let ts := channelHittingTime t0 si
    {t : ℝ | t0 ≤ t ∧ x t i = 0}.Nonempty ∧
      channelHittingTime t0 (fun t ↦ x t i) ≤
        ts + (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
      ts + (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ≤
        t0 + |si t0| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
          (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ ts + (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
        x t i = 0) ∧
      (∀ t ≥ t0 + |si t0| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
          (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
        x t i = 0) := by
  intro ts
  have hsi_ac : ∀ T > t0, ODE.IsAbsolutelyContinuousOn si t0 T := fun T hT ↦ by
    obtain ⟨v, hv, hrep⟩ := P.isAbsolutelyContinuousOn_slidingSurface ht0 hT.le
      (hx_ac T (ht0.trans_lt hT))
    exact ⟨v, hv, fun t ht ↦ by rw [hsurf_eq t ht.1, hsurf_eq t0 le_rfl, hrep t ht]⟩
  obtain ⟨_, _, hts_ge, hts_sub, _, _, hsi_zero⟩ :=
    P.pathwise_finite_time_reaching hsl hzeta_lt hsi_ac hsi_inc hr_bdd hzeta_bdd
  have hts_nn : 0 ≤ ts := ht0.trans hts_ge
  have hsurf_zero : ∀ t ≥ ts, P.slidingSurface x i t = 0 := fun t ht ↦ by
    rw [← hsurf_eq t (hts_ge.trans ht)]; exact hsi_zero t ht
  obtain ⟨_, ⟨τx, hτx_ge, hτx_zero⟩, _, hhit_ts_le, _, hstay_ts⟩ :=
    P.channel_finite_time_zero_of_equivSlidingDynamics
      (fun T hT ↦ (hx_ac T (hts_nn.trans_lt hT)).mono hts_nn hT.le le_rfl)
      (fun _ hT ↦ P.ae_deriv_eq_equivSlidingField_on_manifold hts_nn hx_ac hsurf_zero hT)
  rw [← channelHittingTime_eq_hittingTimeZero_abs] at hhit_ts_le
  have hmono_hit : channelHittingTime t0 (fun t ↦ x t i) ≤
      channelHittingTime ts (fun t ↦ x t i) := by
    rw [channelHittingTime_def, channelHittingTime_def]
    exact csInf_le_csInf ⟨t0, fun _ h ↦ h.1⟩ ⟨τx, hτx_ge, hτx_zero⟩
      fun _ h ↦ ⟨hts_ge.trans h.1, h.2⟩
  have htot_le : ts + (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ≤
      t0 + |si t0| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
        (P.mu i + 1) * |x ts i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) := by
    dsimp only [ts] at hts_sub ⊢; linarith
  exact ⟨⟨τx, hts_ge.trans hτx_ge, hτx_zero⟩, hmono_hit.trans hhit_ts_le, htot_le, hstay_ts,
    fun t ht ↦ hstay_ts t (htot_le.trans ht)⟩

/-- **Almost-sure total finite-time stabilization of each state channel**: under
`IsAlmostSureBoundedDisturbance μ P zeta zetaBar`, `0 ≤ t0`, `0 ≤ sigma i + lam i`, and locally AC
state trajectories `x · ω` whose sliding surfaces `s i t ω = P.slidingSurface (fun τ ↦ x τ ω) i t`
satisfy the perturbed Filippov sliding dynamics, `x t ω i` reaches zero in finite time almost
surely within the combined settling bound and stays zero thereafter. -/
theorem almost_sure_total_state_stabilization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin 3)} {r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 : ℝ}
    (ht0 : 0 ≤ t0) (hsl : ∀ i, 0 ≤ sigma i + lam i)
    (hAss : IsAlmostSureBoundedDisturbance μ P zeta zetaBar)
    (hx_ac : ∀ i, ∀ᵐ ω ∂μ, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ ω i) 0 T)
    (hsurf_eq : ∀ i, ∀ᵐ ω ∂μ, ∀ t ≥ t0, s i t ω = P.slidingSurface (fun τ ↦ x τ ω) i t)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (x t ω i) + P.mu i) * (sigma i + lam i))
    (hs_inc : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (x t ω i) (r i t ω) (zeta i t ω) (s i t ω))
    (i : Fin 3) :
    (∀ᵐ ω ∂μ,
      let ts := channelHittingTime t0 (fun t ↦ s i t ω)
      {t : ℝ | t0 ≤ t ∧ x t ω i = 0}.Nonempty ∧
        channelHittingTime t0 (fun t ↦ x t ω i) ≤
          ts + (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
        ts + (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ≤
          t0 + |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
            (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
        (∀ t ≥ ts + (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
          x t ω i = 0) ∧
        (∀ t ≥ t0 + |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
            (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
          x t ω i = 0)) ∧
      μ {ω | channelHittingTime t0 (fun t ↦ x t ω i) ≤
        t0 + |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
          (P.mu i + 1) * |x (channelHittingTime t0 (fun t ↦ s i t ω)) ω i| ^ (1 - P.omega) /
            (P.gamma1 * (1 - P.omega))} = 1 := by
  have hz_ae := ((isAlmostSureBoundedDisturbance_iff_ae μ).mp hAss i).2.2
  have hall := (hz_ae.and ((hx_ac i).and ((hsurf_eq i).and ((hr i).and (hs_inc i))))).mono
    fun ω ⟨hzω, hacω, hsurfω, hrω, hincω⟩ ↦
      P.pathwise_total_state_stabilization (hsl i) (hAss.zetaBar_lt_gamma6 i) ht0
        hacω hsurfω hincω hrω fun T _ ↦
          ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht0.trans ht.1) hzω
  exact ⟨hall, prob_eq_one_of_ae μ (hall.mono fun _ h ↦ h.2.1.trans h.2.2.1)⟩

/-- **Almost-sure full-state convergence to the origin**: when all three channels satisfy the
hypotheses of `almost_sure_total_state_stabilization`, almost every realization `x · ω` reaches
`0 : EuclideanSpace ℝ (Fin 3)` in finite time and remains at `0` thereafter. -/
theorem almost_sure_state_origin_stabilization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin 3)} {r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 : ℝ}
    (ht0 : 0 ≤ t0) (hsl : ∀ i, 0 ≤ sigma i + lam i)
    (hAss : IsAlmostSureBoundedDisturbance μ P zeta zetaBar)
    (hx_ac : ∀ i, ∀ᵐ ω ∂μ, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ ω i) 0 T)
    (hsurf_eq : ∀ i, ∀ᵐ ω ∂μ, ∀ t ≥ t0, s i t ω = P.slidingSurface (fun τ ↦ x τ ω) i t)
    (hr : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (x t ω i) + P.mu i) * (sigma i + lam i))
    (hs_inc : ∀ i, ∀ᵐ ω ∂μ, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (x t ω i) (r i t ω) (zeta i t ω) (s i t ω)) :
    ∀ᵐ ω ∂μ, ∃ T_fin ≥ t0, ∀ t ≥ T_fin, x t ω = 0 := by
  have hc := fun i ↦ (P.almost_sure_total_state_stabilization μ ht0 hsl hAss hx_ac hsurf_eq hr
    hs_inc i).1
  filter_upwards [hc 0, hc 1, hc 2] with ω h0 h1 h2
  let Bnd : Fin 3 → ℝ := fun i ↦
    let ts := channelHittingTime t0 (fun t ↦ s i t ω)
    t0 + |s i t0 ω| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) +
      (P.mu i + 1) * |x ts ω i| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))
  refine ⟨max t0 (max (Bnd 0) (max (Bnd 1) (Bnd 2))), le_max_left _ _, fun t ht ↦ ?_⟩
  have hmax : max (Bnd 0) (max (Bnd 1) (Bnd 2)) ≤ t := (le_max_right _ _).trans ht
  ext i; fin_cases i
  · exact h0.2.2.2.2 t ((le_max_left _ _).trans hmax)
  · exact h1.2.2.2.2 t (((le_max_left _ _).trans (le_max_right _ _)).trans hmax)
  · exact h2.2.2.2.2 t (((le_max_right _ _).trans (le_max_right _ _)).trans hmax)

end UftSmcParams

/-! ## 5. High-Probability Disturbance Bounds, Probabilistic Reaching, and Stochastic Witnesses -/

namespace UftSmcParams

/-- Deterministic reaching-time upper bound
$\widehat{T}_{s,i} = t_0 + |s_{\mathrm{init}}|^{1 - \beta} / (\gamma_4 (1 - \beta))$. -/
noncomputable def detReachingBound (P : UftSmcParams) (t0 sInit : ℝ) : ℝ :=
  t0 + |sInit| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta))

/-- Definitional formula for `detReachingBound`. -/
theorem detReachingBound_def (P : UftSmcParams) (t0 sInit : ℝ) :
    P.detReachingBound t0 sInit =
      t0 + |sInit| ^ (1 - P.beta) / (P.gamma4 * (1 - P.beta)) := by rfl

/-- Agreement of `detReachingBound` with `finiteTimeSettlingBound`. -/
theorem detReachingBound_eq_finiteTimeSettlingBound (P : UftSmcParams) (t0 sInit : ℝ) :
    P.detReachingBound t0 sInit = finiteTimeSettlingBound t0 |sInit| P.gamma4 P.beta := by
  rw [detReachingBound_def, finiteTimeSettlingBound_def]

/-- When `sInit = 0`, `detReachingBound` equals `t0`. -/
@[simp, grind =]
theorem detReachingBound_zero (P : UftSmcParams) (t0 : ℝ) :
    P.detReachingBound t0 0 = t0 := by
  rw [P.detReachingBound_eq_finiteTimeSettlingBound, abs_zero,
    finiteTimeSettlingBound_zero_val P.beta_lt_one]

/-- Lower bound `t0 ≤ P.detReachingBound t0 sInit`. -/
theorem le_detReachingBound (P : UftSmcParams) (t0 sInit : ℝ) :
    t0 ≤ P.detReachingBound t0 sInit := by
  rw [P.detReachingBound_eq_finiteTimeSettlingBound]
  exact le_finiteTimeSettlingBound (abs_nonneg sInit) P.gamma4_pos P.beta_lt_one

end UftSmcParams

/-- Extended-nonnegative-real supremum characterization of uniform sample-path boundedness on
`Set.Icc t0 T` (`0 ≤ c`), avoiding `Real.sSup` unbounded/empty junk values. -/
theorem sSup_ennreal_image_abs_le_iff {f : ℝ → ℝ} {t0 T c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun t ↦ ENNReal.ofReal |f t|) '' Set.Icc t0 T) ≤ ENNReal.ofReal c ↔
      ∀ t ∈ Set.Icc t0 T, |f t| ≤ c := by
  rw [sSup_le_iff, Set.forall_mem_image]
  exact forall₂_congr fun t _ ↦ ENNReal.ofReal_le_ofReal_iff hc

/-- Guarded `Real.sSup` characterization of uniform sample-path boundedness on `Set.Icc t0 T`
when `t0 ≤ T` and `(fun t ↦ |f t|) '' Set.Icc t0 T` is bounded above. -/
theorem csSup_image_abs_le_iff {f : ℝ → ℝ} {t0 T c : ℝ} (ht0T : t0 ≤ T)
    (hbdd : BddAbove ((fun t ↦ |f t|) '' Set.Icc t0 T)) :
    sSup ((fun t ↦ |f t|) '' Set.Icc t0 T) ≤ c ↔ ∀ t ∈ Set.Icc t0 T, |f t| ≤ c := by
  rw [csSup_le_iff hbdd ((Set.nonempty_Icc.mpr ht0T).image _), Set.forall_mem_image]

namespace UftSmcParams

/-- **Finite-horizon pathwise reaching on `[t0, T]`**: if `P.detReachingBound t0 sInit ≤ T`,
`zetaBar i < P.gamma6`, and a trajectory `si` starting at `si t0 = sInit` is absolutely continuous
on `[t0, T]` and solves `P.stochasticSlidingRHS` on `[t0, T]` with
`|r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i)` a.e. and `|zeta t| ≤ zetaBar i` on
`Set.Icc t0 T`, then `si` hits zero inside `Set.Icc t0 T` and `channelHittingTime t0 si ≤
P.detReachingBound t0 sInit`. -/
theorem pathwise_finite_time_reaching_on_Icc (P : UftSmcParams)
    {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3} (hzeta_lt : zetaBar i < P.gamma6)
    {xi r zeta si : ℝ → ℝ} {t0 T sInit : ℝ}
    (hT_hat : P.detReachingBound t0 sInit ≤ T) (hinit : si t0 = sInit)
    (hsi_ac : ODE.IsAbsolutelyContinuousOn si t0 T)
    (hsi_inc : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv si t ∈ P.stochasticSlidingRHS sigma lam i (xi t) (r t) (zeta t) (si t))
    (hr_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r t| ≤ (ODE.scalarSgn (xi t) + P.mu i) * (sigma i + lam i))
    (hzeta_bdd : ∀ t ∈ Set.Icc t0 T, |zeta t| ≤ zetaBar i) :
    {t ∈ Set.Icc t0 T | si t = 0}.Nonempty ∧
      t0 ≤ channelHittingTime t0 si ∧ channelHittingTime t0 si ≤ P.detReachingBound t0 sInit := by
  let Ts : ℝ := P.detReachingBound t0 sInit
  have hTs_ge : t0 ≤ Ts := P.le_detReachingBound t0 sInit
  by_cases hs0 : sInit = 0
  · have hsi0 : si t0 = 0 := hinit.trans hs0
    refine ⟨⟨t0, ⟨le_rfl, hTs_ge.trans hT_hat⟩, hsi0⟩, ?_, ?_⟩ <;>
      rw [channelHittingTime_of_eq_zero hsi0]
    exact hTs_ge
  · have hsub : Set.Icc t0 Ts ⊆ Set.Icc t0 T := Set.Icc_subset_Icc_right hT_hat
    have hsi_ac_Ts : ODE.IsAbsolutelyContinuousOn si t0 Ts := hsi_ac.mono le_rfl hTs_ge hT_hat
    have hV_ac := isAbsolutelyContinuousOn_abs hTs_ge hsi_ac_Ts
    have hzeta_ae : ∀ᵐ t ∂volume.restrict (Set.Icc t0 Ts), |zeta t| ≤ zetaBar i :=
      (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hzeta_bdd t (hsub ht)
    have hV_final := P.ae_deriv_abs_le_of_stochasticSlidingRHS hTs_ge hsi_ac_Ts
      (ae_restrict_of_ae_restrict_of_subset hsub hsi_inc)
      (ae_restrict_of_ae_restrict_of_subset hsub hr_bdd) hzeta_ae
    have hV_deriv : ∀ᵐ τ ∂volume.restrict (Set.Icc t0 Ts),
        0 < |si τ| → deriv (fun u ↦ |si u|) τ ≤ -P.gamma4 * |si τ| ^ P.beta := by
      filter_upwards [hV_final] with τ hτ hpos
      have hpsi := mul_nonneg P.gamma5_pos.le (statePower_nonneg P.q (si τ))
      linarith [hτ (abs_pos.mp hpos), P.robustnessMargin_pos hzeta_lt]
    have hex_zero : ∃ τ ∈ Set.Icc t0 Ts, si τ = 0 := by
      by_contra hno; push Not at hno
      have hpos : ∀ τ ∈ Set.Icc t0 Ts, 0 < |si τ| := fun τ hτ ↦ abs_pos.mpr (hno τ hτ)
      have hdec := rpow_one_sub_le_of_ac_deriv_le hTs_ge P.beta_lt_one hV_ac hpos hV_deriv
      have hg4 : P.gamma4 ≠ 0 := P.gamma4_pos.ne'
      have hb1 : 1 - P.beta ≠ 0 := P.one_sub_beta_pos.ne'
      have hrhs : |si t0| ^ (1 - P.beta) - P.gamma4 * (1 - P.beta) * (Ts - t0) = 0 := by
        dsimp only [Ts]; rw [P.detReachingBound_def, hinit]; field_simp [hg4, hb1]; ring
      rw [hrhs] at hdec
      exact not_lt_of_ge hdec (Real.rpow_pos_of_pos (hpos Ts ⟨hTs_ge, le_rfl⟩) (1 - P.beta))
    obtain ⟨τ0, hτ0, hsi_τ0⟩ := hex_zero
    rw [channelHittingTime_def]
    exact ⟨⟨τ0, hsub hτ0, hsi_τ0⟩,
      le_csInf (s := {t : ℝ | t0 ≤ t ∧ si t = 0}) ⟨τ0, hτ0.1, hsi_τ0⟩ fun _ h ↦ h.1,
      (csInf_le (s := {t : ℝ | t0 ≤ t ∧ si t = 0}) ⟨t0, fun _ h ↦ h.1⟩ ⟨hτ0.1, hsi_τ0⟩).trans
        hτ0.2⟩

/-- Core outer-measure monotonicity from the finite-horizon disturbance event to the finite-time
reaching event on `[t0, T]`. -/
theorem measure_le_hitting_time_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3}
    {xi r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 T sInit : ℝ}
    (hzeta_lt : zetaBar i < P.gamma6) (hT_hat : P.detReachingBound t0 sInit ≤ T)
    (hs_init : ∀ᵐ ω ∂μ, s i t0 ω = sInit)
    (hs_ac : ∀ᵐ ω ∂μ, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T)
    (hs_inc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω))
    (hr : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i)) :
    μ {ω | ∀ t ∈ Set.Icc t0 T, |zeta i t ω| ≤ zetaBar i} ≤
      μ {ω | {t ∈ Set.Icc t0 T | s i t ω = 0}.Nonempty ∧
        channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit} := by
  have hgood := hs_init.and (hs_ac.and (hs_inc.and hr))
  let G : Set Ω := {ω | s i t0 ω = sInit ∧
    ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i))}
  let B : Set Ω := {ω | {t ∈ Set.Icc t0 T | s i t ω = 0}.Nonempty ∧
    channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit}
  have hsub : {ω | ∀ t ∈ Set.Icc t0 T, |zeta i t ω| ≤ zetaBar i} ⊆ B ∪ Gᶜ := fun ω hω ↦ by
    by_cases hG : ω ∈ G
    · obtain ⟨h1, h2, h3, h4⟩ := hG
      have hreach := P.pathwise_finite_time_reaching_on_Icc hzeta_lt hT_hat h1 h2 h3 h4 hω
      exact Or.inl ⟨hreach.1, hreach.2.2⟩
    · exact Or.inr hG
  exact (measure_mono hsub).trans
    ((measure_union_le B Gᶜ).trans_eq (by rw [mem_ae_iff.mp hgood, add_zero]))

/-- **Finite-time reaching with prescribed probability (`μ.real` form)**: if `zetaBar i < P.gamma6`,
`P.detReachingBound t0 sInit ≤ T`, almost every realization solves the perturbed Filippov sliding
inclusion on `[t0, T]` starting at `sInit` under the residual bound, and
`1 - eps ≤ μ.real {ω | ∀ t ∈ Set.Icc t0 T, |zeta i t ω| ≤ zetaBar i}`, then with probability at
least `1 - eps`, `s i · ω` hits zero on `[t0, T]` with
`channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit`. -/
theorem prob_hitting_time_le_of_high_prob_disturbance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : UftSmcParams)
    {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3}
    {xi r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 T sInit eps : ℝ}
    (hzeta_lt : zetaBar i < P.gamma6) (hT_hat : P.detReachingBound t0 sInit ≤ T)
    (hs_init : ∀ᵐ ω ∂μ, s i t0 ω = sInit)
    (hs_ac : ∀ᵐ ω ∂μ, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T)
    (hs_inc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω))
    (hr : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i))
    (hprob : 1 - eps ≤ μ.real {ω | ∀ t ∈ Set.Icc t0 T, |zeta i t ω| ≤ zetaBar i}) :
    1 - eps ≤
        μ.real {ω | {t ∈ Set.Icc t0 T | s i t ω = 0}.Nonempty ∧
          channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit} ∧
      1 - eps ≤
        μ.real {ω | channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit} := by
  have hμ := P.measure_le_hitting_time_event μ hzeta_lt hT_hat hs_init hs_ac hs_inc hr
  have h1 := hprob.trans (ENNReal.toReal_mono (measure_ne_top μ _) hμ)
  exact ⟨h1, h1.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ h ↦ h.2))⟩

/-- **Finite-time reaching with prescribed probability (`ℝ≥0∞` supremum form)**: under
`0 ≤ zetaBar i < P.gamma6`, `P.detReachingBound t0 sInit ≤ T`, and
`ENNReal.ofReal (1 - eps) ≤ μ {ω | sSup ((fun t ↦ ENNReal.ofReal |zeta i t ω|) '' Set.Icc t0 T) ≤
ENNReal.ofReal (zetaBar i)}`, the reaching probability satisfies `ENNReal.ofReal (1 - eps) ≤ μ ...`.
-/
theorem prob_hitting_time_le_of_high_prob_disturbance_ennreal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : UftSmcParams) {sigma lam zetaBar : Fin 3 → ℝ} {i : Fin 3}
    {xi r zeta s : Fin 3 → ℝ → Ω → ℝ} {t0 T sInit eps : ℝ}
    (hzeta_nn : 0 ≤ zetaBar i) (hzeta_lt : zetaBar i < P.gamma6)
    (hT_hat : P.detReachingBound t0 sInit ≤ T) (hs_init : ∀ᵐ ω ∂μ, s i t0 ω = sInit)
    (hs_ac : ∀ᵐ ω ∂μ, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t ω) t0 T)
    (hs_inc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ s i τ ω) t ∈
        P.stochasticSlidingRHS sigma lam i (xi i t ω) (r i t ω) (zeta i t ω) (s i t ω))
    (hr : ∀ᵐ ω ∂μ, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      |r i t ω| ≤ (ODE.scalarSgn (xi i t ω) + P.mu i) * (sigma i + lam i))
    (hprob : ENNReal.ofReal (1 - eps) ≤
      μ {ω | sSup ((fun t ↦ ENNReal.ofReal |zeta i t ω|) '' Set.Icc t0 T) ≤
        ENNReal.ofReal (zetaBar i)}) :
    ENNReal.ofReal (1 - eps) ≤
        μ {ω | {t ∈ Set.Icc t0 T | s i t ω = 0}.Nonempty ∧
          channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit} ∧
      ENNReal.ofReal (1 - eps) ≤
        μ {ω | channelHittingTime t0 (fun t ↦ s i t ω) ≤ P.detReachingBound t0 sInit} := by
  have hev : {ω | sSup ((fun t ↦ ENNReal.ofReal |zeta i t ω|) '' Set.Icc t0 T) ≤
      ENNReal.ofReal (zetaBar i)} = {ω | ∀ t ∈ Set.Icc t0 T, |zeta i t ω| ≤ zetaBar i} := by
    ext ω; exact sSup_ennreal_image_abs_le_iff hzeta_nn
  rw [hev] at hprob
  have h1 := hprob.trans
    (P.measure_le_hitting_time_event μ hzeta_lt hT_hat hs_init hs_ac hs_inc hr)
  exact ⟨h1, h1.trans (measure_mono fun _ h ↦ h.2)⟩

end UftSmcParams

/-- Asymmetric two-point probability measure `(3 / 4) • δ_false + (1 / 4) • δ_true` on `Bool`. -/
noncomputable def benchmarkProbMeasure : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true

/-- Definitional formula for `benchmarkProbMeasure`. -/
theorem benchmarkProbMeasure_def :
    benchmarkProbMeasure =
      (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true := by rfl

/-- `benchmarkProbMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasure_benchmarkProbMeasure :
    IsProbabilityMeasure benchmarkProbMeasure where
  measure_univ := by
    rw [benchmarkProbMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num, ENNReal.div_self h40 h4t]

/-- Evaluation `benchmarkProbMeasure {false} = 3 / 4`. -/
@[simp, grind =]
theorem benchmarkProbMeasure_singleton_false :
    benchmarkProbMeasure {false} = 3 / 4 := by rw [benchmarkProbMeasure_def]; simp

/-- Evaluation `benchmarkProbMeasure {true} = 1 / 4`. -/
@[simp, grind =]
theorem benchmarkProbMeasure_singleton_true :
    benchmarkProbMeasure {true} = 1 / 4 := by rw [benchmarkProbMeasure_def]; simp

/-- Real-measure evaluation `benchmarkProbMeasure.real {false} = 3 / 4`. -/
@[simp, grind =]
theorem benchmarkProbMeasure_real_singleton_false :
    benchmarkProbMeasure.real {false} = 3 / 4 := by
  rw [Measure.real_def, benchmarkProbMeasure_singleton_false]; simp [ENNReal.toReal_div]

/-- **Non-vacuity witness for almost-sure finite-time reaching**: on `(Bool, benchmarkProbMeasure)`
with `sectionSixParams`, `sInit = 1`, oscillatory state `Real.sin t`, nonzero residual `± 1 / 2`,
and biased non-zero-mean random disturbance `if b then 2 else 1` (expectation `5 / 4 ≠ 0`),
`IsAlmostSureBoundedDisturbance` holds and global Filippov trajectories reach `{s_i = 0}` almost
surely no later than `125 / 43`. -/
theorem sectionSix_almost_sure_reaching_witness :
    let zetaAS : Fin 3 → ℝ → Bool → ℝ := fun _ _ b ↦ if b then 2 else 1
    let zetaBar : Fin 3 → ℝ := fun _ ↦ 2
    let sigma : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let xi : Fin 3 → ℝ → Bool → ℝ := fun _ t _ ↦ Real.sin t
    let rAS : Fin 3 → ℝ → Bool → ℝ := fun _ _ b ↦ if b then 1 / 2 else -(1 / 2)
    IsAlmostSureBoundedDisturbance benchmarkProbMeasure sectionSixParams zetaAS zetaBar ∧
      ∃ s : Fin 3 → ℝ → Bool → ℝ,
        (∀ i b, s i 0 b = 1) ∧
        (∀ i b, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t b) 0 T) ∧
        (∀ i b, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
          deriv (fun τ ↦ s i τ b) t ∈
            sectionSixParams.stochasticSlidingRHS sigma lam i (xi i t b) (rAS i t b)
              (zetaAS i t b) (s i t b)) ∧
        (∀ i, ∀ᵐ b ∂benchmarkProbMeasure,
          channelHittingTime 0 (fun t ↦ s i t b) ≤ 125 / 43 ∧
            ∀ t ≥ channelHittingTime 0 (fun τ ↦ s i τ b), s i t b = 0) := by
  intro zetaAS zetaBar sigma lam xi rAS
  have hAss : IsAlmostSureBoundedDisturbance benchmarkProbMeasure sectionSixParams
      zetaAS zetaBar := by
    rw [isAlmostSureBoundedDisturbance_iff_ae benchmarkProbMeasure]; intro i
    refine ⟨by norm_num [zetaBar], by simp [zetaBar]; norm_num, Eventually.of_forall fun b ↦ ?_⟩
    exact Eventually.of_forall fun _ ↦ by cases b <;> dsimp [zetaAS, zetaBar] <;> norm_num
  have hsl : ∀ i : Fin 3, 0 ≤ sigma i + lam i := fun _ ↦ by dsimp [sigma, lam]; norm_num
  have hr_pw : ∀ (i : Fin 3) (b : Bool) (t : ℝ),
      |rAS i t b| ≤ (ODE.scalarSgn (xi i t b) + sectionSixParams.mu i) * (sigma i + lam i) := by
    intro i b t
    have hsgn : -1 ≤ ODE.scalarSgn (xi i t b) := (abs_le.mp (ODE.abs_scalarSgn_le_one _)).1
    have hmu : sectionSixParams.mu i = 7 / 5 := sectionSixParams_mu_apply i
    have hr_abs : |rAS i t b| = 1 / 2 := by cases b <;> dsimp [rAS] <;> norm_num
    rw [hr_abs, hmu]; dsimp [sigma, lam]; nlinarith
  have hex : ∀ (i : Fin 3) (b : Bool), ∃ si : ℝ → ℝ,
      si 0 = 1 ∧ (∀ T > 0, ODE.IsAbsolutelyContinuousOn si 0 T) ∧
      (∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        deriv si t ∈ sectionSixParams.stochasticSlidingRHS sigma lam i (xi i t b) (rAS i t b)
          (zetaAS i t b) (si t)) := fun i b ↦ by
    obtain ⟨si, h0, _, hac, hinc⟩ := sectionSixParams.exists_stochasticSliding_trajectory
      (hsl i) 0 1 (zetaBar := zetaBar i) (hAss.zetaBar_lt_gamma6 i)
      (xi := fun t ↦ xi i t b) (r := fun t ↦ rAS i t b) (zeta := fun t ↦ zetaAS i t b)
      (fun _ _ ↦ Real.continuous_sin.measurable.aemeasurable)
      (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ Eventually.of_forall fun t ↦ hr_pw i b t)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by cases b <;> dsimp [zetaAS, zetaBar] <;> norm_num)
    exact ⟨si, h0, hac, hinc⟩
  choose sRaw hsRaw_init hsRaw_ac hsRaw_inc using hex
  let s : Fin 3 → ℝ → Bool → ℝ := fun i t b ↦ sRaw i b t
  have hs_init : ∀ i b, s i 0 b = 1 := fun i b ↦ hsRaw_init i b
  have hs_ac : ∀ i b, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t b) 0 T :=
    fun i b ↦ hsRaw_ac i b
  have hs_inc : ∀ i b, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ s i τ b) t ∈
        sectionSixParams.stochasticSlidingRHS sigma lam i (xi i t b) (rAS i t b)
          (zetaAS i t b) (s i t b) := fun i b ↦ hsRaw_inc i b
  refine ⟨hAss, s, hs_init, hs_ac, hs_inc, fun i ↦ ?_⟩
  have hthm := sectionSixParams.almost_sure_finite_time_reaching benchmarkProbMeasure le_rfl hsl
    hAss (xi := xi) (r := rAS) (zeta := zetaAS) (s := s)
    (fun j ↦ Eventually.of_forall fun b _ _ ↦ Eventually.of_forall fun t ↦ hr_pw j b t)
    (fun j ↦ Eventually.of_forall (hs_ac j)) (fun j ↦ Eventually.of_forall (hs_inc j)) i
  filter_upwards [hthm.2.2.2.1, hthm.2.2.2.2.2] with b hb_hit hb_stay
  have hbound : |s i 0 b| ^ (1 - sectionSixParams.beta) /
      (sectionSixParams.gamma4 * (1 - sectionSixParams.beta)) = 125 / 43 := by
    rw [hs_init i b, abs_one, Real.one_rpow, sectionSixParams_gamma4, sectionSixParams_beta]
    norm_num
  exact ⟨by linarith [hb_hit.2], hb_stay.2⟩

/-- **Non-vacuity and sharpness witness for probabilistic reaching**: on
`(Bool, benchmarkProbMeasure)` with `sectionSixParams`, `sInit = 1`, `T = 4`, `eps = 1 / 4`,
admissible residual `if b then -(3 / 10) else 0`, and disturbance `if b then 10 else 1`:
`IsAlmostSureBoundedDisturbance` fails for every `zetaBar`, the outlier `b = true` stays at
`s ≡ 1 ≠ 0`, and `prob_hitting_time_le_of_high_prob_disturbance` gives sharp probability `3 / 4`. -/
theorem sectionSix_high_prob_reaching_witness :
    let zetaHP : Fin 3 → ℝ → Bool → ℝ := fun _ _ b ↦ if b then 10 else 1
    let rHP : Fin 3 → ℝ → Bool → ℝ := fun _ _ b ↦ if b then -(3 / 10) else 0
    let zetaBar : Fin 3 → ℝ := fun _ ↦ 2; let eps : ℝ := 1 / 4
    let sigma : Fin 3 → ℝ := fun _ ↦ 1; let lam : Fin 3 → ℝ := fun _ ↦ 1 / 2
    eps ∈ Set.Ioo (0 : ℝ) 1 ∧ sectionSixParams.detReachingBound 0 1 ≤ 4 ∧
      (∀ i, 1 - eps ≤
        benchmarkProbMeasure.real {b | ∀ t ∈ Set.Icc (0 : ℝ) 4, |zetaHP i t b| ≤ zetaBar i}) ∧
      (∀ zBar : Fin 3 → ℝ,
        ¬ IsAlmostSureBoundedDisturbance benchmarkProbMeasure sectionSixParams zetaHP zBar) ∧
      ∃ s : Fin 3 → ℝ → Bool → ℝ,
        (∀ i b, s i 0 b = 1) ∧
        (∀ i b, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t b) 0 4) ∧
        (∀ i b, ∀ᵐ t ∂volume.restrict (Set.Icc 0 4),
          deriv (fun τ ↦ s i τ b) t ∈
            sectionSixParams.stochasticSlidingRHS sigma lam i 0 (rHP i t b)
              (zetaHP i t b) (s i t b)) ∧
        (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 4, s i t true ≠ 0) ∧
        (∀ i,
          1 - eps ≤
            benchmarkProbMeasure.real
              {b | {t ∈ Set.Icc (0 : ℝ) 4 | s i t b = 0}.Nonempty ∧
                channelHittingTime 0 (fun t ↦ s i t b) ≤ sectionSixParams.detReachingBound 0 1} ∧
          benchmarkProbMeasure.real
            {b | {t ∈ Set.Icc (0 : ℝ) 4 | s i t b = 0}.Nonempty ∧
              channelHittingTime 0 (fun t ↦ s i t b) ≤
                sectionSixParams.detReachingBound 0 1} = 3 / 4) := by
  intro zetaHP rHP zetaBar eps sigma lam
  have heps : eps ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [eps]; constructor <;> norm_num
  have hdet_eq : sectionSixParams.detReachingBound 0 1 = 125 / 43 := by
    rw [sectionSixParams.detReachingBound_def, abs_one, Real.one_rpow,
      sectionSixParams_gamma4, sectionSixParams_beta]; norm_num
  have hdet_le : sectionSixParams.detReachingBound 0 1 ≤ 4 := by rw [hdet_eq]; norm_num
  have hdist_event : ∀ i : Fin 3,
      {b : Bool | ∀ t ∈ Set.Icc (0 : ℝ) 4, |zetaHP i t b| ≤ zetaBar i} = {false} := fun i ↦ by
    ext b; cases b
    · simp [zetaHP, zetaBar]
    · simp only [zetaHP, zetaBar, ↓reduceIte, mem_ofPred_eq, mem_singleton_iff, Bool.true_eq_false,
        iff_false, not_forall]; exact ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num⟩
  have hprob_in : ∀ i : Fin 3, 1 - eps ≤
      benchmarkProbMeasure.real {b | ∀ t ∈ Set.Icc (0 : ℝ) 4, |zetaHP i t b| ≤ zetaBar i} :=
    fun i ↦ by rw [hdist_event i, benchmarkProbMeasure_real_singleton_false]; dsimp [eps]; norm_num
  have hnot_ass : ∀ zBar : Fin 3 → ℝ,
      ¬ IsAlmostSureBoundedDisturbance benchmarkProbMeasure sectionSixParams zetaHP zBar := by
    intro zBar hAss
    have hlt : zBar 0 < 277 / 100 := by simpa using hAss.zetaBar_lt_gamma6 0
    have hae := ((isAlmostSureBoundedDisturbance_iff_ae benchmarkProbMeasure).mp hAss 0).2.2
    have htrue : ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zetaHP 0 t true| ≤ zBar 0 := by
      by_contra hnot
      have hsub : ({true} : Set Bool) ⊆
          {b : Bool | ¬ ∀ᵐ t ∂volume.restrict (Set.Ici 0), |zetaHP 0 t b| ≤ zBar 0} :=
        fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact hnot
      have hzero : benchmarkProbMeasure {true} = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (mem_ae_iff.mp hae).le)
      rw [benchmarkProbMeasure_singleton_true] at hzero; norm_num at hzero
    have hne0 : NeZero (volume.restrict (Set.Ici (0 : ℝ))) := ⟨fun h0 ↦ by
      have hsub01 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ h ↦ h.1
      have h1 := congrArg (fun ν : Measure ℝ ↦ ν (Set.Icc 0 1)) h0
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub01,
        Real.volume_Icc] at h1
      simp at h1⟩
    obtain ⟨t, ht⟩ := htrue.exists
    simp only [zetaHP, ↓reduceIte] at ht; norm_num at ht; linarith
  have hsl : ∀ i : Fin 3, 0 ≤ sigma i + lam i := fun _ ↦ by dsimp [sigma, lam]; norm_num
  have hr_pw : ∀ (i : Fin 3) (b : Bool) (t : ℝ),
      |rHP i t b| ≤ (ODE.scalarSgn 0 + sectionSixParams.mu i) * (sigma i + lam i) := by
    intro i b t; rw [ODE.scalarSgn_zero, zero_add, sectionSixParams_mu_apply i]
    cases b <;> dsimp [rHP, sigma, lam] <;> norm_num
  have hex_false : ∀ i : Fin 3, ∃ yf : ℝ → ℝ, yf 0 = 1 ∧
      ODE.IsAbsolutelyContinuousOn yf 0 4 ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 4),
        deriv yf t ∈ sectionSixParams.stochasticSlidingRHS sigma lam i 0 0 1 (yf t)) := fun i ↦ by
    obtain ⟨yf, h0, _, hac, hinc⟩ := sectionSixParams.exists_stochasticSliding_trajectory
      (hsl i) 0 1 (zetaBar := 2) (by simp; norm_num)
      (xi := fun _ ↦ 0) (r := fun _ ↦ 0) (zeta := fun _ ↦ 1)
      (fun _ _ ↦ aemeasurable_const) (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by
        rw [abs_zero]
        exact mul_nonneg (sectionSixParams.scalarSgn_add_mu_pos i 0).le (hsl i))
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
    exact ⟨yf, h0, hac 4 (by norm_num), hinc 4 (by norm_num)⟩
  choose yf hyf0 hyf_ac hyf_inc using hex_false
  let s : Fin 3 → ℝ → Bool → ℝ := fun i t b ↦ if b then 1 else yf i t
  have hs_init : ∀ i b, s i 0 b = 1 := fun i b ↦ by cases b <;> simp [s, hyf0]
  have hs_ac : ∀ i b, ODE.IsAbsolutelyContinuousOn (fun t ↦ s i t b) 0 4 := fun i b ↦ by
    cases b
    · exact hyf_ac i
    · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp [s]⟩
  have hs_inc : ∀ i b, ∀ᵐ t ∂volume.restrict (Set.Icc 0 4),
      deriv (fun τ ↦ s i τ b) t ∈
        sectionSixParams.stochasticSlidingRHS sigma lam i 0 (rHP i t b)
          (zetaHP i t b) (s i t b) := fun i b ↦ by
    cases b
    · simpa [s, rHP, zetaHP] using hyf_inc i
    · refine Eventually.of_forall fun t ↦ ⟨1, by simp [s], ?_⟩
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) t = _
      rw [deriv_const]; dsimp [s, rHP, zetaHP, sigma, lam]
      rw [ODE.scalarSgn_zero, sectionSixParams_mu_apply i, sectionSixParams_gamma4,
        sectionSixParams_beta, sectionSixParams_gamma5, sectionSixParams_q,
        sectionSixParams_gamma6, statePower_of_pos _ zero_lt_one, abs_one, Real.one_rpow,
        Real.one_rpow]; norm_num
  refine ⟨heps, hdet_le, hprob_in, hnot_ass, s, hs_init, hs_ac, hs_inc,
    fun _ _ _ ↦ by simp [s], fun i ↦ ?_⟩
  let xiZero : Fin 3 → ℝ → Bool → ℝ := fun _ _ _ ↦ 0
  have hcor := (sectionSixParams.prob_hitting_time_le_of_high_prob_disturbance
    benchmarkProbMeasure (sigma := sigma) (lam := lam) (zetaBar := zetaBar) (i := i)
    (xi := xiZero) (r := rHP) (zeta := zetaHP) (s := s)
    (by simp [zetaBar]; norm_num) hdet_le
    (Eventually.of_forall (hs_init i)) (Eventually.of_forall (hs_ac i))
    (Eventually.of_forall (hs_inc i))
    (Eventually.of_forall fun b ↦ Eventually.of_forall fun t ↦ hr_pw i b t) (hprob_in i)).1
  have hreach_event : {b : Bool | {t ∈ Set.Icc (0 : ℝ) 4 | s i t b = 0}.Nonempty ∧
      channelHittingTime 0 (fun t ↦ s i t b) ≤ sectionSixParams.detReachingBound 0 1} =
      {false} := by
    ext b; cases b
    · simp only [mem_ofPred_eq, mem_singleton_iff, iff_true]
      have hpw := sectionSixParams.pathwise_finite_time_reaching_on_Icc (sigma := sigma)
        (lam := lam) (zetaBar := zetaBar) (i := i) (xi := fun _ ↦ 0) (r := fun t ↦ rHP i t false)
        (zeta := fun t ↦ zetaHP i t false) (si := fun t ↦ s i t false)
        (by simp [zetaBar]; norm_num) hdet_le (hs_init i false)
        (hs_ac i false) (hs_inc i false) (Eventually.of_forall fun t ↦ hr_pw i false t)
        (fun t _ ↦ by simp [zetaHP, zetaBar])
      exact ⟨hpw.1, hpw.2.2⟩
    · simp only [mem_ofPred_eq, mem_singleton_iff, Bool.true_eq_false, iff_false]
      rintro ⟨⟨t, _, h0⟩, _⟩; simp [s] at h0
  exact ⟨hcor, by rw [hreach_event, benchmarkProbMeasure_real_singleton_false]⟩

export UftSmcParams (
  residualTerm residualTerm_def residualTerm_zero abs_residualTerm_le abs_residualTerm_chua_le
  stochasticSlidingRHS stochasticSlidingRHS_def mem_stochasticSlidingRHS_iff
  stochasticSlidingRHS_of_pos stochasticSlidingRHS_of_neg stochasticSlidingRHS_at_zero
  stochasticSlidingRHS_eq_two_selector zero_mem_stochasticSlidingRHS_at_zero
  exists_stochasticSliding_trajectory
  robustnessMargin robustnessMargin_def robustnessMargin_zero robustnessMargin_pos
  pathwise_finite_time_reaching almost_sure_channel_finite_time_reaching
  almost_sure_finite_time_reaching pathwise_total_state_stabilization
  almost_sure_total_state_stabilization almost_sure_state_origin_stabilization
  detReachingBound detReachingBound_def detReachingBound_eq_finiteTimeSettlingBound
  detReachingBound_zero le_detReachingBound pathwise_finite_time_reaching_on_Icc
  measure_le_hitting_time_event prob_hitting_time_le_of_high_prob_disturbance
  prob_hitting_time_le_of_high_prob_disturbance_ennreal
)

end Papers.arxiv_2610_35613
