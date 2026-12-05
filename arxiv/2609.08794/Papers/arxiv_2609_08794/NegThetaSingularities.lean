module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.NegThetaZeros
public import Papers.arxiv_2609_08794.InvariantAndAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Removable Singularities and Pole Structure for Negative $\theta$

Formalizes Lemma 4.9 (`poles_hatP_theta`) of `arXiv:2609.08794` for $\theta < 0$ and
$\xi \in (0, 1)$, proving that the poles $Z_{-\theta} / u$ of the individual $q$-trigonometric
building blocks are removable singularities of both $\mathrm{negR1Quot}_{\theta, \xi}$ and
$\hat{P}_{\xi, y, \theta}(z)$, and establishing analyticity of the dominant-pole numerator
`negR1QuotPF θ ξ` on an open disk strictly containing $|z| \le z_0$.

## Main declarations

- `negR1QuotExt`, `negThetaPExt`: removable-singularity extensions of `negR1Quot` and
  `negThetaP` via punctured limits `limUnder (𝓝[≠] z)`.
- `analyticAt_negR1QuotExt_of_negG_ne_zero`, `analyticAt_negThetaPExt_of_negG_ne_zero`,
  `poles_hatP_theta`: Lemma 4.9 (`poles_hatP_theta`), proving analyticity at every
  $z_0 \in \mathbb{C}$ with $g(z_0) \ne 0$.
- `exists_ball_analyticOnNhd_of_closedBall`: compactness extension from a closed disk to a
  strictly larger open disk.
- `negR1QuotPF`, `exists_analyticOnNhd_negR1QuotPF`: analyticity of
  $(z_0 - z)\,\mathrm{negR1QuotExt}_{\theta, \xi}(z)$ on a disk $|z| < z_1$ with $z_1 > z_0$.

## Source correspondence

Corresponds to Section 4.2 (Lemma 4.9, `\label{poles_hatP_theta}`, lines 1474--1510) and the
unconditional quotient denominator cancellation used in Corollary 4.13 of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped Topology

/-! ### 1. Removable-singularity extensions `negR1QuotExt` and `negThetaPExt` -/

/-- Removable-singularity extension of `negR1Quot θ ξ`, agreeing with `negR1Quot θ ξ` at every
point of continuity and taking the removable limit across $(u^{-1}) Z_{-\theta}$ when
$-1 < \theta < 0$. -/
noncomputable def negR1QuotExt (θ ξ : ℝ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) (negR1Quot θ ξ)

/-- Removable-singularity extension of `negThetaP θ ξ y`, agreeing with `negThetaP θ ξ y` at
every point of continuity and taking the removable limit across $(u^{-1}) Z_{-\theta}$ when
$-1 < \theta < 0$. -/
noncomputable def negThetaPExt (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) (negThetaP θ ξ y)

lemma negR1QuotExt_def (θ ξ : ℝ) (z : ℂ) :
    negR1QuotExt θ ξ z = limUnder (𝓝[≠] z) (negR1Quot θ ξ) := by
  unfold negR1QuotExt; rfl

lemma negThetaPExt_def (θ ξ y : ℝ) (z : ℂ) :
    negThetaPExt θ ξ y z = limUnder (𝓝[≠] z) (negThetaP θ ξ y) := by
  unfold negThetaPExt; rfl

lemma analyticAt_qSinShift_of_pos {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : y ≤ 0) {w : ℂ}
    (hw : q < 1 → w ∉ qPoleSet q) :
    AnalyticAt ℂ (fun z : ℂ ↦ qSinShift q z y) w := by
  rcases lt_or_ge q 1 with hlt | hge
  · exact analyticAt_qSinShift_of_notMem_qPoleSet hq hlt y (hw hlt)
  · exact (differentiable_qSinShift_of_one_le hge hy).analyticAt w

lemma analyticAt_qCosShift_of_pos {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : y ≤ 0) {w : ℂ}
    (hw : q < 1 → w ∉ qPoleSet q) :
    AnalyticAt ℂ (fun z : ℂ ↦ qCosShift q z y) w := by
  rcases lt_or_ge q 1 with hlt | hge
  · exact analyticAt_qCosShift_of_notMem_qPoleSet hq hlt y (hw hlt)
  · exact (differentiable_qCosShift_of_one_le hge hy).analyticAt w

lemma negR1QuotExt_eq_of_continuousAt {θ ξ : ℝ} {z : ℂ}
    (hc : ContinuousAt (negR1Quot θ ξ) z) :
    negR1QuotExt θ ξ z = negR1Quot θ ξ z := by
  rw [negR1QuotExt_def]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

lemma negThetaPExt_eq_of_continuousAt {θ ξ y : ℝ} {z : ℂ}
    (hc : ContinuousAt (negThetaP θ ξ y) z) :
    negThetaPExt θ ξ y z = negThetaP θ ξ y z := by
  rw [negThetaPExt_def]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

@[simp]
lemma negR1QuotExt_zero {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) : negR1QuotExt θ ξ 0 = 1 := by
  rw [negR1QuotExt_eq_of_continuousAt (analyticAt_negR1Quot_zero hθ ξ).continuousAt,
    negR1Quot_zero]

/-! ### 2. Removable-extension analyticity helpers and pole cancellation -/

private lemma limUnder_eventuallyEq_of_analyticAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    (fun z : ℂ ↦ limUnder (𝓝[≠] z) f) =ᶠ[𝓝 z₀] f := by
  filter_upwards [hf.eventually_analyticAt] with z hz
  exact (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

private lemma limUnder_eventuallyEq_of_punct {f φ : ℂ → ℂ} {z₀ : ℂ}
    (hφ : AnalyticAt ℂ φ z₀) (hf : f =ᶠ[𝓝[≠] z₀] φ) :
    (fun z : ℂ ↦ limUnder (𝓝[≠] z) f) =ᶠ[𝓝 z₀] φ ∧
      f =ᶠ[𝓝[≠] z₀] (fun z : ℂ ↦ limUnder (𝓝[≠] z) f) := by
  have h1 : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → f z = φ z := eventually_nhdsWithin_iff.mp hf
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (h1.and hφ.eventually_analyticAt)
  have hev : (fun z : ℂ ↦ limUnder (𝓝[≠] z) f) =ᶠ[𝓝 z₀] φ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with w hw
    by_cases hw0 : w = z₀
    · subst hw0
      exact ((hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hf.symm).limUnder_eq
    · have hφ_at : AnalyticAt ℂ φ w := (hball hw).2
      have hfw_punct : f =ᶠ[𝓝[≠] w] φ := by
        have hopen : Metric.ball z₀ δ ∩ {z₀}ᶜ ∈ 𝓝 w :=
          (Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hw, hw0⟩
        filter_upwards [nhdsWithin_le_nhds hopen] with z hz
        exact (hball hz.1).1 hz.2
      exact ((hφ_at.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hfw_punct.symm).limUnder_eq
  exact ⟨hev, hf.trans (hev.filter_mono nhdsWithin_le_nhds).symm⟩

private lemma analyticAt_pole_factor {f : ℂ → ℂ} {u : ℝ} (hu : u ≠ 0) {z₀ : ℂ}
    (hf : MeromorphicAt f ((u : ℂ) * z₀))
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f ((u : ℂ) * z₀)) :
    ∃ A : ℂ → ℂ,
      AnalyticAt ℂ A z₀ ∧
      A z₀ = (u : ℂ)⁻¹ * TauCeti.Contour.residue f ((u : ℂ) * z₀) ∧
      (fun z : ℂ ↦ f ((u : ℂ) * z)) =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ * A z := by
  let w₀ : ℂ := (u : ℂ) * z₀
  obtain ⟨ψ, hψ_an, hψ_eq⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf hord
  have hψ_res : ψ w₀ = TauCeti.Contour.residue f w₀ := by
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hψ_an hψ_eq
    simpa only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, one_smul] using h.symm
  let A : ℂ → ℂ := fun z ↦ (u : ℂ)⁻¹ * ψ ((u : ℂ) * z)
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (u : ℂ) * z) z₀ :=
    analyticAt_const.mul analyticAt_id
  have hA_an : AnalyticAt ℂ A z₀ := analyticAt_const.mul (hψ_an.comp hlin)
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have htend : Tendsto (fun z : ℂ ↦ (u : ℂ) * z) (𝓝[≠] z₀) (𝓝[≠] w₀) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz heq ↦ hz (mul_left_cancel₀ huC heq)⟩
  have hcomp_eq : (fun z : ℂ ↦ f ((u : ℂ) * z)) =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ * A z := by
    filter_upwards [hψ_eq.comp_tendsto htend] with z hz
    dsimp only [Function.comp_def] at hz
    rw [hz, smul_eq_mul, zpow_neg_one]
    dsimp only [A, w₀]
    rw [show (u : ℂ) * z - (u : ℂ) * z₀ = (u : ℂ) * (z - z₀) by ring, mul_inv]
    ring
  exact ⟨A, hA_an, by dsimp only [A, w₀]; rw [hψ_res], hcomp_eq⟩

private lemma exists_analyticAt_pole_cancel_with_sgn {θ ξ : ℝ} (hθ : θ < 0) (hq1 : -θ < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) {z₀ sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    (hres_c_ne : TauCeti.Contour.residue (qCos (-θ)) ((negU ξ : ℂ) * z₀) ≠ 0)
    (hres_s_eq :
      TauCeti.Contour.residue (qSin (-θ)) ((negU ξ : ℂ) * z₀) =
        sgn * TauCeti.Contour.residue (qCos (-θ)) ((negU ξ : ℂ) * z₀))
    (hres_shift_eq : ∀ s : ℝ,
      TauCeti.Contour.residue (fun w ↦ qSinShift (-θ) w s) ((negU ξ : ℂ) * z₀) =
        sgn * TauCeti.Contour.residue (fun w ↦ qCosShift (-θ) w s) ((negU ξ : ℂ) * z₀)) :
    (∃ φR : ℂ → ℂ, AnalyticAt ℂ φR z₀ ∧ negR1Quot θ ξ =ᶠ[𝓝[≠] z₀] φR) ∧
      (∃ φP : ℂ → ℂ, AnalyticAt ℂ φP z₀ ∧ negThetaP θ ξ y =ᶠ[𝓝[≠] z₀] φP) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hu : negU ξ ≠ 0 := (negU_neg hξ0 hξ1).ne
  have huC : (negU ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  let w₀ : ℂ := (negU ξ : ℂ) * z₀
  let s : ℝ := if 0 < y then -y else y
  have hm_c : MeromorphicAt (qCos (-θ)) w₀ := meromorphicOn_qCos_of_lt_one hq hq1 w₀ (mem_univ _)
  have hm_s : MeromorphicAt (qSin (-θ)) w₀ := meromorphicOn_qSin_of_lt_one hq hq1 w₀ (mem_univ _)
  have hm_cs : MeromorphicAt (fun w ↦ qCosShift (-θ) w s) w₀ :=
    meromorphicOn_qCosShift_of_lt_one hq hq1 s w₀ (mem_univ _)
  have hm_ss : MeromorphicAt (fun w ↦ qSinShift (-θ) w s) w₀ :=
    meromorphicOn_qSinShift_of_lt_one hq hq1 s w₀ (mem_univ _)
  have ho_c : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (qCos (-θ)) w₀ := by
    simpa only [qCosShift_zero] using neg_one_le_meromorphicOrderAt_qCosShift hq hq1 0 w₀
  have ho_s : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (qSin (-θ)) w₀ := by
    simpa only [qSinShift_zero] using neg_one_le_meromorphicOrderAt_qSinShift hq hq1 0 w₀
  have ho_cs : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ qCosShift (-θ) w s) w₀ :=
    neg_one_le_meromorphicOrderAt_qCosShift hq hq1 s w₀
  have ho_ss : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ qSinShift (-θ) w s) w₀ :=
    neg_one_le_meromorphicOrderAt_qSinShift hq hq1 s w₀
  obtain ⟨Ac, hAc_an, hAc_0, hAc_eq⟩ := analyticAt_pole_factor hu hm_c ho_c
  obtain ⟨As, hAs_an, hAs_0, hAs_eq⟩ := analyticAt_pole_factor hu hm_s ho_s
  obtain ⟨Acs, hAcs_an, hAcs_0, hAcs_eq⟩ := analyticAt_pole_factor hu hm_cs ho_cs
  obtain ⟨Ass, hAss_an, hAss_0, hAss_eq⟩ := analyticAt_pole_factor hu hm_ss ho_ss
  let γs : ℂ := (Real.sqrt (negGamma ξ) : ℂ)
  have hγs_pos : 0 < Real.sqrt (negGamma ξ) := Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)
  have hγs_ne : γs ≠ 0 := Complex.ofReal_ne_zero.mpr hγs_pos.ne'
  have hsgn_sq : sgn ^ 2 = -1 := by
    rcases hsgn with rfl | rfl
    · exact Complex.I_sq
    · rw [neg_sq]; exact Complex.I_sq
  have h1sgn_ne : 1 + sgn * γs ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    rcases hsgn with rfl | rfl <;> simp [γs] at hre
  have hAc_ne : Ac z₀ ≠ 0 := by
    rw [hAc_0]
    exact mul_ne_zero (inv_ne_zero huC) hres_c_ne
  have hAs_rel : As z₀ = sgn * Ac z₀ := by
    rw [hAs_0, hAc_0, hres_s_eq]
    ring
  have hAss_rel : Ass z₀ = sgn * Acs z₀ := by
    rw [hAss_0, hAcs_0, hres_shift_eq s]
    ring
  let num : ℂ → ℂ := fun z ↦ Ac z - γs⁻¹ * As z
  let den : ℂ → ℂ := fun z ↦ Ac z + γs * As z
  have hnum_an : AnalyticAt ℂ num z₀ := hAc_an.sub (analyticAt_const.mul hAs_an)
  have hden_an : AnalyticAt ℂ den z₀ := hAc_an.add (analyticAt_const.mul hAs_an)
  have hden_ne : den z₀ ≠ 0 := by
    dsimp only [den]
    rw [hAs_rel, show Ac z₀ + γs * (sgn * Ac z₀) = (1 + sgn * γs) * Ac z₀ by ring]
    exact mul_ne_zero h1sgn_ne hAc_ne
  let φR : ℂ → ℂ := fun z ↦ num z / den z
  have hφR_an : AnalyticAt ℂ φR z₀ := hnum_an.div hden_an hden_ne
  have hφR_val : φR z₀ = -sgn * γs⁻¹ := by
    dsimp only [φR, num, den]
    rw [hAs_rel]
    have h1 : Ac z₀ - γs⁻¹ * (sgn * Ac z₀) = (-sgn * γs⁻¹) * (Ac z₀ + γs * (sgn * Ac z₀)) := by
      calc Ac z₀ - γs⁻¹ * (sgn * Ac z₀)
          = (1 - sgn * γs⁻¹) * Ac z₀ := by ring
        _ = (-(sgn ^ 2) * (γs⁻¹ * γs) - sgn * γs⁻¹) * Ac z₀ := by
            rw [hsgn_sq, neg_neg, inv_mul_cancel₀ hγs_ne, mul_one]
        _ = (-sgn * γs⁻¹) * (Ac z₀ + γs * (sgn * Ac z₀)) := by ring
    rw [h1, mul_div_cancel_right₀]
    rw [show Ac z₀ + γs * (sgn * Ac z₀) = (1 + sgn * γs) * Ac z₀ by ring]
    exact mul_ne_zero h1sgn_ne hAc_ne
  have hR_eq : negR1Quot θ ξ =ᶠ[𝓝[≠] z₀] φR := by
    filter_upwards [hAc_eq, hAs_eq, self_mem_nhdsWithin] with z hcz hsz hz0
    have hz_ne : (z - z₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz0)
    rw [negR1Quot_def, negG_def]
    change (qCos (-θ) ((negU ξ : ℂ) * z) - γs⁻¹ * qSin (-θ) ((negU ξ : ℂ) * z)) /
        (qCos (-θ) ((negU ξ : ℂ) * z) + γs * qSin (-θ) ((negU ξ : ℂ) * z)) = num z / den z
    rw [hcz, hsz]
    dsimp only [num, den]
    rw [show (z - z₀)⁻¹ * Ac z - γs⁻¹ * ((z - z₀)⁻¹ * As z) = (z - z₀)⁻¹ * (Ac z - γs⁻¹ * As z)
        by ring,
      show (z - z₀)⁻¹ * Ac z + γs * ((z - z₀)⁻¹ * As z) = (z - z₀)⁻¹ * (Ac z + γs * As z)
        by ring,
      mul_div_mul_left _ _ hz_ne]
  refine ⟨⟨φR, hφR_an, hR_eq⟩, ?_⟩
  by_cases hy : 0 < y
  · have hs_eq : s = -y := ite_eq_left_iff.mpr fun h ↦ absurd hy h
    let H : ℂ → ℂ := fun z ↦ γs⁻¹ * Ass z + φR z * Acs z
    have hH_an : AnalyticAt ℂ H z₀ :=
      (analyticAt_const.mul hAss_an).add (hφR_an.mul hAcs_an)
    have hH_zero : H z₀ = 0 := by
      dsimp only [H]
      rw [hAss_rel, hφR_val]
      ring
    refine ⟨dslope H z₀, hH_an.dslope z₀, ?_⟩
    filter_upwards [hR_eq, hAcs_eq, hAss_eq, self_mem_nhdsWithin] with z hrz hcsz hssz hz0
    have hne : z ≠ z₀ := hz0
    rw [negThetaP_pos_y hy, hrz, ← hs_eq]
    change γs⁻¹ * qSinShift (-θ) ((negU ξ : ℂ) * z) s +
        φR z * qCosShift (-θ) ((negU ξ : ℂ) * z) s = dslope H z₀ z
    rw [hssz, hcsz, dslope_of_ne _ hne, slope_def_field, hH_zero, sub_zero]
    dsimp only [H]
    ring
  · have hy' : y ≤ 0 := not_lt.mp hy
    have hs_eq : s = y := ite_eq_right_iff.mpr fun h ↦ absurd h hy
    let H : ℂ → ℂ := fun z ↦ Acs z - γs * φR z * Ass z
    have hH_an : AnalyticAt ℂ H z₀ :=
      hAcs_an.sub ((analyticAt_const.mul hφR_an).mul hAss_an)
    have hH_zero : H z₀ = 0 := by
      dsimp only [H]
      rw [hAss_rel, hφR_val]
      calc Acs z₀ - γs * (-sgn * γs⁻¹) * (sgn * Acs z₀)
          = Acs z₀ + (γs * γs⁻¹) * sgn ^ 2 * Acs z₀ := by ring
        _ = Acs z₀ + 1 * (-1) * Acs z₀ := by rw [mul_inv_cancel₀ hγs_ne, hsgn_sq]
        _ = 0 := by ring
    refine ⟨dslope H z₀, hH_an.dslope z₀, ?_⟩
    filter_upwards [hR_eq, hAcs_eq, hAss_eq, self_mem_nhdsWithin] with z hrz hcsz hssz hz0
    have hne : z ≠ z₀ := hz0
    rw [negThetaP_nonpos_y hy', hrz, ← hs_eq]
    change qCosShift (-θ) ((negU ξ : ℂ) * z) s -
        γs * φR z * qSinShift (-θ) ((negU ξ : ℂ) * z) s = dslope H z₀ z
    rw [hssz, hcsz, dslope_of_ne _ hne, slope_def_field, hH_zero, sub_zero]
    dsimp only [H]
    ring

private lemma exists_analyticAt_negR1Quot_negThetaP_at_qPole {θ ξ : ℝ} (hθ : θ < 0) (hq1 : -θ < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) {z₀ : ℂ} (hpole : (negU ξ : ℂ) * z₀ ∈ qPoleSet (-θ)) :
    (∃ φR : ℂ → ℂ, AnalyticAt ℂ φR z₀ ∧ negR1Quot θ ξ =ᶠ[𝓝[≠] z₀] φR) ∧
      (∃ φP : ℂ → ℂ, AnalyticAt ℂ φP z₀ ∧ negThetaP θ ξ y =ᶠ[𝓝[≠] z₀] φP) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  rw [mem_qPoleSet_iff] at hpole
  obtain ⟨k, hk | hk⟩ := hpole
  · exact exists_analyticAt_pole_cancel_with_sgn hθ hq1 hξ0 hξ1 y (Or.inl rfl)
      (by rw [hk]; exact residue_qCos_qPolePos_ne_zero hq hq1 k)
      (by rw [hk]; exact residue_qSin_qPolePos hq hq1 k)
      (fun s ↦ by rw [hk]; exact residue_qSinShift_qPolePos hq hq1 k s)
  · exact exists_analyticAt_pole_cancel_with_sgn hθ hq1 hξ0 hξ1 y (Or.inr rfl)
      (by rw [hk]; exact residue_qCos_qPoleNeg_ne_zero hq hq1 k)
      (by rw [hk]; exact residue_qSin_qPoleNeg hq hq1 k)
      (fun s ↦ by rw [hk]; exact residue_qSinShift_qPoleNeg hq hq1 k s)

private lemma analyticAt_negR1Quot_of_notMem {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) {z₀ : ℂ}
    (hg0 : negG θ ξ z₀ ≠ 0) (hz : -θ < 1 → (negU ξ : ℂ) * z₀ ∉ qPoleSet (-θ)) :
    AnalyticAt ℂ (negR1Quot θ ξ) z₀ := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (negU ξ : ℂ) * z) z₀ :=
    analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ qCos (-θ) ((negU ξ : ℂ) * z)) z₀ :=
    (analyticAt_qCos_of_pos hq hz).comp hlin
  have hs : AnalyticAt ℂ (fun z : ℂ ↦ qSin (-θ) ((negU ξ : ℂ) * z)) z₀ :=
    (analyticAt_qSin_of_pos hq hz).comp hlin
  have hg : AnalyticAt ℂ (negG θ ξ) z₀ := analyticAt_negG_of_notMem hθ ξ hz
  have heq : negR1Quot θ ξ = fun z : ℂ ↦
      (qCos (-θ) ((negU ξ : ℂ) * z) -
        ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)) /
        negG θ ξ z := funext (negR1Quot_def θ ξ)
  rw [heq]
  exact (hc.sub (analyticAt_const.mul hs)).div hg hg0

private lemma analyticAt_negThetaP_of_notMem {θ : ℝ} (hθ : θ < 0) (ξ y : ℝ) {z₀ : ℂ}
    (hg0 : negG θ ξ z₀ ≠ 0) (hz : -θ < 1 → (negU ξ : ℂ) * z₀ ∉ qPoleSet (-θ)) :
    AnalyticAt ℂ (negThetaP θ ξ y) z₀ := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (negU ξ : ℂ) * z) z₀ :=
    analyticAt_const.mul analyticAt_id
  have hR : AnalyticAt ℂ (negR1Quot θ ξ) z₀ := analyticAt_negR1Quot_of_notMem hθ ξ hg0 hz
  by_cases hy : 0 < y
  · have heq : negThetaP θ ξ y = fun z : ℂ ↦
        ((Real.sqrt (negGamma ξ))⁻¹ : ℂ) * qSinShift (-θ) ((negU ξ : ℂ) * z) (-y) +
          negR1Quot θ ξ z * qCosShift (-θ) ((negU ξ : ℂ) * z) (-y) :=
      funext (negThetaP_pos_y hy)
    rw [heq]
    have hss : AnalyticAt ℂ (fun z ↦ qSinShift (-θ) ((negU ξ : ℂ) * z) (-y)) z₀ :=
      (analyticAt_qSinShift_of_pos hq (neg_nonpos.mpr hy.le) hz).comp hlin
    have hcs : AnalyticAt ℂ (fun z ↦ qCosShift (-θ) ((negU ξ : ℂ) * z) (-y)) z₀ :=
      (analyticAt_qCosShift_of_pos hq (neg_nonpos.mpr hy.le) hz).comp hlin
    exact (analyticAt_const.mul hss).add (hR.mul hcs)
  · have hy' : y ≤ 0 := not_lt.mp hy
    have heq : negThetaP θ ξ y = fun z : ℂ ↦
        qCosShift (-θ) ((negU ξ : ℂ) * z) y -
          (Real.sqrt (negGamma ξ) : ℂ) * negR1Quot θ ξ z *
            qSinShift (-θ) ((negU ξ : ℂ) * z) y :=
      funext (negThetaP_nonpos_y hy')
    rw [heq]
    have hss : AnalyticAt ℂ (fun z ↦ qSinShift (-θ) ((negU ξ : ℂ) * z) y) z₀ :=
      (analyticAt_qSinShift_of_pos hq hy' hz).comp hlin
    have hcs : AnalyticAt ℂ (fun z ↦ qCosShift (-θ) ((negU ξ : ℂ) * z) y) z₀ :=
      (analyticAt_qCosShift_of_pos hq hy' hz).comp hlin
    exact hcs.sub ((analyticAt_const.mul hR).mul hss)

lemma analyticAt_negThetaP_of_norm_lt {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) (hz : ‖z₀‖ < 2) :
    AnalyticAt ℂ (negThetaP θ ξ y) z₀ :=
  analyticAt_negThetaP_of_notMem hθ ξ y hg0 fun hlt hm ↦
    notMem_qPoleSet_of_norm_lt (neg_pos.mpr hθ) hlt
      (norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0.le hξ1.le hz) hm

lemma negThetaPExt_eq_of_norm_lt {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) (hz : ‖z₀‖ < 2) :
    negThetaPExt θ ξ y z₀ = negThetaP θ ξ y z₀ :=
  negThetaPExt_eq_of_continuousAt
    (analyticAt_negThetaP_of_norm_lt hθ hξ0 hξ1 y hg0 hz).continuousAt

lemma negR1QuotExt_eq_of_norm_lt {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) (hz : ‖z₀‖ < 2) :
    negR1QuotExt θ ξ z₀ = negR1Quot θ ξ z₀ :=
  negR1QuotExt_eq_of_continuousAt
    (analyticAt_negR1Quot_of_notMem hθ ξ hg0 fun hlt hm ↦
      notMem_qPoleSet_of_norm_lt (neg_pos.mpr hθ) hlt
        (norm_negU_mul_lt_inv_of_lt_two (by linarith) hθ hξ0.le hξ1.le hz) hm).continuousAt

/-! ### 3. Lemma 4.9 (`poles_hatP_theta`) and analyticity on $|z| \le z_0$ -/

/-- Analyticity of `negR1QuotExt θ ξ` at every $z_0 \in \mathbb{C}$ with $g(z_0) \ne 0$. -/
theorem analyticAt_negR1QuotExt_of_negG_ne_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) :
    AnalyticAt ℂ (negR1QuotExt θ ξ) z₀ := by
  have heq : negR1QuotExt θ ξ = fun z : ℂ ↦ limUnder (𝓝[≠] z) (negR1Quot θ ξ) :=
    funext (negR1QuotExt_def θ ξ)
  rw [heq]
  by_cases hpole : -θ < 1 ∧ (negU ξ : ℂ) * z₀ ∈ qPoleSet (-θ)
  · obtain ⟨⟨φR, hφR_an, hφR_eq⟩, _⟩ :=
      exists_analyticAt_negR1Quot_negThetaP_at_qPole hθ hpole.1 hξ0 hξ1 0 hpole.2
    exact hφR_an.congr (limUnder_eventuallyEq_of_punct hφR_an hφR_eq).1.symm
  · have hR := analyticAt_negR1Quot_of_notMem hθ ξ hg0 fun hlt hm ↦ hpole ⟨hlt, hm⟩
    exact hR.congr (limUnder_eventuallyEq_of_analyticAt hR).symm

/-- Analyticity of `negThetaPExt θ ξ y` at every $z_0 \in \mathbb{C}$ with $g(z_0) \ne 0$. -/
theorem analyticAt_negThetaPExt_of_negG_ne_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (y : ℝ) {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) :
    AnalyticAt ℂ (negThetaPExt θ ξ y) z₀ := by
  have heq : negThetaPExt θ ξ y = fun z : ℂ ↦ limUnder (𝓝[≠] z) (negThetaP θ ξ y) :=
    funext (negThetaPExt_def θ ξ y)
  rw [heq]
  by_cases hpole : -θ < 1 ∧ (negU ξ : ℂ) * z₀ ∈ qPoleSet (-θ)
  · obtain ⟨_, ⟨φP, hφP_an, hφP_eq⟩⟩ :=
      exists_analyticAt_negR1Quot_negThetaP_at_qPole hθ hpole.1 hξ0 hξ1 y hpole.2
    exact hφP_an.congr (limUnder_eventuallyEq_of_punct hφP_an hφP_eq).1.symm
  · have hP := analyticAt_negThetaP_of_notMem hθ ξ y hg0 fun hlt hm ↦ hpole ⟨hlt, hm⟩
    exact hP.congr (limUnder_eventuallyEq_of_analyticAt hP).symm

/-- Lemma 4.9 (`poles_hatP_theta`): for $\theta < 0$, $\xi \in (0, 1)$, and $y \in \mathbb{R}$,
the poles $Z_{-\theta} / u$ are removable singularities of $\hat{P}_{\xi, y, \theta}(z)$:
every point $z_0 \in \mathbb{C}$ with $g(z_0) \ne 0$ admits an analytic function
`negThetaPExt θ ξ y` at $z_0$ that agrees with `negThetaP θ ξ y` on $\mathcal{N}_{\ne}(z_0)$. -/
theorem poles_hatP_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ)
    {z₀ : ℂ} (hg0 : negG θ ξ z₀ ≠ 0) :
    AnalyticAt ℂ (negThetaPExt θ ξ y) z₀ ∧
      negThetaP θ ξ y =ᶠ[𝓝[≠] z₀] negThetaPExt θ ξ y := by
  refine ⟨analyticAt_negThetaPExt_of_negG_ne_zero hθ hξ0 hξ1 y hg0, ?_⟩
  have heq : negThetaPExt θ ξ y = fun z : ℂ ↦ limUnder (𝓝[≠] z) (negThetaP θ ξ y) :=
    funext (negThetaPExt_def θ ξ y)
  rw [heq]
  by_cases hpole : -θ < 1 ∧ (negU ξ : ℂ) * z₀ ∈ qPoleSet (-θ)
  · obtain ⟨_, ⟨φP, hφP_an, hφP_eq⟩⟩ :=
      exists_analyticAt_negR1Quot_negThetaP_at_qPole hθ hpole.1 hξ0 hξ1 y hpole.2
    exact (limUnder_eventuallyEq_of_punct hφP_an hφP_eq).2
  · have hP := analyticAt_negThetaP_of_notMem hθ ξ y hg0 fun hlt hm ↦ hpole ⟨hlt, hm⟩
    exact ((limUnder_eventuallyEq_of_analyticAt hP).filter_mono nhdsWithin_le_nhds).symm

/-! ### 4. Compactness disk extension and `negR1QuotPF` -/

/-- Compactness extension: any function analytic at every point of `closedBall 0 R` (`0 ≤ R`)
is `AnalyticOnNhd` on `ball 0 z₁` for some `z₁ > R`. -/
lemma exists_ball_analyticOnNhd_of_closedBall {f : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ f z) :
    ∃ z₁ : ℝ, R < z₁ ∧ AnalyticOnNhd ℂ f (Metric.ball 0 z₁) := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz ↦ hz.eventually_analyticAt
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open hU_open hf
  refine ⟨R + δ / 2, by linarith, fun w hw ↦ hthick ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt ‖w‖ R with hle | hgt
  · exact ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, by simpa using hδ_pos⟩
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hgt
    let w₀ : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
    have hw₀_norm : ‖w₀‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    have hdist : dist w w₀ < δ := by
      rw [Complex.dist_eq]
      dsimp only [w₀]
      have hsub : w - ((R / ‖w‖ : ℝ) : ℂ) * w = ((1 - R / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast; ring
      have hnonneg : 0 ≤ 1 - R / ‖w‖ := by
        rw [sub_nonneg, div_le_one hw_pos]
        exact hgt.le
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, sub_mul, one_mul,
        div_mul_cancel₀ _ hw_pos.ne']
      linarith
    exact ⟨w₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_norm.le, hdist⟩

/-- Holomorphic numerator $(z_0 - z)\, \mathrm{negR1QuotExt}_{\theta, \xi}(z)$ extending
smoothly across $z_0$ and all removable $q$-trigonometric poles. -/
noncomputable def negR1QuotPF (θ ξ : ℝ) (z : ℂ) : ℂ :=
  if z = (negZ0 θ ξ : ℂ) then (negC θ ξ : ℂ)
  else ((negZ0 θ ξ : ℂ) - z) * negR1QuotExt θ ξ z

lemma negR1QuotPF_def (θ ξ : ℝ) (z : ℂ) :
    negR1QuotPF θ ξ z =
      if z = (negZ0 θ ξ : ℂ) then (negC θ ξ : ℂ)
      else ((negZ0 θ ξ : ℂ) - z) * negR1QuotExt θ ξ z := by
  unfold negR1QuotPF; rfl

@[simp]
lemma negR1QuotPF_at_pole (θ ξ : ℝ) :
    negR1QuotPF θ ξ (negZ0 θ ξ : ℂ) = (negC θ ξ : ℂ) := by
  simp [negR1QuotPF_def]

lemma negR1QuotPF_div_sub_eq {θ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < negZ0 θ ξ) :
    negR1QuotPF θ ξ z / ((negZ0 θ ξ : ℂ) - z) = negR1QuotExt θ ξ z := by
  have hz_ne : z ≠ (negZ0 θ ξ : ℂ) := fun h ↦ by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (negZ0_pos θ hξ0 hξ1).le] at hz
    exact lt_irrefl _ hz
  have hsub_ne : (negZ0 θ ξ : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  rw [negR1QuotPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne, mul_div_cancel_left₀ _ hsub_ne]

/-- Analyticity of `negR1QuotPF θ ξ` on an open disk $|z| < z_1$ with $z_1 > z_0$. -/
theorem exists_analyticOnNhd_negR1QuotPF {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ z₁ : ℝ, negZ0 θ ξ < z₁ ∧ AnalyticOnNhd ℂ (negR1QuotPF θ ξ) (Metric.ball 0 z₁) := by
  have hz₀_pos : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
  refine exists_ball_analyticOnNhd_of_closedBall hz₀_pos.le fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hz0 : z = (negZ0 θ ξ : ℂ)
  · subst hz0
    let φR : ℂ → ℂ := fun w ↦
      if w = (negZ0 θ ξ : ℂ) then (negC θ ξ : ℂ)
      else ((negZ0 θ ξ : ℂ) - w) * negR1Quot θ ξ w
    have h_an : AnalyticAt ℂ φR (negZ0 θ ξ : ℂ) := (z_0_simple hθ hξ0 hξ1).2.2.2.2.1
    refine h_an.congr ?_
    filter_upwards [h_an.eventually_analyticAt] with w hw
    by_cases hw0 : w = (negZ0 θ ξ : ℂ)
    · rw [hw0]; dsimp only [φR]; simp
    · have hsub_ne : (negZ0 θ ξ : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw0)
      have hdiv_cont : ContinuousAt (fun u : ℂ ↦ φR u / ((negZ0 θ ξ : ℂ) - u)) w :=
        hw.continuousAt.div (continuousAt_const.sub continuousAt_id) hsub_ne
      have hev_eq : (fun u : ℂ ↦ φR u / ((negZ0 θ ξ : ℂ) - u)) =ᶠ[𝓝 w] negR1Quot θ ξ := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hw0] with u hu
        have hu' : u ≠ (negZ0 θ ξ : ℂ) := hu
        dsimp only [φR]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu',
          mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu'.symm)]
      have hR_cont : ContinuousAt (negR1Quot θ ξ) w := hdiv_cont.congr hev_eq
      rw [negR1QuotPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
        negR1QuotExt_eq_of_continuousAt hR_cont]
      dsimp only [φR]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
  · have hg_ne : negG θ ξ z ≠ 0 := by
      intro hg0
      exact hz0 ((zeros_g_neg_theta hθ hξ0 hξ1 hz).mp hg0)
    have hExt := analyticAt_negR1QuotExt_of_negG_ne_zero hθ hξ0 hξ1 hg_ne
    have hprod : AnalyticAt ℂ (fun w : ℂ ↦ ((negZ0 θ ξ : ℂ) - w) * negR1QuotExt θ ξ w) z :=
      (analyticAt_const.sub analyticAt_id).mul hExt
    have hev : (fun w : ℂ ↦ ((negZ0 θ ξ : ℂ) - w) * negR1QuotExt θ ξ w) =ᶠ[𝓝 z]
        negR1QuotPF θ ξ := by
      have hopen : ({(negZ0 θ ξ : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 z :=
        isClosed_singleton.isOpen_compl.mem_nhds hz0
      filter_upwards [hopen] with w hw
      have hw' : w ≠ (negZ0 θ ξ : ℂ) := hw
      rw [negR1QuotPF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw']
    exact hprod.congr hev

end Papers.arxiv_2609_08794
