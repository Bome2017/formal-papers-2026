module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.ControlSol

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of Scaled Indicator Pulse Controls to Asymptotic Dirac Impulses

Proves $L^1$-integrability and nonnegativity of single- and two-pulse scaled indicator controls,
establishes the derivative of `controlAntiderivInv` and the autonomous jump-rescaling ODE engine
`jumpProfile`, and proves pointwise convergence as `ε → 0⁺` of Carathéodory solutions of
`\eqref{controlsyst_g_wo_K_eps}` and `\eqref{controlsyst_g_wo_K_eps_2lachers}` to the unique
solutions of the asymptotic impulse problems `\eqref{Cauchy_IVP}` and `\eqref{Cauchy_IVP_2lachers}`
(Proposition `convergencep` and its two-release counterpart in `arXiv:2601.08630`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.integrableOn_singlePulseControl`, `ae_nonneg_singlePulseControl`,
  `integrableOn_doublePulseControl`, `ae_nonneg_doublePulseControl`.
* `Papers.arxiv_2601_08630.HasControlWeightHyp.strictMonoOn_controlAntiderivInv`,
  `HasControlWeightHyp.continuousOn_controlAntiderivInv`,
  `HasControlWeightHyp.hasDerivWithinAt_controlAntiderivInv`.
* `Papers.arxiv_2601_08630.jumpProfile`, `jumpProfile_zero`, `jumpProfile_one`,
  `jumpProfile_integral`, `tendsto_pulse_endpoint`.
* `Papers.arxiv_2601_08630.controlSol_eqOn_odefFlow_of_u_zero`.
* `Papers.arxiv_2601_08630.tendsto_of_isCaratheodoryControlSol_singlePulse`,
  `proposition_convergencep`, `tendsto_controlSol_singlePulse`,
  `tendsto_controlSol_singlePulse_atTop`, `isAsymptoticJumpSol_jump_eq_of_antideriv`.
* `Papers.arxiv_2601_08630.tendsto_of_isCaratheodoryControlSol_doublePulse`,
  `twoPulse_convergence`, `tendsto_controlSol_doublePulse`,
  `isTwoJumpSol_jumps_eq_of_antideriv`.

## Source correspondence

* `main_results.tex`: Proposition `convergencep`
  (`\eqref{Cauchy_IVP}`), two-release convergence
  (`\eqref{controlsyst_g_wo_K_eps_2lachers}`, `\eqref{Cauchy_IVP_2lachers}`).
* `proofs_ocp.tex`: Proof of Proposition `convergencep`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Integrability and nonnegativity of pulse controls -/

/-- A single scaled indicator pulse is locally integrable on `[0, b]`. -/
theorem integrableOn_singlePulseControl {C t₀ eps b : ℝ} :
    IntegrableOn (singlePulseControl C t₀ eps) (Icc 0 b) := by
  have heq : singlePulseControl C t₀ eps = (Icc (t₀ - eps) t₀).indicator (fun _ ↦ C / eps) :=
    funext fun t ↦ singlePulseControl_apply C t₀ eps t
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc

/-- A single scaled indicator pulse with `C ≥ 0` and `eps > 0` is nonnegative a.e. on `ℝ₊`. -/
theorem ae_nonneg_singlePulseControl {C t₀ eps : ℝ} (hC : 0 ≤ C) (heps : 0 < eps) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ singlePulseControl C t₀ eps t :=
  Filter.Eventually.of_forall fun t ↦ by
    rw [singlePulseControl_def]
    split_ifs
    · exact div_nonneg hC heps.le
    · exact le_rfl

/-- A sum of two scaled indicator pulses is locally integrable on `[0, b]`. -/
theorem integrableOn_doublePulseControl {C₀ C₁ t₀ t₁ eps b : ℝ} :
    IntegrableOn (doublePulseControl C₀ C₁ t₀ t₁ eps) (Icc 0 b) := by
  have heq : doublePulseControl C₀ C₁ t₀ t₁ eps =
      fun t ↦ singlePulseControl C₀ t₀ eps t + singlePulseControl C₁ t₁ eps t :=
    funext fun t ↦ doublePulseControl_apply C₀ C₁ t₀ t₁ eps t
  rw [heq]
  exact integrableOn_singlePulseControl.add integrableOn_singlePulseControl

/-- A sum of two scaled indicator pulses with `C₀, C₁ ≥ 0` and `eps > 0` is nonnegative a.e.
on `ℝ₊`. -/
theorem ae_nonneg_doublePulseControl {C₀ C₁ t₀ t₁ eps : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (heps : 0 < eps) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ doublePulseControl C₀ C₁ t₀ t₁ eps t :=
  (ae_nonneg_singlePulseControl hC₀ heps).mp <|
    (ae_nonneg_singlePulseControl hC₁ heps).mono fun _ h1 h0 ↦ by
      rw [doublePulseControl_apply]
      exact add_nonneg h0 h1

/-! ### Regularity of `controlAntiderivInv` and autonomous jump-rescaling profile -/

/-- `controlAntiderivInv g` is strictly increasing on `[0, +∞)`. -/
theorem HasControlWeightHyp.strictMonoOn_controlAntiderivInv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) : StrictMonoOn (controlAntiderivInv g) (Ici (0 : ℝ)) :=
  fun _ hy₁ _ hy₂ hlt ↦ by
    have h1 := hg.controlAntiderivInv_spec hy₁
    have h2 := hg.controlAntiderivInv_spec hy₂
    by_contra hge
    push Not at hge
    linarith [hg.strictMonoOn_controlAntideriv.monotoneOn h2.1 h1.1 hge, h1.2, h2.2]

/-- `controlAntiderivInv g` is continuous on `[0, +∞)`. -/
theorem HasControlWeightHyp.continuousOn_controlAntiderivInv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) : ContinuousOn (controlAntiderivInv g) (Ici (0 : ℝ)) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set p := controlAntiderivInv g y
  have hp_spec := hg.controlAntiderivInv_spec hy
  have hp : p ∈ Ico (0 : ℝ) 1 := hp_spec.1
  have hGp : controlAntideriv g p = y := hp_spec.2
  set p₂ := min ((p + 1) / 2) (p + ε / 2)
  have hp₂_gt : p < p₂ := lt_min (by linarith [hp.2]) (by linarith)
  have hp₂_mem : p₂ ∈ Ico (0 : ℝ) 1 :=
    ⟨hp.1.trans hp₂_gt.le, (min_le_left _ _).trans_lt (by linarith [hp.2])⟩
  have hp₂_lt : p₂ < p + ε := (min_le_right _ _).trans_lt (by linarith)
  set y₂ := controlAntideriv g p₂
  have hy₂_gt : y < y₂ := by
    rw [← hGp]
    exact hg.strictMonoOn_controlAntideriv hp hp₂_mem hp₂_gt
  have hupper : ∀ z ∈ Ici (0 : ℝ), z < y₂ → controlAntiderivInv g z - p < ε := fun z hz hzy₂ ↦ by
    have hy₂_nn : 0 ≤ y₂ := hg.controlAntideriv_nonneg hp₂_mem
    have hlt := hg.strictMonoOn_controlAntiderivInv hz hy₂_nn hzy₂
    rw [hg.controlAntiderivInv_controlAntideriv hp₂_mem] at hlt
    linarith
  rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
  · refine ⟨y₂ - y, sub_pos.mpr hy₂_gt, fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hge : 0 ≤ controlAntiderivInv g z := (hg.controlAntiderivInv_mem hz).1
    exact ⟨by linarith, hupper z hz (by linarith)⟩
  · set p₁ := max (p / 2) (p - ε / 2)
    have hp₁_lt : p₁ < p := max_lt (by linarith) (by linarith)
    have hp₁_mem : p₁ ∈ Ico (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans' (by linarith), hp₁_lt.trans hp.2⟩
    have hp₁_gt : p - ε < p₁ := (le_max_right _ _).trans_lt' (by linarith)
    set y₁ := controlAntideriv g p₁
    have hy₁_lt : y₁ < y := by
      rw [← hGp]
      exact hg.strictMonoOn_controlAntideriv hp₁_mem hp hp₁_lt
    refine ⟨min (y₂ - y) (y - y₁), lt_min (sub_pos.mpr hy₂_gt) (sub_pos.mpr hy₁_lt),
      fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have h1 : y₁ < z := by linarith [min_le_right (y₂ - y) (y - y₁)]
    have h2 : z < y₂ := by linarith [min_le_left (y₂ - y) (y - y₁)]
    have hlt := hg.strictMonoOn_controlAntiderivInv (hg.controlAntideriv_nonneg hp₁_mem) hz h1
    rw [hg.controlAntiderivInv_controlAntideriv hp₁_mem] at hlt
    exact ⟨by linarith, hupper z hz h2⟩

/-- Derivative of `controlAntiderivInv g` on `[0, +∞)`: `(G⁻¹)'(y) = g(G⁻¹(y))`. -/
theorem HasControlWeightHyp.hasDerivWithinAt_controlAntiderivInv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {y : ℝ} (hy : y ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (controlAntiderivInv g) (g (controlAntiderivInv g y)) (Ici (0 : ℝ)) y := by
  set p := controlAntiderivInv g y
  have hp_spec := hg.controlAntiderivInv_spec hy
  have hp : p ∈ Ico (0 : ℝ) 1 := hp_spec.1
  have hGp : controlAntideriv g p = y := hp_spec.2
  have hG_slope : Tendsto (slope (controlAntideriv g) p) (𝓝[Ico (0 : ℝ) 1 \ {p}] p) (𝓝 (g p)⁻¹) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt_controlAntideriv hp)
  have hmaps : Tendsto (controlAntiderivInv g) (𝓝[Ici (0 : ℝ) \ {y}] y)
      (𝓝[Ico (0 : ℝ) 1 \ {p}] p) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hg.continuousOn_controlAntiderivInv y hy).mono_left (nhdsWithin_mono y sdiff_subset)) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨hg.controlAntiderivInv_mem hz.1, fun hqp ↦ hz.2 ?_⟩
    have hGz := hg.controlAntideriv_controlAntiderivInv hz.1
    rw [hqp, hGp] at hGz
    exact hGz.symm
  have hcomp : Tendsto (fun z ↦ (slope (controlAntideriv g) p (controlAntiderivInv g z))⁻¹)
      (𝓝[Ici (0 : ℝ) \ {y}] y) (𝓝 (g p)) := by
    have hinv := (hG_slope.comp hmaps).inv₀ (inv_ne_zero (hg.pos_of_mem_Ico hp).ne')
    simpa only [Function.comp_def, inv_inv] using hinv
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hGz := hg.controlAntideriv_controlAntiderivInv hz.1
  dsimp only [p] at hGp ⊢
  simp only [slope_def_field, hGp, hGz, inv_div]

/-- Autonomous jump-rescaling profile `τ ↦ G⁻¹(G(a) + c * τ)` solving `q'(τ) = c * g(q(τ))`
with `q(0) = a`. -/
noncomputable def jumpProfile (g : ℝ → ℝ) (a c τ : ℝ) : ℝ :=
  controlAntiderivInv g (controlAntideriv g a + c * τ)

theorem jumpProfile_def (g : ℝ → ℝ) (a c τ : ℝ) :
    jumpProfile g a c τ = controlAntiderivInv g (controlAntideriv g a + c * τ) := by rfl

/-- Initial value of the jump-rescaling profile: `jumpProfile g a c 0 = a`. -/
theorem jumpProfile_zero {g : ℝ → ℝ} (hg : HasControlWeightHyp g) {a c : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) : jumpProfile g a c 0 = a := by
  rw [jumpProfile_def, mul_zero, add_zero, hg.controlAntiderivInv_controlAntideriv ha]

/-- Terminal value of the jump-rescaling profile at `τ = 1`. -/
@[simp, grind =]
theorem jumpProfile_one (g : ℝ → ℝ) (a c : ℝ) :
    jumpProfile g a c 1 = controlAntiderivInv g (controlAntideriv g a + c) := by
  rw [jumpProfile_def, mul_one]

/-- The jump-rescaling profile takes values in `[0, 1)` for `τ ≥ 0`. -/
theorem jumpProfile_mem_Ico {g : ℝ → ℝ} (hg : HasControlWeightHyp g) {a c τ : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    jumpProfile g a c τ ∈ Ico (0 : ℝ) 1 :=
  hg.controlAntiderivInv_mem (add_nonneg (hg.controlAntideriv_nonneg ha) (mul_nonneg hc hτ))

/-- Derivative of the jump-rescaling profile on `[0, +∞)`: `q'(τ) = c * g(q(τ))`. -/
theorem hasDerivWithinAt_jumpProfile {g : ℝ → ℝ} (hg : HasControlWeightHyp g) {a c τ : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hτ : τ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (jumpProfile g a c) (c * g (jumpProfile g a c τ)) (Ici (0 : ℝ)) τ := by
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ controlAntideriv g a + c * s) c (Ici (0 : ℝ)) τ := by
    have h := (((hasDerivAt_id' τ).const_mul c).const_add (controlAntideriv g a)).hasDerivWithinAt
      (s := Ici (0 : ℝ))
    simpa only [mul_one] using h
  have hmaps : MapsTo (fun s : ℝ ↦ controlAntideriv g a + c * s) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
    fun s hs ↦ add_nonneg (hg.controlAntideriv_nonneg ha) (mul_nonneg hc hs)
  have hcomp := (hg.hasDerivWithinAt_controlAntiderivInv (hmaps hτ)).comp τ hlin hmaps
  have hfn : controlAntiderivInv g ∘ (fun s : ℝ ↦ controlAntideriv g a + c * s) =
      jumpProfile g a c := funext fun s ↦ (jumpProfile_def g a c s).symm
  rw [hfn, mul_comm] at hcomp
  exact hcomp

/-- Continuity of the jump-rescaling profile on `[0, +∞)`. -/
theorem continuousOn_jumpProfile {g : ℝ → ℝ} (hg : HasControlWeightHyp g) {a c : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) : ContinuousOn (jumpProfile g a c) (Ici (0 : ℝ)) :=
  fun _ hτ ↦ (hasDerivWithinAt_jumpProfile hg ha hc hτ).continuousWithinAt

/-- Integral equation for the jump-rescaling profile on `[0, 1]`. -/
theorem jumpProfile_integral {g : ℝ → ℝ} (hg : HasControlWeightHyp g) {a c τ : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    jumpProfile g a c τ = a + c * ∫ s in (0 : ℝ)..τ, g (jumpProfile g a c s) := by
  have hcont_q : ContinuousOn (jumpProfile g a c) (Icc 0 τ) :=
    (continuousOn_jumpProfile hg ha hc).mono Icc_subset_Ici_self
  have hcont_rhs : ContinuousOn (fun s ↦ c * g (jumpProfile g a c s)) (Icc 0 τ) :=
    continuousOn_const.mul <| hg.continuousOn.comp hcont_q fun s hs ↦
      Ico_subset_Icc_self (jumpProfile_mem_Ico hg ha hc hs.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hcont_q
    (fun s hs ↦ (hasDerivWithinAt_jumpProfile hg ha hc hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (hcont_rhs.intervalIntegrable_of_Icc hτ.1)
  rw [intervalIntegral.integral_const_mul, jumpProfile_zero hg ha] at hftc
  linarith

/-! ### Core pulse-window convergence engine -/

private lemma abs_projIcc_sub_le' (x y : ℝ) :
    |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
      (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| ≤ |x - y| := by
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc zero_le_one).dist_le_mul x y

/-- **Pulse-window convergence lemma**: if `pEps ε` satisfies the pulse-window Carathéodory
integral equation on `[t₀ - ε, t₀]` with `pEps ε (t₀ - ε) → pMinus ∈ [0, 1)` as `ε → 0⁺`, then
`pEps ε t₀ → G⁻¹(G(pMinus) + C / K(t₀))`. -/
theorem tendsto_pulse_endpoint {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T t₀ C pMinus : ℝ}
    {pEps : ℝ → ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hpM : pMinus ∈ Ico (0 : ℝ) 1)
    (hpEps_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (t₀ - ε) t₀, pEps ε t ∈ Icc (0 : ℝ) 1)
    (hpEps_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (pEps ε) (Icc (t₀ - ε) t₀))
    (hpEps_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (t₀ - ε) t₀,
      pEps ε t = pEps ε (t₀ - ε) +
        ∫ s in (t₀ - ε)..t, (f s (pEps ε s) + (C / (ε * K s)) * g (pEps ε s)))
    (hpEps_tend : Tendsto (fun ε ↦ pEps ε (t₀ - ε)) (𝓝[>] (0 : ℝ)) (𝓝 pMinus)) :
    Tendsto (fun ε ↦ pEps ε t₀) (𝓝[>] (0 : ℝ))
      (𝓝 (controlAntiderivInv g (controlAntideriv g pMinus + C / K t₀))) := by
  obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
  have hKt₀_pos : 0 < K t₀ := hK.pos_of_nonneg ht₀.le
  set c : ℝ := C / K t₀
  have hc_nn : 0 ≤ c := div_nonneg hC hKt₀_pos.le
  set q : ℝ → ℝ := jumpProfile g pMinus c
  set f₁ : ℝ → ℝ → ℝ := fun _ x ↦ c * g (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hf₁_lip : ODE.IsCaratheodoryLipschitzOn f₁ 0 1 (fun _ ↦ c * (Lg : ℝ)) := by
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ ↦ by positivity,
      fun _ ↦ aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ x y ↦ ?_⟩
    set px : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    set py : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
    have hgl := hLg.dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
    simp only [f₁, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc_nn]
    simp only [Real.dist_eq] at hgl
    calc c * |g px - g py| ≤ c * ((Lg : ℝ) * |px - py|) := by gcongr
      _ = (c * (Lg : ℝ)) * |px - py| := by ring
      _ ≤ (c * (Lg : ℝ)) * |x - y| :=
          mul_le_mul_of_nonneg_left (abs_projIcc_sub_le' x y) (by positivity)
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    (continuousOn_jumpProfile hg hpM hc_nn).mono Icc_subset_Ici_self
  have hq_int : ∀ τ ∈ Icc (0 : ℝ) 1, q τ = q 0 + ∫ s in (0 : ℝ)..τ, f₁ s (q s) := fun τ hτ ↦ by
    dsimp only [q]
    rw [jumpProfile_zero hg hpM, jumpProfile_integral hg hpM hc_nn hτ]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.1] at hs
      simp only [f₁, Set.projIcc_of_mem _ (Ico_subset_Icc_self (jumpProfile_mem_Ico hg hpM hc_nn
        hs.1))]
  have hKinv_contAt : ContinuousAt (fun t ↦ (K t)⁻¹) t₀ :=
    ((hcont_K.continuousAt (Ici_mem_nhds ht₀)).inv₀ hKt₀_pos.ne')
  rw [← jumpProfile_one g pMinus c, Metric.tendsto_nhds]
  intro η hη
  set E : ℝ := Real.exp (c * (Lg : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  set δ₀ : ℝ := η / (3 * E)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hKinv_ev := Metric.continuousAt_iff.mp hKinv_contAt (δ₀ / (C + 1)) (by positivity)
  obtain ⟨δK, hδK_pos, hδK⟩ := hKinv_ev
  have hinit_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |pEps ε (t₀ - ε) - pMinus| < δ₀ := by
    have h := Metric.tendsto_nhds.mp hpEps_tend δ₀ hδ₀_pos
    simpa only [Real.dist_eq] using h
  have hsmall_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min t₀ (min (δ₀ / Mf) δK)) :=
    Ioo_mem_nhdsGT (lt_min ht₀ (lt_min (div_pos hδ₀_pos hMf_pos) hδK_pos))
  filter_upwards [hpEps_mem, hpEps_cont, hpEps_int, hinit_ev, hsmall_ev]
    with ε hmem hcont hint hinit hsmall
  have hε_pos : 0 < ε := hsmall.1
  have hε_t₀ : ε < t₀ := hsmall.2.trans_le (min_le_left _ _)
  have hε_Mf : ε < δ₀ / Mf := hsmall.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_K : ε < δK := hsmall.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set qEps : ℝ → ℝ := fun τ ↦ pEps ε (t₀ + (τ - 1) * ε)
  have hmap_Icc : MapsTo (fun τ : ℝ ↦ t₀ + (τ - 1) * ε) (Icc 0 1) (Icc (t₀ - ε) t₀) :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hqEps_mem : ∀ τ ∈ Icc (0 : ℝ) 1, qEps τ ∈ Icc (0 : ℝ) 1 :=
    fun τ hτ ↦ hmem _ (hmap_Icc hτ)
  have hqEps_cont : ContinuousOn qEps (Icc 0 1) :=
    hcont.comp ((continuous_const.add ((continuous_id.sub continuous_const).mul
      continuous_const)).continuousOn) hmap_Icc
  set f₂ : ℝ → ℝ → ℝ :=
    fun s x ↦ ε * f (t₀ + (s - 1) * ε) x + (C / K (t₀ + (s - 1) * ε)) * g x
  have hf₂_cont : ContinuousOn (fun s ↦ f₂ s (qEps s)) (Icc 0 1) := by
    have htime_cont : ContinuousOn (fun s : ℝ ↦ t₀ + (s - 1) * ε) (Icc 0 1) :=
      (continuous_const.add ((continuous_id.sub continuous_const).mul
        continuous_const)).continuousOn
    have htime_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ t₀ + (s - 1) * ε := fun s hs ↦ by
      linarith [(hmap_Icc hs).1]
    have h1 : ContinuousOn (fun s ↦ ε * f (t₀ + (s - 1) * ε) (qEps s)) (Icc 0 1) :=
      continuousOn_const.mul <| hcont_f.comp (htime_cont.prodMk hqEps_cont)
        fun s hs ↦ ⟨htime_nn s hs, hqEps_mem s hs⟩
    have h2 : ContinuousOn (fun s ↦ (C / K (t₀ + (s - 1) * ε)) * g (qEps s)) (Icc 0 1) :=
      (continuousOn_const.div (hcont_K.comp htime_cont fun s hs ↦ htime_nn s hs)
        fun s hs ↦ (hK.pos_of_nonneg (htime_nn s hs)).ne').mul
        (hg.continuousOn.comp hqEps_cont fun s hs ↦ hqEps_mem s hs)
    exact h1.add h2
  have hqEps_int : ∀ τ ∈ Icc (0 : ℝ) 1, qEps τ = qEps 0 + ∫ s in (0 : ℝ)..τ, f₂ s (qEps s) := by
    intro τ hτ
    have hq0 : qEps 0 = pEps ε (t₀ - ε) := by simp [qEps, sub_eq_add_neg]
    rw [hq0]
    have hraw := hint (t₀ + (τ - 1) * ε) (hmap_Icc hτ)
    have hchg : (∫ s in (t₀ - ε)..(t₀ + (τ - 1) * ε),
        (f s (pEps ε s) + (C / (ε * K s)) * g (pEps ε s))) =
        ∫ r in (0 : ℝ)..τ, f₂ r (qEps r) := by
      have hsub := intervalIntegral.integral_comp_mul_add
        (fun s ↦ f s (pEps ε s) + (C / (ε * K s)) * g (pEps ε s)) hε_pos.ne' (t₀ - ε)
        (a := (0 : ℝ)) (b := τ)
      simp only [smul_eq_mul, mul_zero, zero_add] at hsub
      have hend : ε * τ + (t₀ - ε) = t₀ + (τ - 1) * ε := by ring
      rw [hend] at hsub
      have hmul : (∫ s in (t₀ - ε)..(t₀ + (τ - 1) * ε),
          (f s (pEps ε s) + (C / (ε * K s)) * g (pEps ε s))) =
          ε * ∫ r in (0 : ℝ)..τ,
            (f (ε * r + (t₀ - ε)) (pEps ε (ε * r + (t₀ - ε))) +
              (C / (ε * K (ε * r + (t₀ - ε)))) * g (pEps ε (ε * r + (t₀ - ε)))) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul]
      rw [hmul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have harg : ε * r + (t₀ - ε) = t₀ + (r - 1) * ε := by ring
      simp only [qEps, f₂, harg]
      field_simp [hε_pos.ne']
    rw [← hchg]
    exact hraw
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁_lip hq_cont hqEps_cont
    hf₂_cont.integrableOn_Icc hq_int hqEps_int 1 (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul] at hgr
  have hrem_int : IntervalIntegrable (fun s ↦ |f₁ s (qEps s) - f₂ s (qEps s)|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hf₁_lip.integrableOn_comp hqEps_cont).sub hf₂_cont.integrableOn_Icc).norm
  have hrem_le : (∫ s in (0 : ℝ)..1, |f₁ s (qEps s) - f₂ s (qEps s)|) ≤ 2 * δ₀ := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, |f₁ s (qEps s) - f₂ s (qEps s)| ≤ 2 * δ₀ := fun s hs ↦ by
      have hqmem := hqEps_mem s hs
      have ht_nn : 0 ≤ t₀ + (s - 1) * ε := by linarith [(hmap_Icc hs).1]
      have hdist_t : dist (t₀ + (s - 1) * ε) t₀ < δK := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε_pos,
          abs_of_nonpos (sub_nonpos.mpr hs.2)]
        nlinarith [hs.1]
      have hK_diff : |(K (t₀ + (s - 1) * ε))⁻¹ - (K t₀)⁻¹| < δ₀ / (C + 1) := by
        simpa only [Real.dist_eq] using hδK hdist_t
      have hrew : f₁ s (qEps s) - f₂ s (qEps s) =
          -(ε * f (t₀ + (s - 1) * ε) (qEps s)) +
            (C * ((K t₀)⁻¹ - (K (t₀ + (s - 1) * ε))⁻¹)) * g (qEps s) := by
        simp only [f₁, f₂, Set.projIcc_of_mem _ hqmem, c, div_eq_mul_inv]
        ring
      rw [hrew]
      have hterm1 : |-(ε * f (t₀ + (s - 1) * ε) (qEps s))| ≤ δ₀ := by
        rw [abs_neg, abs_mul, abs_of_pos hε_pos]
        calc ε * |f (t₀ + (s - 1) * ε) (qEps s)| ≤ ε * Mf :=
              mul_le_mul_of_nonneg_left (hMf _ ht_nn _ hqmem) hε_pos.le
          _ ≤ δ₀ := by linarith [(lt_div_iff₀ hMf_pos).mp hε_Mf]
      have hterm2 : |(C * ((K t₀)⁻¹ - (K (t₀ + (s - 1) * ε))⁻¹)) * g (qEps s)| ≤ δ₀ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hC, abs_sub_comm,
          abs_of_nonneg (hg.nonneg_of_mem hqmem)]
        calc C * |(K (t₀ + (s - 1) * ε))⁻¹ - (K t₀)⁻¹| * g (qEps s)
            ≤ C * (δ₀ / (C + 1)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK_diff.le hC) (hg.le_one_of_mem hqmem)
                (hg.nonneg_of_mem hqmem) (by positivity)
          _ ≤ δ₀ := by
              rw [mul_one, mul_div_assoc']
              exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      linarith [abs_add_le (-(ε * f (t₀ + (s - 1) * ε) (qEps s)))
        ((C * ((K t₀)⁻¹ - (K (t₀ + (s - 1) * ε))⁻¹)) * g (qEps s))]
    calc (∫ s in (0 : ℝ)..1, |f₁ s (qEps s) - f₂ s (qEps s)|)
        ≤ ∫ _ in (0 : ℝ)..1, (2 * δ₀) :=
          intervalIntegral.integral_mono_on zero_le_one hrem_int intervalIntegrable_const hpt
      _ = 2 * δ₀ := by simp
  have hq0_diff : |q 0 - qEps 0| < δ₀ := by
    dsimp only [q]
    rw [jumpProfile_zero hg hpM, abs_sub_comm]
    simpa only [qEps, zero_sub, neg_one_mul, ← sub_eq_add_neg] using hinit
  have hqEps1 : qEps 1 = pEps ε t₀ := by simp [qEps]
  rw [Real.dist_eq, abs_sub_comm, ← hqEps1]
  have hstrict : (|q 0 - qEps 0| + ∫ s in (0 : ℝ)..1, |f₁ s (qEps s) - f₂ s (qEps s)|) * E <
      (3 * δ₀) * E := by
    exact mul_lt_mul_of_pos_right (by linarith) hE_pos
  have h3 : (3 * δ₀) * E = η := by
    simp only [δ₀]; field_simp [hE_pos.ne']
  linarith

/-! ### Local agreement with the uncontrolled ODE flow where `u = 0` -/

/-- If `u = 0` a.e. on `[a, b]` with `0 ≤ a ≤ b`, then any Carathéodory control solution agrees
with the uncontrolled ODE flow `odefFlow f a (p a)` on `[a, b]`. -/
theorem controlSol_eqOn_odefFlow_of_u_zero {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ a b : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hu_int : ∀ r ≥ (0 : ℝ), IntegrableOn u (Icc 0 r))
    (ha : 0 ≤ a) (hab : a ≤ b) (hu0 : ∀ᵐ s ∂volume.restrict (Icc a b), u s = 0)
    (hp : IsCaratheodoryControlSol f g K u p₀ p) :
    ∀ t ∈ Icc a b, p t = odefFlow f a (p a) t := by
  obtain ⟨hmem, hcont, _, _, hint⟩ := isCaratheodoryControlSol_iff.mp hp
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have hb0 : 0 ≤ b := ha.trans hab
  have hL_ctrl := isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK hKmin_pos hKmin
    le_rfl hb0 (hu_int b hb0)
  have hRHS_int : IntegrableOn (fun s ↦ f s (p s) + (u s / K s) * g (p s)) (Icc 0 b) :=
    (hL_ctrl.integrableOn_comp (hcont.mono Icc_subset_Ici_self)).congr_fun
      (fun s hs ↦ by simp [clampedControlVF_apply, Set.projIcc_of_mem _ (hmem s hs.1)])
      measurableSet_Icc
  have hp_ode_int : ∀ t ∈ Icc a b, p t = p a + ∫ s in a..t, clampedODEVF f s (p s) := by
    intro t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hRHS_int.mono_set (Icc_subset_Icc_right hab)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hRHS_int.mono_set (Icc_subset_Icc ha ht.2)))
    have hp_sub : p t = p a + ∫ s in a..t, (f s (p s) + (u s / K s) * g (p s)) := by
      linarith [hint t (ha.trans ht.1), hint a ha, hsplit]
    rw [hp_sub]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu0] with s hsu hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hs_ab : s ∈ Icc a b := ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩
    simp [clampedODEVF_apply, Set.projIcc_of_mem _ (hmem s (ha.trans hs_ab.1)), hsu hs_ab]
  obtain ⟨hq_sol, hq_0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ha (hmem a ha))
  obtain ⟨hq_mem, hq_deriv⟩ := isOdefSol_iff.mp hq_sol
  have hq_cont : ContinuousOn (odefFlow f a (p a)) (Icc a b) :=
    fun t ht ↦ (hq_deriv t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hfq_cont : ContinuousOn (fun s ↦ f s (odefFlow f a (p a) s)) (Icc a b) :=
    hcont_f.comp (continuousOn_id.prodMk hq_cont) fun s hs ↦ ⟨ha.trans hs.1, hq_mem s hs.1⟩
  have hq_ode_int : ∀ t ∈ Icc a b,
      odefFlow f a (p a) t = p a + ∫ s in a..t, clampedODEVF f s (odefFlow f a (p a) s) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hq_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hq_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      ((hfq_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hcongr : (∫ s in a..t, clampedODEVF f s (odefFlow f a (p a) s)) =
        ∫ s in a..t, f s (odefFlow f a (p a) s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        simp [clampedODEVF_apply, Set.projIcc_of_mem _ (hq_mem s hs.1)]
    rw [hcongr, hftc, hq_0]
    ring
  have hL_ode := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ha hab
  have heq_p := hL_ode.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hcont.mono (fun _ hs ↦ ha.trans hs.1)) hp_ode_int
  have heq_q := hL_ode.eqOn_forwardSol_of_eq_add_intervalIntegral hq_cont hq_ode_int
  exact fun t ht ↦ (heq_p ht).trans (heq_q ht).symm

private lemma isCaratheodoryControlSol_pulse_window_int {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ}
    {T p₀ t₀ C ε : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hu_int : ∀ r ≥ (0 : ℝ), IntegrableOn u (Icc 0 r))
    (hε_le : ε ≤ t₀) (hu_eq : ∀ s ∈ Icc (t₀ - ε) t₀, u s = C / ε)
    (hp : IsCaratheodoryControlSol f g K u p₀ p) :
    ∀ t ∈ Icc (t₀ - ε) t₀,
      p t = p (t₀ - ε) + ∫ s in (t₀ - ε)..t, (f s (p s) + (C / (ε * K s)) * g (p s)) := by
  obtain ⟨hmem, hcont, _, _, hint⟩ := isCaratheodoryControlSol_iff.mp hp
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have ha : 0 ≤ t₀ - ε := sub_nonneg.mpr hε_le
  intro t ht
  have ht₀_nn : 0 ≤ t₀ := ha.trans (ht.1.trans ht.2)
  have hL_ctrl := isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK hKmin_pos hKmin
    le_rfl ht₀_nn (hu_int t₀ ht₀_nn)
  have hRHS_int : IntegrableOn (fun s ↦ f s (p s) + (u s / K s) * g (p s)) (Icc 0 t₀) :=
    (hL_ctrl.integrableOn_comp (hcont.mono Icc_subset_Ici_self)).congr_fun
      (fun s hs ↦ by simp [clampedControlVF_apply, Set.projIcc_of_mem _ (hmem s hs.1)])
      measurableSet_Icc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hRHS_int.mono_set (Icc_subset_Icc_right (ht.1.trans ht.2))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hRHS_int.mono_set (Icc_subset_Icc ha ht.2)))
  have hp_sub : p t = p (t₀ - ε) + ∫ s in (t₀ - ε)..t, (f s (p s) + (u s / K s) * g (p s)) := by
    linarith [hint t (ha.trans ht.1), hint (t₀ - ε) ha, hsplit]
  rw [hp_sub]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    rw [hu_eq s ⟨hs.1, hs.2.trans ht.2⟩, div_div]

/-! ### Proposition `convergencep` (single-pulse convergence to `\eqref{Cauchy_IVP}`) -/

/-- **Proposition `convergencep` (pointwise convergence)**: Carathéodory solutions `pEps ε` for
single scaled indicator pulses `u^ε = (C / ε) 1_{[t₀ - ε, t₀]}` converge pointwise on `ℝ₊` as
`ε → 0⁺` to `asymptoticJumpSol f g K p₀ C t₀`. -/
theorem tendsto_of_isCaratheodoryControlSol_singlePulse {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ}
    {T p₀ C t₀ : ℝ} {pEps : ℝ → ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hpEps : ∀ ε ∈ Ioc 0 t₀,
      IsCaratheodoryControlSol f g K (singlePulseControl C t₀ ε) p₀ (pEps ε)) :
    ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (asymptoticJumpSol f g K p₀ C t₀ t)) := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨hflow0_sol, hflow0_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf le_rfl (Ico_subset_Icc_self hp₀))
  have hflow0_cont : ContinuousOn (odefFlow f 0 p₀) (Ici (0 : ℝ)) :=
    fun s hs ↦ ((isOdefSol_iff.mp hflow0_sol).2 s hs).continuousWithinAt
  have hpM_mem : odefFlow f 0 p₀ t₀ ∈ Ico (0 : ℝ) 1 :=
    isOdefSol_mem_Ico hf le_rfl hflow0_sol (by rw [hflow0_0]; exact hp₀) t₀ ht₀.le
  have hpre_eq : ∀ ε ∈ Ioc 0 t₀, ∀ t ∈ Icc (0 : ℝ) (t₀ - ε),
      pEps ε t = odefFlow f 0 p₀ t := by
    intro ε hε
    have hu0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (t₀ - ε)),
        singlePulseControl C t₀ ε s = 0 := by
      have hne : ∀ᵐ s ∂volume, s ≠ t₀ - ε := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hsne hsI
      rw [singlePulseControl_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm hsI.2 h.1) hsne
    have heq := controlSol_eqOn_odefFlow_of_u_zero hf hg hK
      (fun _ _ ↦ integrableOn_singlePulseControl) le_rfl (sub_nonneg.mpr hε.2) hu0 (hpEps ε hε)
    rwa [(isCaratheodoryControlSol_iff.mp (hpEps ε hε)).2.2.1] at heq
  have hpMinus_tend : Tendsto (fun ε ↦ pEps ε (t₀ - ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (odefFlow f 0 p₀ t₀)) := by
    have hcont_t₀ : ContinuousAt (odefFlow f 0 p₀) t₀ :=
      hflow0_cont.continuousAt (Ici_mem_nhds ht₀)
    have hsub : Tendsto (fun ε : ℝ ↦ t₀ - ε) (𝓝[>] (0 : ℝ)) (𝓝 t₀) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_zero] using (tendsto_const_nhds (x := t₀)).sub hid
    refine (hcont_t₀.tendsto.comp hsub).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht₀] with ε hε
    exact (hpre_eq ε hε (t₀ - ε) ⟨sub_nonneg.mpr hε.2, le_rfl⟩).symm
  set pPlus : ℝ := controlAntiderivInv g (controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀)
  have hpPlus_mem : pPlus ∈ Ico (0 : ℝ) 1 := hg.controlAntiderivInv_mem <|
    add_nonneg (hg.controlAntideriv_nonneg hpM_mem) (div_nonneg hC (hK.pos_of_nonneg ht₀.le).le)
  have ht₀_tend : Tendsto (fun ε ↦ pEps ε t₀) (𝓝[>] (0 : ℝ)) (𝓝 pPlus) := by
    refine tendsto_pulse_endpoint hf hg hK ht₀ hC hpM_mem ?_ ?_ ?_ hpMinus_tend
    · filter_upwards [Ioc_mem_nhdsGT ht₀] with ε hε t ht
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε hε)).1 t ((sub_nonneg.mpr hε.2).trans ht.1)
    · filter_upwards [Ioc_mem_nhdsGT ht₀] with ε hε
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε hε)).2.1.mono
        (fun _ hs ↦ (sub_nonneg.mpr hε.2).trans hs.1)
    · filter_upwards [Ioc_mem_nhdsGT ht₀] with ε hε
      exact isCaratheodoryControlSol_pulse_window_int hf hg hK
        (fun _ _ ↦ integrableOn_singlePulseControl) hε.2
        (fun s hs ↦ by rw [singlePulseControl_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (hpEps ε hε)
  intro t ht
  rw [asymptoticJumpSol_def]
  split_ifs with hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
    exact (hpre_eq ε ⟨hε.1, by linarith [hε.2, mem_Ici.mp ht]⟩ t
      ⟨ht, by linarith [hε.2]⟩).symm
  · have ht_ge : t₀ ≤ t := not_lt.mp hlt
    obtain ⟨hflow1_sol, hflow1_0⟩ := isOdefSolFrom_iff.mp
      (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hpPlus_mem))
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |pEps ε t - odefFlow f t₀ pPlus t| ≤
          |pEps ε t₀ - pPlus| * Real.exp ((Lf : ℝ) * (t - t₀)) := by
      filter_upwards [Ioc_mem_nhdsGT ht₀] with ε hε
      have hu0_after : ∀ᵐ s ∂volume.restrict (Ioi t₀), singlePulseControl C t₀ ε s = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [singlePulseControl_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hs)
      have hsol_after := controlSol_isOdefSol_after hf hg hK
        (fun _ _ ↦ integrableOn_singlePulseControl) ht₀.le hu0_after (hpEps ε hε)
      have hlip := odefFlow_Lipschitz hf hLf ht₀.le (isOdefSolFrom_iff.mp hsol_after).1 hflow1_sol
        t ht_ge
      rwa [hflow1_0] at hlip
    have h0 : Tendsto (fun ε ↦ |pEps ε t₀ - pPlus| * Real.exp ((Lf : ℝ) * (t - t₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdiff : Tendsto (fun ε ↦ |pEps ε t₀ - pPlus|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using (ht₀_tend.sub (tendsto_const_nhds (x := pPlus))).abs
      simpa only [zero_mul] using hdiff.mul_const (Real.exp ((Lf : ℝ) * (t - t₀)))
    have habs : Tendsto (fun ε ↦ |pEps ε t - odefFlow f t₀ pPlus t|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound h0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- Pointwise convergence of single-pulse Carathéodory solutions toward any solution `p` of
`\eqref{Cauchy_IVP}`. -/
theorem tendsto_of_isCaratheodoryControlSol_singlePulse_of_isAsymptoticJumpSol
    {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ} {pEps : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hpEps : ∀ ε ∈ Ioc 0 t₀,
      IsCaratheodoryControlSol f g K (singlePulseControl C t₀ ε) p₀ (pEps ε))
    (hp : IsAsymptoticJumpSol f g K p₀ C t₀ p) :
    ∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t)) := fun t ht ↦ by
  rw [isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg hp t ht]
  exact tendsto_of_isCaratheodoryControlSol_singlePulse hf hg hK hp₀ hC ht₀ hpEps t ht

/-- **Proposition `convergencep`**: `(pEps ε)_{ε > 0}` converges pointwise on `ℝ₊` as `ε → 0⁺`
to the unique solution `p` of `\eqref{Cauchy_IVP}` on `ℝ₊`. -/
theorem proposition_convergencep {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    {pEps : ℝ → ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀)
    (hpEps : ∀ ε ∈ Ioc 0 t₀,
      IsCaratheodoryControlSol f g K (singlePulseControl C t₀ ε) p₀ (pEps ε)) :
    ∃ p : ℝ → ℝ,
      IsAsymptoticJumpSol f g K p₀ C t₀ p ∧
      (∀ q, IsAsymptoticJumpSol f g K p₀ C t₀ q → ∀ t ∈ Ici (0 : ℝ), q t = p t) ∧
      (∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t))) :=
  ⟨asymptoticJumpSol f g K p₀ C t₀, asymptoticJumpSol_spec hf hg hK hp₀ hC ht₀,
    fun _ hq ↦ isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg hq,
    tendsto_of_isCaratheodoryControlSol_singlePulse hf hg hK hp₀ hC ht₀ hpEps⟩

/-- Invariance of the jump condition in `\eqref{Cauchy_IVP}` under any choice of antiderivative `G`
of `1 / g` on `[0, 1)`. -/
theorem isAsymptoticJumpSol_jump_eq_of_antideriv {f : ℝ → ℝ → ℝ} {g G K : ℝ → ℝ}
    {p₀ C t₀ : ℝ} {p : ℝ → ℝ} (hg : HasControlWeightHyp g)
    (hG : ∀ q ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (g q)⁻¹ (Ico (0 : ℝ) 1) q)
    (hp : IsAsymptoticJumpSol f g K p₀ C t₀ p) :
    ∃ pMinus ∈ Ico (0 : ℝ) 1,
      Tendsto p (𝓝[<] t₀) (𝓝 pMinus) ∧ G (p t₀) - G pMinus = C / K t₀ := by
  obtain ⟨ht₀, hmem, _, _, _, _, _, _, _, pM, hpM_mem, htend, hjump⟩ :=
    isAsymptoticJumpSol_iff.mp hp
  refine ⟨pM, hpM_mem, htend, ?_⟩
  rw [hg.sub_eq_controlAntideriv_sub hG hpM_mem (hmem t₀ ht₀.le), hjump]

/-- Pointwise convergence of the canonical single-pulse Carathéodory solution `controlSol` as
`ε → 0⁺`. -/
theorem tendsto_controlSol_singlePulse {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀) :
    ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun ε ↦ controlSol f g K (singlePulseControl C t₀ ε) p₀ t) (𝓝[>] (0 : ℝ))
        (𝓝 (asymptoticJumpSol f g K p₀ C t₀ t)) :=
  tendsto_of_isCaratheodoryControlSol_singlePulse hf hg hK hp₀ hC ht₀ fun _ hε ↦
    controlSol_spec hf hg hK (Ico_subset_Icc_self hp₀)
      (fun _ _ ↦ integrableOn_singlePulseControl) (ae_nonneg_singlePulseControl hC hε.1)

/-- Pointwise convergence of the canonical single-pulse Carathéodory solution with pulse width
`ε = 1 / S` as `S → +∞`. -/
theorem tendsto_controlSol_singlePulse_atTop {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀) :
    ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun S : ℝ ↦ controlSol f g K (singlePulseControl C t₀ (1 / S)) p₀ t) atTop
        (𝓝 (asymptoticJumpSol f g K p₀ C t₀ t)) := fun t ht ↦ by
  have hinv : Tendsto (fun S : ℝ ↦ 1 / S) atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  exact (tendsto_controlSol_singlePulse hf hg hK hp₀ hC ht₀ t ht).comp hinv

/-! ### Two-pulse convergence to `\eqref{Cauchy_IVP_2lachers}` -/

/-- Pointwise convergence of Carathéodory solutions `pEps ε` of
`\eqref{controlsyst_g_wo_K_eps_2lachers}` for two scaled indicator pulses at `0 < t₀ < t₁` to
`twoJumpSol f g K C₀ C₁ t₀ t₁`. -/
theorem tendsto_of_isCaratheodoryControlSol_doublePulse {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ}
    {T C₀ C₁ t₀ t₁ : ℝ} {pEps : ℝ → ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁)
    (hpEps : ∀ ε ∈ Ioc 0 (min t₀ (t₁ - t₀)),
      IsCaratheodoryControlSol f g K (doublePulseControl C₀ C₁ t₀ t₁ ε) 0 (pEps ε)) :
    ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (twoJumpSol f g K C₀ C₁ t₀ t₁ t)) := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  have ht₁ : 0 < t₁ := ht₀.trans ht₀₁
  set δ : ℝ := min t₀ (t₁ - t₀)
  have hδ_pos : 0 < δ := lt_min ht₀ (sub_pos.mpr ht₀₁)
  have hpre0_eq : ∀ ε ∈ Ioo 0 δ, ∀ t ∈ Icc (0 : ℝ) (t₀ - ε), pEps ε t = 0 := by
    intro ε hε
    have hε_t₀ : ε < t₀ := hε.2.trans_le (min_le_left _ _)
    have hε_gap : ε < t₁ - t₀ := hε.2.trans_le (min_le_right _ _)
    have hu0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (t₀ - ε)),
        doublePulseControl C₀ C₁ t₀ t₁ ε s = 0 := by
      have hne : ∀ᵐ s ∂volume, s ≠ t₀ - ε := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hsne hsI
      rw [doublePulseControl_apply, singlePulseControl_def, singlePulseControl_def]
      have h1 : s ∉ Icc (t₀ - ε) t₀ := fun h ↦ hsne (le_antisymm hsI.2 h.1)
      have h2 : s ∉ Icc (t₁ - ε) t₁ := fun h ↦ by linarith [hsI.2, h.1]
      simp [h1, h2]
    exact controlSol_eq_zero_of_u_zero hf hg hK (fun _ _ ↦ integrableOn_doublePulseControl)
      (sub_nonneg.mpr hε_t₀.le) hu0 (hpEps ε ⟨hε.1, hε.2.le⟩)
  set pPlus₀ : ℝ := controlAntiderivInv g (C₀ / K t₀)
  have hpPlus₀_mem : pPlus₀ ∈ Ico (0 : ℝ) 1 :=
    hg.controlAntiderivInv_mem (div_nonneg hC₀ (hK.pos_of_nonneg ht₀.le).le)
  have ht₀_tend : Tendsto (fun ε ↦ pEps ε t₀) (𝓝[>] (0 : ℝ)) (𝓝 pPlus₀) := by
    have hrew : pPlus₀ = controlAntiderivInv g (controlAntideriv g 0 + C₀ / K t₀) := by
      simp [pPlus₀]
    rw [hrew]
    refine tendsto_pulse_endpoint hf hg hK ht₀ hC₀ ⟨le_rfl, zero_lt_one⟩ ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε t ht
      have hε_t₀ : ε ≤ t₀ := hε.2.le.trans (min_le_left _ _)
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε.1, hε.2.le⟩)).1 t
        ((sub_nonneg.mpr hε_t₀).trans ht.1)
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_t₀ : ε ≤ t₀ := hε.2.le.trans (min_le_left _ _)
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε.1, hε.2.le⟩)).2.1.mono
        (fun _ hs ↦ (sub_nonneg.mpr hε_t₀).trans hs.1)
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_t₀ : ε ≤ t₀ := hε.2.le.trans (min_le_left _ _)
      have hε_gap : ε < t₁ - t₀ := hε.2.trans_le (min_le_right _ _)
      refine isCaratheodoryControlSol_pulse_window_int hf hg hK
        (fun _ _ ↦ integrableOn_doublePulseControl) hε_t₀ (fun s hs ↦ ?_)
        (hpEps ε ⟨hε.1, hε.2.le⟩)
      rw [doublePulseControl_apply, singlePulseControl_def, singlePulseControl_def]
      have h2 : s ∉ Icc (t₁ - ε) t₁ := fun h ↦ by linarith [hs.2, h.1]
      simp [hs, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_t₀ : ε ≤ t₀ := hε.2.le.trans (min_le_left _ _)
      exact (hpre0_eq ε hε (t₀ - ε) ⟨sub_nonneg.mpr hε_t₀, le_rfl⟩).symm
  have hmid_eq : ∀ ε ∈ Ioo 0 δ, ∀ t ∈ Icc t₀ (t₁ - ε),
      pEps ε t = odefFlow f t₀ (pEps ε t₀) t := by
    intro ε hε
    have hε_gap : ε < t₁ - t₀ := hε.2.trans_le (min_le_right _ _)
    have hu0 : ∀ᵐ s ∂volume.restrict (Icc t₀ (t₁ - ε)),
        doublePulseControl C₀ C₁ t₀ t₁ ε s = 0 := by
      have hne0 : ∀ᵐ s ∂volume, s ≠ t₀ := by rw [ae_iff]; simp
      have hne1 : ∀ᵐ s ∂volume, s ≠ t₁ - ε := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae (hne0.and hne1), ae_restrict_mem measurableSet_Icc]
        with s ⟨hs0, hs1⟩ hsI
      rw [doublePulseControl_apply, singlePulseControl_def, singlePulseControl_def]
      have h1 : s ∉ Icc (t₀ - ε) t₀ := fun h ↦ hs0 (le_antisymm h.2 hsI.1)
      have h2 : s ∉ Icc (t₁ - ε) t₁ := fun h ↦ hs1 (le_antisymm hsI.2 h.1)
      simp [h1, h2]
    exact controlSol_eqOn_odefFlow_of_u_zero hf hg hK (fun _ _ ↦ integrableOn_doublePulseControl)
      ht₀.le (by linarith) hu0 (hpEps ε ⟨hε.1, hε.2.le⟩)
  obtain ⟨hq₁_sol, hq₁_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hpPlus₀_mem))
  have hq₁_cont : ContinuousOn (odefFlow f t₀ pPlus₀) (Ici t₀) :=
    fun s hs ↦ ((isOdefSol_iff.mp hq₁_sol).2 s hs).continuousWithinAt
  set pMinus₁ : ℝ := odefFlow f t₀ pPlus₀ t₁
  have hpM₁_mem : pMinus₁ ∈ Ico (0 : ℝ) 1 :=
    isOdefSol_mem_Ico hf ht₀.le hq₁_sol (by rw [hq₁_0]; exact hpPlus₀_mem) t₁ ht₀₁.le
  have hpM₁_tend : Tendsto (fun ε ↦ pEps ε (t₁ - ε)) (𝓝[>] (0 : ℝ)) (𝓝 pMinus₁) := by
    have hq₁_shift : Tendsto (fun ε : ℝ ↦ odefFlow f t₀ pPlus₀ (t₁ - ε)) (𝓝[>] (0 : ℝ))
        (𝓝 pMinus₁) := by
      have hsub : Tendsto (fun ε : ℝ ↦ t₁ - ε) (𝓝[>] (0 : ℝ)) (𝓝 t₁) := by
        have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [sub_zero] using (tendsto_const_nhds (x := t₁)).sub hid
      exact (hq₁_cont.continuousAt (Ici_mem_nhds ht₀₁)).tendsto.comp hsub
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |pEps ε (t₁ - ε) - pMinus₁| ≤
          |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t₁ - t₀)) +
            |odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁| := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_gap : ε < t₁ - t₀ := hε.2.trans_le (min_le_right _ _)
      have hpt₀_mem : pEps ε t₀ ∈ Icc (0 : ℝ) 1 :=
        (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε.1, hε.2.le⟩)).1 t₀ ht₀.le
      obtain ⟨hfe_sol, hfe_0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀.le hpt₀_mem)
      have hlip := odefFlow_Lipschitz hf hLf ht₀.le hfe_sol hq₁_sol (t₁ - ε)
        (mem_Ici.mpr (by linarith [hε_gap]))
      rw [hfe_0, hq₁_0] at hlip
      have hexp : Real.exp ((Lf : ℝ) * (t₁ - ε - t₀)) ≤ Real.exp ((Lf : ℝ) * (t₁ - t₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hε.1]) Lf.coe_nonneg)
      have hmid_val := hmid_eq ε hε (t₁ - ε) ⟨by linarith, le_rfl⟩
      rw [hmid_val]
      calc |odefFlow f t₀ (pEps ε t₀) (t₁ - ε) - pMinus₁|
          = |(odefFlow f t₀ (pEps ε t₀) (t₁ - ε) - odefFlow f t₀ pPlus₀ (t₁ - ε)) +
              (odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁)| := by ring_nf
        _ ≤ |odefFlow f t₀ (pEps ε t₀) (t₁ - ε) - odefFlow f t₀ pPlus₀ (t₁ - ε)| +
              |odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁| := abs_add_le _ _
        _ ≤ |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t₁ - t₀)) +
              |odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁| := by
            gcongr
            exact hlip.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
    have h0 : Tendsto (fun ε ↦ |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t₁ - t₀)) +
        |odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun ε ↦ |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t₁ - t₀)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [sub_self, abs_zero, zero_mul] using
          ((ht₀_tend.sub (tendsto_const_nhds (x := pPlus₀))).abs).mul_const
            (Real.exp ((Lf : ℝ) * (t₁ - t₀)))
      have h2 : Tendsto (fun ε ↦ |odefFlow f t₀ pPlus₀ (t₁ - ε) - pMinus₁|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using
          (hq₁_shift.sub (tendsto_const_nhds (x := pMinus₁))).abs
      simpa only [add_zero] using h1.add h2
    have habs := squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound h0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  set pPlus₁ : ℝ := controlAntiderivInv g (controlAntideriv g pMinus₁ + C₁ / K t₁)
  have hpPlus₁_mem : pPlus₁ ∈ Ico (0 : ℝ) 1 := hg.controlAntiderivInv_mem <|
    add_nonneg (hg.controlAntideriv_nonneg hpM₁_mem) (div_nonneg hC₁ (hK.pos_of_nonneg ht₁.le).le)
  have ht₁_tend : Tendsto (fun ε ↦ pEps ε t₁) (𝓝[>] (0 : ℝ)) (𝓝 pPlus₁) := by
    refine tendsto_pulse_endpoint hf hg hK ht₁ hC₁ hpM₁_mem ?_ ?_ ?_ hpM₁_tend
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε t ht
      have hε_t₁ : ε ≤ t₁ := hε.2.le.trans ((min_le_left _ _).trans ht₀₁.le)
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε.1, hε.2.le⟩)).1 t
        ((sub_nonneg.mpr hε_t₁).trans ht.1)
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_t₁ : ε ≤ t₁ := hε.2.le.trans ((min_le_left _ _).trans ht₀₁.le)
      exact (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε.1, hε.2.le⟩)).2.1.mono
        (fun _ hs ↦ (sub_nonneg.mpr hε_t₁).trans hs.1)
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε_t₁ : ε ≤ t₁ := hε.2.le.trans ((min_le_left _ _).trans ht₀₁.le)
      have hε_gap : ε < t₁ - t₀ := hε.2.trans_le (min_le_right _ _)
      refine isCaratheodoryControlSol_pulse_window_int hf hg hK
        (fun _ _ ↦ integrableOn_doublePulseControl) hε_t₁ (fun s hs ↦ ?_)
        (hpEps ε ⟨hε.1, hε.2.le⟩)
      rw [doublePulseControl_apply, singlePulseControl_def, singlePulseControl_def]
      have h1 : s ∉ Icc (t₀ - ε) t₀ := fun h ↦ by linarith [hs.1, h.2]
      simp [hs, h1]
  intro t ht
  rw [twoJumpSol_def]
  split_ifs with hlt0 hlt1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (sub_pos.mpr hlt0))] with ε hε
    exact (hpre0_eq ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ t
      ⟨ht, by linarith [hε.2.trans_le (min_le_right _ _)]⟩).symm
  · have ht_ge0 : t₀ ≤ t := not_lt.mp hlt0
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |pEps ε t - odefFlow f t₀ pPlus₀ t| ≤
          |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t - t₀)) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (sub_pos.mpr hlt1))] with ε hε
      have hε_δ : ε ∈ Ioo 0 δ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
      have ht_le : t ≤ t₁ - ε := by linarith [hε.2.trans_le (min_le_right _ _)]
      have hpt₀_mem : pEps ε t₀ ∈ Icc (0 : ℝ) 1 :=
        (isCaratheodoryControlSol_iff.mp (hpEps ε ⟨hε_δ.1, hε_δ.2.le⟩)).1 t₀ ht₀.le
      obtain ⟨hfe_sol, hfe_0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀.le hpt₀_mem)
      have hlip := odefFlow_Lipschitz hf hLf ht₀.le hfe_sol hq₁_sol t ht_ge0
      rw [hfe_0, hq₁_0] at hlip
      rwa [hmid_eq ε hε_δ t ⟨ht_ge0, ht_le⟩]
    have h0 : Tendsto (fun ε ↦ |pEps ε t₀ - pPlus₀| * Real.exp ((Lf : ℝ) * (t - t₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((ht₀_tend.sub (tendsto_const_nhds (x := pPlus₀))).abs).mul_const
          (Real.exp ((Lf : ℝ) * (t - t₀)))
    have habs := squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound h0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  · have ht_ge1 : t₁ ≤ t := not_lt.mp hlt1
    obtain ⟨hq₂_sol, hq₂_0⟩ := isOdefSolFrom_iff.mp
      (odefFlow_spec hf ht₁.le (Ico_subset_Icc_self hpPlus₁_mem))
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |pEps ε t - odefFlow f t₁ pPlus₁ t| ≤
          |pEps ε t₁ - pPlus₁| * Real.exp ((Lf : ℝ) * (t - t₁)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hu0_after : ∀ᵐ s ∂volume.restrict (Ioi t₁),
          doublePulseControl C₀ C₁ t₀ t₁ ε s = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [doublePulseControl_apply, singlePulseControl_def, singlePulseControl_def]
        have h1 : s ∉ Icc (t₀ - ε) t₀ := fun h ↦ by linarith [h.2, ht₀₁, mem_Ioi.mp hs]
        have h2 : s ∉ Icc (t₁ - ε) t₁ := fun h ↦ absurd h.2 (not_le_of_gt hs)
        simp [h1, h2]
      have hsol_after := controlSol_isOdefSol_after hf hg hK
        (fun _ _ ↦ integrableOn_doublePulseControl) ht₁.le hu0_after (hpEps ε ⟨hε.1, hε.2.le⟩)
      have hlip := odefFlow_Lipschitz hf hLf ht₁.le (isOdefSolFrom_iff.mp hsol_after).1 hq₂_sol
        t ht_ge1
      rwa [hq₂_0] at hlip
    have h0 : Tendsto (fun ε ↦ |pEps ε t₁ - pPlus₁| * Real.exp ((Lf : ℝ) * (t - t₁)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((ht₁_tend.sub (tendsto_const_nhds (x := pPlus₁))).abs).mul_const
          (Real.exp ((Lf : ℝ) * (t - t₁)))
    have habs := squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound h0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- Pointwise convergence of two-pulse Carathéodory solutions toward any solution `p` of
`\eqref{Cauchy_IVP_2lachers}`. -/
theorem tendsto_of_isCaratheodoryControlSol_doublePulse_of_isTwoJumpSol
    {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ} {pEps : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁)
    (hpEps : ∀ ε ∈ Ioc 0 (min t₀ (t₁ - t₀)),
      IsCaratheodoryControlSol f g K (doublePulseControl C₀ C₁ t₀ t₁ ε) 0 (pEps ε))
    (hp : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p) :
    ∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t)) := fun t ht ↦ by
  rw [isTwoJumpSol_eq_twoJumpSol hf hg hp t ht]
  exact tendsto_of_isCaratheodoryControlSol_doublePulse hf hg hK hC₀ hC₁ ht₀ ht₀₁ hpEps t ht

/-- Combined existence, uniqueness on `ℝ₊`, and pointwise convergence for two scaled indicator
pulses (`\eqref{controlsyst_g_wo_K_eps_2lachers}` to `\eqref{Cauchy_IVP_2lachers}`). -/
theorem twoPulse_convergence {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    {pEps : ℝ → ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁)
    (hpEps : ∀ ε ∈ Ioc 0 (min t₀ (t₁ - t₀)),
      IsCaratheodoryControlSol f g K (doublePulseControl C₀ C₁ t₀ t₁ ε) 0 (pEps ε)) :
    ∃ p : ℝ → ℝ,
      IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p ∧
      (∀ q, IsTwoJumpSol f g K C₀ C₁ t₀ t₁ q → ∀ t ∈ Ici (0 : ℝ), q t = p t) ∧
      (∀ t ∈ Ici (0 : ℝ), Tendsto (fun ε ↦ pEps ε t) (𝓝[>] (0 : ℝ)) (𝓝 (p t))) :=
  ⟨twoJumpSol f g K C₀ C₁ t₀ t₁, twoJumpSol_spec hf hg hK hC₀ hC₁ ht₀ ht₀₁,
    fun _ hq ↦ isTwoJumpSol_eq_twoJumpSol hf hg hq,
    tendsto_of_isCaratheodoryControlSol_doublePulse hf hg hK hC₀ hC₁ ht₀ ht₀₁ hpEps⟩

/-- Pointwise convergence of the canonical two-pulse Carathéodory solution `controlSol` as
`ε → 0⁺`. -/
theorem tendsto_controlSol_doublePulse {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) :
    ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun ε ↦ controlSol f g K (doublePulseControl C₀ C₁ t₀ t₁ ε) 0 t) (𝓝[>] (0 : ℝ))
        (𝓝 (twoJumpSol f g K C₀ C₁ t₀ t₁ t)) :=
  tendsto_of_isCaratheodoryControlSol_doublePulse hf hg hK hC₀ hC₁ ht₀ ht₀₁ fun _ hε ↦
    controlSol_spec hf hg hK (left_mem_Icc.mpr zero_le_one)
      (fun _ _ ↦ integrableOn_doublePulseControl) (ae_nonneg_doublePulseControl hC₀ hC₁ hε.1)

/-- Invariance of both jump conditions in `\eqref{Cauchy_IVP_2lachers}` under any choice of
antiderivative `G` of `1 / g` on `[0, 1)`. -/
theorem isTwoJumpSol_jumps_eq_of_antideriv {f : ℝ → ℝ → ℝ} {g G K : ℝ → ℝ}
    {C₀ C₁ t₀ t₁ : ℝ} {p : ℝ → ℝ} (hg : HasControlWeightHyp g)
    (hG : ∀ q ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (g q)⁻¹ (Ico (0 : ℝ) 1) q)
    (hp : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p) :
    (∃ pM₀ ∈ Ico (0 : ℝ) 1,
      Tendsto p (𝓝[<] t₀) (𝓝 pM₀) ∧ G (p t₀) - G pM₀ = C₀ / K t₀) ∧
    (∃ pM₁ ∈ Ico (0 : ℝ) 1,
      Tendsto p (𝓝[<] t₁) (𝓝 pM₁) ∧ G (p t₁) - G pM₁ = C₁ / K t₁) := by
  obtain ⟨ht₀, ht₀₁, hmem, _, _, _, _, _, _, _, _, _, _, ⟨pM₀, hpM₀_mem, htend₀, hjump₀⟩,
    ⟨pM₁, hpM₁_mem, htend₁, hjump₁⟩⟩ := isTwoJumpSol_iff.mp hp
  refine ⟨⟨pM₀, hpM₀_mem, htend₀, ?_⟩, ⟨pM₁, hpM₁_mem, htend₁, ?_⟩⟩
  · rw [hg.sub_eq_controlAntideriv_sub hG hpM₀_mem (hmem t₀ ht₀.le), hjump₀]
  · rw [hg.sub_eq_controlAntideriv_sub hG hpM₁_mem (hmem t₁ (ht₀.trans ht₀₁).le), hjump₁]

end Papers.arxiv_2601_08630
