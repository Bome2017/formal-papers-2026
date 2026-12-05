module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lukas Ecker and Thomas Voglhuber-Brunnmaier, "Adaptive
Average Current-Mode Control of a Buck Converter Supplying Plasma Arc Loads",
arXiv:2610.07930v1 (v1), https://arxiv.org/abs/2610.07930v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2610_07930/README.md. -/

public import Papers.arxiv_2610_07930.ArcAndConverterModel
public import Papers.arxiv_2610_07930.Stability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Physical Closed-Loop Corollaries, Experimental Witnesses, and Sharpness

Connects physical inductor-current and parameter-adaptation trajectories (`IsPhysicalAdaptiveSolOn`)
directly to the Lyapunov tracking and LaSalle parameter-convergence theorems, instantiates the
concrete argon-arc and buck-converter experimental parameters (`arXiv:2610.07930v1`, Sections 2.1,
3.2, and 4), establishes non-vacuity witnesses for the ignition and time-varying reference tracking
scenarios, and proves hypothesis-sharpness counterexamples for parameter convergence without
excitation.

## Main declarations

* `Dynamics.BuckArc.existsUnique_physicalAdaptiveSolOn`,
  `Dynamics.BuckArc.physicalAdaptive_tracking_convergence`,
  `Dynamics.BuckArc.physicalAdaptive_constantRef_convergence`: global existence, disturbance-free
  uniqueness, uniform physical error bounds, square-integrability, asymptotic current tracking, and
  constant-reference resistance convergence for `IsPhysicalAdaptiveSolOn`.
* `Dynamics.BuckArc.argonSetupArcParams`, `Dynamics.BuckArc.experimentalBuckParams`,
  `Dynamics.BuckArc.experimentalAdaptiveGains`: concrete parameter records from the argon plasma
  test setup and SI converter/controller specifications.
* `Dynamics.BuckArc.argonSetupArcParams_discharge_witness`,
  `Dynamics.BuckArc.argonSetupArcParams_ten_mm_witness`,
  `Dynamics.BuckArc.experimentalScenarioA_constantRef_witness`,
  `Dynamics.BuckArc.experimentalScenarioB_timeVaryingRef_witness`: joint intended-domain
  non-vacuity witnesses for the static discharge characteristic, constant-reference ignition
  regulation, and sinusoidal `[10, 20]` A reference tracking.
* `Dynamics.BuckArc.constantZeroRef_resistanceError_not_tendsto_zero`,
  `Dynamics.BuckArc.constantNonzeroRef_inductanceError_not_tendsto_zero`: sharpness witnesses
  demonstrating non-convergence of `\hat{R}_L` when `\bar{I}_{L,\mathrm{ref}} = 0` and
  non-convergence of `\hat{L}` under constant nonzero reference without derivative excitation.

## Source correspondence

* Staged source `cas-dc-sample.tex` (`arXiv:2610.07930v1`):
  - Section 2.1:
    `argonSetupArcParams`, `argonSetupArcParams_discharge_witness`,
    `argonSetupArcParams_ten_mm_witness`.
  - Section 3.2:
    `existsUnique_physicalAdaptiveSolOn`, `physicalAdaptive_tracking_convergence`,
    `physicalAdaptive_constantRef_convergence`,
    `constantZeroRef_resistanceError_not_tendsto_zero`,
    `constantNonzeroRef_inductanceError_not_tendsto_zero`.
  - Section 4:
    `experimentalBuckParams`, `experimentalAdaptiveGains`,
    `experimentalScenarioA_constantRef_witness`,
    `experimentalScenarioB_timeVaryingRef_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics.BuckArc

/-! ### Physical-Variable Closed-Loop Existence and Convergence Corollaries -/

/-- Under positive converter inductance and controller gains, if `I_{L,\mathrm{ref}}` has bounded
continuous derivative `\dot{I}_{L,\mathrm{ref}}` on `[0, \infty)` and is itself bounded on
`[0, \infty)`, then for any arc-voltage signal `U_{\mathrm{arc}}` and initial state
`(I_{L,0}, \hat{R}_{L,0}, \hat{L}_0)` there exists a global physical adaptive trajectory on
`[0, \infty)`, unique on `[0, \infty)` independently of the measured feedforward voltage. -/
theorem existsUnique_physicalAdaptiveSolOn {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {mRef mDot : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (hiref_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt iref (irefDot t) (Ici 0) t)
    (hirefDot_cont : ContinuousOn irefDot (Ici 0))
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef)
    (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    (uArc : ℝ → ℝ) (iL₀ rLHat₀ lHat₀ : ℝ) :
    ∃ iL rLHat lHat : ℝ → ℝ,
      iL 0 = iL₀ ∧ rLHat 0 = rLHat₀ ∧ lHat 0 = lHat₀ ∧
      IsPhysicalAdaptiveSolOn p k iref irefDot uArc iL rLHat lHat (Ici 0) ∧
      ∀ uArc' iL' rLHat' lHat',
        iL' 0 = iL₀ → rLHat' 0 = rLHat₀ → lHat' 0 = lHat₀ →
        IsPhysicalAdaptiveSolOn p k iref irefDot uArc' iL' rLHat' lHat' (Ici 0) →
        EqOn iL' iL (Ici 0) ∧ EqOn rLHat' rLHat (Ici 0) ∧ EqOn lHat' lHat (Ici 0) := by
  have hiref_cont : ContinuousOn iref (Ici 0) :=
    fun t ht ↦ (hiref_deriv t ht).continuousWithinAt
  let e₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![iref 0 - iL₀, p.rL - rLHat₀, p.l - lHat₀]
  obtain ⟨e, he_init, he_sol, he_uniq⟩ :=
    existsUnique_closedLoopErrorSolOn hl hke hgammaR hgammaL
      hiref_cont hirefDot_cont hiref_bd hirefDot_bd e₀
  obtain ⟨hphys, htraj⟩ :=
    isPhysicalAdaptiveSolOn_of_isClosedLoopErrorSolOn uArc hl.ne' hiref_deriv he_sol
  refine ⟨fun t ↦ iref t - e t 0, fun t ↦ p.rL - e t 1, fun t ↦ p.l - e t 2,
    ?_, ?_, ?_, hphys, ?_⟩
  · simp [he_init, e₀]
  · simp [he_init, e₀]
  · simp [he_init, e₀]
  · intro uArc' iL' rLHat' lHat' hi0 hr0 hl0 hphys'
    have he'_sol : IsClosedLoopErrorSolOn p k iref irefDot
        (physicalErrorTrajectory p iref iL' rLHat' lHat') (Ici 0) :=
      (isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn hl.ne' hiref_deriv).mp hphys'
    have he'_init : physicalErrorTrajectory p iref iL' rLHat' lHat' 0 = e₀ := by
      ext j
      fin_cases j
      · simp [e₀, hi0]
      · simp [e₀, hr0]
      · simp [e₀, hl0]
    have heq := he_uniq _ he'_init he'_sol
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (heq ht)
      simp only [physicalErrorTrajectory_apply_zero] at h0
      linarith
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq ht)
      simp only [physicalErrorTrajectory_apply_one] at h1
      linarith
    · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (heq ht)
      simp only [physicalErrorTrajectory_apply_two] at h2
      linarith

/-- Physical-variable closed-loop stability and current tracking convergence: along any trajectory
`(I_L, \hat{R}_L, \hat{L})` of the unsaturated adaptive current controller on `[0, \infty)` driven
by bounded reference signals `(I_{L,\mathrm{ref}}, \dot{I}_{L,\mathrm{ref}})`, the current tracking
error and parameter estimation errors satisfy uniform bounds in terms of the initial Lyapunov
value, `I_{L,\mathrm{ref}} - I_L` is square-integrable on `[0, \infty)`, and
`I_{L,\mathrm{ref}}(t) - I_L(t) \to 0` as `t \to \infty`. -/
theorem physicalAdaptive_tracking_convergence {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot uArc iL rLHat lHat : ℝ → ℝ} {mRef mDot : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (hiref_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt iref (irefDot t) (Ici 0) t)
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef)
    (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    (hphys : IsPhysicalAdaptiveSolOn p k iref irefDot uArc iL rLHat lHat (Ici 0)) :
    let v₀ := lyapunovCandidate p k (physicalErrorTrajectory p iref iL rLHat lHat 0)
    (∀ t ≥ 0,
      |iref t - iL t| ≤ Real.sqrt (2 * v₀ / p.l) ∧
      |p.rL - rLHat t| ≤ Real.sqrt (2 * k.gammaR * v₀) ∧
      |p.l - lHat t| ≤ Real.sqrt (2 * k.gammaL * v₀)) ∧
    IntegrableOn (fun t ↦ (iref t - iL t) ^ 2) (Ici 0) volume ∧
    ∫ t in Ici (0 : ℝ), (iref t - iL t) ^ 2 ≤ v₀ / k.ke ∧
    Tendsto (fun t ↦ iref t - iL t) atTop (𝓝 0) := by
  have he : IsClosedLoopErrorSolOn p k iref irefDot
      (physicalErrorTrajectory p iref iL rLHat lHat) (Ici 0) :=
    (isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn hl.ne' hiref_deriv).mp hphys
  simpa using errorSystem_lyapunov_convergence hl hke hgammaR hgammaL hiref_bd hirefDot_bd he

/-- Physical-variable convergence under a constant nonzero current reference
`I_{L,\mathrm{ref}}(t) \equiv \bar{I}_{L,\mathrm{ref}} \neq 0`: the inductor current converges to
`\bar{I}_{L,\mathrm{ref}}`, the online series-resistance estimate `\hat{R}_L(t)` converges to the
true converter series resistance `R_L`, the inductance estimate `\hat{L}(t)` has zero derivative and
remains identically equal to `\hat{L}(0)` on `[0, \infty)`, and `\bar{I}_{L,\mathrm{ref}} - I_L` is
square-integrable on `[0, \infty)`. -/
theorem physicalAdaptive_constantRef_convergence {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {uArc iL rLHat lHat : ℝ → ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    {iRefBar : ℝ} (hiRefBar : iRefBar ≠ 0)
    (hphys : IsPhysicalAdaptiveSolOn p k (fun _ ↦ iRefBar) (fun _ ↦ 0)
      uArc iL rLHat lHat (Ici 0)) :
    Tendsto iL atTop (𝓝 iRefBar) ∧
    Tendsto rLHat atTop (𝓝 p.rL) ∧
    ((∀ t ≥ 0, HasDerivWithinAt lHat 0 (Ici 0) t) ∧ ∀ t ≥ 0, lHat t = lHat 0) ∧
    IntegrableOn (fun t ↦ (iRefBar - iL t) ^ 2) (Ici 0) volume := by
  have hiref_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ iRefBar) 0 (Ici 0) t :=
    fun t _ ↦ hasDerivWithinAt_const t (Ici 0) iRefBar
  have he : IsClosedLoopErrorSolOn p k (fun _ ↦ iRefBar) (fun _ ↦ 0)
      (physicalErrorTrajectory p (fun _ ↦ iRefBar) iL rLHat lHat) (Ici 0) :=
    (isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn hl.ne' hiref_deriv).mp hphys
  obtain ⟨htend0, htend1, ⟨_, he2_const⟩, _, hint⟩ :=
    errorSystem_constantRef_convergence hl hke hgammaR hgammaL hiRefBar he
  simp only [physicalErrorTrajectory_apply_zero, physicalErrorTrajectory_apply_one,
    physicalErrorTrajectory_apply_two] at htend0 htend1 he2_const hint
  have hiL_tend : Tendsto iL atTop (𝓝 iRefBar) := by
    have hsub := tendsto_const_nhds (x := iRefBar).sub htend0
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ by ring
  have hr_tend : Tendsto rLHat atTop (𝓝 p.rL) := by
    have hsub := tendsto_const_nhds (x := p.rL).sub htend1
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ by ring
  have hl_deriv : ∀ t ≥ 0, HasDerivWithinAt lHat 0 (Ici 0) t := fun t ht ↦ by
    obtain ⟨_, _, hlHat⟩ :=
      (isPhysicalAdaptiveSolOn_iff p k (fun _ ↦ iRefBar) (fun _ ↦ 0)
        uArc iL rLHat lHat (Ici 0)).mp hphys t ht
    simpa using hlHat
  have hl_const : ∀ t ≥ 0, lHat t = lHat 0 := fun t ht ↦ by
    linarith [he2_const t ht]
  exact ⟨hiL_tend, hr_tend, ⟨hl_deriv, hl_const⟩, hint⟩

/-! ### Concrete Experimental Parameter Records -/

/-- Representative static electric-arc characteristic parameters for the argon plasma test setup
(`\gamma = 2` V/mm, `\delta = 15` V, `\beta_0 = 0.18` A⁻¹, `\eta = 0.004` A⁻¹ mm⁻¹, non-arcing
branch resistance `R_c = 100` Ω, and closed-contact resistance `R_{\mathrm{contact}} = 0.05` Ω). -/
noncomputable def argonSetupArcParams : AndreaArcParams where
  gamma := 2
  delta := 15
  beta0 := 18 / 100
  eta := 4 / 1000
  rc := 100
  rContact := 5 / 100

/-- Definitional equation for `argonSetupArcParams`. -/
lemma argonSetupArcParams_def :
    argonSetupArcParams =
      { gamma := 2
        delta := 15
        beta0 := 18 / 100
        eta := 4 / 1000
        rc := 100
        rContact := 5 / 100 } := rfl

@[simp, grind =]
lemma argonSetupArcParams_gamma : argonSetupArcParams.gamma = 2 := rfl

@[simp, grind =]
lemma argonSetupArcParams_delta : argonSetupArcParams.delta = 15 := rfl

@[simp, grind =]
lemma argonSetupArcParams_beta0 : argonSetupArcParams.beta0 = 18 / 100 := rfl

@[simp, grind =]
lemma argonSetupArcParams_eta : argonSetupArcParams.eta = 4 / 1000 := rfl

@[simp, grind =]
lemma argonSetupArcParams_rc : argonSetupArcParams.rc = 100 := rfl

@[simp, grind =]
lemma argonSetupArcParams_rContact : argonSetupArcParams.rContact = 5 / 100 := rfl

/-- Experimental SI parameters of the single-phase buck converter stage (`U_S = 40` V,
`L = 2.5` mH `= 25 / 10000` H, `R_L = 200` mΩ `= 2 / 10` Ω, `C = 470` nF `= 47 / 100000000` F,
and `R_C = 47` Ω). -/
noncomputable def experimentalBuckParams : BuckConverterParams where
  uS := 40
  l := 25 / 10000
  rL := 2 / 10
  c := 47 / 100000000
  rC := 47

/-- Definitional equation for `experimentalBuckParams`. -/
lemma experimentalBuckParams_def :
    experimentalBuckParams =
      { uS := 40
        l := 25 / 10000
        rL := 2 / 10
        c := 47 / 100000000
        rC := 47 } := rfl

@[simp, grind =]
lemma experimentalBuckParams_uS : experimentalBuckParams.uS = 40 := rfl

@[simp, grind =]
lemma experimentalBuckParams_l : experimentalBuckParams.l = 25 / 10000 := rfl

@[simp, grind =]
lemma experimentalBuckParams_rL : experimentalBuckParams.rL = 2 / 10 := rfl

@[simp, grind =]
lemma experimentalBuckParams_c : experimentalBuckParams.c = 47 / 100000000 := rfl

@[simp, grind =]
lemma experimentalBuckParams_rC : experimentalBuckParams.rC = 47 := rfl

/-- Experimental tuning gains of the adaptive average current-mode controller
(`K_e = 4`, `\gamma_R = 0.01`, `\gamma_L = 0.001`). -/
noncomputable def experimentalAdaptiveGains : AdaptiveCurrentGains where
  ke := 4
  gammaR := 1 / 100
  gammaL := 1 / 1000

/-- Definitional equation for `experimentalAdaptiveGains`. -/
lemma experimentalAdaptiveGains_def :
    experimentalAdaptiveGains =
      { ke := 4
        gammaR := 1 / 100
        gammaL := 1 / 1000 } := rfl

@[simp, grind =]
lemma experimentalAdaptiveGains_ke : experimentalAdaptiveGains.ke = 4 := rfl

@[simp, grind =]
lemma experimentalAdaptiveGains_gammaR : experimentalAdaptiveGains.gammaR = 1 / 100 := rfl

@[simp, grind =]
lemma experimentalAdaptiveGains_gammaL : experimentalAdaptiveGains.gammaL = 1 / 1000 := rfl

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- For the argon plasma arc parameters `argonSetupArcParams` and any nonnegative arc length
`\ell_{\mathrm{arc}} \ge 0`, the coefficients `\alpha(\ell_{\mathrm{arc}})` and
`\beta(\ell_{\mathrm{arc}})` are strictly positive, `R_{\mathrm{contact}} < R_c`, the pure-arc
voltage is strictly decreasing on `(0, \infty)`, the combined discharge characteristic has
zero-current slope `100` Ω, and its high-current asymptote is
`(2 \ell_{\mathrm{arc}} + 15) / (\pi / 2)`. -/
theorem argonSetupArcParams_discharge_witness {lArc : ℝ} (hlArc : 0 ≤ lArc) :
    0 < argonSetupArcParams.alpha lArc ∧
    0 < argonSetupArcParams.beta lArc ∧
    argonSetupArcParams.rContact < argonSetupArcParams.rc ∧
    StrictAntiOn (fun iArc ↦ argonSetupArcParams.staticArcVoltage iArc lArc) (Ioi 0) ∧
    HasDerivAt (fun iArc ↦ argonSetupArcParams.dischargeVoltage iArc lArc) 100 0 ∧
    Tendsto (fun iArc ↦ argonSetupArcParams.dischargeVoltage iArc lArc)
      atTop (𝓝 ((2 * lArc + 15) / (Real.pi / 2))) := by
  have halpha : 0 < argonSetupArcParams.alpha lArc :=
    argonSetupArcParams.alpha_pos (by simp) (by simp) hlArc
  have hbeta : 0 < argonSetupArcParams.beta lArc :=
    argonSetupArcParams.beta_pos
      (by rw [argonSetupArcParams_beta0]; norm_num)
      (by rw [argonSetupArcParams_eta]; norm_num) hlArc
  have hrc_lt : argonSetupArcParams.rContact < argonSetupArcParams.rc := by
    rw [argonSetupArcParams_rContact, argonSetupArcParams_rc]
    norm_num
  have hrc_pos : 0 < argonSetupArcParams.rc := by simp
  have halpha_eq : argonSetupArcParams.alpha lArc = 2 * lArc + 15 := by
    rw [AndreaArcParams.alpha_def]
    simp
  refine ⟨halpha, hbeta, hrc_lt,
    argonSetupArcParams.staticArcVoltage_strictAntiOn halpha hbeta,
    by simpa using argonSetupArcParams.hasDerivAt_dischargeVoltage_zero halpha, ?_⟩
  rw [← halpha_eq]
  exact argonSetupArcParams.tendsto_dischargeVoltage_atTop halpha hbeta hrc_pos

/-- Concrete specialization of `argonSetupArcParams_discharge_witness` at the `10` mm established
arc length and `15` A operating current, verifying `\alpha(10) = 35` V, `\beta(10) = 22 / 100` A⁻¹,
positive discharge voltage at `15` A, zero-current slope `100` Ω, and high-current limit
`35 / (\pi / 2)`. -/
theorem argonSetupArcParams_ten_mm_witness :
    argonSetupArcParams.alpha 10 = 35 ∧
    argonSetupArcParams.beta 10 = 22 / 100 ∧
    argonSetupArcParams.rContact < argonSetupArcParams.rc ∧
    0 < argonSetupArcParams.dischargeVoltage 15 10 ∧
    StrictAntiOn (fun iArc ↦ argonSetupArcParams.staticArcVoltage iArc 10) (Ioi 0) ∧
    HasDerivAt (fun iArc ↦ argonSetupArcParams.dischargeVoltage iArc 10) 100 0 ∧
    Tendsto (fun iArc ↦ argonSetupArcParams.dischargeVoltage iArc 10)
      atTop (𝓝 (35 / (Real.pi / 2))) := by
  obtain ⟨halpha, hbeta, hrc_lt, hanti, hderiv, htend⟩ :=
    argonSetupArcParams_discharge_witness (lArc := 10) (by norm_num)
  have ha10 : argonSetupArcParams.alpha 10 = 35 := by
    rw [AndreaArcParams.alpha_def, argonSetupArcParams_gamma, argonSetupArcParams_delta]
    norm_num
  have hb10 : argonSetupArcParams.beta 10 = 22 / 100 := by
    rw [AndreaArcParams.beta_def, argonSetupArcParams_beta0, argonSetupArcParams_eta]
    norm_num
  have hdis_pos : 0 < argonSetupArcParams.dischargeVoltage 15 10 :=
    argonSetupArcParams.dischargeVoltage_pos halpha hbeta.le (by simp) (by norm_num)
  refine ⟨ha10, hb10, hrc_lt, hdis_pos, hanti, hderiv, ?_⟩
  simpa [show (2 : ℝ) * 10 + 15 = 35 by norm_num] using htend

/-- Experimental Scenario A non-vacuity witness (constant `15` A current reference, initial state
`I_L(0) = 0` A, `\hat{R}_L(0) = 0.5` Ω, `\hat{L}(0) = 20` mH, and arbitrary arc-voltage trajectory
`U_{\mathrm{arc}}`): there exist global physical trajectories `(I_L, \hat{R}_L, \hat{L})` on
`[0, \infty)` solving `IsPhysicalAdaptiveSolOn` under `experimentalBuckParams` and
`experimentalAdaptiveGains` with non-degenerate initial error `(15, -3/10, -175/10000) \neq 0`,
bounded error trajectory, `I_L(t) \to 15`, `\hat{R}_L(t) \to 2/10`, constant
`\hat{L}(t) = 20/1000`, and square-integrable current error. -/
theorem experimentalScenarioA_constantRef_witness (uArc : ℝ → ℝ) :
    ∃ iL rLHat lHat : ℝ → ℝ,
      iL 0 = 0 ∧
      rLHat 0 = 1 / 2 ∧
      lHat 0 = 20 / 1000 ∧
      IsPhysicalAdaptiveSolOn experimentalBuckParams experimentalAdaptiveGains
        (fun _ ↦ 15) (fun _ ↦ 0) uArc iL rLHat lHat (Ici 0) ∧
      physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat 0 =
        WithLp.toLp 2 ![15, -3 / 10, -175 / 10000] ∧
      physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat 0 ≠ 0 ∧
      Bornology.IsBounded
        (physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat '' Ici 0) ∧
      Tendsto iL atTop (𝓝 15) ∧
      Tendsto rLHat atTop (𝓝 (2 / 10)) ∧
      (∀ t ≥ 0, lHat t = 20 / 1000) ∧
      IntegrableOn (fun t ↦ (15 - iL t) ^ 2) (Ici 0) volume := by
  have hl : 0 < experimentalBuckParams.l := by simp
  have hke : 0 < experimentalAdaptiveGains.ke := by simp
  have hgammaR : 0 < experimentalAdaptiveGains.gammaR := by simp
  have hgammaL : 0 < experimentalAdaptiveGains.gammaL := by simp
  have hiref_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ (15 : ℝ)) 0 (Ici 0) t :=
    fun t _ ↦ hasDerivWithinAt_const t (Ici 0) 15
  obtain ⟨iL, rLHat, lHat, hi0, hr0, hl0, hphys, _⟩ :=
    existsUnique_physicalAdaptiveSolOn hl hke hgammaR hgammaL hiref_deriv
      continuousOn_const (mRef := 15) (mDot := 0)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) uArc 0 (1 / 2) (20 / 1000)
  have he_init : physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat 0 =
      WithLp.toLp 2 ![15, -3 / 10, -175 / 10000] := by
    ext j
    fin_cases j
    · simp [hi0]
    · simp only [Fin.mk_one, Fin.isValue, physicalErrorTrajectory_apply_one,
        experimentalBuckParams_rL, hr0, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    · simp only [Fin.reduceFinMk, physicalErrorTrajectory_apply_two,
        experimentalBuckParams_l, hl0, Matrix.cons_val]
      norm_num
  have he_ne : physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat 0 ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
    simp [hi0] at h0
  have he_sol : IsClosedLoopErrorSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 15) (fun _ ↦ 0)
      (physicalErrorTrajectory experimentalBuckParams (fun _ ↦ 15) iL rLHat lHat) (Ici 0) :=
    (isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn hl.ne' hiref_deriv).mp hphys
  have hbdd := errorSystem_isBounded hl hke hgammaR hgammaL he_sol
  obtain ⟨hiL_tend, hr_tend, ⟨_, hl_const⟩, hint⟩ :=
    physicalAdaptive_constantRef_convergence hl hke hgammaR hgammaL (by norm_num) hphys
  rw [experimentalBuckParams_rL] at hr_tend
  refine ⟨iL, rLHat, lHat, hi0, hr0, hl0, hphys, he_init, he_ne, hbdd, hiL_tend, hr_tend,
    fun t ht ↦ (hl_const t ht).trans hl0, hint⟩

/-- Experimental Scenario B non-vacuity witness (time-varying current reference
`I_{L,\mathrm{ref}}(t) = 15 + 5 \sin t` ranging over `[10, 20]` A with derivative
`\dot{I}_{L,\mathrm{ref}}(t) = 5 \cos t`, initial state `I_L(0) = 10` A, `\hat{R}_L(0) = 0.5` Ω,
`\hat{L}(0) = 20` mH, and arbitrary arc-voltage trajectory `U_{\mathrm{arc}}`): there exist global
physical trajectories `(I_L, \hat{R}_L, \hat{L})` on `[0, \infty)` under `experimentalBuckParams`
and `experimentalAdaptiveGains` satisfying uniform tracking and parameter-error bounds,
square-integrable tracking error, and asymptotic tracking `I_{L,\mathrm{ref}}(t) - I_L(t) \to 0`. -/
theorem experimentalScenarioB_timeVaryingRef_witness (uArc : ℝ → ℝ) :
    let iref : ℝ → ℝ := fun t ↦ 15 + 5 * Real.sin t
    let irefDot : ℝ → ℝ := fun t ↦ 5 * Real.cos t
    (∀ t, iref t ∈ Icc 10 20) ∧
    ∃ iL rLHat lHat : ℝ → ℝ,
      iL 0 = 10 ∧
      rLHat 0 = 1 / 2 ∧
      lHat 0 = 20 / 1000 ∧
      IsPhysicalAdaptiveSolOn experimentalBuckParams experimentalAdaptiveGains
        iref irefDot uArc iL rLHat lHat (Ici 0) ∧
      physicalErrorTrajectory experimentalBuckParams iref iL rLHat lHat 0 ≠ 0 ∧
      (let v₀ := lyapunovCandidate experimentalBuckParams experimentalAdaptiveGains
        (physicalErrorTrajectory experimentalBuckParams iref iL rLHat lHat 0)
      ∀ t ≥ 0,
        |iref t - iL t| ≤ Real.sqrt (2 * v₀ / experimentalBuckParams.l) ∧
        |experimentalBuckParams.rL - rLHat t| ≤
          Real.sqrt (2 * experimentalAdaptiveGains.gammaR * v₀) ∧
        |experimentalBuckParams.l - lHat t| ≤
          Real.sqrt (2 * experimentalAdaptiveGains.gammaL * v₀)) ∧
      IntegrableOn (fun t ↦ (iref t - iL t) ^ 2) (Ici 0) volume ∧
      Tendsto (fun t ↦ iref t - iL t) atTop (𝓝 0) := by
  intro iref irefDot
  have hiref_range : ∀ t, iref t ∈ Icc 10 20 := fun t ↦ by
    dsimp [iref]
    exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hl : 0 < experimentalBuckParams.l := by simp
  have hke : 0 < experimentalAdaptiveGains.ke := by simp
  have hgammaR : 0 < experimentalAdaptiveGains.gammaR := by simp
  have hgammaL : 0 < experimentalAdaptiveGains.gammaL := by simp
  have hiref_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt iref (irefDot t) (Ici 0) t :=
    fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 15 + 5 * Real.sin s) (0 + 5 * Real.cos t) t :=
        (hasDerivAt_const t (15 : ℝ)).add ((Real.hasDerivAt_sin t).const_mul 5)
      rw [zero_add] at hd
      exact hd.hasDerivWithinAt
  have hirefDot_cont : ContinuousOn irefDot (Ici 0) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hiref_bd : ∀ t ≥ 0, |iref t| ≤ 20 := fun t _ ↦ by
    obtain ⟨h10, h20⟩ := hiref_range t
    exact abs_le.mpr ⟨by linarith, h20⟩
  have hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ 5 := fun t _ ↦ by
    dsimp [irefDot]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    linarith [Real.abs_cos_le_one t]
  obtain ⟨iL, rLHat, lHat, hi0, hr0, hl0, hphys, _⟩ :=
    existsUnique_physicalAdaptiveSolOn hl hke hgammaR hgammaL hiref_deriv
      hirefDot_cont hiref_bd hirefDot_bd uArc 10 (1 / 2) (20 / 1000)
  have he_ne : physicalErrorTrajectory experimentalBuckParams iref iL rLHat lHat 0 ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
    rw [physicalErrorTrajectory_apply_zero, PiLp.zero_apply] at h0
    dsimp [iref] at h0
    rw [Real.sin_zero, hi0] at h0
    norm_num at h0
  obtain ⟨hbd, hint, _, htend⟩ :=
    physicalAdaptive_tracking_convergence hl hke hgammaR hgammaL hiref_deriv
      hiref_bd hirefDot_bd hphys
  exact ⟨hiref_range, iL, rLHat, lHat, hi0, hr0, hl0, hphys, he_ne, hbd, hint, htend⟩

/-! ### Hypothesis-Sharpness Counterexamples for Parameter Convergence -/

private lemma not_tendsto_const_one_zero : ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Sharpness of the nonzero-reference hypothesis `\bar{I}_{L,\mathrm{ref}} \neq 0` for
series-resistance parameter convergence: when `\bar{I}_{L,\mathrm{ref}} = 0`, the constant
trajectory `e(t) = (0, 1, 1)` solves `IsClosedLoopErrorSolOn` under `experimentalBuckParams` and
`experimentalAdaptiveGains` on `[0, \infty)` with `e_I(t) = 0`, yet neither the resistance error
`e_{R_L}(t) = 1` nor the inductance error `e_L(t) = 1` converges to `0`. -/
theorem constantZeroRef_resistanceError_not_tendsto_zero :
    let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 1, 1]
    IsClosedLoopErrorSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 0) (fun _ ↦ 0) e (Ici 0) ∧
    (∀ t ≥ 0, e t 0 = 0 ∧ e t 1 = 1 ∧ e t 2 = 1) ∧
    ¬ Tendsto (fun t ↦ e t 1) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t ↦ e t 2) atTop (𝓝 0) := by
  intro e
  have hsol : IsClosedLoopErrorSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 0) (fun _ ↦ 0) e (Ici 0) := by
    rw [isClosedLoopErrorSolOn_iff]
    intro t _
    have hvf : errorVectorField experimentalBuckParams experimentalAdaptiveGains
        (fun _ ↦ 0) (fun _ ↦ 0) t (e t) = 0 := by
      ext j
      fin_cases j <;> simp [e]
    rw [hvf]
    exact hasDerivWithinAt_const t (Ici 0) (WithLp.toLp 2 ![0, 1, 1])
  exact ⟨hsol, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, not_tendsto_const_one_zero, not_tendsto_const_one_zero⟩

/-- Sharpness of persistent derivative excitation for inductance convergence: even under a nonzero
constant current reference `\bar{I}_{L,\mathrm{ref}} = 15 \neq 0`, the constant trajectory
`e(t) = (0, 0, 1)` and corresponding physical trajectory `(I_L, \hat{R}_L, \hat{L}) =
(15, R_L, L - 1)` solve the closed-loop error and physical adaptive equations on `[0, \infty)` for
any arc voltage `U_{\mathrm{arc}}`, with `e_I(t) = 0` and `e_{R_L}(t) = 0`, while `e_L(t) = 1` does
not converge to `0` and `\hat{L}(t)` does not converge to `L`. -/
theorem constantNonzeroRef_inductanceError_not_tendsto_zero (uArc : ℝ → ℝ) :
    let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 0, 1]
    let iL : ℝ → ℝ := fun _ ↦ 15
    let rLHat : ℝ → ℝ := fun _ ↦ experimentalBuckParams.rL
    let lHat : ℝ → ℝ := fun _ ↦ experimentalBuckParams.l - 1
    IsClosedLoopErrorSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 15) (fun _ ↦ 0) e (Ici 0) ∧
    IsPhysicalAdaptiveSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 15) (fun _ ↦ 0) uArc iL rLHat lHat (Ici 0) ∧
    (∀ t ≥ 0, e t 0 = 0 ∧ e t 1 = 0 ∧ e t 2 = 1) ∧
    ¬ Tendsto (fun t ↦ e t 2) atTop (𝓝 0) ∧
    ¬ Tendsto lHat atTop (𝓝 experimentalBuckParams.l) := by
  intro e iL rLHat lHat
  have hsol : IsClosedLoopErrorSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 15) (fun _ ↦ 0) e (Ici 0) := by
    rw [isClosedLoopErrorSolOn_iff]
    intro t _
    have hvf : errorVectorField experimentalBuckParams experimentalAdaptiveGains
        (fun _ ↦ 15) (fun _ ↦ 0) t (e t) = 0 := by
      ext j
      fin_cases j <;> simp [e]
    rw [hvf]
    exact hasDerivWithinAt_const t (Ici 0) (WithLp.toLp 2 ![0, 0, 1])
  have hl : experimentalBuckParams.l ≠ 0 := by simp
  have hiref_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ (15 : ℝ)) 0 (Ici 0) t :=
    fun t _ ↦ hasDerivWithinAt_const t (Ici 0) 15
  obtain ⟨hphys, _⟩ :=
    isPhysicalAdaptiveSolOn_of_isClosedLoopErrorSolOn uArc hl hiref_deriv hsol
  have hphys' : IsPhysicalAdaptiveSolOn experimentalBuckParams experimentalAdaptiveGains
      (fun _ ↦ 15) (fun _ ↦ 0) uArc iL rLHat lHat (Ici 0) := by
    simpa [e, iL, rLHat, lHat] using hphys
  have hl_not_tend : ¬ Tendsto lHat atTop (𝓝 experimentalBuckParams.l) := by
    intro h
    have heq : experimentalBuckParams.l - 1 = experimentalBuckParams.l :=
      tendsto_nhds_unique tendsto_const_nhds h
    linarith
  exact ⟨hsol, hphys', fun _ _ ↦ ⟨rfl, rfl, rfl⟩, not_tendsto_const_one_zero, hl_not_tend⟩

end Dynamics.BuckArc
