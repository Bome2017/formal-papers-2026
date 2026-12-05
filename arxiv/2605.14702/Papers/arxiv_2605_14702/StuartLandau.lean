module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stuart-Landau Normal Form and Limit-Cycle Scaling

This module formalizes the Stuart-Landau amplitude equation (Section V, `sec:stuartlandau`,
Eqs. (28)–(38)), its polar amplitude-phase decomposition, uniform-amplitude periodic limit-cycle
branches, linearization at the trivial equilibrium and radial stability derivative
$-2\,\mathrm{Re}(\beta)\,\Delta$ at the nontrivial branch, exact radial Bernoulli dynamics,
global nonlinear orbital asymptotic stability and subthreshold decay across both supercritical
onset and subcritical upper-threshold transitions (including subcritical local decay and
finite-time blowup above the unstable branch), and the signed leading-order physical transverse
tip amplitude and frequency predictions, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.stuartLandauRHS`: cubic normal-form vector field
  $\alpha |a|^2 a + \beta \chi a$.
* `Papers.arxiv_2605_14702.SolvesStuartLandau`,
  `Papers.arxiv_2605_14702.SolvesStuartLandauForward`: global and forward-time
  ($[0, \infty)$) slow-time complex ODE
  $\mathrm{d}A/\mathrm{d}T = \alpha |A|^2 A + \beta \chi A$.
* `Papers.arxiv_2605_14702.periodicAnsatz`: uniform-amplitude harmonic ansatz
  $A(T) = \rho e^{i \sigma T}$.
* `Papers.arxiv_2605_14702.saturatedAmplitude`: constant-modulus steady-state limit-cycle
  amplitude $\sqrt{-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\chi}$.
* `Papers.arxiv_2605_14702.slowFreqShift`: slow-time nonlinear frequency shift
  $-\mathrm{Im}\,\alpha\,(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\chi
    + \mathrm{Im}\,\beta\,\chi$.
* `Papers.arxiv_2605_14702.limitCycle_solves_of_radicand_pos` and
  `Papers.arxiv_2605_14702.not_solvesStuartLandau_periodicAnsatz_of_radicand_nonpos`:
  general existence and non-existence of constant-modulus periodic branches for arbitrary sign of
  $\Delta$ and $\mathrm{Re}\,\alpha$.
* `Papers.arxiv_2605_14702.explicitStuartLandauSol`: closed-form trajectory of the
  Stuart-Landau initial-value problem.
* `Papers.arxiv_2605_14702.radialStuartLandauRHS` (with `_def`, `_zero`),
  `Papers.arxiv_2605_14702.phaseStuartLandauRHS` (with `_def`),
  `Papers.arxiv_2605_14702.solvesStuartLandau_of_polar`,
  `Papers.arxiv_2605_14702.hasDerivAt_norm_of_solvesStuartLandau`, and
  `Papers.arxiv_2605_14702.hasDerivAt_phase_of_solvesStuartLandau`:
  polar amplitude-phase decomposition (`eq:radial_amplitude`, `eq:phase_amplitude`).
* `Papers.arxiv_2605_14702.hasDerivAt_radialStuartLandauRHS_zero` and
  `Papers.arxiv_2605_14702.hasDerivAt_radialStuartLandauRHS_saturatedAmplitude`:
  radial linearization derivative $\mathrm{Re}\,\beta\,\Delta$ at $R = 0$ and stability
  derivative $-2\,\mathrm{Re}\,\beta\,\Delta$ at $R_*$.
* `Papers.arxiv_2605_14702.tendsto_norm_saturatedAmplitude_of_solvesStuartLandau_general`,
  `Papers.arxiv_2605_14702.tendsto_norm_saturatedAmplitude_of_solvesStuartLandauForward`,
  `Papers.arxiv_2605_14702.tendsto_norm_zero_of_subthreshold_mul`,
  `Papers.arxiv_2605_14702.exists_nontrivial_subthreshold_forward_solution`,
  `Papers.arxiv_2605_14702.tendsto_norm_zero_of_subcritical_below`,
  `Papers.arxiv_2605_14702.exists_nontrivial_subcritical_below_solution`, and
  `Papers.arxiv_2605_14702.no_global_forward_solution_of_subcritical_above`:
  generalized supercritical convergence, forward-time subthreshold decay with nontrivial
  witness, and subcritical basin vs. forward-time finite blowup.
* `Papers.arxiv_2605_14702.modulatedTransverseY`: leading-order modulated physical transverse
  displacement $\epsilon (A(\epsilon^2 t) Y(u) e^{i\omega_c t} + \mathrm{c.c.})$.
* `Papers.arxiv_2605_14702.predictedTipDisplacement`: threshold-identified steady-state tip
  oscillation formula exhibiting square-root growth above onset.
* `Papers.arxiv_2605_14702.tipAmplitudePrediction` (with `_def`, `_at_threshold`),
  `Papers.arxiv_2605_14702.tipFrequencyPrediction` (with `_def`, `_at_threshold`),
  `Papers.arxiv_2605_14702.signedPredictedTipDisplacement` (with `_def`, `_at_threshold`),
  `Papers.arxiv_2605_14702.signedPredictedTipDisplacement_eq_predictedTipDisplacement`,
  `Papers.arxiv_2605_14702.modulatedTransverseY_eq_signedPredictedTipDisplacement`, and
  `Papers.arxiv_2605_14702.sSup_abs_signedPredictedTipDisplacement`:
  signed physical tip amplitude and frequency predictions across both lower and upper Hopf
  thresholds (`eq:tipamplitude`, `eq:tipfrequency`).

## Source correspondence

* First-order linear modulated ansatz: Section V (`sec:stuartlandau`), Eq. (27)
  (`eq:solutionlinear`).
* Stuart-Landau normal form: Section V (`sec:stuartlandau`), Eq. (28) (`eq:SL`), and
  Appendix B.4 (`eq:stuart_landau`).
* Polar amplitude-phase decomposition: Section V (`sec:stuartlandau`), Eqs. (30)–(32)
  (`eq:radial_amplitude`, `eq:phase_amplitude`).
* Constant-modulus limit-cycle amplitude, radial stability derivative
  $-2\,\mathrm{Re}(\beta)\,\Delta$, slow frequency shift, and supercritical onset vs.
  subcritical upper-threshold transitions: Section V (`sec:stuartlandau`), Eqs. (33)–(35)
  (`eq:saturated_amplitude`, `eq:slow_frequency`).
* Signed physical tip amplitude and nonlinear frequency predictions across lower and upper
  thresholds: Section V (`sec:stuartlandau`), Eqs. (36)–(38) (`eq:tipamplitude`,
  `eq:tipfrequency`), with $\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c = \epsilon^2 \Delta$
  from Section IV, Eq. (20).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Stuart-Landau Normal Form ODE -/

/-- Right-hand side $\alpha |a|^2 a + \beta \chi a$ of the Stuart-Landau amplitude equation. -/
noncomputable def stuartLandauRHS (α β : ℂ) (χ : ℝ) (a : ℂ) : ℂ :=
  α * (‖a‖ ^ 2 : ℂ) * a + β * (χ : ℂ) * a

/-- Explicit unfolding of `stuartLandauRHS`. -/
theorem stuartLandauRHS_def (α β : ℂ) (χ : ℝ) (a : ℂ) :
    stuartLandauRHS α β χ a = α * (‖a‖ ^ 2 : ℂ) * a + β * (χ : ℂ) * a := by rfl

/-- The Stuart-Landau vector field vanishes at the origin. -/
@[simp, grind =]
theorem stuartLandauRHS_zero (α β : ℂ) (χ : ℝ) :
    stuartLandauRHS α β χ 0 = 0 := by simp [stuartLandauRHS]

/-- Rotational phase equivariance of the Stuart-Landau vector field under $a \mapsto e^{i\varphi} a$
for real phase $\varphi$. -/
theorem stuartLandauRHS_phaseShift (α β : ℂ) (χ φ : ℝ) (a : ℂ) :
    stuartLandauRHS α β χ (Complex.exp (Complex.I * (φ : ℂ)) * a) =
      Complex.exp (Complex.I * (φ : ℂ)) * stuartLandauRHS α β χ a := by
  have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ)) * a‖ = ‖a‖ := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [stuartLandauRHS, hnorm]; ring

/-- Slow-time complex ODE $\mathrm{d}A/\mathrm{d}T = \alpha |A|^2 A + \beta \chi A$. -/
def SolvesStuartLandau (α β : ℂ) (χ : ℝ) (A : ℝ → ℂ) : Prop :=
  ∀ T : ℝ, HasDerivAt A (stuartLandauRHS α β χ (A T)) T

/-- Unfolding equivalence for `SolvesStuartLandau`. -/
@[simp, grind =]
theorem solvesStuartLandau_iff (α β : ℂ) (χ : ℝ) (A : ℝ → ℂ) :
    SolvesStuartLandau α β χ A ↔ ∀ T : ℝ, HasDerivAt A (stuartLandauRHS α β χ (A T)) T := by rfl

/-- Equivalence between `SolvesStuartLandau` and global differentiability with matching `deriv`. -/
theorem solvesStuartLandau_iff_deriv (α β : ℂ) (χ : ℝ) (A : ℝ → ℂ) :
    SolvesStuartLandau α β χ A ↔
      Differentiable ℝ A ∧ ∀ T : ℝ, deriv A T = stuartLandauRHS α β χ (A T) :=
  ⟨fun h ↦ ⟨fun T ↦ (h T).differentiableAt, fun T ↦ (h T).deriv⟩,
    fun ⟨hd, hderiv⟩ T ↦ hderiv T ▸ (hd T).hasDerivAt⟩

/-- Any solution of the Stuart-Landau equation is globally differentiable over $\mathbb{R}$. -/
theorem SolvesStuartLandau.differentiable {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) : Differentiable ℝ A := fun T ↦ (hA T).differentiableAt

/-- Any solution of the Stuart-Landau equation is continuous on $\mathbb{R}$. -/
theorem SolvesStuartLandau.continuous {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) : Continuous A := hA.differentiable.continuous

/-- Forward-time slow-time complex ODE $\mathrm{d}A/\mathrm{d}T = \alpha |A|^2 A + \beta \chi A$
on $[0, \infty)$. -/
def SolvesStuartLandauForward (α β : ℂ) (χ : ℝ) (A : ℝ → ℂ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → HasDerivWithinAt A (stuartLandauRHS α β χ (A T)) (Set.Ici 0) T

/-- Unfolding equivalence for `SolvesStuartLandauForward`. -/
@[simp, grind =]
theorem solvesStuartLandauForward_iff (α β : ℂ) (χ : ℝ) (A : ℝ → ℂ) :
    SolvesStuartLandauForward α β χ A ↔
      ∀ T : ℝ, 0 ≤ T → HasDerivWithinAt A (stuartLandauRHS α β χ (A T)) (Set.Ici 0) T := by rfl

/-- Every global solution of the Stuart-Landau equation is a forward-time solution on
$[0, \infty)$. -/
theorem SolvesStuartLandau.forward {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) : SolvesStuartLandauForward α β χ A :=
  fun T _ ↦ (hA T).hasDerivWithinAt

/-- Any forward-time Stuart-Landau solution is continuous on $[0, \infty)$. -/
theorem SolvesStuartLandauForward.continuousOn {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) : ContinuousOn A (Set.Ici 0) :=
  fun T hT ↦ (hA T hT).continuousWithinAt

/-- At any strictly positive time $T > 0$, a forward-time Stuart-Landau solution has a full
two-sided derivative. -/
theorem SolvesStuartLandauForward.hasDerivAt_of_pos {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) {T : ℝ} (hT : 0 < T) :
    HasDerivAt A (stuartLandauRHS α β χ (A T)) T :=
  (hA T hT.le).hasDerivAt (Ici_mem_nhds hT)

/-- The identically zero amplitude $A \equiv 0$ solves the forward-time Stuart-Landau equation. -/
theorem zero_solvesStuartLandauForward (α β : ℂ) (χ : ℝ) :
    SolvesStuartLandauForward α β χ (fun _ ↦ 0) :=
  fun T _ ↦ by simpa using (hasDerivAt_const T (0 : ℂ)).hasDerivWithinAt

/-- The identically zero amplitude $A \equiv 0$ solves the Stuart-Landau equation. -/
theorem zero_solvesStuartLandau (α β : ℂ) (χ : ℝ) :
    SolvesStuartLandau α β χ (fun _ ↦ 0) := fun T ↦ by simpa using hasDerivAt_const T (0 : ℂ)

/-- Phase equivariance of the Stuart-Landau ODE under $A \mapsto e^{i\varphi} A$. -/
theorem phaseShift_solvesStuartLandau_iff (α β : ℂ) (χ φ : ℝ) (A : ℝ → ℂ) :
    SolvesStuartLandau α β χ (fun T ↦ Complex.exp (Complex.I * (φ : ℂ)) * A T) ↔
      SolvesStuartLandau α β χ A := by
  refine ⟨fun h T ↦ ?_, fun h T ↦ ?_⟩
  · have hrot := (h T).const_mul (Complex.exp (-(Complex.I * (φ : ℂ))))
    have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hfun : (fun s ↦ Complex.exp (-(Complex.I * (φ : ℂ))) *
        (Complex.exp (Complex.I * (φ : ℂ)) * A s)) = A :=
      funext fun s ↦ by rw [← mul_assoc, hexp, one_mul]
    rwa [hfun, stuartLandauRHS_phaseShift, ← mul_assoc, hexp, one_mul] at hrot
  · rw [stuartLandauRHS_phaseShift]; exact (h T).const_mul (Complex.exp (Complex.I * (φ : ℂ)))

/-! ### Section 2: Uniform-Amplitude Periodic Slow-Time Ansatz & Dispersion Relation -/

/-- Uniform-amplitude periodic slow-time ansatz $A(T) = \rho e^{i \sigma T}$. -/
noncomputable def periodicAnsatz (ρ : ℂ) (σ : ℝ) (T : ℝ) : ℂ :=
  ρ * Complex.exp (Complex.I * (σ : ℂ) * (T : ℂ))

/-- Explicit unfolding of `periodicAnsatz`. -/
theorem periodicAnsatz_def (ρ : ℂ) (σ T : ℝ) :
    periodicAnsatz ρ σ T = ρ * Complex.exp (Complex.I * (σ : ℂ) * (T : ℂ)) := by rfl

/-- Evaluation of `periodicAnsatz` at slow time $T = 0$. -/
@[simp, grind =]
theorem periodicAnsatz_zero_right (ρ : ℂ) (σ : ℝ) :
    periodicAnsatz ρ σ 0 = ρ := by simp [periodicAnsatz]

/-- `periodicAnsatz` with zero complex amplitude vanishes identically. -/
@[simp, grind =]
theorem periodicAnsatz_zero (σ T : ℝ) :
    periodicAnsatz 0 σ T = 0 := by simp [periodicAnsatz]

/-- The modulus of `periodicAnsatz ρ σ T` is constant in slow time and equals `‖ρ‖`. -/
@[simp, grind =]
theorem norm_periodicAnsatz (ρ : ℂ) (σ T : ℝ) :
    ‖periodicAnsatz ρ σ T‖ = ‖ρ‖ := by
  have hexp : Complex.I * (σ : ℂ) * (T : ℂ) = ((σ * T : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [periodicAnsatz, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact slow-time derivative of the harmonic ansatz $T \mapsto \rho e^{i \sigma T}$. -/
theorem hasDerivAt_periodicAnsatz (ρ : ℂ) (σ T : ℝ) :
    HasDerivAt (periodicAnsatz ρ σ) (Complex.I * (σ : ℂ) * periodicAnsatz ρ σ T) T := by
  have hcast : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 T := (hasDerivAt_id T).ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (σ : ℂ) * (s : ℂ)) (Complex.I * (σ : ℂ)) T := by
    simpa only [mul_one] using hcast.const_mul (Complex.I * (σ : ℂ))
  have hexp := HasDerivAt.comp T (Complex.hasDerivAt_exp (Complex.I * (σ : ℂ) * (T : ℂ))) hlin
  have hval : Complex.I * (σ : ℂ) * periodicAnsatz ρ σ T =
      ρ * (Complex.exp (Complex.I * (σ : ℂ) * (T : ℂ)) * (Complex.I * (σ : ℂ))) := by
    simp only [periodicAnsatz]; ring
  exact hval ▸ hexp.const_mul ρ

/-- Exact complex dispersion relation for nonzero uniform-amplitude periodic solutions of the
Stuart-Landau normal form: $A(T) = \rho e^{i \sigma T}$ ($\rho \neq 0$) solves the ODE if and only
if $\alpha |\rho|^2 + \beta \chi - i \sigma = 0$. -/
theorem solvesStuartLandau_periodicAnsatz_iff {α β ρ : ℂ} {χ σ : ℝ} (hρ : ρ ≠ 0) :
    SolvesStuartLandau α β χ (periodicAnsatz ρ σ) ↔
      α * (‖ρ‖ ^ 2 : ℂ) + β * (χ : ℂ) - Complex.I * (σ : ℂ) = 0 := by
  refine ⟨fun h ↦ ?_, fun hdisp T ↦ ?_⟩
  · have h0 := (h 0).unique (hasDerivAt_periodicAnsatz ρ σ 0)
    simp only [stuartLandauRHS, periodicAnsatz_zero_right] at h0
    have hsub : (α * (‖ρ‖ ^ 2 : ℂ) + β * (χ : ℂ) - Complex.I * (σ : ℂ)) * ρ = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hsub).resolve_right hρ
  · have hfactor : Complex.I * (σ : ℂ) = α * (‖ρ‖ ^ 2 : ℂ) + β * (χ : ℂ) :=
      (sub_eq_zero.mp hdisp).symm
    convert hasDerivAt_periodicAnsatz ρ σ T using 1
    simp only [stuartLandauRHS, norm_periodicAnsatz, hfactor]; ring

/-- Real and imaginary part decomposition of the complex Stuart-Landau dispersion relation. -/
theorem dispersion_eq_zero_iff (α β ρ : ℂ) (χ σ : ℝ) :
    α * (‖ρ‖ ^ 2 : ℂ) + β * (χ : ℂ) - Complex.I * (σ : ℂ) = 0 ↔
      α.re * ‖ρ‖ ^ 2 + β.re * χ = 0 ∧ σ = α.im * ‖ρ‖ ^ 2 + β.im * χ := by
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.zero_im, ← Complex.ofReal_pow]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Characterization of nonzero periodic Stuart-Landau solutions via real amplitude balance and
imaginary frequency correction. -/
theorem solvesStuartLandau_periodicAnsatz_re_im_iff {α β ρ : ℂ} {χ σ : ℝ} (hρ : ρ ≠ 0) :
    SolvesStuartLandau α β χ (periodicAnsatz ρ σ) ↔
      α.re * ‖ρ‖ ^ 2 + β.re * χ = 0 ∧ σ = α.im * ‖ρ‖ ^ 2 + β.im * χ :=
  (solvesStuartLandau_periodicAnsatz_iff hρ).trans (dispersion_eq_zero_iff α β ρ χ σ)

/-! ### Section 3: Supercritical Hopf Steady-State Limit Cycle Amplitude & Frequency Shift -/

/-- Supercritical Hopf steady-state limit-cycle amplitude
$|\rho| = \sqrt{-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\chi}$. -/
noncomputable def saturatedAmplitude (α β : ℂ) (χ : ℝ) : ℝ :=
  Real.sqrt (-(β.re / α.re) * χ)

/-- Explicit unfolding of `saturatedAmplitude`. -/
theorem saturatedAmplitude_def (α β : ℂ) (χ : ℝ) :
    saturatedAmplitude α β χ = Real.sqrt (-(β.re / α.re) * χ) := by rfl

/-- Slow-time nonlinear frequency shift
$\sigma = -\mathrm{Im}\,\alpha\,(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\chi
  + \mathrm{Im}\,\beta\,\chi$. -/
noncomputable def slowFreqShift (α β : ℂ) (χ : ℝ) : ℝ :=
  -α.im * (β.re / α.re) * χ + β.im * χ

/-- Explicit unfolding of `slowFreqShift`. -/
theorem slowFreqShift_def (α β : ℂ) (χ : ℝ) :
    slowFreqShift α β χ = -α.im * (β.re / α.re) * χ + β.im * χ := by rfl

/-- `saturatedAmplitude` vanishes at threshold $\chi = 0$. -/
@[simp, grind =]
theorem saturatedAmplitude_zero (α β : ℂ) :
    saturatedAmplitude α β 0 = 0 := by simp [saturatedAmplitude]

/-- `slowFreqShift` vanishes at threshold $\chi = 0$. -/
@[simp, grind =]
theorem slowFreqShift_zero (α β : ℂ) :
    slowFreqShift α β 0 = 0 := by simp [slowFreqShift]

/-- Nonnegativity of `saturatedAmplitude`. -/
theorem saturatedAmplitude_nonneg (α β : ℂ) (χ : ℝ) :
    0 ≤ saturatedAmplitude α β χ := Real.sqrt_nonneg _

/-- Positivity of the radicand $-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\chi$ in the
supercritical Hopf regime ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $\chi > 0$). -/
theorem radicand_pos_of_supercritical {α β : ℂ} {χ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ) :
    0 < -(β.re / α.re) * χ :=
  mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hβ hα)) hχ

/-- Strict positivity of `saturatedAmplitude` in the supercritical Hopf regime above threshold. -/
theorem saturatedAmplitude_pos {α β : ℂ} {χ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ) :
    0 < saturatedAmplitude α β χ :=
  Real.sqrt_pos.mpr (radicand_pos_of_supercritical hα hβ hχ)

/-- Nonnegative radicand square identity for `saturatedAmplitude`. -/
theorem sq_saturatedAmplitude_of_nonneg {α β : ℂ} {χ : ℝ} (h : 0 ≤ -(β.re / α.re) * χ) :
    saturatedAmplitude α β χ ^ 2 = -(β.re / α.re) * χ := Real.sq_sqrt h

/-- Square of `saturatedAmplitude` in the supercritical Hopf regime above threshold. -/
theorem sq_saturatedAmplitude {α β : ℂ} {χ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ) :
    saturatedAmplitude α β χ ^ 2 = -(β.re / α.re) * χ :=
  Real.sq_sqrt (radicand_pos_of_supercritical hα hβ hχ).le

/-- General constant-modulus limit-cycle solution for any initial phase $\varphi$ whenever
$-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\Delta > 0$, covering supercritical onset,
supercritical upper thresholds, and subcritical lower/upper constant-modulus branches. -/
theorem limitCycle_solves_of_radicand_pos {α β : ℂ} {χ : ℝ} (φ : ℝ)
    (hα : α.re ≠ 0) (hrad : 0 < -(β.re / α.re) * χ) :
    let ρ : ℂ := (saturatedAmplitude α β χ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖ρ‖ = saturatedAmplitude α β χ ∧ ρ ≠ 0 ∧
      SolvesStuartLandau α β χ (periodicAnsatz ρ (slowFreqShift α β χ)) := by
  intro ρ
  have hsat_pos : 0 < saturatedAmplitude α β χ := Real.sqrt_pos.mpr hrad
  have hnorm : ‖ρ‖ = saturatedAmplitude α β χ := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hsat_pos.le]
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  refine ⟨hnorm, hρ_ne, ?_⟩
  rw [solvesStuartLandau_periodicAnsatz_re_im_iff hρ_ne, hnorm,
    sq_saturatedAmplitude_of_nonneg hrad.le]
  exact ⟨by field_simp [hα]; ring, by simp only [slowFreqShift]; ring⟩

/-- Existence of periodic limit-cycle solutions for every initial phase $\varphi$ in the
supercritical Hopf regime ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $\chi > 0$). -/
theorem supercritical_limitCycle_solves {α β : ℂ} {χ : ℝ} (φ : ℝ)
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ) :
    let ρ : ℂ := (saturatedAmplitude α β χ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖ρ‖ = saturatedAmplitude α β χ ∧ ρ ≠ 0 ∧
      SolvesStuartLandau α β χ (periodicAnsatz ρ (slowFreqShift α β χ)) :=
  limitCycle_solves_of_radicand_pos φ hα.ne (radicand_pos_of_supercritical hα hβ hχ)

/-- Complete classification and uniqueness of the amplitude and slow frequency shift of any
nonzero uniform-amplitude periodic Stuart-Landau solution when $\mathrm{Re}\,\alpha \neq 0$. -/
theorem eq_saturatedAmplitude_and_slowFreqShift_of_periodicAnsatz {α β ρ : ℂ} {χ σ : ℝ}
    (hα : α.re ≠ 0) (hρ : ρ ≠ 0)
    (hsol : SolvesStuartLandau α β χ (periodicAnsatz ρ σ)) :
    0 < -(β.re / α.re) * χ ∧
      ‖ρ‖ = saturatedAmplitude α β χ ∧
      σ = slowFreqShift α β χ := by
  obtain ⟨hre, him⟩ := (solvesStuartLandau_periodicAnsatz_re_im_iff hρ).mp hsol
  have hsq : ‖ρ‖ ^ 2 = -(β.re / α.re) * χ := by
    calc ‖ρ‖ ^ 2 = -(β.re * χ) / α.re := eq_div_of_mul_eq hα (by linarith)
      _ = -(β.re / α.re) * χ := by ring
  refine ⟨by rw [← hsq]; exact pow_pos (norm_pos_iff.mpr hρ) 2, ?_, by
    rw [him, hsq, slowFreqShift]; ring⟩
  rw [saturatedAmplitude, ← hsq, Real.sqrt_sq (norm_nonneg ρ)]

/-- Non-existence of nonzero constant-modulus periodic solutions whenever
$-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,\Delta \le 0$. -/
theorem not_solvesStuartLandau_periodicAnsatz_of_radicand_nonpos {α β ρ : ℂ} {χ σ : ℝ}
    (hα : α.re ≠ 0) (hrad : -(β.re / α.re) * χ ≤ 0) (hρ : ρ ≠ 0) :
    ¬ SolvesStuartLandau α β χ (periodicAnsatz ρ σ) := fun hsol ↦ by
  obtain ⟨hrad_pos, -, -⟩ :=
    eq_saturatedAmplitude_and_slowFreqShift_of_periodicAnsatz hα hρ hsol
  linarith

/-- Non-existence of nonzero periodic limit cycles at or below the Hopf threshold ($\chi \le 0$)
in the supercritical regime ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$). -/
theorem not_solvesStuartLandau_periodicAnsatz_of_subthreshold {α β ρ : ℂ} {χ σ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : χ ≤ 0) (hρ : ρ ≠ 0) :
    ¬ SolvesStuartLandau α β χ (periodicAnsatz ρ σ) :=
  not_solvesStuartLandau_periodicAnsatz_of_radicand_nonpos hα.ne
    (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr (div_neg_of_pos_of_neg hβ hα)).le hχ) hρ

/-- Non-existence of nonzero periodic limit cycles at or above threshold ($\chi \ge 0$) in the
subcritical regime ($\mathrm{Re}\,\alpha > 0$, $\mathrm{Re}\,\beta > 0$). -/
theorem not_solvesStuartLandau_periodicAnsatz_of_subcritical {α β ρ : ℂ} {χ σ : ℝ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hχ : 0 ≤ χ) (hρ : ρ ≠ 0) :
    ¬ SolvesStuartLandau α β χ (periodicAnsatz ρ σ) :=
  not_solvesStuartLandau_periodicAnsatz_of_radicand_nonpos hα.ne'
    (mul_nonpos_of_nonpos_of_nonneg (neg_neg_of_pos (div_pos hβ hα)).le hχ) hρ

/-! ### Section 4: Radial Bernoulli ODE, Explicit Closed-Form Trajectory & Orbital Stability -/

private theorem hasDerivAt_const_mul_real (c T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c T := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 T := hasDerivAt_id T
  simpa only [mul_one] using hid.const_mul c

private theorem hasDerivAt_exp_const_mul_real (c T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * T) * c) T :=
  HasDerivAt.comp T (Real.hasDerivAt_exp (c * T)) (hasDerivAt_const_mul_real c T)

private theorem hasDerivWithinAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {T : ℝ}
    (hf : HasDerivWithinAt f f' s T) :
    HasDerivWithinAt (fun t ↦ ‖f t‖ ^ 2) (2 * ((f T).re * f'.re + (f T).im * f'.im)) s T := by
  have hre : HasDerivWithinAt (fun t ↦ (f t).re) f'.re s T :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt T hf
  have him : HasDerivWithinAt (fun t ↦ (f t).im) f'.im s T :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt T hf
  have hfun : (fun t ↦ ‖f t‖ ^ 2) = fun t ↦ (f t).re ^ 2 + (f t).im ^ 2 :=
    funext fun t ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hfun]
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [Nat.cast_ofNat]; ring

private theorem hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {T : ℝ} (hf : HasDerivAt f f' T) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ((f T).re * f'.re + (f T).im * f'.im)) T :=
  (hasDerivWithinAt_norm_sq hf.hasDerivWithinAt).hasDerivAt Filter.univ_mem

private theorem hasDerivWithinAt_norm_sq_stuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    {s : Set ℝ} {T : ℝ} (hA : HasDerivWithinAt A (stuartLandauRHS α β χ (A T)) s T) :
    HasDerivWithinAt (fun t ↦ ‖A t‖ ^ 2)
      (2 * (α.re * ‖A T‖ ^ 4 + β.re * χ * ‖A T‖ ^ 2)) s T := by
  convert hasDerivWithinAt_norm_sq hA using 1
  have hsq : (A T).re ^ 2 + (A T).im ^ 2 = ‖A T‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [stuartLandauRHS, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, ← Complex.ofReal_pow,
    mul_zero, sub_zero, zero_add]
  rw [show ‖A T‖ ^ 4 = (‖A T‖ ^ 2) ^ 2 by ring, ← hsq]; ring

/-- Exact radial squared-amplitude ODE for any solution of the Stuart-Landau equation:
$\frac{\mathrm{d}}{\mathrm{d}T} |A(T)|^2 = 2 (\mathrm{Re}\,\alpha\,|A(T)|^4
  + \mathrm{Re}\,\beta\,\chi\,|A(T)|^2)$. -/
theorem hasDerivAt_norm_sq_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (T : ℝ) :
    HasDerivAt (fun s ↦ ‖A s‖ ^ 2) (2 * (α.re * ‖A T‖ ^ 4 + β.re * χ * ‖A T‖ ^ 2)) T :=
  (hasDerivWithinAt_norm_sq_stuartLandau (hA T).hasDerivWithinAt).hasDerivAt Filter.univ_mem

/-- Exact radial squared-amplitude ODE on $[0, \infty)$ for any forward-time Stuart-Landau
solution. -/
theorem hasDerivWithinAt_norm_sq_of_solvesStuartLandauForward {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivWithinAt (fun s ↦ ‖A s‖ ^ 2)
      (2 * (α.re * ‖A T‖ ^ 4 + β.re * χ * ‖A T‖ ^ 2)) (Set.Ici 0) T :=
  hasDerivWithinAt_norm_sq_stuartLandau (hA T hT)

private theorem eq_zero_of_stuartLandau_Icc {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ} {T₀ T₁ : ℝ}
    (hcont : ContinuousOn A (Set.Icc (min T₀ T₁) (max T₀ T₁)))
    (hderiv : ∀ s ∈ interior (Set.Icc (min T₀ T₁) (max T₀ T₁)),
      HasDerivAt A (stuartLandauRHS α β χ (A s)) s)
    (h0 : A T₀ = 0) : A T₁ = 0 := by
  let a : ℝ := min T₀ T₁
  let b : ℝ := max T₀ T₁
  let r : ℝ → ℝ := fun s ↦ 2 * (α.re * ‖A s‖ ^ 2 + β.re * χ)
  have hr_cont : ContinuousOn r (Set.Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.mul (hcont.norm.pow 2)).add continuousOn_const)
  obtain ⟨sₘ, _, hsₘ_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_trans (min_le_left T₀ T₁) (le_max_left T₀ T₁))) hr_cont.abs
  let M : ℝ := |r sₘ|
  have hM_bound : ∀ s ∈ Set.Icc a b, |r s| ≤ M := fun s hs ↦ hsₘ_max hs
  have hT₀_mem : T₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hT₁_mem : T₁ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  let g : ℝ → ℝ → ℝ := fun c s ↦ ‖A s‖ ^ 2 * Real.exp (c * s)
  have hg_cont : ∀ c, ContinuousOn (g c) (Set.Icc a b) := fun c ↦
    (hcont.norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ c, ∀ s ∈ interior (Set.Icc a b),
      HasDerivAt (g c) ((r s + c) * ‖A s‖ ^ 2 * Real.exp (c * s)) s := fun c s hs ↦ by
    have hsq : HasDerivAt (fun t ↦ ‖A t‖ ^ 2) (r s * ‖A s‖ ^ 2) s := by
      convert (hasDerivWithinAt_norm_sq_stuartLandau (hderiv s hs).hasDerivWithinAt).hasDerivAt
        Filter.univ_mem using 1
      dsimp [r]; ring
    convert hsq.mul (hasDerivAt_exp_const_mul_real c s) using 1; ring
  have hg_zero : ∀ {c}, g c T₁ = 0 → A T₁ = 0 := fun hg1 ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hg1).resolve_right (Real.exp_ne_zero _)))
  rcases le_total T₀ T₁ with hle | hge
  · have hg_anti : AntitoneOn (g (-M)) (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hg_cont (-M)) (fun s hs ↦ (hg_deriv (-M) s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hg_deriv (-M) s hs).deriv]
        have hrs : r s + -M ≤ 0 := by linarith [le_abs_self (r s), hM_bound s (interior_subset hs)]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hrs (sq_nonneg _)) (Real.exp_pos _).le
    have hle0 : g (-M) T₁ ≤ 0 := by
      have h := hg_anti hT₀_mem hT₁_mem hle
      rwa [show g (-M) T₀ = 0 by simp [g, h0]] at h
    exact hg_zero (le_antisymm hle0 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  · have hg_mono : MonotoneOn (g M) (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hg_cont M) (fun s hs ↦ (hg_deriv M s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hg_deriv M s hs).deriv]
        have hrs : 0 ≤ r s + M := by linarith [neg_abs_le (r s), hM_bound s (interior_subset hs)]
        exact mul_nonneg (mul_nonneg hrs (sq_nonneg _)) (Real.exp_pos _).le
    have hle0 : g M T₁ ≤ 0 := by
      have h := hg_mono hT₁_mem hT₀_mem hge
      rwa [show g M T₀ = 0 by simp [g, h0]] at h
    exact hg_zero (le_antisymm hle0 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))

private theorem eq_zero_of_solvesStuartLandau_eq_zero_at {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) {T₀ T₁ : ℝ} (h0 : A T₀ = 0) : A T₁ = 0 :=
  eq_zero_of_stuartLandau_Icc hA.continuous.continuousOn (fun s _ ↦ hA s) h0

private theorem eq_zero_of_solvesStuartLandauForward_eq_zero_at {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) {T₀ T₁ : ℝ}
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (h0 : A T₀ = 0) : A T₁ = 0 :=
  eq_zero_of_stuartLandau_Icc (hA.continuousOn.mono fun _ hs ↦ (le_min hT₀ hT₁).trans hs.1)
    (fun _ hs ↦ hA.hasDerivAt_of_pos (lt_of_le_of_lt (le_min hT₀ hT₁)
      (by rw [interior_Icc] at hs; exact hs.1))) h0

/-- Invariance of nonvanishing amplitude along Stuart-Landau trajectories: if $A(0) \neq 0$, then
$A(T) \neq 0$ for all $T \in \mathbb{R}$. -/
theorem apply_ne_zero_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) (T : ℝ) : A T ≠ 0 :=
  fun hT ↦ h0 (eq_zero_of_solvesStuartLandau_eq_zero_at hA hT)

/-- Uniqueness of the zero trajectory: if a Stuart-Landau solution vanishes at $T = 0$, it vanishes
for all $T \in \mathbb{R}$. -/
theorem apply_eq_zero_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 = 0) (T : ℝ) : A T = 0 :=
  eq_zero_of_solvesStuartLandau_eq_zero_at hA h0

/-- Forward invariance of nonvanishing amplitude along Stuart-Landau trajectories on
$[0, \infty)$: if $A(0) \neq 0$, then $A(T) \neq 0$ for all $T \ge 0$. -/
theorem apply_ne_zero_of_solvesStuartLandauForward {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) (h0 : A 0 ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    A T ≠ 0 :=
  fun hT0 ↦ h0 (eq_zero_of_solvesStuartLandauForward_eq_zero_at hA hT le_rfl hT0)

/-- Forward uniqueness of the zero trajectory on $[0, \infty)$: if a forward-time Stuart-Landau
solution vanishes at $T = 0$, it vanishes for all $T \ge 0$. -/
theorem apply_eq_zero_of_solvesStuartLandauForward {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) (h0 : A 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    A T = 0 :=
  eq_zero_of_solvesStuartLandauForward_eq_zero_at hA le_rfl hT h0

/-- Exact derivative of the Bernoulli integrating-factor reciprocal variable
$T \mapsto \|A(T)\|^{-2} e^{2 \mathrm{Re}\,\beta\,\chi T}$ along any nonvanishing solution. -/
theorem hasDerivAt_inv_norm_sq_mul_exp {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) (T : ℝ) :
    HasDerivAt (fun s ↦ (‖A s‖ ^ 2)⁻¹ * Real.exp (2 * β.re * χ * s))
      (-2 * α.re * Real.exp (2 * β.re * χ * T)) T := by
  have hnorm_ne : ‖A T‖ ≠ 0 := norm_ne_zero_iff.mpr (apply_ne_zero_of_solvesStuartLandau hA h0 T)
  have hinv : HasDerivAt (fun s ↦ (‖A s‖ ^ 2)⁻¹)
      (-(2 * (α.re * ‖A T‖ ^ 4 + β.re * χ * ‖A T‖ ^ 2)) / (‖A T‖ ^ 2) ^ 2) T :=
    (hasDerivAt_norm_sq_of_solvesStuartLandau hA T).inv (pow_ne_zero 2 hnorm_ne)
  convert hinv.mul (hasDerivAt_exp_const_mul_real (2 * β.re * χ) T) using 1
  field_simp [hnorm_ne]; ring

private theorem inv_norm_sq_eq_of_convex {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ} {D : Set ℝ}
    (hD : Convex ℝ D) (h0D : (0 : ℝ) ∈ D) {T : ℝ} (hTD : T ∈ D)
    (hcont : ContinuousOn A D)
    (hderiv : ∀ s ∈ interior D, HasDerivAt A (stuartLandauRHS α β χ (A s)) s)
    (hne : ∀ s ∈ D, A s ≠ 0) (hβχ : β.re * χ ≠ 0) :
    (‖A T‖ ^ 2)⁻¹ =
      (‖A 0‖ ^ 2)⁻¹ * Real.exp (-2 * β.re * χ * T) -
        (α.re / (β.re * χ)) * (1 - Real.exp (-2 * β.re * χ * T)) := by
  let k : ℝ := 2 * β.re * χ
  let F : ℝ → ℝ := fun s ↦ ((‖A s‖ ^ 2)⁻¹ + α.re / (β.re * χ)) * Real.exp (k * s)
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (k * s)) D :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_cont : ContinuousOn F D :=
    (((hcont.norm.pow 2).inv₀ (fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s hs)))).add
      continuousOn_const).mul hexp_cont
  have hF_int : ∀ s ∈ interior D, HasDerivAt F 0 s := fun s hs ↦ by
    have hnorm_ne : ‖A s‖ ≠ 0 := norm_ne_zero_iff.mpr (hne s (interior_subset hs))
    have hsq := (hasDerivWithinAt_norm_sq_stuartLandau (hderiv s hs).hasDerivWithinAt).hasDerivAt
      Filter.univ_mem
    have hinv := hsq.inv (pow_ne_zero 2 hnorm_ne)
    convert (hinv.add_const (α.re / (β.re * χ))).mul (hasDerivAt_exp_const_mul_real k s) using 1
    have hβ_ne := left_ne_zero_of_mul hβχ
    have hχ_ne := right_ne_zero_of_mul hβχ
    dsimp [k]; field_simp [hnorm_ne, hβ_ne, hχ_ne]; ring
  have hF_diff : DifferentiableOn ℝ F (interior D) :=
    fun s hs ↦ (hF_int s hs).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg hD hF_cont hF_diff fun s hs ↦ by rw [(hF_int s hs).deriv]
  have hanti := antitoneOn_of_deriv_nonpos hD hF_cont hF_diff fun s hs ↦ by rw [(hF_int s hs).deriv]
  have hconst : F T = F 0 := by
    rcases le_total 0 T with h0T | hT0
    · exact le_antisymm (hanti h0D hTD h0T) (hmono h0D hTD h0T)
    · exact (le_antisymm (hanti hTD h0D hT0) (hmono hTD h0D hT0)).symm
  have hexp_mul : Real.exp (k * T) * Real.exp (-k * T) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  have hF0 : F 0 = (‖A 0‖ ^ 2)⁻¹ + α.re / (β.re * χ) := by simp [F]
  have hconst' : F T * Real.exp (-k * T) =
      ((‖A 0‖ ^ 2)⁻¹ + α.re / (β.re * χ)) * Real.exp (-k * T) := by rw [hconst, hF0]
  calc (‖A T‖ ^ 2)⁻¹
      = ((‖A T‖ ^ 2)⁻¹ + α.re / (β.re * χ)) * (Real.exp (k * T) * Real.exp (-k * T)) -
          α.re / (β.re * χ) := by rw [hexp_mul]; ring
    _ = F T * Real.exp (-k * T) - α.re / (β.re * χ) := by dsimp [F]; ring
    _ = (‖A 0‖ ^ 2)⁻¹ * Real.exp (-2 * β.re * χ * T) -
          (α.re / (β.re * χ)) * (1 - Real.exp (-2 * β.re * χ * T)) := by
        rw [hconst', show -k * T = -2 * β.re * χ * T by dsimp [k]; ring]; ring

/-- Exact closed-form Bernoulli reciprocal identity for any nonvanishing solution of the
Stuart-Landau normal form when $\mathrm{Re}\,\beta \cdot \chi \neq 0$:
$$\|A(T)\|^{-2} = \|A(0)\|^{-2} e^{-2 \mathrm{Re}\,\beta\,\chi T}
  - \frac{\mathrm{Re}\,\alpha}{\mathrm{Re}\,\beta\,\chi}
    \left(1 - e^{-2 \mathrm{Re}\,\beta\,\chi T}\right).$$ -/
theorem inv_norm_sq_eq_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) (hβχ : β.re * χ ≠ 0) (T : ℝ) :
    (‖A T‖ ^ 2)⁻¹ =
      (‖A 0‖ ^ 2)⁻¹ * Real.exp (-2 * β.re * χ * T) -
        (α.re / (β.re * χ)) * (1 - Real.exp (-2 * β.re * χ * T)) :=
  inv_norm_sq_eq_of_convex convex_univ (Set.mem_univ 0) (Set.mem_univ T)
    hA.continuous.continuousOn (fun s _ ↦ hA s)
    (fun s _ ↦ apply_ne_zero_of_solvesStuartLandau hA h0 s) hβχ

/-- Exact closed-form Bernoulli reciprocal identity for any nonvanishing forward-time solution of
the Stuart-Landau normal form when $\mathrm{Re}\,\beta \cdot \chi \neq 0$ and $T \ge 0$. -/
theorem inv_norm_sq_eq_of_solvesStuartLandauForward {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandauForward α β χ A) (h0 : A 0 ≠ 0) (hβχ : β.re * χ ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) :
    (‖A T‖ ^ 2)⁻¹ =
      (‖A 0‖ ^ 2)⁻¹ * Real.exp (-2 * β.re * χ * T) -
        (α.re / (β.re * χ)) * (1 - Real.exp (-2 * β.re * χ * T)) :=
  inv_norm_sq_eq_of_convex (convex_Ici 0) (Set.mem_Ici.mpr le_rfl) hT
    hA.continuousOn (fun _ hs ↦ by rw [interior_Ici] at hs; exact hA.hasDerivAt_of_pos hs)
    (fun _ hs ↦ apply_ne_zero_of_solvesStuartLandauForward hA h0 hs) hβχ

/-- Forward-time global nonlinear orbital asymptotic stability of the supercritical Stuart-Landau
limit cycle: for $\mathrm{Re}\,\alpha < 0$ and $\mathrm{Re}\,\beta \cdot \chi > 0$, the modulus
$\|A(T)\|$ of every nonzero forward-time solution converges to `saturatedAmplitude α β χ` as
$T \to +\infty$. -/
theorem tendsto_norm_saturatedAmplitude_of_solvesStuartLandauForward {α β : ℂ} {χ : ℝ}
    {A : ℝ → ℂ} (hα : α.re < 0) (hβχ : 0 < β.re * χ)
    (hA : SolvesStuartLandauForward α β χ A) (h0 : A 0 ≠ 0) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ)) := by
  have hexp_tendsto :
      Filter.Tendsto (fun T : ℝ ↦ Real.exp (-2 * β.re * χ * T)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * β.re * χ < 0))
  have hinv_tendsto : Filter.Tendsto (fun T : ℝ ↦ (‖A T‖ ^ 2)⁻¹) Filter.atTop
      (nhds (-(α.re / (β.re * χ)))) := by
    have h1 := hexp_tendsto.const_mul (‖A 0‖ ^ 2)⁻¹
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tendsto).const_mul
      (α.re / (β.re * χ))
    have hlim : Filter.Tendsto (fun T : ℝ ↦ (‖A 0‖ ^ 2)⁻¹ * Real.exp (-2 * β.re * χ * T) -
        (α.re / (β.re * χ)) * (1 - Real.exp (-2 * β.re * χ * T)))
        Filter.atTop (nhds (-(α.re / (β.re * χ)))) := by
      convert h1.sub h2 using 2; ring
    exact hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      (inv_norm_sq_eq_of_solvesStuartLandauForward hA h0 hβχ.ne' hT).symm)
  have hsq_tendsto : Filter.Tendsto (fun T : ℝ ↦ ‖A T‖ ^ 2) Filter.atTop
      (nhds (-(β.re / α.re) * χ)) := by
    have hinv_inv := hinv_tendsto.inv₀ (by linarith [div_neg_of_neg_of_pos hα hβχ])
    rw [funext fun T ↦ inv_inv (‖A T‖ ^ 2)] at hinv_inv
    convert hinv_inv using 2
    have hα_ne : α.re ≠ 0 := hα.ne
    field_simp [hα_ne, hβχ.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto (-(β.re / α.re) * χ)).comp hsq_tendsto
  have hfun_sqrt : (Real.sqrt ∘ fun T : ℝ ↦ ‖A T‖ ^ 2) = fun T : ℝ ↦ ‖A T‖ :=
    funext fun T ↦ Real.sqrt_sq (norm_nonneg (A T))
  rwa [hfun_sqrt] at hsqrt

/-- Global nonlinear orbital asymptotic stability of the supercritical Stuart-Landau limit cycle:
for $\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, and $\chi > 0$, the modulus $\|A(T)\|$ of
every nonzero solution converges to `saturatedAmplitude α β χ` as $T \to +\infty$. -/
theorem tendsto_norm_saturatedAmplitude_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ)
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ)) :=
  tendsto_norm_saturatedAmplitude_of_solvesStuartLandauForward hα (mul_pos hβ hχ) hA.forward h0

private noncomputable def bernoulliDenom (α β : ℂ) (χ : ℝ) (A0 : ℂ) (T : ℝ) : ℝ :=
  1 - (α.re / (β.re * χ)) * ‖A0‖ ^ 2 * (Real.exp (2 * β.re * χ * T) - 1)

/-- Closed-form global trajectory of the Stuart-Landau initial-value problem with initial
condition $A(0) = A_0$. -/
noncomputable def explicitStuartLandauSol (α β : ℂ) (χ : ℝ) (A0 : ℂ) (T : ℝ) : ℂ :=
  if β.re * χ = 0 then
    if α.re = 0 then
      A0 * Complex.exp (Complex.I * ((β.im * χ * T + α.im * ‖A0‖ ^ 2 * T : ℝ) : ℂ))
    else
      A0 * ((Real.sqrt (1 - 2 * α.re * ‖A0‖ ^ 2 * T))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((β.im * χ * T -
          (α.im / (2 * α.re)) * Real.log (1 - 2 * α.re * ‖A0‖ ^ 2 * T) : ℝ) : ℂ))
  else
    A0 * ((Real.exp (β.re * χ * T) / Real.sqrt (bernoulliDenom α β χ A0 T) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β.im * χ * T +
        (if α.re = 0 then
          α.im * ‖A0‖ ^ 2 * ((Real.exp (2 * β.re * χ * T) - 1) / (2 * β.re * χ))
        else
          -(α.im / (2 * α.re)) * Real.log (bernoulliDenom α β χ A0 T)) : ℝ) : ℂ))

/-- Initial value of `explicitStuartLandauSol` at $T = 0$ equals $A_0$ unconditionally. -/
@[simp, grind =]
theorem explicitStuartLandauSol_zero_time (α β : ℂ) (χ : ℝ) (A0 : ℂ) :
    explicitStuartLandauSol α β χ A0 0 = A0 := by simp [explicitStuartLandauSol, bernoulliDenom]

/-- `explicitStuartLandauSol` with zero initial condition vanishes identically. -/
@[simp, grind =]
theorem explicitStuartLandauSol_zero_init (α β : ℂ) (χ T : ℝ) :
    explicitStuartLandauSol α β χ 0 T = 0 := by simp [explicitStuartLandauSol]

/-- When $A_0 = 0$, `explicitStuartLandauSol` solves the Stuart-Landau ODE globally on $\mathbb{R}$.
-/
theorem solvesStuartLandau_explicitStuartLandauSol_zero (α β : ℂ) (χ : ℝ) :
    SolvesStuartLandau α β χ (explicitStuartLandauSol α β χ 0) :=
  (funext (explicitStuartLandauSol_zero_init α β χ)) ▸ zero_solvesStuartLandau α β χ

private theorem bernoulliDenom_pos_of_alpha_nonpos_forward {α β : ℂ} {χ : ℝ} (A0 : ℂ) {T : ℝ}
    (hα : α.re ≤ 0) (hβχ : β.re * χ ≠ 0) (hT : 0 ≤ T) :
    0 < bernoulliDenom α β χ A0 T := by
  simp only [bernoulliDenom]
  have hprod : (α.re / (β.re * χ)) * (Real.exp (2 * β.re * χ * T) - 1) ≤ 0 := by
    rcases lt_or_gt_of_ne hβχ with hneg | hpos
    · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos hα hneg.le)
        (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : 2 * β.re * χ * T ≤ 0)])
    · exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα hpos.le)
        (by linarith [Real.one_le_exp (by nlinarith : 0 ≤ 2 * β.re * χ * T)])
  have hterm : (α.re / (β.re * χ)) * ‖A0‖ ^ 2 * (Real.exp (2 * β.re * χ * T) - 1) ≤ 0 := by
    calc (α.re / (β.re * χ)) * ‖A0‖ ^ 2 * (Real.exp (2 * β.re * χ * T) - 1)
        = ‖A0‖ ^ 2 * ((α.re / (β.re * χ)) * (Real.exp (2 * β.re * χ * T) - 1)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hprod
  linarith

private theorem hasDerivAt_explicitStuartLandauSol_of_denom_pos {α β : ℂ} {χ : ℝ} (A0 : ℂ) {T : ℝ}
    (hβχ_ne : β.re * χ ≠ 0) (hD_pos : 0 < bernoulliDenom α β χ A0 T) :
    HasDerivAt (explicitStuartLandauSol α β χ A0)
      (stuartLandauRHS α β χ (explicitStuartLandauSol α β χ A0 T)) T := by
  have hD_ne : bernoulliDenom α β χ A0 T ≠ 0 := hD_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (bernoulliDenom α β χ A0 T) := Real.sqrt_pos.mpr hD_pos
  have hsqrt_ne : Real.sqrt (bernoulliDenom α β χ A0 T) ≠ 0 := hsqrt_pos.ne'
  have hexp_sq : Real.exp (2 * β.re * χ * T) = Real.exp (β.re * χ * T) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hD_deriv : HasDerivAt (bernoulliDenom α β χ A0)
      (-2 * α.re * ‖A0‖ ^ 2 * Real.exp (2 * β.re * χ * T)) T := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * β.re * χ * s) - 1)
        (Real.exp (2 * β.re * χ * T) * (2 * β.re * χ)) T :=
      (hasDerivAt_exp_const_mul_real (2 * β.re * χ) T).sub_const 1
    have hmul : HasDerivAt (bernoulliDenom α β χ A0)
        (-((α.re / (β.re * χ)) * ‖A0‖ ^ 2 * (Real.exp (2 * β.re * χ * T) * (2 * β.re * χ)))) T :=
      (hexp.const_mul ((α.re / (β.re * χ)) * ‖A0‖ ^ 2)).const_sub 1
    convert hmul using 1
    have hβ_ne := left_ne_zero_of_mul hβχ_ne
    have hχ_ne := right_ne_zero_of_mul hβχ_ne
    field_simp [hβ_ne, hχ_ne]
  let R : ℝ → ℝ := fun s ↦ Real.exp (β.re * χ * s) / Real.sqrt (bernoulliDenom α β χ A0 s)
  have hsq_sqrt : Real.sqrt (bernoulliDenom α β χ A0 T) ^ 2 = bernoulliDenom α β χ A0 T :=
    Real.sq_sqrt hD_pos.le
  have hR_deriv : HasDerivAt R (R T * (β.re * χ + α.re * ‖A0‖ ^ 2 * R T ^ 2)) T := by
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (bernoulliDenom α β χ A0 s))
        (1 / (2 * Real.sqrt (bernoulliDenom α β χ A0 T)) *
          (-2 * α.re * ‖A0‖ ^ 2 * Real.exp (2 * β.re * χ * T))) T :=
      HasDerivAt.comp T (Real.hasDerivAt_sqrt hD_ne) hD_deriv
    have hdiv : HasDerivAt R _ T :=
      (hasDerivAt_exp_const_mul_real (β.re * χ) T).div hsqrt_d hsqrt_ne
    convert hdiv using 1
    simp only [R, hexp_sq]; field_simp [hsqrt_ne, hD_ne]; rw [hsq_sqrt]; ring
  let Θ : ℝ → ℝ := fun s ↦ β.im * χ * s +
    (if α.re = 0 then α.im * ‖A0‖ ^ 2 * ((Real.exp (2 * β.re * χ * s) - 1) / (2 * β.re * χ))
      else -(α.im / (2 * α.re)) * Real.log (bernoulliDenom α β χ A0 s))
  have hΘ_deriv : HasDerivAt Θ (β.im * χ + α.im * ‖A0‖ ^ 2 * R T ^ 2) T := by
    have hlin := hasDerivAt_const_mul_real (β.im * χ) T
    by_cases hα0 : α.re = 0
    · have hD1 : bernoulliDenom α β χ A0 T = 1 := by simp [bernoulliDenom, hα0]
      have hexp : HasDerivAt
          (fun s ↦ α.im * ‖A0‖ ^ 2 * ((Real.exp (2 * β.re * χ * s) - 1) / (2 * β.re * χ)))
          (α.im * ‖A0‖ ^ 2 * Real.exp (2 * β.re * χ * T)) T := by
        have he : HasDerivAt (fun s ↦ Real.exp (2 * β.re * χ * s) - 1)
            (Real.exp (2 * β.re * χ * T) * (2 * β.re * χ)) T :=
          (hasDerivAt_exp_const_mul_real (2 * β.re * χ) T).sub_const 1
        have hβ_ne := left_ne_zero_of_mul hβχ_ne
        have hχ_ne := right_ne_zero_of_mul hβχ_ne
        convert (he.div_const (2 * β.re * χ)).const_mul (α.im * ‖A0‖ ^ 2) using 1
        field_simp [hβ_ne, hχ_ne]
      have hfun : Θ = fun s ↦ β.im * χ * s +
          α.im * ‖A0‖ ^ 2 * ((Real.exp (2 * β.re * χ * s) - 1) / (2 * β.re * χ)) :=
        funext fun s ↦ by simp [Θ, hα0]
      rw [hfun]
      convert hlin.add hexp using 1; simp [R, hD1, hexp_sq]
    · have hlog : HasDerivAt
          (fun s ↦ -(α.im / (2 * α.re)) * Real.log (bernoulliDenom α β χ A0 s))
          (α.im * ‖A0‖ ^ 2 * R T ^ 2) T := by
        have hl : HasDerivAt (fun s ↦ Real.log (bernoulliDenom α β χ A0 s)) _ T :=
          HasDerivAt.comp T (Real.hasDerivAt_log hD_ne) hD_deriv
        convert hl.const_mul (-(α.im / (2 * α.re))) using 1
        simp only [R, hexp_sq]; field_simp [hα0, hD_ne, hsqrt_ne]; rw [hsq_sqrt]
      have hfun : Θ = fun s ↦ β.im * χ * s +
          (-(α.im / (2 * α.re)) * Real.log (bernoulliDenom α β χ A0 s)) :=
        funext fun s ↦ by simp [Θ, hα0]
      exact hfun ▸ hlin.add hlog
  have hsol_eq : explicitStuartLandauSol α β χ A0 =
      fun s ↦ A0 * ((R s : ℂ) * Complex.exp (Complex.I * (Θ s : ℂ))) :=
    funext fun s ↦ by simp only [explicitStuartLandauSol, hβχ_ne, ↓reduceIte, R, Θ]; ring
  rw [hsol_eq]
  have hRc : HasDerivAt (fun s ↦ (R s : ℂ))
      ((R T * (β.re * χ + α.re * ‖A0‖ ^ 2 * R T ^ 2) : ℝ) : ℂ) T := hR_deriv.ofReal_comp
  have hΘc : HasDerivAt (fun s ↦ Complex.I * (Θ s : ℂ))
      (Complex.I * ((β.im * χ + α.im * ‖A0‖ ^ 2 * R T ^ 2 : ℝ) : ℂ)) T :=
    hΘ_deriv.ofReal_comp.const_mul Complex.I
  have hexpc : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (Θ s : ℂ)))
      (Complex.exp (Complex.I * (Θ T : ℂ)) *
        (Complex.I * ((β.im * χ + α.im * ‖A0‖ ^ 2 * R T ^ 2 : ℝ) : ℂ))) T :=
    HasDerivAt.comp T (Complex.hasDerivAt_exp (Complex.I * (Θ T : ℂ))) hΘc
  convert (hRc.mul hexpc).const_mul A0 using 1
  have hnorm_sol :
      ‖A0 * ((R T : ℂ) * Complex.exp (Complex.I * (Θ T : ℂ)))‖ = ‖A0‖ * R T := by
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hsqrt_pos.le)]
  have hα_decomp : α = (α.re : ℂ) + Complex.I * (α.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im α).symm
  have hβ_decomp : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im β).symm
  simp only [stuartLandauRHS, hnorm_sol]
  conv_lhs => rw [hα_decomp, hβ_decomp]
  push_cast; ring

/-- Forward-time exact ODE verification for `explicitStuartLandauSol`: when
$\mathrm{Re}\,\alpha \le 0$, $\mathrm{Re}\,\beta > 0$, and $\chi > 0$, the closed-form trajectory
satisfies `HasDerivAt` for the Stuart-Landau equation whenever $A_0 = 0$ or $T \ge 0$. -/
theorem hasDerivAt_explicitStuartLandauSol {α β : ℂ} {χ : ℝ} (A0 : ℂ) {T : ℝ}
    (hα : α.re ≤ 0) (hβ : 0 < β.re) (hχ : 0 < χ) (hT : A0 = 0 ∨ 0 ≤ T) :
    HasDerivAt (explicitStuartLandauSol α β χ A0)
      (stuartLandauRHS α β χ (explicitStuartLandauSol α β χ A0 T)) T := by
  rcases hT with rfl | hT_nonneg
  · exact solvesStuartLandau_explicitStuartLandauSol_zero α β χ T
  · exact hasDerivAt_explicitStuartLandauSol_of_denom_pos A0 (mul_pos hβ hχ).ne'
      (bernoulliDenom_pos_of_alpha_nonpos_forward A0 hα (mul_pos hβ hχ).ne' hT_nonneg)

private theorem bernoulliDenom_pos_of_c_le_one {α β : ℂ} {χ : ℝ} (A0 : ℂ) (T : ℝ)
    (hα_ne : α.re ≠ 0) (hβχ_ne : β.re * χ ≠ 0)
    (hq_pos : 0 < -(α.re / (β.re * χ)))
    (hsq_le : ‖A0‖ ^ 2 ≤ -(β.re / α.re) * χ) :
    0 < bernoulliDenom α β χ A0 T := by
  let c : ℝ := -(α.re / (β.re * χ)) * ‖A0‖ ^ 2
  have hc_nonneg : 0 ≤ c := mul_nonneg hq_pos.le (sq_nonneg _)
  have hc_le : c ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hsq_le hq_pos.le
    have hβ_ne := left_ne_zero_of_mul hβχ_ne
    have hχ_ne := right_ne_zero_of_mul hβχ_ne
    have hcancel : -(α.re / (β.re * χ)) * (-(β.re / α.re) * χ) = 1 := by
      field_simp [hα_ne, hβ_ne, hχ_ne]
    rwa [hcancel] at hm
  have hD_eq : bernoulliDenom α β χ A0 T = (1 - c) + c * Real.exp (2 * β.re * χ * T) := by
    simp only [bernoulliDenom, c]; ring
  rw [hD_eq]
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
  · rw [← hc0]; linarith
  · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hc_pos (Real.exp_pos _))

/-- Global two-sided ODE verification on all of $\mathbb{R}$ when $\mathrm{Re}\,\alpha < 0$,
$\mathrm{Re}\,\beta > 0$, $\chi > 0$, and the initial amplitude lies in the forward-and-backward
global existence ball $\|A_0\| \le \text{`saturatedAmplitude α β χ`}$. -/
theorem solvesStuartLandau_explicitStuartLandauSol_of_norm_le {α β : ℂ} {χ : ℝ} (A0 : ℂ)
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ)
    (hA0 : ‖A0‖ ≤ saturatedAmplitude α β χ) :
    SolvesStuartLandau α β χ (explicitStuartLandauSol α β χ A0) := fun T ↦ by
  have hβχ : 0 < β.re * χ := mul_pos hβ hχ
  have hsq_le : ‖A0‖ ^ 2 ≤ -(β.re / α.re) * χ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg A0) hA0 2
    rwa [sq_saturatedAmplitude hα hβ hχ] at h1
  exact hasDerivAt_explicitStuartLandauSol_of_denom_pos A0 hβχ.ne'
    (bernoulliDenom_pos_of_c_le_one A0 T hα.ne hβχ.ne'
      (neg_pos.mpr (div_neg_of_neg_of_pos hα hβχ)) hsq_le)

/-- Forward-time ODE verification on $[0, \infty)$ for `explicitStuartLandauSol` whenever
$\mathrm{Re}\,\alpha \le 0$ and $\mathrm{Re}\,\beta \cdot \chi \neq 0$, covering both the
supercritical regime (arbitrary $A_0$) and the subthreshold regime ($\mathrm{Re}\,\beta \cdot
\chi < 0$, where nontrivial trajectories blow up in backward time $T < 0$ when
$\mathrm{Re}\,\alpha < 0$). -/
theorem solvesStuartLandauForward_explicitStuartLandauSol_of_alpha_nonpos {α β : ℂ} {χ : ℝ}
    (A0 : ℂ) (hα : α.re ≤ 0) (hβχ : β.re * χ ≠ 0) :
    SolvesStuartLandauForward α β χ (explicitStuartLandauSol α β χ A0) := fun _ hT ↦
  (hasDerivAt_explicitStuartLandauSol_of_denom_pos A0 hβχ
    (bernoulliDenom_pos_of_alpha_nonpos_forward A0 hα hβχ hT)).hasDerivWithinAt

/-- Global two-sided ODE verification on all of $\mathbb{R}$ in the subcritical below-threshold
basin ($\mathrm{Re}\,\alpha > 0$, $\mathrm{Re}\,\beta \cdot \chi < 0$, $\|A_0\| < R_*$). -/
theorem solvesStuartLandau_explicitStuartLandauSol_of_subcritical_below {α β : ℂ} {χ : ℝ}
    (A0 : ℂ) (hα : 0 < α.re) (hβχ : β.re * χ < 0)
    (hA0 : ‖A0‖ < saturatedAmplitude α β χ) :
    SolvesStuartLandau α β χ (explicitStuartLandauSol α β χ A0) := fun T ↦ by
  have hrad : 0 ≤ -(β.re / α.re) * χ := by
    have : -(β.re / α.re) * χ = -(β.re * χ) / α.re := by ring
    rw [this]; exact (div_pos (neg_pos.mpr hβχ) hα).le
  have hsq_le : ‖A0‖ ^ 2 ≤ -(β.re / α.re) * χ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg A0) hA0.le 2
    rwa [sq_saturatedAmplitude_of_nonneg hrad] at h1
  exact hasDerivAt_explicitStuartLandauSol_of_denom_pos A0 hβχ.ne
    (bernoulliDenom_pos_of_c_le_one A0 T hα.ne' hβχ.ne
      (neg_pos.mpr (div_neg_of_pos_of_neg hα hβχ)) hsq_le)

/-! #### Polar Amplitude-Phase Decomposition (Section V, Eqs. (30)–(32)) -/

/-- Radial Stuart-Landau vector field
$(\mathrm{Re}\,\beta\,\Delta + \mathrm{Re}\,\alpha\,R^2) R$ from Eq. (31) (`eq:radial_amplitude`).
-/
noncomputable def radialStuartLandauRHS (α β : ℂ) (χ R : ℝ) : ℝ :=
  (β.re * χ + α.re * R ^ 2) * R

/-- Explicit unfolding of `radialStuartLandauRHS`. -/
theorem radialStuartLandauRHS_def (α β : ℂ) (χ R : ℝ) :
    radialStuartLandauRHS α β χ R = (β.re * χ + α.re * R ^ 2) * R := by rfl

/-- The radial Stuart-Landau vector field vanishes at $R = 0$. -/
@[simp, grind =]
theorem radialStuartLandauRHS_zero (α β : ℂ) (χ : ℝ) :
    radialStuartLandauRHS α β χ 0 = 0 := by simp [radialStuartLandauRHS]

/-- Slow-phase Stuart-Landau vector field
$\mathrm{Im}\,\beta\,\Delta + \mathrm{Im}\,\alpha\,R^2$ from Eq. (32) (`eq:phase_amplitude`). -/
noncomputable def phaseStuartLandauRHS (α β : ℂ) (χ R : ℝ) : ℝ :=
  β.im * χ + α.im * R ^ 2

/-- Explicit unfolding of `phaseStuartLandauRHS`. -/
theorem phaseStuartLandauRHS_def (α β : ℂ) (χ R : ℝ) :
    phaseStuartLandauRHS α β χ R = β.im * χ + α.im * R ^ 2 := by rfl

private theorem stuartLandauRHS_polar (α β : ℂ) (χ R φ : ℝ) :
    stuartLandauRHS α β χ ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      (radialStuartLandauRHS α β χ R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
        (R : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.I * (phaseStuartLandauRHS α β χ R : ℂ))) := by
  have hnorm_sq : (‖(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 : ℂ) = (R ^ 2 : ℂ) := by
    norm_cast
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hα_decomp : α = (α.re : ℂ) + Complex.I * (α.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im α).symm
  have hβ_decomp : β = (β.re : ℂ) + Complex.I * (β.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im β).symm
  rw [stuartLandauRHS, hnorm_sq, radialStuartLandauRHS, phaseStuartLandauRHS]
  conv_lhs => rw [hα_decomp, hβ_decomp]
  push_cast; ring

/-- Polar synthesis for the Stuart-Landau ODE: if $R(T)$ and $\varphi(T)$ solve the radial and
phase ODEs (31)–(32), then $A(T) = R(T) e^{i\varphi(T)}$ solves `SolvesStuartLandau`. -/
theorem solvesStuartLandau_of_polar {α β : ℂ} {χ : ℝ} {R φ : ℝ → ℝ}
    (hR : ∀ T : ℝ, HasDerivAt R (radialStuartLandauRHS α β χ (R T)) T)
    (hφ : ∀ T : ℝ, HasDerivAt φ (phaseStuartLandauRHS α β χ (R T)) T) :
    SolvesStuartLandau α β χ (fun T ↦ (R T : ℂ) * Complex.exp (Complex.I * (φ T : ℂ))) :=
  fun T ↦ by
    have hRc : HasDerivAt (fun s ↦ (R s : ℂ))
        ((radialStuartLandauRHS α β χ (R T) : ℝ) : ℂ) T := (hR T).ofReal_comp
    have hφc : HasDerivAt (fun s ↦ Complex.I * (φ s : ℂ))
        (Complex.I * (phaseStuartLandauRHS α β χ (R T) : ℂ)) T :=
      (hφ T).ofReal_comp.const_mul Complex.I
    have hexpc : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)))
        (Complex.exp (Complex.I * (φ T : ℂ)) *
          (Complex.I * (phaseStuartLandauRHS α β χ (R T) : ℂ))) T :=
      HasDerivAt.comp T (Complex.hasDerivAt_exp (Complex.I * (φ T : ℂ))) hφc
    convert hRc.mul hexpc using 1
    exact stuartLandauRHS_polar α β χ (R T) (φ T)

/-- Radial amplitude ODE (31) along any nonvanishing solution of the Stuart-Landau equation. -/
theorem hasDerivAt_norm_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) (T : ℝ) :
    HasDerivAt (fun s ↦ ‖A s‖) (radialStuartLandauRHS α β χ ‖A T‖) T := by
  have hnorm_ne : ‖A T‖ ≠ 0 := norm_ne_zero_iff.mpr (apply_ne_zero_of_solvesStuartLandau hA h0 T)
  have hfun : (fun s ↦ ‖A s‖) = fun s ↦ Real.sqrt (‖A s‖ ^ 2) :=
    funext fun s ↦ (Real.sqrt_sq (norm_nonneg (A s))).symm
  rw [hfun]
  have hsqrt := HasDerivAt.comp T
    (Real.hasDerivAt_sqrt (x := ‖A T‖ ^ 2) (pow_ne_zero 2 hnorm_ne))
    (hasDerivAt_norm_sq_of_solvesStuartLandau hA T)
  convert hsqrt using 1
  · rfl
  · rw [Real.sqrt_sq (norm_nonneg (A T))]
    simp only [radialStuartLandauRHS]
    field_simp [hnorm_ne]; ring

/-- Phase evolution ODE (32) along any nonvanishing polar representation of a Stuart-Landau
solution. -/
theorem hasDerivAt_phase_of_solvesStuartLandau {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ} {φ : ℝ → ℝ}
    {φ' T : ℝ} (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0)
    (hpolar : ∀ s : ℝ, A s = (‖A s‖ : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
    (hφ : HasDerivAt φ φ' T) :
    φ' = phaseStuartLandauRHS α β χ ‖A T‖ := by
  have hR := hasDerivAt_norm_of_solvesStuartLandau hA h0 T
  have hRc : HasDerivAt (fun s ↦ (‖A s‖ : ℂ))
      ((radialStuartLandauRHS α β χ ‖A T‖ : ℝ) : ℂ) T := hR.ofReal_comp
  have hφc : HasDerivAt (fun s ↦ Complex.I * (φ s : ℂ)) (Complex.I * (φ' : ℂ)) T :=
    hφ.ofReal_comp.const_mul Complex.I
  have hexpc : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)))
      (Complex.exp (Complex.I * (φ T : ℂ)) * (Complex.I * (φ' : ℂ))) T :=
    HasDerivAt.comp T (Complex.hasDerivAt_exp (Complex.I * (φ T : ℂ))) hφc
  have hA_polar : HasDerivAt A
      ((radialStuartLandauRHS α β χ ‖A T‖ : ℂ) * Complex.exp (Complex.I * (φ T : ℂ)) +
        (‖A T‖ : ℂ) * (Complex.exp (Complex.I * (φ T : ℂ)) * (Complex.I * (φ' : ℂ)))) T :=
    (hRc.mul hexpc).congr_of_eventuallyEq (Filter.Eventually.of_forall hpolar)
  have heq := (hA T).unique hA_polar
  conv_lhs at heq => rw [hpolar T, stuartLandauRHS_polar]
  have hdiff : ((‖A T‖ : ℂ) * Complex.exp (Complex.I * (φ T : ℂ)) * Complex.I) *
      ((phaseStuartLandauRHS α β χ ‖A T‖ : ℂ) - (φ' : ℂ)) = 0 := by
    linear_combination heq
  have hnorm_ne : (‖A T‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (apply_ne_zero_of_solvesStuartLandau hA h0 T))
  have hfactor_ne : (‖A T‖ : ℂ) * Complex.exp (Complex.I * (φ T : ℂ)) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero hnorm_ne (Complex.exp_ne_zero _)) Complex.I_ne_zero
  have hsub : (phaseStuartLandauRHS α β χ ‖A T‖ : ℂ) - (φ' : ℂ) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hfactor_ne
  exact Complex.ofReal_inj.mp (sub_eq_zero.mp hsub).symm

/-! #### Radial Linearization, Stability Derivative & Subcritical Dynamics (Section V) -/

private theorem hasDerivAt_radialStuartLandauRHS (α β : ℂ) (χ R : ℝ) :
    HasDerivAt (radialStuartLandauRHS α β χ) (β.re * χ + 3 * α.re * R ^ 2) R := by
  have h1 := (hasDerivAt_const R (β.re * χ)).fun_add ((hasDerivAt_pow 2 R).const_mul α.re)
  convert h1.fun_mul (hasDerivAt_id R) using 1
  · ext i; simp [radialStuartLandauRHS]
  · simp only [id_eq]; ring

/-- Linearization of the radial vector field about the straight equilibrium $R = 0$: the radial
stability derivative equals $\mathrm{Re}\,\beta\,\Delta$, so $R = 0$ is linearly unstable for
$\mathrm{Re}\,\beta\,\Delta > 0$ and linearly stable for $\mathrm{Re}\,\beta\,\Delta < 0$. -/
theorem hasDerivAt_radialStuartLandauRHS_zero (α β : ℂ) (χ : ℝ) :
    HasDerivAt (radialStuartLandauRHS α β χ) (β.re * χ) 0 := by
  simpa using hasDerivAt_radialStuartLandauRHS α β χ 0

/-- Radial stability derivative (34) at the constant-modulus branch $R_*$:
$\left.\frac{\mathrm{d}}{\mathrm{d}R}\right|_{R=R_*}
[(\mathrm{Re}\,\beta\,\Delta + \mathrm{Re}\,\alpha\,R^2)R] = -2\,\mathrm{Re}\,\beta\,\Delta$,
which is negative (stable) for supercritical branches ($\mathrm{Re}\,\beta\,\Delta > 0$) and
positive (unstable) for subcritical branches ($\mathrm{Re}\,\beta\,\Delta < 0$). -/
theorem hasDerivAt_radialStuartLandauRHS_saturatedAmplitude {α β : ℂ} {χ : ℝ}
    (hα : α.re ≠ 0) (hrad : 0 ≤ -(β.re / α.re) * χ) :
    HasDerivAt (radialStuartLandauRHS α β χ) (-2 * β.re * χ) (saturatedAmplitude α β χ) := by
  convert hasDerivAt_radialStuartLandauRHS α β χ (saturatedAmplitude α β χ) using 1
  rw [sq_saturatedAmplitude_of_nonneg hrad]
  field_simp [hα]; ring

/-- Generalized global nonlinear orbital asymptotic stability of the supercritical limit cycle
($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta\,\Delta > 0$), covering both lower and upper
thresholds whenever $\mathrm{Re}\,\beta$ and $\Delta$ share the same sign. -/
theorem tendsto_norm_saturatedAmplitude_of_solvesStuartLandau_general {α β : ℂ} {χ : ℝ}
    {A : ℝ → ℂ} (hα : α.re < 0) (hβχ : 0 < β.re * χ)
    (hA : SolvesStuartLandau α β χ A) (h0 : A 0 ≠ 0) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ)) :=
  tendsto_norm_saturatedAmplitude_of_solvesStuartLandauForward hα hβχ hA.forward h0

/-- Generalized asymptotic stability of the zero equilibrium for $\mathrm{Re}\,\alpha \le 0$ and
$\mathrm{Re}\,\beta\,\Delta < 0$ along forward-time solutions on $[0, \infty)$. -/
theorem tendsto_norm_zero_of_subthreshold_mul {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hα : α.re ≤ 0) (hβχ : β.re * χ < 0) (hA : SolvesStuartLandauForward α β χ A) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds 0) := by
  let k : ℝ := -(2 * β.re * χ)
  have hk : 0 < k := by simp only [k]; nlinarith
  let g : ℝ → ℝ := fun T ↦ ‖A T‖ ^ 2 * Real.exp (k * T)
  have hg_cont : ContinuousOn g (Set.Ici 0) := (hA.continuousOn.norm.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ T ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt g (2 * α.re * ‖A T‖ ^ 4 * Real.exp (k * T)) T := fun T hT ↦ by
    rw [interior_Ici] at hT
    convert ((hasDerivWithinAt_norm_sq_of_solvesStuartLandauForward hA hT.le).hasDerivAt
      (Ici_mem_nhds hT)).mul (hasDerivAt_exp_const_mul_real k T) using 1
    simp only [k]; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont
    (fun T hT ↦ (hg_deriv T hT).differentiableAt.differentiableWithinAt) fun T hT ↦ by
      rw [(hg_deriv T hT).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (norm_nonneg _) 4))
        (Real.exp_pos _).le
  have hsq_bound : ∀ T : ℝ, 0 ≤ T → ‖A T‖ ^ 2 ≤ ‖A 0‖ ^ 2 * Real.exp (-k * T) := fun T hT ↦ by
    have hle : g T ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) hT hT
    simp only [g, mul_zero, Real.exp_zero, mul_one] at hle
    have hcan : Real.exp (k * T) * Real.exp (-k * T) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc ‖A T‖ ^ 2 = ‖A T‖ ^ 2 * Real.exp (k * T) * Real.exp (-k * T) := by
          rw [mul_assoc, hcan, mul_one]
      _ ≤ ‖A 0‖ ^ 2 * Real.exp (-k * T) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hexp_tendsto :
      Filter.Tendsto (fun T : ℝ ↦ ‖A 0‖ ^ 2 * Real.exp (-k * T)) Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-k * T)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
    simpa using hb.const_mul (‖A 0‖ ^ 2)
  have hsq_tendsto : Filter.Tendsto (fun T : ℝ ↦ ‖A T‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
      (Filter.Eventually.of_forall fun T ↦ sq_nonneg (‖A T‖))
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hsq_bound)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  have hfun_sqrt : (Real.sqrt ∘ fun T : ℝ ↦ ‖A T‖ ^ 2) = fun T : ℝ ↦ ‖A T‖ :=
    funext fun T ↦ Real.sqrt_sq (norm_nonneg (A T))
  rwa [hfun_sqrt, Real.sqrt_zero] at hsqrt

/-- Subthreshold asymptotic stability of the zero equilibrium: when $\mathrm{Re}\,\alpha \le 0$,
$\mathrm{Re}\,\beta > 0$, and $\chi < 0$, every forward-time Stuart-Landau trajectory satisfies
$\|A(T)\| \to 0$ as $T \to +\infty$. -/
theorem tendsto_norm_zero_of_subthreshold {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hα : α.re ≤ 0) (hβ : 0 < β.re) (hχ : χ < 0) (hA : SolvesStuartLandauForward α β χ A) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds 0) :=
  tendsto_norm_zero_of_subthreshold_mul hα (mul_neg_of_pos_of_neg hβ hχ) hA

/-- Non-vacuity witness for subthreshold forward-time decay (`tendsto_norm_zero_of_subthreshold_mul`
and `tendsto_norm_zero_of_subthreshold`), including the supercritical subthreshold regime
$\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta \cdot \Delta < 0$. -/
theorem exists_nontrivial_subthreshold_forward_solution {α β : ℂ} {χ : ℝ}
    (hα : α.re ≤ 0) (hβχ : β.re * χ < 0) :
    ∃ A : ℝ → ℂ, SolvesStuartLandauForward α β χ A ∧ A 0 ≠ 0 ∧
      Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds 0) :=
  ⟨explicitStuartLandauSol α β χ 1,
    solvesStuartLandauForward_explicitStuartLandauSol_of_alpha_nonpos 1 hα hβχ.ne,
    by simp [explicitStuartLandauSol_zero_time],
    tendsto_norm_zero_of_subthreshold_mul hα hβχ
      (solvesStuartLandauForward_explicitStuartLandauSol_of_alpha_nonpos 1 hα hβχ.ne)⟩

private theorem subcritical_inv_eq {α β : ℂ} {χ : ℝ}
    (hα_ne : α.re ≠ 0) (hβχ_ne : β.re * χ ≠ 0) :
    (-(β.re / α.re) * χ)⁻¹ = -(α.re / (β.re * χ)) := by
  have hβ_ne := left_ne_zero_of_mul hβχ_ne
  have hχ_ne := right_ne_zero_of_mul hβχ_ne
  field_simp [hα_ne, hβ_ne, hχ_ne]

/-- Local basin of attraction of the straight equilibrium in the subcritical regime
($\mathrm{Re}\,\alpha > 0$, $\mathrm{Re}\,\beta\,\Delta < 0$): any forward-time trajectory starting
strictly below the unstable branch $\|A(0)\| < R_*$ decays to $0$ as $T \to +\infty$. -/
theorem tendsto_norm_zero_of_subcritical_below {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hα : 0 < α.re) (hβχ : β.re * χ < 0) (hA : SolvesStuartLandauForward α β χ A)
    (hA0 : ‖A 0‖ < saturatedAmplitude α β χ) :
    Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds 0) := by
  by_cases h0 : A 0 = 0
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        dsimp only; rw [apply_eq_zero_of_solvesStuartLandauForward hA h0 hT, norm_zero])
  · have hrad : 0 < -(β.re / α.re) * χ := by
      have : -(β.re / α.re) * χ = -(β.re * χ) / α.re := by ring
      rw [this]; exact div_pos (neg_pos.mpr hβχ) hα
    have hsq_lt : ‖A 0‖ ^ 2 < -(β.re / α.re) * χ := by
      have h1 := pow_lt_pow_left₀ hA0 (norm_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [sq_saturatedAmplitude_of_nonneg hrad.le] at h1
    have hinv_gt : (-(β.re / α.re) * χ)⁻¹ < (‖A 0‖ ^ 2)⁻¹ :=
      (inv_lt_inv₀ hrad (pow_pos (norm_pos_iff.mpr h0) 2)).mpr hsq_lt
    let d : ℝ := (‖A 0‖ ^ 2)⁻¹ + α.re / (β.re * χ)
    have hd_pos : 0 < d := by
      dsimp [d]; linarith [hinv_gt, subcritical_inv_eq hα.ne' hβχ.ne]
    have hexp_atTop := Real.tendsto_exp_atTop.comp
      (Filter.tendsto_id.const_mul_atTop (by linarith : 0 < -2 * β.re * χ))
    have hinv_atTop : Filter.Tendsto (fun T : ℝ ↦ (‖A T‖ ^ 2)⁻¹) Filter.atTop Filter.atTop := by
      have hlim := (hexp_atTop.const_mul_atTop hd_pos).atTop_add (tendsto_const_nhds
        (x := -(α.re / (β.re * χ))))
      refine hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
      dsimp only; rw [inv_norm_sq_eq_of_solvesStuartLandauForward hA h0 hβχ.ne hT]; dsimp [d]; ring
    have hsq_tendsto : Filter.Tendsto (fun T : ℝ ↦ ‖A T‖ ^ 2) Filter.atTop (nhds 0) := by
      convert tendsto_inv_atTop_zero.comp hinv_atTop using 1; ext T; simp
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    have hfun_sqrt : (Real.sqrt ∘ fun T : ℝ ↦ ‖A T‖ ^ 2) = fun T : ℝ ↦ ‖A T‖ :=
      funext fun T ↦ Real.sqrt_sq (norm_nonneg (A T))
    rwa [hfun_sqrt, Real.sqrt_zero] at hsqrt

/-- Non-vacuity witness for the subcritical below-threshold basin
(`tendsto_norm_zero_of_subcritical_below`), yielding a nontrivial global and forward-time
solution satisfying $A(0) \neq 0$, $\|A(0)\| < R_*$, and $\|A(T)\| \to 0$. -/
theorem exists_nontrivial_subcritical_below_solution {α β : ℂ} {χ : ℝ}
    (hα : 0 < α.re) (hβχ : β.re * χ < 0) :
    ∃ A : ℝ → ℂ, SolvesStuartLandau α β χ A ∧ SolvesStuartLandauForward α β χ A ∧
      A 0 ≠ 0 ∧ ‖A 0‖ < saturatedAmplitude α β χ ∧
      Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds 0) := by
  have hrad : 0 < -(β.re / α.re) * χ := by
    have : -(β.re / α.re) * χ = -(β.re * χ) / α.re := by ring
    rw [this]; exact div_pos (neg_pos.mpr hβχ) hα
  have hR_pos : 0 < saturatedAmplitude α β χ :=
    lt_of_le_of_ne (saturatedAmplitude_nonneg α β χ) fun h ↦ by
      have := sq_saturatedAmplitude_of_nonneg hrad.le; rw [← h] at this; linarith
  let A0 : ℂ := ((saturatedAmplitude α β χ / 2 : ℝ) : ℂ)
  have hA0_ne : A0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hA0_norm : ‖A0‖ < saturatedAmplitude α β χ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos two_pos)]
    exact half_lt_self hR_pos
  have hsol := solvesStuartLandau_explicitStuartLandauSol_of_subcritical_below A0 hα hβχ hA0_norm
  refine ⟨explicitStuartLandauSol α β χ A0, hsol, hsol.forward, ?_, ?_, ?_⟩
  · simpa [explicitStuartLandauSol_zero_time] using hA0_ne
  · simpa [explicitStuartLandauSol_zero_time] using hA0_norm
  · exact tendsto_norm_zero_of_subcritical_below hα hβχ hsol.forward
      (by simpa [explicitStuartLandauSol_zero_time] using hA0_norm)

/-- Finite-time forward blowup above the unstable subcritical branch: when $\mathrm{Re}\,\alpha >
0$, $\mathrm{Re}\,\beta\,\Delta < 0$, and $\|A(0)\| > R_*$, no global forward-time solution to the
Stuart-Landau ODE exists on $[0, \infty)$. -/
theorem no_global_forward_solution_of_subcritical_above {α β : ℂ} {χ : ℝ} {A : ℝ → ℂ}
    (hα : 0 < α.re) (hβχ : β.re * χ < 0) (hA0 : saturatedAmplitude α β χ < ‖A 0‖) :
    ¬ SolvesStuartLandauForward α β χ A := fun hA ↦ by
  have h0 : A 0 ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_le_of_lt (saturatedAmplitude_nonneg α β χ) hA0).ne'
  have hrad : 0 < -(β.re / α.re) * χ := by
    have : -(β.re / α.re) * χ = -(β.re * χ) / α.re := by ring
    rw [this]; exact div_pos (neg_pos.mpr hβχ) hα
  have hsq_lt : -(β.re / α.re) * χ < ‖A 0‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hA0 (saturatedAmplitude_nonneg α β χ) (by norm_num : 2 ≠ 0)
    rwa [sq_saturatedAmplitude_of_nonneg hrad.le] at h1
  have hinv_lt : (‖A 0‖ ^ 2)⁻¹ < -(α.re / (β.re * χ)) := by
    have hlt := (inv_lt_inv₀ (pow_pos (norm_pos_iff.mpr h0) 2) hrad).mpr hsq_lt
    rwa [subcritical_inv_eq hα.ne' hβχ.ne] at hlt
  let d : ℝ := (‖A 0‖ ^ 2)⁻¹ + α.re / (β.re * χ)
  have hd_neg : d < 0 := by dsimp [d]; linarith
  have hratio_gt_one : 1 < (α.re / (β.re * χ)) / d := by
    have hsub : α.re / (β.re * χ) < d := by
      dsimp [d]; linarith [inv_pos.mpr (pow_pos (norm_pos_iff.mpr h0) 2)]
    exact (one_lt_div_of_neg hd_neg).mpr hsub
  have hratio_pos : 0 < (α.re / (β.re * χ)) / d := zero_lt_one.trans hratio_gt_one
  let T : ℝ := Real.log ((α.re / (β.re * χ)) / d) / (-2 * β.re * χ)
  have hT_pos : 0 < T := div_pos (Real.log_pos hratio_gt_one) (by linarith)
  have hexp_T : Real.exp (-2 * β.re * χ * T) = (α.re / (β.re * χ)) / d := by
    simp only [T]; rw [mul_div_cancel₀ _ (by linarith), Real.exp_log hratio_pos]
  have hinv_T := inv_norm_sq_eq_of_solvesStuartLandauForward hA h0 hβχ.ne hT_pos.le
  have hinv_zero : (‖A T‖ ^ 2)⁻¹ = 0 := by
    rw [hinv_T, hexp_T]
    have hd_ne := hd_neg.ne
    have hrew : (‖A 0‖ ^ 2)⁻¹ * ((α.re / (β.re * χ)) / d) -
        (α.re / (β.re * χ)) * (1 - (α.re / (β.re * χ)) / d) =
        (d * ((α.re / (β.re * χ)) / d) - α.re / (β.re * χ)) := by
      dsimp [d]; ring
    rw [hrew, mul_div_cancel₀ _ hd_ne, sub_self]
  have hAT_ne : A T ≠ 0 := apply_ne_zero_of_solvesStuartLandauForward hA h0 hT_pos.le
  have hpos : 0 < (‖A T‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hAT_ne) 2)
  linarith

/-! ### Section 5: Physical Transverse Tip Displacement & Square-Root Threshold Scaling -/

/-- Complex leading-order transverse perturbation $A(\epsilon^2 t) Y(u) e^{i\omega_c t} +
\overline{A(\epsilon^2 t) Y(u) e^{i\omega_c t}}$ on the physical diagonal $\tau = t$,
$T = \epsilon^2 t$. -/
noncomputable def modulatedTransverseComplex (ε ωc : ℝ) (Y : ℝ → ℂ) (A : ℝ → ℂ) (u t : ℝ) : ℂ :=
  let z := A (ε ^ 2 * t) * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ))
  z + star z

/-- The conjugate-symmetric sum $A(\epsilon^2 t) Y(u) e^{i\omega_c t} + \mathrm{c.c.}$ has zero
imaginary part. -/
@[simp, grind =]
theorem modulatedTransverseComplex_im (ε ωc : ℝ) (Y : ℝ → ℂ) (A : ℝ → ℂ) (u t : ℝ) :
    (modulatedTransverseComplex ε ωc Y A u t).im = 0 := by
  simp only [modulatedTransverseComplex, Complex.add_im, Complex.star_def, Complex.conj_im,
    add_neg_cancel]

/-- Leading-order physical transverse displacement
$y(u, t) = \epsilon (A(\epsilon^2 t) Y(u) e^{i\omega_c t} + \mathrm{c.c.})$. -/
noncomputable def modulatedTransverseY (ε ωc : ℝ) (Y : ℝ → ℂ) (A : ℝ → ℂ) (u t : ℝ) : ℝ :=
  ε * (A (ε ^ 2 * t) * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
    star (A (ε ^ 2 * t) * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)))).re

/-- Explicit unfolding of `modulatedTransverseY`. -/
theorem modulatedTransverseY_def (ε ωc : ℝ) (Y : ℝ → ℂ) (A : ℝ → ℂ) (u t : ℝ) :
    modulatedTransverseY ε ωc Y A u t =
      ε * (A (ε ^ 2 * t) * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
        star (A (ε ^ 2 * t) * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)))).re := by rfl

/-- Compatibility between `modulatedTransverseY` and `modulatedTransverseComplex`. -/
theorem ofReal_modulatedTransverseY (ε ωc : ℝ) (Y : ℝ → ℂ) (A : ℝ → ℂ) (u t : ℝ) :
    (modulatedTransverseY ε ωc Y A u t : ℂ) =
      (ε : ℂ) * modulatedTransverseComplex ε ωc Y A u t :=
  Complex.ext (by simp [modulatedTransverseY, modulatedTransverseComplex])
    (by simp [modulatedTransverseComplex_im])

/-- Evaluation of `modulatedTransverseY` at the rod tip $u = 1$ under $Y(1) = 1$ and periodic
slow-time ansatz $\rho = r e^{i\varphi}$. -/
theorem modulatedTransverseY_tip_periodicAnsatz {ε ωc σ r φ : ℝ} {Y : ℝ → ℂ} (hY : Y 1 = 1)
    (t : ℝ) :
    modulatedTransverseY ε ωc Y
      (periodicAnsatz ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) σ) 1 t =
        2 * ε * r * Real.cos (ωc * t + σ * ε ^ 2 * t + φ) := by
  simp only [modulatedTransverseY, periodicAnsatz, hY, mul_one]
  have hexp_combine :
      (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (σ : ℂ) * ((ε ^ 2 * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) =
        (r : ℂ) * Complex.exp (((ωc * t + σ * ε ^ 2 * t + φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc ((r : ℂ)), mul_assoc ((r : ℂ)), ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hexp_combine, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_im, zero_mul, sub_zero]
  ring

/-- Threshold-identified steady-state physical tip displacement prediction with
$\epsilon^2 = \tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c$ and $\chi = 1$. -/
noncomputable def predictedTipDisplacement (α β : ℂ) (Fc F ωc φ t : ℝ) : ℝ :=
  2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) *
    Real.cos ((ωc + (F - Fc) * slowFreqShift α β 1) * t + φ)

/-- Explicit unfolding of `predictedTipDisplacement`. -/
theorem predictedTipDisplacement_def (α β : ℂ) (Fc F ωc φ t : ℝ) :
    predictedTipDisplacement α β Fc F ωc φ t =
      2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) *
        Real.cos ((ωc + (F - Fc) * slowFreqShift α β 1) * t + φ) := by rfl

/-- At threshold $\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c$, `predictedTipDisplacement` is $0$.
-/
@[simp, grind =]
theorem predictedTipDisplacement_at_threshold (α β : ℂ) (Fc ωc φ t : ℝ) :
    predictedTipDisplacement α β Fc Fc ωc φ t = 0 := by simp [predictedTipDisplacement]

/-- Derivation of `predictedTipDisplacement` from the supercritical Stuart-Landau limit cycle under
$\epsilon = \sqrt{\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c}$, $\chi = 1$, and $Y(1) = 1$. -/
theorem modulatedTransverseY_eq_predictedTipDisplacement {α β : ℂ} {Fc F ωc φ : ℝ} {Y : ℝ → ℂ}
    (hF : Fc ≤ F) (hY : Y 1 = 1) (hα : α.re < 0) (hβ : 0 < β.re) :
    let ρ : ℂ := (saturatedAmplitude α β 1 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    SolvesStuartLandau α β 1 (periodicAnsatz ρ (slowFreqShift α β 1)) ∧
      ∀ t : ℝ,
        modulatedTransverseY (Real.sqrt (F - Fc)) ωc Y
          (periodicAnsatz ρ (slowFreqShift α β 1)) 1 t =
            predictedTipDisplacement α β Fc F ωc φ t := by
  intro ρ
  refine ⟨(supercritical_limitCycle_solves φ hα hβ zero_lt_one).2.2, fun t ↦ ?_⟩
  rw [modulatedTransverseY_tip_periodicAnsatz hY t, predictedTipDisplacement,
    Real.sq_sqrt (sub_nonneg.mpr hF)]
  congr 1; · ring
  · congr 1; ring

private theorem sSup_abs_mul_cos {A Ω φ : ℝ} (hA : 0 ≤ A) (hΩ : Ω ≠ 0) :
    sSup (Set.range fun t : ℝ ↦ |A * Real.cos (Ω * t + φ)|) = A := by
  have ht₀ : |A * Real.cos (Ω * (-φ / Ω) + φ)| = A := by
    have harg : Ω * (-φ / Ω) + φ = 0 := by field_simp [hΩ]; ring
    simp [harg, abs_of_nonneg hA]
  have hbd : ∀ y ∈ Set.range (fun t : ℝ ↦ |A * Real.cos (Ω * t + φ)|), y ≤ A := by
    rintro _ ⟨t, rfl⟩
    dsimp only; rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_of_le_one_right hA (Real.abs_cos_le_one _)
  exact le_antisymm (csSup_le ⟨_, ⟨-φ / Ω, rfl⟩⟩ hbd) (le_csSup ⟨A, hbd⟩ ⟨-φ / Ω, ht₀⟩)

/-- Pointwise amplitude bound on `predictedTipDisplacement`. -/
theorem abs_predictedTipDisplacement_le (α β : ℂ) {Fc F : ℝ} (ωc φ t : ℝ) :
    |predictedTipDisplacement α β Fc F ωc φ t| ≤
      2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) := by
  have hamp : 0 ≤ 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) :=
    mul_nonneg (mul_nonneg (by norm_num) (saturatedAmplitude_nonneg α β 1)) (Real.sqrt_nonneg _)
  rw [predictedTipDisplacement, abs_mul, abs_of_nonneg hamp]
  exact mul_le_of_le_one_right hamp (Real.abs_cos_le_one _)

/-- Exact peak-amplitude square-root scaling law above onset: when the effective frequency is
nonzero and $\tilde{\mathcal{F}} > \tilde{\mathcal{F}}_c$, the supremum of $|y_{\mathrm{tip}}(t)|$
over $t \in \mathbb{R}$ equals $2 |\rho| \sqrt{\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c} > 0$. -/
theorem sSup_abs_predictedTipDisplacement {α β : ℂ} {Fc F ωc φ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hF : Fc < F)
    (hΩ : ωc + (F - Fc) * slowFreqShift α β 1 ≠ 0) :
    sSup (Set.range fun t : ℝ ↦ |predictedTipDisplacement α β Fc F ωc φ t|) =
      2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) ∧
      0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) :=
  have hC_pos : 0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) := mul_pos
    (mul_pos (by norm_num) (saturatedAmplitude_pos hα hβ zero_lt_one))
    (Real.sqrt_pos.mpr (sub_pos.mpr hF))
  ⟨sSup_abs_mul_cos hC_pos.le hΩ, hC_pos⟩

/-! #### Signed Physical Tip Amplitude & Frequency Predictions (Section V, Eqs. (37)–(38)) -/

/-- Signed leading-order tip oscillation amplitude prediction
$A_{\mathrm{tip}} = 2\sqrt{-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,(\tilde{\mathcal{F}}
- \tilde{\mathcal{F}}_c)}$, valid on whichever side of threshold makes the radicand positive. -/
noncomputable def tipAmplitudePrediction (α β : ℂ) (Fc F : ℝ) : ℝ :=
  2 * Real.sqrt (-(β.re / α.re) * (F - Fc))

/-- Explicit unfolding of `tipAmplitudePrediction`. -/
theorem tipAmplitudePrediction_def (α β : ℂ) (Fc F : ℝ) :
    tipAmplitudePrediction α β Fc F = 2 * Real.sqrt (-(β.re / α.re) * (F - Fc)) := by rfl

/-- At threshold $\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c$, `tipAmplitudePrediction` vanishes.
-/
@[simp, grind =]
theorem tipAmplitudePrediction_at_threshold (α β : ℂ) (Fc : ℝ) :
    tipAmplitudePrediction α β Fc Fc = 0 := by simp [tipAmplitudePrediction]

/-- Signed leading-order nonlinear oscillation frequency prediction
$\omega = \omega_c + (\mathrm{Im}\,\beta - \mathrm{Im}\,\alpha\,\mathrm{Re}\,\beta /
\mathrm{Re}\,\alpha)\,(\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c)$. -/
noncomputable def tipFrequencyPrediction (α β : ℂ) (Fc F ωc : ℝ) : ℝ :=
  ωc + slowFreqShift α β (F - Fc)

/-- Explicit unfolding of `tipFrequencyPrediction`. -/
theorem tipFrequencyPrediction_def (α β : ℂ) (Fc F ωc : ℝ) :
    tipFrequencyPrediction α β Fc F ωc = ωc + slowFreqShift α β (F - Fc) := by rfl

/-- At threshold $\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c$, `tipFrequencyPrediction` reduces
to the linear Hopf frequency $\omega_c$. -/
@[simp, grind =]
theorem tipFrequencyPrediction_at_threshold (α β : ℂ) (Fc ωc : ℝ) :
    tipFrequencyPrediction α β Fc Fc ωc = ωc := by simp [tipFrequencyPrediction]

/-- Signed steady-state leading-order tip displacement
$y_{\mathrm{tip}}(t) = A_{\mathrm{tip}} \cos(\omega t + \phi)$ valid on either side of a lower
or upper Hopf threshold. -/
noncomputable def signedPredictedTipDisplacement (α β : ℂ) (Fc F ωc φ t : ℝ) : ℝ :=
  tipAmplitudePrediction α β Fc F *
    Real.cos (tipFrequencyPrediction α β Fc F ωc * t + φ)

/-- Explicit unfolding of `signedPredictedTipDisplacement`. -/
theorem signedPredictedTipDisplacement_def (α β : ℂ) (Fc F ωc φ t : ℝ) :
    signedPredictedTipDisplacement α β Fc F ωc φ t =
      tipAmplitudePrediction α β Fc F *
        Real.cos (tipFrequencyPrediction α β Fc F ωc * t + φ) := by rfl

/-- At threshold $\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c$,
`signedPredictedTipDisplacement` is identically $0$. -/
@[simp, grind =]
theorem signedPredictedTipDisplacement_at_threshold (α β : ℂ) (Fc ωc φ t : ℝ) :
    signedPredictedTipDisplacement α β Fc Fc ωc φ t = 0 := by
  simp [signedPredictedTipDisplacement]

/-- Equivalence between `signedPredictedTipDisplacement` and `predictedTipDisplacement` above
threshold ($\tilde{\mathcal{F}}_c \le \tilde{\mathcal{F}}$) when
$-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha) \ge 0$. -/
theorem signedPredictedTipDisplacement_eq_predictedTipDisplacement {α β : ℂ}
    {Fc F ωc φ t : ℝ} (hF : Fc ≤ F) (hquot : 0 ≤ -(β.re / α.re)) :
    signedPredictedTipDisplacement α β Fc F ωc φ t =
      predictedTipDisplacement α β Fc F ωc φ t := by
  simp only [signedPredictedTipDisplacement, tipAmplitudePrediction, tipFrequencyPrediction,
    predictedTipDisplacement, saturatedAmplitude, slowFreqShift]
  have hsqrt_eq : Real.sqrt (-(β.re / α.re) * (F - Fc)) =
      Real.sqrt (-(β.re / α.re) * 1) * Real.sqrt (F - Fc) := by
    have hprod_nn : 0 ≤ Real.sqrt (-(β.re / α.re) * 1) * Real.sqrt (F - Fc) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hprod_nn, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (sub_nonneg.mpr hF), mul_one]
  rw [hsqrt_eq]
  congr 1
  · ring
  · congr 1; ring

/-- Derivation of `signedPredictedTipDisplacement` from the constant-modulus Stuart-Landau limit
cycle on whichever side of a lower or upper Hopf threshold yields
$-(\mathrm{Re}\,\beta / \mathrm{Re}\,\alpha)\,(\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c)
> 0$, using $\Delta = \mathrm{sgn}(\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c) = \pm 1$,
$\epsilon = \sqrt{|\tilde{\mathcal{F}} - \tilde{\mathcal{F}}_c|}$, and $Y(1) = 1$. -/
theorem modulatedTransverseY_eq_signedPredictedTipDisplacement {α β : ℂ} {Fc F ωc φ : ℝ}
    {Y : ℝ → ℂ} (hα : α.re ≠ 0) (hside : 0 < -(β.re / α.re) * (F - Fc))
    (hY : Y 1 = 1) :
    let Δ : ℝ := if Fc < F then 1 else -1
    let ε : ℝ := Real.sqrt |F - Fc|
    let ρ : ℂ := (saturatedAmplitude α β Δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    SolvesStuartLandau α β Δ (periodicAnsatz ρ (slowFreqShift α β Δ)) ∧
      ∀ t : ℝ,
        modulatedTransverseY ε ωc Y (periodicAnsatz ρ (slowFreqShift α β Δ)) 1 t =
          signedPredictedTipDisplacement α β Fc F ωc φ t := by
  intro Δ ε ρ
  have hΔ_mul : |F - Fc| * Δ = F - Fc := by
    by_cases hlt : Fc < F
    · simp [Δ, hlt, abs_of_nonneg (sub_pos.mpr hlt).le]
    · simp [Δ, hlt, abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hlt))]
  have habs_pos : 0 < |F - Fc| := abs_pos.mpr fun h0 ↦ by
    rw [h0, mul_zero] at hside; exact lt_irrefl 0 hside
  have hrad : 0 < -(β.re / α.re) * Δ := (mul_pos_iff_of_pos_right habs_pos).mp
    (by rw [mul_assoc, mul_comm Δ, hΔ_mul]; exact hside)
  refine ⟨(limitCycle_solves_of_radicand_pos φ hα hrad).2.2, fun t ↦ ?_⟩
  rw [modulatedTransverseY_tip_periodicAnsatz hY t]
  simp only [signedPredictedTipDisplacement, tipAmplitudePrediction, tipFrequencyPrediction,
    saturatedAmplitude]
  have hamp : 2 * ε * Real.sqrt (-(β.re / α.re) * Δ) =
      2 * Real.sqrt (-(β.re / α.re) * (F - Fc)) := by
    rw [mul_assoc, ← Real.sqrt_mul (abs_nonneg _),
      show |F - Fc| * (-(β.re / α.re) * Δ) = -(β.re / α.re) * (|F - Fc| * Δ) by ring, hΔ_mul]
  have hfreq : ωc * t + slowFreqShift α β Δ * ε ^ 2 * t + φ =
      (ωc + slowFreqShift α β (F - Fc)) * t + φ := by
    rw [Real.sq_sqrt (abs_nonneg (F - Fc))]
    simp only [slowFreqShift]
    have : (β.im - α.im * β.re / α.re) * Δ * |F - Fc| =
        (β.im - α.im * β.re / α.re) * (F - Fc) := by
      rw [mul_assoc, mul_comm Δ, hΔ_mul]
    linear_combination t * this
  rw [hamp, hfreq]

/-- Exact peak-amplitude scaling law for `signedPredictedTipDisplacement` on whichever side of a
lower or upper Hopf threshold yields a positive radicand. -/
theorem sSup_abs_signedPredictedTipDisplacement {α β : ℂ} {Fc F ωc φ : ℝ}
    (hside : 0 < -(β.re / α.re) * (F - Fc))
    (hΩ : tipFrequencyPrediction α β Fc F ωc ≠ 0) :
    sSup (Set.range fun t : ℝ ↦ |signedPredictedTipDisplacement α β Fc F ωc φ t|) =
      tipAmplitudePrediction α β Fc F ∧
      0 < tipAmplitudePrediction α β Fc F :=
  have hamp_pos : 0 < tipAmplitudePrediction α β Fc F :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hside)
  ⟨sSup_abs_mul_cos hamp_pos.le hΩ, hamp_pos⟩

end Papers.arxiv_2605_14702
