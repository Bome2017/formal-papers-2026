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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Definitions for Adaptive Average Current-Mode Control of a Buck Converter

Canonical parameter records, circuit equations, adaptive controller law, closed-loop error vector
field, Lyapunov function, and trajectory predicates on `EuclideanSpace ℝ (Fin 3)` for the
averaged buck converter supplying a plasma arc load (`arXiv:2610.07930v1`).

## Main declarations

* `Dynamics.BuckArc.AndreaArcParams`: static electric-arc characteristic parameters
  `(\gamma, \delta, \beta_0, \eta, R_c, R_{\mathrm{contact}})`, together with
  `AndreaArcParams.alpha`, `AndreaArcParams.beta`, `AndreaArcParams.staticArcVoltage`,
  `AndreaArcParams.dischargeVoltage`, and `AndreaArcParams.staticArcResistance`.
* `Dynamics.BuckArc.BuckConverterParams`: buck-converter stage parameters `(U_S, L, R_L, C, R_C)`,
  together with `BuckConverterParams.averagedInputVoltage` and
  `BuckConverterParams.inductorEnergy`.
* `Dynamics.BuckArc.AdaptiveCurrentGains`: controller and adaptation gains
  `(K_e, \gamma_R, \gamma_L)`.
* `Dynamics.BuckArc.adaptiveControlVoltage`: adaptive control law with arc-voltage feedforward.
* `Dynamics.BuckArc.physicalErrorTrajectory`: error vector
  `e(t) = (I_{L,\mathrm{ref}}(t) - I_L(t), R_L - \hat{R}_L(t), L - \hat{L}(t))` in
  `EuclideanSpace ℝ (Fin 3)`.
* `Dynamics.BuckArc.errorVectorField`: nonautonomous closed-loop error ODE right-hand side.
* `Dynamics.BuckArc.lyapunovCandidate`: quadratic Lyapunov function `V(e)`.
* `Dynamics.BuckArc.zeroErrorSubspace`: LaSalle invariant subspace
  `\mathcal{M} = \{e \mid e_I = 0, e_{R_L} = 0\}`.
* `Dynamics.BuckArc.IsClosedLoopErrorSolOn`, `Dynamics.BuckArc.IsPhysicalAdaptiveSolOn`,
  `Dynamics.BuckArc.IsOutputNodeBalancedOn`: solution predicates on `Set ℝ`.

## Source correspondence

* Staged source `cas-dc-sample.tex` (`arXiv:2610.07930v1`,
  Sections 2 and 3.1):
  - `\label{eq:andrea_static}`, `\label{eq:andrea_Rarc}`:
    `AndreaArcParams`, `alpha`, `beta`, `staticArcVoltage`, `dischargeVoltage`,
    `staticArcResistance`.
  - `\label{eq:UD_avg}`, `\label{eq:Iarc_Rarc}`:
    `BuckConverterParams`, `averagedInputVoltage`, `IsOutputNodeBalancedOn`.
  - `\label{eq:current_error}`, `\label{eq:error_dynamics}`:
    `AdaptiveCurrentGains`, `adaptiveControlVoltage`, `physicalErrorTrajectory`,
    `errorVectorField`, `IsClosedLoopErrorSolOn`, `IsPhysicalAdaptiveSolOn`.
  - `\label{eq:V_candidate}`, `\label{cor:RL_convergence}`:
    `lyapunovCandidate`, `zeroErrorSubspace`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Dynamics.BuckArc

/-! ### Static Electric Arc Parameters and Characteristic -/

/-- Parameters of the static voltage--current electric arc characteristic:
`gamma` (`\gamma`), `delta` (`\delta`), `beta0` (`\beta_0`), `eta` (`\eta`),
high-resistance non-arcing branch `rc` (`R_c`), and closed-contact resistance
`rContact` (`R_{\mathrm{contact}}`). -/
@[ext]
structure AndreaArcParams where
  /-- Arc-voltage length slope `\gamma`. -/
  gamma : ℝ
  /-- Arc-voltage length intercept `\delta`. -/
  delta : ℝ
  /-- Arc-curvature length intercept `\beta_0`. -/
  beta0 : ℝ
  /-- Arc-curvature length slope `\eta`. -/
  eta : ℝ
  /-- High-resistance non-arcing branch resistance `R_c`. -/
  rc : ℝ
  /-- Closed-contact metallic resistance `R_{\mathrm{contact}}`. -/
  rContact : ℝ

/-- Arc-length-dependent voltage coefficient `\alpha(\ell_{\mathrm{arc}}) =
\gamma \ell_{\mathrm{arc}} + \delta`. -/
def AndreaArcParams.alpha (a : AndreaArcParams) (lArc : ℝ) : ℝ :=
  a.gamma * lArc + a.delta

/-- Definitional equation for `AndreaArcParams.alpha`. -/
lemma AndreaArcParams.alpha_def (a : AndreaArcParams) (lArc : ℝ) :
    a.alpha lArc = a.gamma * lArc + a.delta := rfl

/-- Arc-length-dependent curvature coefficient `\beta(\ell_{\mathrm{arc}}) =
\beta_0 + \eta \ell_{\mathrm{arc}}`. -/
def AndreaArcParams.beta (a : AndreaArcParams) (lArc : ℝ) : ℝ :=
  a.beta0 + a.eta * lArc

/-- Definitional equation for `AndreaArcParams.beta`. -/
lemma AndreaArcParams.beta_def (a : AndreaArcParams) (lArc : ℝ) :
    a.beta lArc = a.beta0 + a.eta * lArc := rfl

/-- Pure-arc static voltage `U_{\mathrm{arc}} = \alpha(\ell_{\mathrm{arc}}) /
\arctan(\beta(\ell_{\mathrm{arc}}) I_{\mathrm{arc}})`. -/
noncomputable def AndreaArcParams.staticArcVoltage (a : AndreaArcParams)
    (iArc lArc : ℝ) : ℝ :=
  a.alpha lArc / Real.arctan (a.beta lArc * iArc)

/-- Definitional equation for `AndreaArcParams.staticArcVoltage`. -/
lemma AndreaArcParams.staticArcVoltage_def (a : AndreaArcParams) (iArc lArc : ℝ) :
    a.staticArcVoltage iArc lArc = a.alpha lArc / Real.arctan (a.beta lArc * iArc) := rfl

/-- Combined static discharge characteristic joining the high-resistance branch and
established-arc branch:
`\alpha(\ell) R_c I / (\arctan(\beta(\ell) I) I R_c + \alpha(\ell))`. -/
noncomputable def AndreaArcParams.dischargeVoltage (a : AndreaArcParams)
    (iArc lArc : ℝ) : ℝ :=
  (a.alpha lArc * a.rc * iArc) /
    (Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc)

/-- Definitional equation for `AndreaArcParams.dischargeVoltage`. -/
lemma AndreaArcParams.dischargeVoltage_def (a : AndreaArcParams) (iArc lArc : ℝ) :
    a.dischargeVoltage iArc lArc =
      (a.alpha lArc * a.rc * iArc) /
        (Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc) := rfl

@[simp, grind =]
lemma AndreaArcParams.dischargeVoltage_zero (a : AndreaArcParams) (lArc : ℝ) :
    a.dischargeVoltage 0 lArc = 0 := by
  simp [dischargeVoltage_def]

/-- Effective static arc resistance
`R_{\mathrm{arc}}(I_{\mathrm{arc}}, \ell_{\mathrm{arc}}) =
\alpha(\ell_{\mathrm{arc}}) /
(\arctan(\beta(\ell_{\mathrm{arc}}) I_{\mathrm{arc}}) I_{\mathrm{arc}})`. -/
noncomputable def AndreaArcParams.staticArcResistance (a : AndreaArcParams)
    (iArc lArc : ℝ) : ℝ :=
  a.alpha lArc / (Real.arctan (a.beta lArc * iArc) * iArc)

/-- Definitional equation for `AndreaArcParams.staticArcResistance`. -/
lemma AndreaArcParams.staticArcResistance_def (a : AndreaArcParams)
    (iArc lArc : ℝ) :
    a.staticArcResistance iArc lArc =
      a.alpha lArc / (Real.arctan (a.beta lArc * iArc) * iArc) := rfl

/-! ### Averaged Buck Converter Parameters and Control Gains -/

/-- Electrical parameters of the single-phase buck converter stage:
DC-link voltage `uS` (`U_S`), inductance `l` (`L`), series resistance `rL` (`R_L`),
output capacitance `c` (`C`), and parallel leakage resistance `rC` (`R_C`). -/
@[ext]
structure BuckConverterParams where
  /-- DC-link supply voltage `U_S`. -/
  uS : ℝ
  /-- Converter filter inductance `L`. -/
  l : ℝ
  /-- Effective inductor series resistance `R_L`. -/
  rL : ℝ
  /-- Output filter capacitance `C`. -/
  c : ℝ
  /-- Parallel leakage resistance `R_C`. -/
  rC : ℝ

/-- Averaged converter input voltage `U_D(d) = U_S d`. -/
def BuckConverterParams.averagedInputVoltage (p : BuckConverterParams) (d : ℝ) : ℝ :=
  p.uS * d

/-- Definitional equation for `BuckConverterParams.averagedInputVoltage`. -/
lemma BuckConverterParams.averagedInputVoltage_def (p : BuckConverterParams) (d : ℝ) :
    p.averagedInputVoltage d = p.uS * d := rfl

@[simp, grind =]
lemma BuckConverterParams.averagedInputVoltage_zero (p : BuckConverterParams) :
    p.averagedInputVoltage 0 = 0 := by
  simp [averagedInputVoltage_def]

/-- Magnetic energy stored in the converter inductor, `\frac{1}{2} L I_L^2`. -/
noncomputable def BuckConverterParams.inductorEnergy (p : BuckConverterParams) (iL : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.l * iL ^ 2

/-- Definitional equation for `BuckConverterParams.inductorEnergy`. -/
lemma BuckConverterParams.inductorEnergy_def (p : BuckConverterParams) (iL : ℝ) :
    p.inductorEnergy iL = (1 / 2 : ℝ) * p.l * iL ^ 2 := rfl

@[simp, grind =]
lemma BuckConverterParams.inductorEnergy_zero (p : BuckConverterParams) :
    p.inductorEnergy 0 = 0 := by
  simp [inductorEnergy_def]

/-- Tuning gains of the adaptive current-mode controller:
proportional error feedback gain `ke` (`K_e`), resistance adaptation gain `gammaR` (`\gamma_R`),
and inductance adaptation gain `gammaL` (`\gamma_L`). -/
@[ext]
structure AdaptiveCurrentGains where
  /-- Current-error proportional feedback gain `K_e`. -/
  ke : ℝ
  /-- Series-resistance adaptation gain `\gamma_R`. -/
  gammaR : ℝ
  /-- Inductance adaptation gain `\gamma_L`. -/
  gammaL : ℝ

/-! ### Adaptive Control Law, Closed-Loop Error Dynamics, and Lyapunov Function -/

/-- Adaptive average current-mode control law with measured arc-voltage feedforward:
`U_D = K_e (I_{L,\mathrm{ref}} - I_L) + \hat{L} \dot{I}_{L,\mathrm{ref}} +
\hat{R}_L I_L + U_{\mathrm{arc}}`. -/
def adaptiveControlVoltage (k : AdaptiveCurrentGains)
    (iref irefDot iL lHat rLHat uArc : ℝ) : ℝ :=
  k.ke * (iref - iL) + lHat * irefDot + rLHat * iL + uArc

/-- Definitional equation for `adaptiveControlVoltage`. -/
lemma adaptiveControlVoltage_def (k : AdaptiveCurrentGains)
    (iref irefDot iL lHat rLHat uArc : ℝ) :
    adaptiveControlVoltage k iref irefDot iL lHat rLHat uArc =
      k.ke * (iref - iL) + lHat * irefDot + rLHat * iL + uArc := rfl

/-- Closed-loop error vector `e(t) = (I_{L,\mathrm{ref}}(t) - I_L(t),
R_L - \hat{R}_L(t), L - \hat{L}(t))` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def physicalErrorTrajectory (p : BuckConverterParams)
    (iref iL rLHat lHat : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![iref t - iL t, p.rL - rLHat t, p.l - lHat t]

/-- Definitional equation for `physicalErrorTrajectory`. -/
lemma physicalErrorTrajectory_def (p : BuckConverterParams)
    (iref iL rLHat lHat : ℝ → ℝ) (t : ℝ) :
    physicalErrorTrajectory p iref iL rLHat lHat t =
      WithLp.toLp 2 ![iref t - iL t, p.rL - rLHat t, p.l - lHat t] := rfl

@[simp, grind =]
lemma physicalErrorTrajectory_apply_zero (p : BuckConverterParams)
    (iref iL rLHat lHat : ℝ → ℝ) (t : ℝ) :
    physicalErrorTrajectory p iref iL rLHat lHat t 0 = iref t - iL t := rfl

@[simp, grind =]
lemma physicalErrorTrajectory_apply_one (p : BuckConverterParams)
    (iref iL rLHat lHat : ℝ → ℝ) (t : ℝ) :
    physicalErrorTrajectory p iref iL rLHat lHat t 1 = p.rL - rLHat t := rfl

@[simp, grind =]
lemma physicalErrorTrajectory_apply_two (p : BuckConverterParams)
    (iref iL rLHat lHat : ℝ → ℝ) (t : ℝ) :
    physicalErrorTrajectory p iref iL rLHat lHat t 2 = p.l - lHat t := rfl

/-- Time-varying closed-loop error vector field on `EuclideanSpace ℝ (Fin 3)` for
`e = (e_I, e_{R_L}, e_L)` driven by reference `(I_{L,\mathrm{ref}}, \dot{I}_{L,\mathrm{ref}})`,
with `I_L = I_{L,\mathrm{ref}} - e_I`. -/
noncomputable def errorVectorField (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -(k.ke / p.l) * e 0 + ((iref t - e 0) / p.l) * e 1 + (irefDot t / p.l) * e 2,
    -k.gammaR * (iref t - e 0) * e 0,
    -k.gammaL * irefDot t * e 0]

/-- Definitional equation for `errorVectorField`. -/
lemma errorVectorField_def (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    errorVectorField p k iref irefDot t e =
      WithLp.toLp 2 ![
        -(k.ke / p.l) * e 0 + ((iref t - e 0) / p.l) * e 1 + (irefDot t / p.l) * e 2,
        -k.gammaR * (iref t - e 0) * e 0,
        -k.gammaL * irefDot t * e 0] := rfl

@[simp, grind =]
lemma errorVectorField_apply_zero (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    errorVectorField p k iref irefDot t e 0 =
      -(k.ke / p.l) * e 0 + ((iref t - e 0) / p.l) * e 1 + (irefDot t / p.l) * e 2 := rfl

@[simp, grind =]
lemma errorVectorField_apply_one (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    errorVectorField p k iref irefDot t e 1 = -k.gammaR * (iref t - e 0) * e 0 := rfl

@[simp, grind =]
lemma errorVectorField_apply_two (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (t : ℝ) (e : EuclideanSpace ℝ (Fin 3)) :
    errorVectorField p k iref irefDot t e 2 = -k.gammaL * irefDot t * e 0 := rfl

/-- Quadratic Lyapunov candidate
`V(e) = \frac{1}{2} L e_I^2 + \frac{1}{2\gamma_R} e_{R_L}^2 + \frac{1}{2\gamma_L} e_L^2`. -/
noncomputable def lyapunovCandidate (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (e : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * p.l * (e 0) ^ 2 +
    (1 / (2 * k.gammaR)) * (e 1) ^ 2 +
    (1 / (2 * k.gammaL)) * (e 2) ^ 2

/-- Definitional equation for `lyapunovCandidate`. -/
lemma lyapunovCandidate_def (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (e : EuclideanSpace ℝ (Fin 3)) :
    lyapunovCandidate p k e =
      (1 / 2 : ℝ) * p.l * (e 0) ^ 2 +
        (1 / (2 * k.gammaR)) * (e 1) ^ 2 +
        (1 / (2 * k.gammaL)) * (e 2) ^ 2 := rfl

@[simp, grind =]
lemma lyapunovCandidate_zero (p : BuckConverterParams) (k : AdaptiveCurrentGains) :
    lyapunovCandidate p k 0 = 0 := by
  simp [lyapunovCandidate_def]

/-- Largest invariant subset `\mathcal{M} = \{(e_I, e_{R_L}, e_L) \mid e_I = 0, e_{R_L} = 0\}`
for constant nonzero current references. -/
def zeroErrorSubspace : Set (EuclideanSpace ℝ (Fin 3)) :=
  {e : EuclideanSpace ℝ (Fin 3) | e 0 = 0 ∧ e 1 = 0}

/-- Definitional equation for `zeroErrorSubspace`. -/
lemma zeroErrorSubspace_def :
    zeroErrorSubspace = {e : EuclideanSpace ℝ (Fin 3) | e 0 = 0 ∧ e 1 = 0} := rfl

@[simp, grind =]
lemma mem_zeroErrorSubspace_iff (e : EuclideanSpace ℝ (Fin 3)) :
    e ∈ zeroErrorSubspace ↔ e 0 = 0 ∧ e 1 = 0 := Iff.rfl

/-- Solution predicate for the closed-loop error ODE on a time set `s ⊆ ℝ`. -/
def IsClosedLoopErrorSolOn (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (e : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt e (errorVectorField p k iref irefDot t (e t)) s t

/-- Definitional characterization of `IsClosedLoopErrorSolOn`. -/
lemma isClosedLoopErrorSolOn_iff (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot : ℝ → ℝ) (e : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    IsClosedLoopErrorSolOn p k iref irefDot e s ↔
      ∀ t ∈ s, HasDerivWithinAt e (errorVectorField p k iref irefDot t (e t)) s t := Iff.rfl

/-- Solution predicate for the physical averaged inductor and online parameter-adaptation
equations under unsaturated adaptive control and exact arc-voltage feedforward on `s ⊆ ℝ`. -/
def IsPhysicalAdaptiveSolOn (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot uArc iL rLHat lHat : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    let uD := adaptiveControlVoltage k (iref t) (irefDot t) (iL t) (lHat t) (rLHat t) (uArc t)
    HasDerivWithinAt iL ((uD - p.rL * iL t - uArc t) / p.l) s t ∧
      HasDerivWithinAt rLHat (k.gammaR * iL t * (iref t - iL t)) s t ∧
      HasDerivWithinAt lHat (k.gammaL * irefDot t * (iref t - iL t)) s t

/-- Definitional characterization of `IsPhysicalAdaptiveSolOn`. -/
lemma isPhysicalAdaptiveSolOn_iff (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot uArc iL rLHat lHat : ℝ → ℝ) (s : Set ℝ) :
    IsPhysicalAdaptiveSolOn p k iref irefDot uArc iL rLHat lHat s ↔
      ∀ t ∈ s,
        let uD := adaptiveControlVoltage k (iref t) (irefDot t) (iL t) (lHat t) (rLHat t) (uArc t)
        HasDerivWithinAt iL ((uD - p.rL * iL t - uArc t) / p.l) s t ∧
          HasDerivWithinAt rLHat (k.gammaR * iL t * (iref t - iL t)) s t ∧
          HasDerivWithinAt lHat (k.gammaL * irefDot t * (iref t - iL t)) s t := Iff.rfl

/-- Output-node Kirchhoff current balance coupled to the static arc resistance on `s ⊆ ℝ`:
`I_L = C \dot{U}_{\mathrm{arc}} + U_{\mathrm{arc}} / R_C + I_{\mathrm{arc}}` and
`I_{\mathrm{arc}} = U_{\mathrm{arc}} / R_{\mathrm{arc}}(I_{\mathrm{arc}}, \ell_{\mathrm{arc}})`. -/
def IsOutputNodeBalancedOn (p : BuckConverterParams) (a : AndreaArcParams)
    (lArc iL uArc uArcDot iArc : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt uArc (uArcDot t) s t ∧
      iL t = p.c * uArcDot t + uArc t / p.rC + iArc t ∧
      iArc t = uArc t / a.staticArcResistance (iArc t) (lArc t)

/-- Definitional characterization of `IsOutputNodeBalancedOn`. -/
lemma isOutputNodeBalancedOn_iff (p : BuckConverterParams) (a : AndreaArcParams)
    (lArc iL uArc uArcDot iArc : ℝ → ℝ) (s : Set ℝ) :
    IsOutputNodeBalancedOn p a lArc iL uArc uArcDot iArc s ↔
      ∀ t ∈ s,
        HasDerivWithinAt uArc (uArcDot t) s t ∧
          iL t = p.c * uArcDot t + uArc t / p.rC + iArc t ∧
          iArc t = uArc t / a.staticArcResistance (iArc t) (lArc t) := Iff.rfl

end Dynamics.BuckArc
