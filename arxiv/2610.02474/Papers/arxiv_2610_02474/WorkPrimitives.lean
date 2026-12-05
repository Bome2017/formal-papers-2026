module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs

/-!
# Mechanical-Work-Rate and Deformation Primitives

This module defines the mechanical-work-rate, solvent deformation, and velocity-amplitude
functionals for linearized electroconvection of an Oldroyd-B electrolyte, together with their
explicit component formulas and basic nonnegativity properties.

## Main declarations

* `Papers.«arxiv-2610.02474».pressureWork`, `Papers.«arxiv-2610.02474».stressDivWork`,
  `Papers.«arxiv-2610.02474».solventWork`, `Papers.«arxiv-2610.02474».solventSurfWork`,
  `Papers.«arxiv-2610.02474».solventIntWork`, `Papers.«arxiv-2610.02474».solventIntWorkNormal`,
  `Papers.«arxiv-2610.02474».solventIntWorkShear`: Pressure, stress-divergence, and solvent
  work-rate functionals on `[y₁, y₂]`.
* `Papers.«arxiv-2610.02474».solventDeformNormal`,
  `Papers.«arxiv-2610.02474».solventDeformShear`,
  `Papers.«arxiv-2610.02474».solventDeformTotal`,
  `Papers.«arxiv-2610.02474».velocityAmplitudeMeasure`: Solvent deformation and
  velocity-amplitude measures.
* `Papers.«arxiv-2610.02474».polymerWork`, `Papers.«arxiv-2610.02474».polymerSurfWork`,
  `Papers.«arxiv-2610.02474».polymerIntWork`, `Papers.«arxiv-2610.02474».electricWork`,
  `Papers.«arxiv-2610.02474».electricWorkNorm`, `Papers.«arxiv-2610.02474».totalSurfWork`:
  Polymeric, electric, and total surface mechanical-work functionals.
* `Papers.«arxiv-2610.02474».solventSurfWork_eq`,
  `Papers.«arxiv-2610.02474».solventIntWork_eq_components`,
  `Papers.«arxiv-2610.02474».polymerSurfWork_eq`, `Papers.«arxiv-2610.02474».electricWork_eq`:
  Explicit boundary and componentwise expressions.
* `Papers.«arxiv-2610.02474».solventDeformNormal_nonneg`,
  `Papers.«arxiv-2610.02474».solventDeformShear_nonneg`,
  `Papers.«arxiv-2610.02474».solventDeformTotal_nonneg`,
  `Papers.«arxiv-2610.02474».electricWorkNorm_nonneg`: Nonnegativity lemmas.

## Source correspondence

Formalizes the mechanical-work and deformation functionals from Sections 3.4.1
(`sec:work_balance`), 3.5.3 (`eq:k10_solvent_deformation`--`eq:velocity_amplitude_measure`), and
Appendix B.1--B.2 (`app:work_derivation`) of `FLMguide.tex`
(`arXiv:2610.02474v1`).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory
open scoped Interval

/-! ### 1. Mechanical-Work-Rate and Deformation Functionals -/

/-- Pressure mechanical-work rate
$W_{\mathrm{pr}} = -\mathrm{Re}\int_{y_1}^{y_2}(ik\hat u^*\hat p + \hat v^* D\hat p)\,
\mathrm{d}y$. -/
def pressureWork (y₁ y₂ k : ℝ) (uHat vHat pHat : ℝ → ℂ) : ℝ :=
  -∫ y in y₁..y₂,
    (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
      starRingEnd ℂ (vHat y) * deriv pHat y).re

/-- Definitional unfolding of `pressureWork`. -/
theorem pressureWork_def :
    pressureWork = fun (y₁ y₂ k : ℝ) uHat vHat pHat ↦
      -∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
          starRingEnd ℂ (vHat y) * deriv pHat y).re := (rfl)

/-- Evaluation of `pressureWork`. -/
@[simp] theorem pressureWork_apply (y₁ y₂ k : ℝ) (uHat vHat pHat : ℝ → ℂ) :
    pressureWork y₁ y₂ k uHat vHat pHat =
      -∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) * pHat y +
          starRingEnd ℂ (vHat y) * deriv pHat y).re := (rfl)

/-- Mechanical-work rate of a symmetric stress perturbation
$\mathrm{Re}\int_{y_1}^{y_2}\widehat{\boldsymbol u}^*\cdot(\nabla_k\cdot\hat{\boldsymbol\tau})
\,\mathrm{d}y$. -/
def stressDivWork (y₁ y₂ k : ℝ) (uHat vHat tauXX tauXY tauYY : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
      starRingEnd ℂ (vHat y) * (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)).re

/-- Definitional unfolding of `stressDivWork`. -/
theorem stressDivWork_def :
    stressDivWork = fun (y₁ y₂ k : ℝ) uHat vHat tauXX tauXY tauYY ↦
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)).re := (rfl)

/-- Evaluation of `stressDivWork`. -/
@[simp] theorem stressDivWork_apply (y₁ y₂ k : ℝ)
    (uHat vHat tauXX tauXY tauYY : ℝ → ℂ) :
    stressDivWork y₁ y₂ k uHat vHat tauXX tauXY tauYY =
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * (Complex.I * (k : ℂ) * tauXX y + deriv tauXY y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * tauXY y + deriv tauYY y)).re := (rfl)

/-- Total solvent mechanical-work rate
$W_{\mathrm{sol}} = \mathrm{Re}\int_{y_1}^{y_2}\widehat{\boldsymbol u}^*\cdot
(\nabla_k\cdot\hat{\boldsymbol\tau}_{\mathrm{sol}})\,\mathrm{d}y$. -/
def solventWork (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (starRingEnd ℂ (uHat y) *
        (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
          deriv (solventStressXY β k uHat vHat) y) +
      starRingEnd ℂ (vHat y) *
        (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
          deriv (solventStressYY β vHat) y)).re

/-- Definitional unfolding of `solventWork`. -/
theorem solventWork_def :
    solventWork = fun (y₁ y₂ β k : ℝ) uHat vHat ↦
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) *
            (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
              deriv (solventStressXY β k uHat vHat) y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
              deriv (solventStressYY β vHat) y)).re := (rfl)

/-- Evaluation of `solventWork`. -/
@[simp] theorem solventWork_apply (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventWork y₁ y₂ β k uHat vHat =
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) *
            (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
              deriv (solventStressXY β k uHat vHat) y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
              deriv (solventStressYY β vHat) y)).re := (rfl)

/-- Solvent traction surface-work rate
$W_{\mathrm{sol}}^{\mathrm{surf}} =
\mathrm{Re}[\widehat{\boldsymbol u}^*\cdot\hat{\boldsymbol\tau}_{\mathrm{sol}}\cdot
\boldsymbol e_y]_{y_1}^{y_2}$. -/
def solventSurfWork (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  (starRingEnd ℂ (uHat y₂) * solventStressXY β k uHat vHat y₂ +
      starRingEnd ℂ (vHat y₂) * solventStressYY β vHat y₂).re -
    (starRingEnd ℂ (uHat y₁) * solventStressXY β k uHat vHat y₁ +
      starRingEnd ℂ (vHat y₁) * solventStressYY β vHat y₁).re

/-- Definitional unfolding of `solventSurfWork`. -/
theorem solventSurfWork_def :
    solventSurfWork = fun (y₁ y₂ β k : ℝ) uHat vHat ↦
      (starRingEnd ℂ (uHat y₂) * solventStressXY β k uHat vHat y₂ +
          starRingEnd ℂ (vHat y₂) * solventStressYY β vHat y₂).re -
        (starRingEnd ℂ (uHat y₁) * solventStressXY β k uHat vHat y₁ +
          starRingEnd ℂ (vHat y₁) * solventStressYY β vHat y₁).re := (rfl)

/-- Evaluation of `solventSurfWork`. -/
@[simp] theorem solventSurfWork_apply (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventSurfWork y₁ y₂ β k uHat vHat =
      (starRingEnd ℂ (uHat y₂) * solventStressXY β k uHat vHat y₂ +
          starRingEnd ℂ (vHat y₂) * solventStressYY β vHat y₂).re -
        (starRingEnd ℂ (uHat y₁) * solventStressXY β k uHat vHat y₁ +
          starRingEnd ℂ (vHat y₁) * solventStressYY β vHat y₁).re := (rfl)

/-- Normal solvent deformation measure $\mathcal{D}_N = \int_{y_1}^{y_2} 2|ik\hat u|^2\,
\mathrm{d}y$. -/
def solventDeformNormal (y₁ y₂ k : ℝ) (uHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂, 2 * ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2

/-- Definitional unfolding of `solventDeformNormal`. -/
theorem solventDeformNormal_def :
    solventDeformNormal = fun (y₁ y₂ k : ℝ) uHat ↦
      ∫ y in y₁..y₂, 2 * ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 := (rfl)

/-- Evaluation of `solventDeformNormal`. -/
@[simp] theorem solventDeformNormal_apply (y₁ y₂ k : ℝ) (uHat : ℝ → ℂ) :
    solventDeformNormal y₁ y₂ k uHat =
      ∫ y in y₁..y₂, 2 * ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 := (rfl)

/-- Shear solvent deformation measure $\mathcal{D}_S = \int_{y_1}^{y_2} \frac{1}{2}
|\hat\gamma|^2\,\mathrm{d}y$. -/
def solventDeformShear (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂, (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2

/-- Definitional unfolding of `solventDeformShear`. -/
theorem solventDeformShear_def :
    solventDeformShear = fun (y₁ y₂ k : ℝ) uHat vHat ↦
      ∫ y in y₁..y₂, (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2 := (rfl)

/-- Evaluation of `solventDeformShear`. -/
@[simp] theorem solventDeformShear_apply (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventDeformShear y₁ y₂ k uHat vHat =
      ∫ y in y₁..y₂, (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2 := (rfl)

/-- Total solvent deformation measure
$\mathcal{D} = \int_{y_1}^{y_2} \hat{\mathsf{E}}^* : \hat{\mathsf{E}}\,\mathrm{d}y$. -/
def solventDeformTotal (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 + ‖deriv vHat y‖ ^ 2 +
      (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2

/-- Definitional unfolding of `solventDeformTotal`. -/
theorem solventDeformTotal_def :
    solventDeformTotal = fun (y₁ y₂ k : ℝ) uHat vHat ↦
      ∫ y in y₁..y₂,
        ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 + ‖deriv vHat y‖ ^ 2 +
          (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2 := (rfl)

/-- Evaluation of `solventDeformTotal`. -/
@[simp] theorem solventDeformTotal_apply (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventDeformTotal y₁ y₂ k uHat vHat =
      ∫ y in y₁..y₂,
        ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 + ‖deriv vHat y‖ ^ 2 +
          (1 / 2 : ℝ) * ‖shearRate k uHat vHat y‖ ^ 2 := (rfl)

/-- Internal solvent-viscous dissipation rate
$W_{\mathrm{sol}}^{\mathrm{int}} = -2\beta \mathcal{D}$. -/
def solventIntWork (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  -2 * β * solventDeformTotal y₁ y₂ k uHat vHat

/-- Definitional unfolding of `solventIntWork`. -/
theorem solventIntWork_def :
    solventIntWork = fun (y₁ y₂ β k : ℝ) uHat vHat ↦
      -2 * β * solventDeformTotal y₁ y₂ k uHat vHat := (rfl)

/-- Evaluation of `solventIntWork`. -/
@[simp] theorem solventIntWork_apply (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventIntWork y₁ y₂ β k uHat vHat =
      -2 * β * solventDeformTotal y₁ y₂ k uHat vHat := (rfl)

/-- Normal-deformation solvent work
$W_{\mathrm{sol}, N}^{\mathrm{int}} = -2\beta\mathcal{D}_N$. -/
def solventIntWorkNormal (y₁ y₂ β k : ℝ) (uHat : ℝ → ℂ) : ℝ :=
  -2 * β * solventDeformNormal y₁ y₂ k uHat

/-- Definitional unfolding of `solventIntWorkNormal`. -/
theorem solventIntWorkNormal_def :
    solventIntWorkNormal = fun (y₁ y₂ β k : ℝ) uHat ↦
      -2 * β * solventDeformNormal y₁ y₂ k uHat := (rfl)

/-- Evaluation of `solventIntWorkNormal`. -/
@[simp] theorem solventIntWorkNormal_apply (y₁ y₂ β k : ℝ) (uHat : ℝ → ℂ) :
    solventIntWorkNormal y₁ y₂ β k uHat =
      -2 * β * solventDeformNormal y₁ y₂ k uHat := (rfl)

/-- Shear-deformation solvent work $W_{\mathrm{sol}, S}^{\mathrm{int}} = -2\beta\mathcal{D}_S$. -/
def solventIntWorkShear (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  -2 * β * solventDeformShear y₁ y₂ k uHat vHat

/-- Definitional unfolding of `solventIntWorkShear`. -/
theorem solventIntWorkShear_def :
    solventIntWorkShear = fun (y₁ y₂ β k : ℝ) uHat vHat ↦
      -2 * β * solventDeformShear y₁ y₂ k uHat vHat := (rfl)

/-- Evaluation of `solventIntWorkShear`. -/
@[simp] theorem solventIntWorkShear_apply (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventIntWorkShear y₁ y₂ β k uHat vHat =
      -2 * β * solventDeformShear y₁ y₂ k uHat vHat := (rfl)

/-- Velocity amplitude measure $K_u = \int_{y_1}^{y_2}(|\hat u|^2 + |\hat v|^2)\,\mathrm{d}y$. -/
def velocityAmplitudeMeasure (y₁ y₂ : ℝ) (uHat vHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂, ‖uHat y‖ ^ 2 + ‖vHat y‖ ^ 2

/-- Definitional unfolding of `velocityAmplitudeMeasure`. -/
theorem velocityAmplitudeMeasure_def :
    velocityAmplitudeMeasure = fun (y₁ y₂ : ℝ) uHat vHat ↦
      ∫ y in y₁..y₂, ‖uHat y‖ ^ 2 + ‖vHat y‖ ^ 2 := (rfl)

/-- Evaluation of `velocityAmplitudeMeasure`. -/
@[simp] theorem velocityAmplitudeMeasure_apply (y₁ y₂ : ℝ) (uHat vHat : ℝ → ℂ) :
    velocityAmplitudeMeasure y₁ y₂ uHat vHat =
      ∫ y in y₁..y₂, ‖uHat y‖ ^ 2 + ‖vHat y‖ ^ 2 := (rfl)

/-- Total polymeric mechanical-work rate
$W_p = \mathrm{Re}\int_{y_1}^{y_2}\widehat{\boldsymbol u}^*\cdot
(\nabla_k\cdot\hat{\boldsymbol\tau}_p)\,\mathrm{d}y$. -/
def polymerWork (y₁ y₂ β Wi k : ℝ)
    (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (starRingEnd ℂ (uHat y) *
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
      starRingEnd ℂ (vHat y) *
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y)).re

/-- Definitional unfolding of `polymerWork`. -/
theorem polymerWork_def :
    polymerWork = fun (y₁ y₂ β Wi k : ℝ) uHat vHat AxxHat AxyHat AyyHat ↦
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) *
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y)).re := (rfl)

/-- Evaluation of `polymerWork`. -/
@[simp] theorem polymerWork_apply (y₁ y₂ β Wi k : ℝ)
    (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    polymerWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat =
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) *
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
          starRingEnd ℂ (vHat y) *
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y)).re := (rfl)

/-- Polymeric traction surface-work rate
$W_p^{\mathrm{surf}} =
\mathrm{Re}[\widehat{\boldsymbol u}^*\cdot\hat{\boldsymbol\tau}_p\cdot
\boldsymbol e_y]_{y_1}^{y_2}$. -/
def polymerSurfWork (y₁ y₂ β Wi : ℝ) (uHat vHat AxyHat AyyHat : ℝ → ℂ) : ℝ :=
  (starRingEnd ℂ (uHat y₂) * polymerStressComp β Wi (AxyHat y₂) +
      starRingEnd ℂ (vHat y₂) * polymerStressComp β Wi (AyyHat y₂)).re -
    (starRingEnd ℂ (uHat y₁) * polymerStressComp β Wi (AxyHat y₁) +
      starRingEnd ℂ (vHat y₁) * polymerStressComp β Wi (AyyHat y₁)).re

/-- Definitional unfolding of `polymerSurfWork`. -/
theorem polymerSurfWork_def :
    polymerSurfWork = fun (y₁ y₂ β Wi : ℝ) uHat vHat AxyHat AyyHat ↦
      (starRingEnd ℂ (uHat y₂) * polymerStressComp β Wi (AxyHat y₂) +
          starRingEnd ℂ (vHat y₂) * polymerStressComp β Wi (AyyHat y₂)).re -
        (starRingEnd ℂ (uHat y₁) * polymerStressComp β Wi (AxyHat y₁) +
          starRingEnd ℂ (vHat y₁) * polymerStressComp β Wi (AyyHat y₁)).re := (rfl)

/-- Evaluation of `polymerSurfWork`. -/
@[simp] theorem polymerSurfWork_apply (y₁ y₂ β Wi : ℝ)
    (uHat vHat AxyHat AyyHat : ℝ → ℂ) :
    polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat =
      (starRingEnd ℂ (uHat y₂) * polymerStressComp β Wi (AxyHat y₂) +
          starRingEnd ℂ (vHat y₂) * polymerStressComp β Wi (AyyHat y₂)).re -
        (starRingEnd ℂ (uHat y₁) * polymerStressComp β Wi (AxyHat y₁) +
          starRingEnd ℂ (vHat y₁) * polymerStressComp β Wi (AyyHat y₁)).re := (rfl)

/-- Internal polymeric mechanical-work rate
$W_p^{\mathrm{int}} = -\mathrm{Re}\int_{y_1}^{y_2}(\nabla_k\widehat{\boldsymbol u})^* :
\hat{\boldsymbol\tau}_p\,\mathrm{d}y$. -/
def polymerIntWork (y₁ y₂ β Wi k : ℝ)
    (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        polymerStressComp β Wi (AxxHat y) -
      starRingEnd ℂ (deriv uHat y) * polymerStressComp β Wi (AxyHat y) +
      Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) *
        polymerStressComp β Wi (AxyHat y) -
      starRingEnd ℂ (deriv vHat y) * polymerStressComp β Wi (AyyHat y)).re

/-- Definitional unfolding of `polymerIntWork`. -/
theorem polymerIntWork_def :
    polymerIntWork = fun (y₁ y₂ β Wi k : ℝ) uHat vHat AxxHat AxyHat AyyHat ↦
      ∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
            polymerStressComp β Wi (AxxHat y) -
          starRingEnd ℂ (deriv uHat y) * polymerStressComp β Wi (AxyHat y) +
          Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) *
            polymerStressComp β Wi (AxyHat y) -
          starRingEnd ℂ (deriv vHat y) * polymerStressComp β Wi (AyyHat y)).re := (rfl)

/-- Evaluation of `polymerIntWork`. -/
@[simp] theorem polymerIntWork_apply (y₁ y₂ β Wi k : ℝ)
    (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    polymerIntWork y₁ y₂ β Wi k uHat vHat AxxHat AxyHat AyyHat =
      ∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
            polymerStressComp β Wi (AxxHat y) -
          starRingEnd ℂ (deriv uHat y) * polymerStressComp β Wi (AxyHat y) +
          Complex.I * (k : ℂ) * starRingEnd ℂ (vHat y) *
            polymerStressComp β Wi (AxyHat y) -
          starRingEnd ℂ (deriv vHat y) * polymerStressComp β Wi (AyyHat y)).re := (rfl)

/-- Electric body-force mechanical-work rate
$W_e = \mathrm{Re}\int_{y_1}^{y_2}\widehat{\boldsymbol u}^*\cdot
\hat{\boldsymbol f}_e\,\mathrm{d}y$. -/
def electricWork (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (starRingEnd ℂ (uHat y) * linearizedElectricForceX RaE Pe k phiBar phiHat y +
      starRingEnd ℂ (vHat y) * linearizedElectricForceY RaE Pe k phiBar phiHat y).re

/-- Definitional unfolding of `electricWork`. -/
theorem electricWork_def :
    electricWork = fun (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ) uHat vHat phiHat ↦
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * linearizedElectricForceX RaE Pe k phiBar phiHat y +
          starRingEnd ℂ (vHat y) *
            linearizedElectricForceY RaE Pe k phiBar phiHat y).re := (rfl)

/-- Evaluation of `electricWork`. -/
@[simp] theorem electricWork_apply (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) :
    electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat =
      ∫ y in y₁..y₂,
        (starRingEnd ℂ (uHat y) * linearizedElectricForceX RaE Pe k phiBar phiHat y +
          starRingEnd ℂ (vHat y) *
            linearizedElectricForceY RaE Pe k phiBar phiHat y).re := (rfl)

/-- Normalization scale $\mathcal{W}_e = |W_e|$ for mechanical-work budgets. -/
def electricWorkNorm (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) : ℝ :=
  |electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat|

/-- Definitional unfolding of `electricWorkNorm`. -/
theorem electricWorkNorm_def :
    electricWorkNorm = fun (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ) uHat vHat phiHat ↦
      |electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat| := (rfl)

/-- Evaluation of `electricWorkNorm`. -/
@[simp] theorem electricWorkNorm_apply (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) :
    electricWorkNorm y₁ y₂ RaE Pe k phiBar uHat vHat phiHat =
      |electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat| := (rfl)

/-- Total traction-mediated surface work
$W_{\mathrm{tot}}^{\mathrm{surf}} = W_{\mathrm{pr}} + W_{\mathrm{sol}}^{\mathrm{surf}} +
W_p^{\mathrm{surf}}$. -/
def totalSurfWork (y₁ y₂ β Wi k : ℝ)
    (uHat vHat pHat AxyHat AyyHat : ℝ → ℂ) : ℝ :=
  pressureWork y₁ y₂ k uHat vHat pHat +
    solventSurfWork y₁ y₂ β k uHat vHat +
    polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat

/-- Definitional unfolding of `totalSurfWork`. -/
theorem totalSurfWork_def :
    totalSurfWork = fun (y₁ y₂ β Wi k : ℝ) uHat vHat pHat AxyHat AyyHat ↦
      pressureWork y₁ y₂ k uHat vHat pHat +
        solventSurfWork y₁ y₂ β k uHat vHat +
        polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat := (rfl)

/-- Evaluation of `totalSurfWork`. -/
@[simp] theorem totalSurfWork_apply (y₁ y₂ β Wi k : ℝ)
    (uHat vHat pHat AxyHat AyyHat : ℝ → ℂ) :
    totalSurfWork y₁ y₂ β Wi k uHat vHat pHat AxyHat AyyHat =
      pressureWork y₁ y₂ k uHat vHat pHat +
        solventSurfWork y₁ y₂ β k uHat vHat +
        polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat := (rfl)

/-! ### 2. Explicit Component Formulas and Nonnegativity -/

/-- Explicit boundary expression for solvent surface work (`eq:app_solvent_surface`). -/
theorem solventSurfWork_eq (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventSurfWork y₁ y₂ β k uHat vHat =
      β * ((starRingEnd ℂ (uHat y₂) * (deriv uHat y₂ + Complex.I * (k : ℂ) * vHat y₂) +
          2 * starRingEnd ℂ (vHat y₂) * deriv vHat y₂).re -
        (starRingEnd ℂ (uHat y₁) * (deriv uHat y₁ + Complex.I * (k : ℂ) * vHat y₁) +
          2 * starRingEnd ℂ (vHat y₁) * deriv vHat y₁).re) := by
  simp only [solventSurfWork_apply, solventStressXY_apply, shearRate_apply, solventStressYY_apply]
  have hterm : ∀ y : ℝ,
      (starRingEnd ℂ (uHat y) * ((β : ℂ) * (deriv uHat y + Complex.I * (k : ℂ) * vHat y)) +
        starRingEnd ℂ (vHat y) * (2 * (β : ℂ) * deriv vHat y)).re =
      β * (starRingEnd ℂ (uHat y) * (deriv uHat y + Complex.I * (k : ℂ) * vHat y) +
        2 * starRingEnd ℂ (vHat y) * deriv vHat y).re := by
    intro y
    have hmul :
        starRingEnd ℂ (uHat y) * ((β : ℂ) * (deriv uHat y + Complex.I * (k : ℂ) * vHat y)) +
          starRingEnd ℂ (vHat y) * (2 * (β : ℂ) * deriv vHat y) =
        (β : ℂ) * (starRingEnd ℂ (uHat y) * (deriv uHat y + Complex.I * (k : ℂ) * vHat y) +
          2 * starRingEnd ℂ (vHat y) * deriv vHat y) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hterm y₂, hterm y₁, mul_sub]

/-- Explicit componentwise integral for internal solvent dissipation
(`eq:app_solvent_internal_components`). -/
theorem solventIntWork_eq_components (y₁ y₂ β k : ℝ) (uHat vHat : ℝ → ℂ) :
    solventIntWork y₁ y₂ β k uHat vHat =
      -β * ∫ y in y₁..y₂,
        (2 * k ^ 2 * ‖uHat y‖ ^ 2 + 2 * ‖deriv vHat y‖ ^ 2 +
          ‖deriv uHat y + Complex.I * (k : ℂ) * vHat y‖ ^ 2) := by
  simp only [solventIntWork_apply, solventDeformTotal_apply, shearRate_apply]
  have hint :
      ∫ y in y₁..y₂,
        (‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 + ‖deriv vHat y‖ ^ 2 +
          (1 / 2 : ℝ) * ‖deriv uHat y + Complex.I * (k : ℂ) * vHat y‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ y in y₁..y₂,
        (2 * k ^ 2 * ‖uHat y‖ ^ 2 + 2 * ‖deriv vHat y‖ ^ 2 +
          ‖deriv uHat y + Complex.I * (k : ℂ) * vHat y‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext y
    have hnorm : ‖Complex.I * (k : ℂ) * uHat y‖ ^ 2 = k ^ 2 * ‖uHat y‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    linarith
  rw [hint]
  ring

/-- Explicit boundary expression for polymer surface work (`eq:app_polymer_surface`). -/
theorem polymerSurfWork_eq (y₁ y₂ β Wi : ℝ) (uHat vHat AxyHat AyyHat : ℝ → ℂ) :
    polymerSurfWork y₁ y₂ β Wi uHat vHat AxyHat AyyHat =
      ((1 - β) / Wi) *
        ((starRingEnd ℂ (uHat y₂) * AxyHat y₂ + starRingEnd ℂ (vHat y₂) * AyyHat y₂).re -
          (starRingEnd ℂ (uHat y₁) * AxyHat y₁ + starRingEnd ℂ (vHat y₁) * AyyHat y₁).re) := by
  simp only [polymerSurfWork_apply, polymerStressComp_apply]
  have hterm : ∀ y : ℝ,
      (starRingEnd ℂ (uHat y) * ((((1 - β) / Wi : ℝ) : ℂ) * AxyHat y) +
        starRingEnd ℂ (vHat y) * ((((1 - β) / Wi : ℝ) : ℂ) * AyyHat y)).re =
      ((1 - β) / Wi) * (starRingEnd ℂ (uHat y) * AxyHat y +
        starRingEnd ℂ (vHat y) * AyyHat y).re := by
    intro y
    have hmul :
        starRingEnd ℂ (uHat y) * ((((1 - β) / Wi : ℝ) : ℂ) * AxyHat y) +
          starRingEnd ℂ (vHat y) * ((((1 - β) / Wi : ℝ) : ℂ) * AyyHat y) =
        (((1 - β) / Wi : ℝ) : ℂ) *
          (starRingEnd ℂ (uHat y) * AxyHat y + starRingEnd ℂ (vHat y) * AyyHat y) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hterm y₂, hterm y₁, mul_sub]

/-- Explicit expanded expression for electric body-force work (`eq:app_electric_work`). -/
theorem electricWork_eq (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) :
    electricWork y₁ y₂ RaE Pe k phiBar uHat vHat phiHat =
      (RaE / Pe) * ∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
            ((deriv (deriv phiBar) y : ℝ) : ℂ) * phiHat y +
          starRingEnd ℂ (vHat y) * ((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
          starRingEnd ℂ (vHat y) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
            ((deriv phiBar y : ℝ) : ℂ)).re := by
  simp only [electricWork_apply, linearizedElectricForceX_apply, linearizedElectricForceY_apply]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext y
  have hmul :
      starRingEnd ℂ (uHat y) * (((RaE / Pe : ℝ) : ℂ) *
          (((deriv (deriv phiBar) y : ℝ) : ℂ) * (Complex.I * (k : ℂ) * phiHat y))) +
        starRingEnd ℂ (vHat y) * (((RaE / Pe : ℝ) : ℂ) *
          (((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
            (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
              ((deriv phiBar y : ℝ) : ℂ))) =
      ((RaE / Pe : ℝ) : ℂ) *
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
            ((deriv (deriv phiBar) y : ℝ) : ℂ) * phiHat y +
          starRingEnd ℂ (vHat y) * ((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
          starRingEnd ℂ (vHat y) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
            ((deriv phiBar y : ℝ) : ℂ)) := by ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Nonnegativity of normal solvent deformation on `[y₁, y₂]` for `y₁ ≤ y₂`. -/
theorem solventDeformNormal_nonneg {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (k : ℝ) (uHat : ℝ → ℂ) :
    0 ≤ solventDeformNormal y₁ y₂ k uHat := by
  rw [solventDeformNormal_apply]
  exact intervalIntegral.integral_nonneg_of_forall hy fun y ↦ by positivity

/-- Nonnegativity of shear solvent deformation on `[y₁, y₂]` for `y₁ ≤ y₂`. -/
theorem solventDeformShear_nonneg {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (k : ℝ) (uHat vHat : ℝ → ℂ) :
    0 ≤ solventDeformShear y₁ y₂ k uHat vHat := by
  rw [solventDeformShear_apply]
  exact intervalIntegral.integral_nonneg_of_forall hy fun y ↦ by positivity

/-- Nonnegativity of total solvent deformation on `[y₁, y₂]` for `y₁ ≤ y₂`. -/
theorem solventDeformTotal_nonneg {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (k : ℝ) (uHat vHat : ℝ → ℂ) :
    0 ≤ solventDeformTotal y₁ y₂ k uHat vHat := by
  rw [solventDeformTotal_apply]
  exact intervalIntegral.integral_nonneg_of_forall hy fun y ↦ by positivity

/-- Nonnegativity of the electric-work normalization scale. -/
theorem electricWorkNorm_nonneg (y₁ y₂ RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat phiHat : ℝ → ℂ) :
    0 ≤ electricWorkNorm y₁ y₂ RaE Pe k phiBar uHat vHat phiHat :=
  abs_nonneg _

end Papers.arxiv_2610_02474
