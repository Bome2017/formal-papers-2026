module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.Coords
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Characteristic Problem, Cone Geometry, and Dyadic Integrals

This module formalizes the distributional characteristic Cauchy problem for the ultrahyperbolic
equation, the initial-data Fourier transform and asymptotic profile $F^\beta$, the characteristic
cone submanifolds $\mathcal{C}$, $\mathcal{C}_0$, $\mathcal{C}_1$, $\mathcal{C}_{\mathrm{st}}$ and
surface measure $dS_{\xi,\eta}$, the generalized Fourier transform, and the Littlewood-Paley
dyadic oscillatory integrals $I^\beta_j$ and $I^\beta_{\varkappa, j}$ from `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.ultrahyperbolicCharOp`, `Papers.arxiv_2605_05839.curveCharPairing`,
  `Papers.arxiv_2605_05839.IsCharProblemSolution`: distributional ultrahyperbolic operator and
  $C(\mathbb{R}, L^2(\mathbb{R}^{N+1}))$ solution predicate for equations (1.1)–(1.2).
- `Papers.arxiv_2605_05839.initFourier`, `Papers.arxiv_2605_05839.asymptoticKernel`,
  `Papers.arxiv_2605_05839.asymptoticProfile`: $\widetilde{v}_0$, $G^\beta_{d,n}$, and
  $F^\beta(\theta, \omega, p)$.
- `Papers.arxiv_2605_05839.coneC`, `Papers.arxiv_2605_05839.coneC0`,
  `Papers.arxiv_2605_05839.coneC1`, `Papers.arxiv_2605_05839.stationaryRays`,
  `Papers.arxiv_2605_05839.coneMeasure`, `Papers.arxiv_2605_05839.generalizedFourier`:
  characteristic cone submanifolds, surface measure $dS_{\xi,\eta}$, and generalized Fourier
  transform.
- `Papers.arxiv_2605_05839.IsDyadicCutoff`, `Papers.arxiv_2605_05839.dyadicAmp`,
  `Papers.arxiv_2605_05839.shiftedDyadicAmp`, `Papers.arxiv_2605_05839.dyadicConeIntegral`,
  `Papers.arxiv_2605_05839.cutoffConeIntegral`, `Papers.arxiv_2605_05839.cutoffRayIntegral`,
  `Papers.arxiv_2605_05839.IsOpenInCone`, `Papers.arxiv_2605_05839.IsSmoothConeCutoff`:
  Littlewood-Paley dyadic amplitudes, localized cone integrals, and smooth submanifold cutoffs.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Equations `\label{eqn-psi}`, `\label{cauchy}` (lines 63–85): `ultrahyperbolicCharOp`,
    `curveCharPairing`, `IsCharProblemSolution`.
  - Theorem 1 formulas (lines 228–257): `initFourier`, `asymptoticKernel`, `asymptoticProfile`.
  - Section 3 `\label{uhat}`, `\label{uhat-C}`
    (lines 268–352): `upsilon`, `upsilon0`, `coneC`, `coneC1`, `coneC0`, `phasePhi`, `coneParam`,
    `coneMeasure`, `coneAmp`, `lorentzFourierSchwartzCLM`, `generalizedFourier`.
  - Section 4 & Section 6 `\label{sum-chi}`,
    `\label{bj-def}` (lines 354–477, 695–720, 818–828): `IsDyadicCutoff`, `coneCutoff`,
    `coneCutoffDyadic`, `coneAmpDeriv`, `dyadicAmp`, `shiftedDyadicAmp`, `dyadicConeIntegral`,
    `cutoffConeIntegral`, `cutoffRayIntegral`, `stationaryRays`, `IsOpenInCone`,
    `IsSmoothConeCutoff`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

/-! ### Distributional characteristic problem -/

/-- Standard basis vector $e_t$ along coordinate $t$ in $\mathbb{R}^{2+(d+n)}$. -/
def basisCharT (d n : ℕ) : CharSpacetime d n :=
  EuclideanSpace.single (Fin.castAdd (d + n) 0) 1

/-- Standard basis vector $e_s$ along coordinate $s$ in $\mathbb{R}^{2+(d+n)}$. -/
def basisCharS (d n : ℕ) : CharSpacetime d n :=
  EuclideanSpace.single (Fin.castAdd (d + n) 1) 1

/-- Standard basis vector $e_{x_i}$ in $\mathbb{R}^{2+(d+n)}$. -/
def basisCharBarX {d : ℕ} (n : ℕ) (i : Fin d) : CharSpacetime d n :=
  EuclideanSpace.single (Fin.natAdd 2 (Fin.castAdd n i)) 1

/-- Standard basis vector $e_{y_j}$ in $\mathbb{R}^{2+(d+n)}$. -/
def basisCharBarY (d : ℕ) {n : ℕ} (j : Fin n) : CharSpacetime d n :=
  EuclideanSpace.single (Fin.natAdd 2 (Fin.natAdd d j)) 1

theorem basisCharT_def (d n : ℕ) :
    basisCharT d n = EuclideanSpace.single (Fin.castAdd (d + n) 0) 1 := by rfl

theorem basisCharS_def (d n : ℕ) :
    basisCharS d n = EuclideanSpace.single (Fin.castAdd (d + n) 1) 1 := by rfl

theorem basisCharBarX_def {d : ℕ} (n : ℕ) (i : Fin d) :
    basisCharBarX n i = EuclideanSpace.single (Fin.natAdd 2 (Fin.castAdd n i)) 1 := by rfl

theorem basisCharBarY_def (d : ℕ) {n : ℕ} (j : Fin n) :
    basisCharBarY d j = EuclideanSpace.single (Fin.natAdd 2 (Fin.natAdd d j)) 1 := by rfl

/-- Distributional ultrahyperbolic differential operator
$\partial^2_{ts} + \Delta_{\overline{x}} - \Delta_{\overline{y}}$ on
$\mathcal{D}'(\mathbb{R}^{N+2})$. -/
def ultrahyperbolicCharOp {d n : ℕ}
    (T : 𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ)) :
    𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ) :=
  ∂_{basisCharT d n} (∂_{basisCharS d n} T) +
    (∑ i : Fin d, ∂_{basisCharBarX n i} (∂_{basisCharBarX n i} T)) -
    (∑ j : Fin n, ∂_{basisCharBarY d j} (∂_{basisCharBarY d j} T))

theorem ultrahyperbolicCharOp_def {d n : ℕ} (T : 𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ)) :
    ultrahyperbolicCharOp T = ∂_{basisCharT d n} (∂_{basisCharS d n} T) +
      (∑ i : Fin d, ∂_{basisCharBarX n i} (∂_{basisCharBarX n i} T)) -
      (∑ j : Fin n, ∂_{basisCharBarY d j} (∂_{basisCharBarY d j} T)) := by rfl

/-- Pairing functional $\varphi \mapsto \int_{\mathbb{R}} \int_{\mathbb{R}^{N+1}}
\varphi(t, w) v(t)(w)\,dw\,dt$ of an $L^2(\mathbb{R}^{N+1})$-valued trajectory $v$. -/
def curveCharPairing {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) : ℂ :=
  ∫ t : ℝ, ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w

theorem curveCharPairing_def {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    curveCharPairing v φ = ∫ t : ℝ, ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w := by rfl

/-- Solution predicate for the characteristic problem
$(\partial^2_{ts} + \Delta_{\overline{x}} - \Delta_{\overline{y}}) v = 0$, $v|_{t=0} = v_0$ in the
class of continuous $L^2(\mathbb{R}^{N+1})$-valued functions of $t \in \mathbb{R}$. -/
structure IsCharProblemSolution {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))) : Prop where
  /-- Continuity of $t \mapsto v(t)$ into $L^2(\mathbb{R}^{N+1})$. -/
  continuous_sol : Continuous v
  /-- Characteristic initial condition $v|_{t=0} = v_0$. -/
  init_eq : v 0 = v₀
  /-- Distributional ultrahyperbolic equation in $\mathbb{R}^{N+2}$. -/
  exists_dist_pde : ∃ T : 𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ),
    (∀ φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ), T φ = curveCharPairing v φ) ∧
      ultrahyperbolicCharOp T = 0

/-! ### Initial Fourier transform and asymptotic profile -/

/-- Initial-data Fourier transform
$\widetilde{v}_0(\lambda, \overline{\xi}, \overline{\eta}) = 2 \int_{\mathbb{R}^{N+1}}
e^{-i(s\lambda + \overline{x}\cdot\overline{\xi} - \overline{y}\cdot\overline{\eta})}
v_0(s, \overline{x}, \overline{y})\,ds\,d\overline{x}\,d\overline{y}$. -/
def initFourier {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (lam : ℝ) (ξBar : BarX d) (ηBar : BarY n) : ℂ :=
  2 * ∫ w : InitSpace d n,
    Complex.exp (-Complex.I *
      ((initS w * lam + ⟪initBarX w, ξBar⟫_ℝ - ⟪initBarY w, ηBar⟫_ℝ : ℝ) : ℂ)) * v₀ w

theorem initFourier_def {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (lam : ℝ) (ξBar : BarX d) (ηBar : BarY n) :
    initFourier v₀ lam ξBar ηBar = 2 * ∫ w : InitSpace d n,
      Complex.exp (-Complex.I *
        ((initS w * lam + ⟪initBarX w, ξBar⟫_ℝ - ⟪initBarY w, ηBar⟫_ℝ : ℝ) : ℂ)) * v₀ w := by rfl

/-- Asymptotic kernel $G^\beta_{d, n}(r) = \frac{e^{i (\mathrm{sgn}\,r) \pi (n-d)/4}
(\mathrm{sgn}\,r)^{|\beta|} |r|^{N/2 + |\beta|}}{2 (2\pi)^{N/2 + 1}}$. -/
def asymptoticKernel (d n : ℕ) (β : MultiIndex ((d + 1) + (n + 1))) (r : ℝ) : ℂ :=
  (Complex.exp (Complex.I *
      (((SignType.sign r : ℝ) * Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
    ((SignType.sign r : ℝ) : ℂ) ^ β.degree *
    ((|r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) : ℝ) : ℂ)) /
    ((2 * (2 * Real.pi) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)

theorem asymptoticKernel_def (d n : ℕ) (β : MultiIndex ((d + 1) + (n + 1))) (r : ℝ) :
    asymptoticKernel d n β r =
      (Complex.exp (Complex.I *
          (((SignType.sign r : ℝ) * Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
        ((SignType.sign r : ℝ) : ℂ) ^ β.degree *
        ((|r| ^ (((d + n : ℝ) / 2) + (β.degree : ℝ)) : ℝ) : ℂ)) /
        ((2 * (2 * Real.pi) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) := by rfl

/-- Leading asymptotic profile $F^\beta(\theta, \omega, p) = P^\beta(\theta, \omega)
|\theta_0 + \omega_0| \int_{\mathbb{R}} e^{i r p} G^\beta_{d, n}(r)
\widetilde{v}_0(r(\theta_0 + \omega_0), r\overline{\theta}, r\overline{\omega})\,dr$. -/
def asymptoticProfile {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n) (p : ℝ) : ℂ :=
  symbolPoly β θ.1 om.1 * ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) *
    ∫ r : ℝ, Complex.exp (Complex.I * ((r * p : ℝ) : ℂ)) * asymptoticKernel d n β r *
      initFourier v₀ (r * (headCoord θ.1 + headCoord om.1))
        (r • tailCoords θ.1) (r • tailCoords om.1)

theorem asymptoticProfile_def {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n) (p : ℝ) :
    asymptoticProfile v₀ β θ om p =
      symbolPoly β θ.1 om.1 * ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) *
        ∫ r : ℝ, Complex.exp (Complex.I * ((r * p : ℝ) : ℂ)) * asymptoticKernel d n β r *
          initFourier v₀ (r * (headCoord θ.1 + headCoord om.1))
            (r • tailCoords θ.1) (r • tailCoords om.1) := by rfl

/-! ### Characteristic cone submanifolds, volume form, and generalized Fourier transform -/

/-- Quadratic form $\Upsilon(\xi, \eta) = |\xi|^2 - |\eta|^2$ on $\mathbb{R}^{N+2}$. -/
def upsilon {d n : ℕ} (z : Spacetime d n) : ℝ := ‖fstX z‖ ^ 2 - ‖sndY z‖ ^ 2

/-- Linear functional $\Upsilon_0(\xi, \eta) = \xi_0 + \eta_0$ on $\mathbb{R}^{N+2}$. -/
def upsilon0 {d n : ℕ} (z : Spacetime d n) : ℝ := headCoord (fstX z) + headCoord (sndY z)

theorem upsilon_def {d n : ℕ} (z : Spacetime d n) :
    upsilon z = ‖fstX z‖ ^ 2 - ‖sndY z‖ ^ 2 := by rfl

theorem upsilon0_def {d n : ℕ} (z : Spacetime d n) :
    upsilon0 z = headCoord (fstX z) + headCoord (sndY z) := by rfl

@[simp]
theorem upsilon_mkXY {d n : ℕ} (ξ : SpaceX d) (η : SpaceY n) :
    upsilon (mkXY ξ η) = ‖ξ‖ ^ 2 - ‖η‖ ^ 2 := by simp [upsilon]

@[simp]
theorem upsilon0_mkXY {d n : ℕ} (ξ : SpaceX d) (η : SpaceY n) :
    upsilon0 (mkXY ξ η) = headCoord ξ + headCoord η := by simp [upsilon0]

/-- Characteristic cone $\mathcal{C} = \{(\xi, \eta) \in \mathbb{R}^{N+2} \setminus \{0\} \mid
\Upsilon(\xi, \eta) = 0\}$. -/
def coneC (d n : ℕ) : Set (Spacetime d n) := {z | z ≠ 0 ∧ upsilon z = 0}

/-- Singular 1D ray locus $\mathcal{C}_1 = \{(\xi, \eta) \in \mathbb{R}^{N+2} \setminus \{0\} \mid
\Upsilon(\xi, \eta) = \Upsilon_0(\xi, \eta) = |\overline{\xi}| = |\overline{\eta}| = 0\}$. -/
def coneC1 (d n : ℕ) : Set (Spacetime d n) :=
  {z | z ≠ 0 ∧ upsilon z = 0 ∧ upsilon0 z = 0 ∧
    ‖tailCoords (fstX z)‖ = 0 ∧ ‖tailCoords (sndY z)‖ = 0}

/-- Singular codimension-1 submanifold $\mathcal{C}_0 = \{(\xi, \eta) \in \mathbb{R}^{N+2}
\setminus \{0\} \mid \Upsilon(\xi, \eta) = \Upsilon_0(\xi, \eta) = 0,\,
|\overline{\xi}| = |\overline{\eta}| \neq 0\}$. -/
def coneC0 (d n : ℕ) : Set (Spacetime d n) :=
  {z | z ≠ 0 ∧ upsilon z = 0 ∧ upsilon0 z = 0 ∧
    ‖tailCoords (fstX z)‖ = ‖tailCoords (sndY z)‖ ∧ ‖tailCoords (fstX z)‖ ≠ 0}

/-- Stationary phase rays
$\mathcal{C}_{\mathrm{st}} = \{(\pm r\theta, \pm r\omega) \mid r > 0\}$. -/
def stationaryRays {d n : ℕ} (θ : SphereX d) (om : SphereY n) : Set (Spacetime d n) :=
  {z | ∃ r : ℝ, 0 < r ∧ (z = mkXY (r • θ.1) (r • om.1) ∨ z = mkXY ((-r) • θ.1) ((-r) • om.1))}

@[simp]
theorem mem_coneC_iff {d n : ℕ} {z : Spacetime d n} :
    z ∈ coneC d n ↔ z ≠ 0 ∧ upsilon z = 0 := Iff.rfl

@[simp]
theorem mem_coneC1_iff {d n : ℕ} {z : Spacetime d n} :
    z ∈ coneC1 d n ↔ z ≠ 0 ∧ upsilon z = 0 ∧ upsilon0 z = 0 ∧
      ‖tailCoords (fstX z)‖ = 0 ∧ ‖tailCoords (sndY z)‖ = 0 := Iff.rfl

@[simp]
theorem mem_coneC0_iff {d n : ℕ} {z : Spacetime d n} :
    z ∈ coneC0 d n ↔ z ≠ 0 ∧ upsilon z = 0 ∧ upsilon0 z = 0 ∧
      ‖tailCoords (fstX z)‖ = ‖tailCoords (sndY z)‖ ∧ ‖tailCoords (fstX z)‖ ≠ 0 := Iff.rfl

@[simp]
theorem mem_stationaryRays_iff {d n : ℕ} {θ : SphereX d} {om : SphereY n} {z : Spacetime d n} :
    z ∈ stationaryRays θ om ↔
      ∃ r : ℝ, 0 < r ∧
        (z = mkXY (r • θ.1) (r • om.1) ∨ z = mkXY ((-r) • θ.1) ((-r) • om.1)) := Iff.rfl

/-- Linear phase function $\Phi(\xi, \eta) = \theta\cdot\xi - \omega\cdot\eta$. -/
def phasePhi {d n : ℕ} (θ : SphereX d) (om : SphereY n) (z : Spacetime d n) : ℝ :=
  ⟪θ.1, fstX z⟫_ℝ - ⟪om.1, sndY z⟫_ℝ

theorem phasePhi_def {d n : ℕ} (θ : SphereX d) (om : SphereY n) (z : Spacetime d n) :
    phasePhi θ om z = ⟪θ.1, fstX z⟫_ℝ - ⟪om.1, sndY z⟫_ℝ := by rfl

@[simp]
theorem phasePhi_mkXY {d n : ℕ} (θ : SphereX d) (om : SphereY n) (ξ : SpaceX d) (η : SpaceY n) :
    phasePhi θ om (mkXY ξ η) = ⟪θ.1, ξ⟫_ℝ - ⟪om.1, η⟫_ℝ := by simp [phasePhi]

/-- Polar parameterization $(\zeta, \sigma, r) \mapsto (r\zeta, r\sigma)$ of $\mathcal{C}$. -/
def coneParam {d n : ℕ} (ζ : SphereX d) (σ : SphereY n) (r : ℝ) : Spacetime d n :=
  mkXY (r • ζ.1) (r • σ.1)

theorem coneParam_def {d n : ℕ} (ζ : SphereX d) (σ : SphereY n) (r : ℝ) :
    coneParam ζ σ r = mkXY (r • ζ.1) (r • σ.1) := by rfl

@[simp]
theorem fstX_coneParam {d n : ℕ} (ζ : SphereX d) (σ : SphereY n) (r : ℝ) :
    fstX (coneParam ζ σ r) = r • ζ.1 := by simp [coneParam]

@[simp]
theorem sndY_coneParam {d n : ℕ} (ζ : SphereX d) (σ : SphereY n) (r : ℝ) :
    sndY (coneParam ζ σ r) = r • σ.1 := by simp [coneParam]

theorem coneParam_mem_coneC {d n : ℕ} (ζ : SphereX d) (σ : SphereY n) {r : ℝ} (hr : 0 < r) :
    coneParam ζ σ r ∈ coneC d n := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hnorm : ‖fstX (coneParam ζ σ r)‖ = 0 := by simp [h0]
    simp only [fstX_coneParam, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ζ, mul_one,
      abs_eq_zero] at hnorm
    exact hr.ne' hnorm
  · simp [coneParam, norm_smul, norm_eq_of_mem_sphere]

/-- Surface measure $dS_{\xi, \eta} = \frac{1}{2} r^{N-1}\,dS_\zeta\,dS_\sigma\,dr$ on
$\mathcal{C}$, pushed forward from $\Sigma \times \mathbb{R}_+$ via `coneParam`. -/
def coneMeasure (d n : ℕ) : Measure (Spacetime d n) :=
  Measure.map (fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2)
    ((((volume : Measure (SpaceX d)).toSphere).prod
      ((volume : Measure (SpaceY n)).toSphere)).prod
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1)))))

theorem coneMeasure_def (d n : ℕ) :
    coneMeasure d n = Measure.map (fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2)
      ((((volume : Measure (SpaceX d)).toSphere).prod
        ((volume : Measure (SpaceY n)).toSphere)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1))))) := by rfl

/-- Fourier amplitude $a(\xi, \eta) = 2\pi |\xi_0 + \eta_0|
\widetilde{v}_0(\xi_0 + \eta_0, \overline{\xi}, \overline{\eta})$. -/
def coneAmp {d n : ℕ} (v₀ : InitSpace d n → ℂ) (z : Spacetime d n) : ℂ :=
  ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) *
    initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))

/-- Differentiated Fourier amplitude $a^\beta(\xi, \eta) = P^\beta(\xi, \eta) a(\xi, \eta)$. -/
def coneAmpDeriv {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (β : MultiIndex ((d + 1) + (n + 1))) (z : Spacetime d n) : ℂ :=
  symbolPoly β (fstX z) (sndY z) * coneAmp v₀ z

theorem coneAmp_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (z : Spacetime d n) :
    coneAmp v₀ z = ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) *
      initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z)) := by rfl

theorem coneAmpDeriv_def {d n : ℕ} (v₀ : InitSpace d n → ℂ)
    (β : MultiIndex ((d + 1) + (n + 1))) (z : Spacetime d n) :
    coneAmpDeriv v₀ β z = symbolPoly β (fstX z) (sndY z) * coneAmp v₀ z := by rfl

/-- Linear equivalence $z = (x, y) \mapsto (2\pi)^{-1} (x, -y)$ relating the paper's Lorentzian
Fourier kernel $e^{-i(x\cdot\xi - y\cdot\eta)}$ to Mathlib's `𝓕` kernel
$e^{-2\pi i \langle z, \zeta \rangle}$. -/
def lorentzFreqEquiv (d n : ℕ) : Spacetime d n ≃L[ℝ] Spacetime d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ((2 * Real.pi)⁻¹ : ℝ) • mkXY (fstX z) (-sndY z)
      invFun := fun z ↦ (2 * Real.pi : ℝ) • mkXY (fstX z) (-sndY z)
      left_inv := fun z ↦ by
        simp only [← mkXY_smul, fstX_mkXY, sndY_mkXY, smul_neg, neg_neg, smul_smul,
          mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul, mkXY_fstX_sndY]
      right_inv := fun z ↦ by
        simp only [← mkXY_smul, fstX_mkXY, sndY_mkXY, smul_neg, neg_neg, smul_smul,
          inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, mkXY_fstX_sndY]
      map_add' := fun z w ↦ by
        have hneg : -(sndY z + sndY w) = -sndY z + -sndY w := neg_add (sndY z) (sndY w)
        rw [fstX_add, sndY_add, hneg, mkXY_add, smul_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, fstX_smul, sndY_smul, smul_neg, ← mkXY_smul, smul_comm r] }

/-- Action of the Lorentzian Fourier kernel $\varphi \mapsto \int_{\mathbb{R}^{N+2}}
e^{-i(x\cdot\xi - y\cdot\eta)} \varphi(\xi, \eta)\,d\xi\,d\eta$ on
$\mathcal{S}(\mathbb{R}^{N+2})$. -/
def lorentzFourierSchwartzCLM (d n : ℕ) :
    𝓢(Spacetime d n, ℂ) →L[ℂ] 𝓢(Spacetime d n, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzFreqEquiv d n)).comp
    (SchwartzMap.fourierTransformCLM ℂ)

@[simp]
theorem lorentzFreqEquiv_apply (d n : ℕ) (z : Spacetime d n) :
    lorentzFreqEquiv d n z = ((2 * Real.pi)⁻¹ : ℝ) • mkXY (fstX z) (-sndY z) := by rfl

@[simp]
theorem lorentzFreqEquiv_symm_apply (d n : ℕ) (z : Spacetime d n) :
    (lorentzFreqEquiv d n).symm z = (2 * Real.pi : ℝ) • mkXY (fstX z) (-sndY z) := by rfl

@[simp]
theorem lorentzFourierSchwartzCLM_apply (d n : ℕ) (φ : 𝓢(Spacetime d n, ℂ))
    (z : Spacetime d n) :
    lorentzFourierSchwartzCLM d n φ z = 𝓕 φ (lorentzFreqEquiv d n z) := by rfl

/-- Generalized Fourier transform $\hat{U} \in \mathcal{S}'(\mathbb{R}^{N+2}, \mathbb{C})$ with
kernel $e^{-i(x\cdot\xi - y\cdot\eta)}$. -/
def generalizedFourier {d n : ℕ} (U : 𝓢'(Spacetime d n, ℂ)) : 𝓢'(Spacetime d n, ℂ) :=
  U.comp (lorentzFourierSchwartzCLM d n)

theorem generalizedFourier_def {d n : ℕ} (U : 𝓢'(Spacetime d n, ℂ)) :
    generalizedFourier U = U.comp (lorentzFourierSchwartzCLM d n) := by rfl

@[simp]
theorem generalizedFourier_apply {d n : ℕ} (U : 𝓢'(Spacetime d n, ℂ))
    (φ : 𝓢(Spacetime d n, ℂ)) :
    generalizedFourier U φ = U (lorentzFourierSchwartzCLM d n φ) := by rfl

/-! ### Littlewood-Paley decomposition and dyadic cone integrals -/

/-- Dyadic partition-of-unity condition $\tilde{\chi} \in C_0^\infty(\mathbb{R}_+)$ with
$\sum_{j \in \mathbb{Z}} \tilde{\chi}(2^{-j} \rho) = 1$ for all $\rho > 0$. -/
structure IsDyadicCutoff (χTil : ℝ → ℝ) : Prop where
  /-- Smoothness on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ ∞ χTil
  /-- Compact topological support. -/
  hasCompactSupport : HasCompactSupport χTil
  /-- Support strictly inside $(0, \infty)$. -/
  tsupport_subset_Ioi : tsupport χTil ⊆ Ioi 0
  /-- Dyadic partition-of-unity identity on $(0, \infty)$. -/
  hasSum_dyadic : ∀ ⦃ρ : ℝ⦄, 0 < ρ → HasSum (fun j : ℤ ↦ χTil ((2 : ℝ) ^ (-j) * ρ)) 1

/-- Radial frequency cutoff $\chi(\xi, \eta) = \tilde{\chi}(\sqrt{(|\xi|^2 + |\eta|^2)/2})$. -/
def coneCutoff {d n : ℕ} (χTil : ℝ → ℝ) (z : Spacetime d n) : ℝ :=
  χTil (Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2))

/-- Dyadically rescaled frequency cutoff $\chi_j(\xi, \eta) = \chi(2^{-j}\xi, 2^{-j}\eta)$. -/
def coneCutoffDyadic {d n : ℕ} (χTil : ℝ → ℝ) (j : ℤ) (z : Spacetime d n) : ℝ :=
  coneCutoff χTil (((2 : ℝ) ^ (-j)) • z)

theorem coneCutoff_def {d n : ℕ} (χTil : ℝ → ℝ) (z : Spacetime d n) :
    coneCutoff χTil z = χTil (Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2)) := by rfl

theorem coneCutoffDyadic_def {d n : ℕ} (χTil : ℝ → ℝ) (j : ℤ) (z : Spacetime d n) :
    coneCutoffDyadic χTil j z = coneCutoff χTil (((2 : ℝ) ^ (-j)) • z) := by rfl

@[simp]
theorem coneCutoff_coneParam {d n : ℕ} (χTil : ℝ → ℝ) (ζ : SphereX d) (σ : SphereY n)
    {r : ℝ} (hr : 0 ≤ r) :
    coneCutoff χTil (coneParam ζ σ r) = χTil r := by
  have hsq : (‖fstX (coneParam ζ σ r)‖ ^ 2 + ‖sndY (coneParam ζ σ r)‖ ^ 2) / 2 = r ^ 2 := by
    simp only [fstX_coneParam, sndY_coneParam, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere, mul_one, sq_abs]
    ring
  rw [coneCutoff, hsq, Real.sqrt_sq hr]

/-- Rescaled Littlewood-Paley amplitude $a^\beta_j(\xi, \eta) = \chi(\xi, \eta)
a^\beta(2^j \xi, 2^j \eta)$. -/
def dyadicAmp {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) : ℂ :=
  (coneCutoff χTil z : ℂ) * coneAmpDeriv v₀ β (((2 : ℝ) ^ j) • z)

/-- Shifted dyadic amplitude $b^\beta_j(\xi, \eta) = a^\beta_j(\xi, \eta)
e^{i 2^j (X\cdot\xi - Y\cdot\eta)}$. -/
def shiftedDyadicAmp {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (j : ℤ) (z : Spacetime d n) : ℂ :=
  dyadicAmp v₀ χTil β j z *
    Complex.exp (Complex.I * (((2 : ℝ) ^ j * (⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ) : ℝ) : ℂ))

theorem dyadicAmp_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) :
    dyadicAmp v₀ χTil β j z =
      (coneCutoff χTil z : ℂ) * coneAmpDeriv v₀ β (((2 : ℝ) ^ j) • z) := by rfl

theorem shiftedDyadicAmp_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (j : ℤ) (z : Spacetime d n) :
    shiftedDyadicAmp v₀ χTil β X Y j z =
      dyadicAmp v₀ χTil β j z *
        Complex.exp (Complex.I * (((2 : ℝ) ^ j * (⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ) : ℝ) : ℂ)) :=
  by rfl

/-- Dyadic cone oscillatory integral
$I^\beta_j(x, y) = \int_{\mathcal{C}} a^\beta_j(\xi, \eta) e^{i 2^j (x\cdot\xi - y\cdot\eta)}
\,dS_{\xi, \eta}$. -/
def dyadicConeIntegral {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) : ℂ :=
  ∫ w : Spacetime d n, dyadicAmp v₀ χTil β j w *
    Complex.exp (Complex.I * (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
    ∂(coneMeasure d n)

/-- Localized dyadic cone oscillatory integral
$I^\beta_{\varkappa, j}(x, y) = \int_{\mathcal{C}} (\varkappa a^\beta_j)(\xi, \eta)
e^{i 2^j (x\cdot\xi - y\cdot\eta)}\,dS_{\xi, \eta}$. -/
def cutoffConeIntegral {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (κ : Spacetime d n → ℂ)
    (j : ℤ) (z : Spacetime d n) : ℂ :=
  ∫ w : Spacetime d n, κ w * dyadicAmp v₀ χTil β j w *
    Complex.exp (Complex.I * (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
    ∂(coneMeasure d n)

/-- Localized dyadic cone integral $I^\beta_{\varkappa, j}(\tau)$ evaluated along the
characteristic ray $(X + \tau\theta, Y + \tau\omega)$. -/
def cutoffRayIntegral {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) (κ : Spacetime d n → ℂ) (j : ℤ) (τ : ℝ) : ℂ :=
  cutoffConeIntegral v₀ χTil β κ j (charRay X Y θ om τ)

theorem dyadicConeIntegral_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) :
    dyadicConeIntegral v₀ χTil β j z =
      ∫ w : Spacetime d n, dyadicAmp v₀ χTil β j w *
        Complex.exp (Complex.I *
          (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
        ∂(coneMeasure d n) := by rfl

theorem cutoffConeIntegral_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (κ : Spacetime d n → ℂ)
    (j : ℤ) (z : Spacetime d n) :
    cutoffConeIntegral v₀ χTil β κ j z =
      ∫ w : Spacetime d n, κ w * dyadicAmp v₀ χTil β j w *
        Complex.exp (Complex.I *
          (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
        ∂(coneMeasure d n) := by rfl

theorem cutoffRayIntegral_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) (κ : Spacetime d n → ℂ) (j : ℤ) (τ : ℝ) :
    cutoffRayIntegral v₀ χTil β X Y θ om κ j τ =
      cutoffConeIntegral v₀ χTil β κ j (charRay X Y θ om τ) := by rfl

/-- Open subset predicate $V \subseteq \mathcal{C}$ in the subspace topology of $\mathcal{C}$. -/
def IsOpenInCone {d n : ℕ} (V : Set (Spacetime d n)) : Prop :=
  V ⊆ coneC d n ∧ IsOpen ((Subtype.val : coneC d n → Spacetime d n) ⁻¹' V)

theorem isOpenInCone_iff {d n : ℕ} {V : Set (Spacetime d n)} :
    IsOpenInCone V ↔ V ⊆ coneC d n ∧ ∃ U : Set (Spacetime d n), IsOpen U ∧ V = coneC d n ∩ U := by
  rw [IsOpenInCone, isOpen_induced_iff]
  refine and_congr_right fun hsub ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, hpre⟩
    refine ⟨U, hU, Subset.antisymm (fun z hz ↦ ⟨hsub hz, ?_⟩) (fun z ⟨hzC, hzU⟩ ↦ ?_)⟩
    · have : (⟨z, hsub hz⟩ : coneC d n) ∈ Subtype.val ⁻¹' U := hpre ▸ hz
      exact this
    · have : (⟨z, hzC⟩ : coneC d n) ∈ Subtype.val ⁻¹' V := hpre ▸ hzU
      exact this
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, by ext ⟨z, _⟩; simp⟩

/-- Smooth compactly supported cutoff predicate $\varkappa \in C_0^\infty(V)$ on an open subset
$V \subseteq \mathcal{C}$ of the submanifold $\mathcal{C}$. -/
structure IsSmoothConeCutoff {d n : ℕ} (V : Set (Spacetime d n))
    (κ : Spacetime d n → ℂ) : Prop where
  /-- Submanifold smoothness of $\varkappa|_{\mathcal{C}}$ around every point of $\mathcal{C}$. -/
  smooth_on_cone : ∀ z ∈ coneC d n, ∃ W : Set (Spacetime d n), IsOpen W ∧ z ∈ W ∧
    ∃ F : Spacetime d n → ℂ, ContDiffOn ℝ ∞ F W ∧ EqOn κ F (coneC d n ∩ W)
  /-- Compactness of the support of $\varkappa|_{\mathcal{C}}$ in the subspace $\mathcal{C}$. -/
  hasCompactSupport_on_cone : HasCompactSupport (fun z : coneC d n ↦ κ z.1)
  /-- Inclusion of the closed support of $\varkappa|_{\mathcal{C}}$ inside $V$. -/
  tsupport_subset : Subtype.val '' tsupport (fun z : coneC d n ↦ κ z.1) ⊆ V

end Papers.arxiv_2605_05839

end
