module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.FastDynamics
public import Papers.arxiv_2601_20762.MacdonaldSmallArg
public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Inner Radial ODE, Matching System, and Asymptotic Quantization Condition

This module formalizes Section 3 (*Slow Dynamics*, up to Eq. `\eqref{eq:toBeSolved}`) of G. Basti,
D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer
Approximation* (`arXiv:2601.20762v1`):

1. **Radial $s$-wave ODE reduction and exterior inverse-square potential**: equivalence between the
   three-dimensional radial $s$-wave eigenvalue equation
   $-\zeta''(r) - \frac{2}{r}\zeta'(r) + \mu\mathcal{E}(r)\zeta(r) = \mu E_{\mathrm{BO}}\zeta(r)$
   and the reduced one-dimensional problem $u''(r) - (\mu\mathcal{E}(r) + \lambda^2)u(r) = 0$
   for $u(r) = r\zeta(r)$ and $\lambda = \sqrt{-\mu E_{\mathrm{BO}}}$ (`radial_sWave_ode_iff`),
   together with the Efimov inverse-square exterior potential
   $\mu\mathcal{E}(r) = -(\beta^2 + \frac{1}{4})/r^2$ for $r \ge r_0$
   (`efimovExponent_sq_add_quarter`, `exterior_effective_potential_eq`).
2. **Inner radial ODE on $[0, r_0]$**: construction of the regular fundamental solution
   $w_\lambda(r)$ (`innerSolution`) and its derivative $w_\lambda'(r)$ (`innerSolutionDeriv`)
   satisfying $w_\lambda(0) = 0$, $w_\lambda'(0) = 1$, and
   $w_\lambda''(r) = (v(r) + \lambda^2)w_\lambda(r)$ via two-parameter linear matrix propagators,
   non-simultaneous vanishing of $(w_\lambda(r_0), w_\lambda'(r_0))$
   (`innerSolution_eq_zero_of_end_zero`), non-vanishing of $a^2 + b^2$ at $\lambda = 0$
   (`innerBoundaryA_sq_add_innerBoundaryB_sq_pos`), quantitative $O(\lambda^2)$ and
   $O(|\lambda|)$ perturbation bounds as $\lambda \to 0$ (`exists_innerSolution_sub_zero_bound`,
   `exists_deriv_innerSolution_end_bound`), and the explicit square-well solution
   (`square_well_innerSolution_eq`, `square_well_innerSolution_lt`).
3. **$C^1$ matching at $r = r_0$ and asymptotic quantization equation**: the homogeneous linear
   matching system (`matchingLinearSystem`), its determinant condition
   (`vanishingDeterminantLHS`, `matchingLinearSystem_of_vanishingDeterminant`), and exact
   reformulation as the trigonometric quantization equation
   $-a\sin(\vartheta_\beta - \beta\log(\lambda r_0 / 2)) +
   b\cos(\vartheta_\beta - \beta\log(\lambda r_0 / 2)) = F_{r_0}(\lambda)$
   (`quantizationRemainder`, `vanishingDeterminantLHS_eq_zero_iff`) with
   $F_{r_0}(\lambda) = O(\lambda)$ and $F_{r_0}'(\lambda) = O(1)$ as $\lambda \to 0^+$
   (`exists_quantizationRemainder_bound`, `tendsto_quantizationRemainder_nhdsGT_zero`,
   `exists_deriv_quantizationRemainder_bound`).

## Main declarations

* `radial_sWave_ode_iff`, `efimovExponent_sq_add_quarter`, `exterior_effective_potential_eq`:
  radial $s$-wave substitution and exterior inverse-square potential identity.
* `innerPropagator`, `innerSolution`, `innerSolutionDeriv`, `innerSolution_zero`,
  `innerSolutionDeriv_zero`, `hasDerivAt_innerSolution`, `hasDerivAt_innerSolutionDeriv`,
  `contDiffOn_two_innerSolution`, `contDiffOn_two_innerSolutionDeriv`,
  `contDiffOn_three_innerSolution`, `innerSolution_eq_zero_of_end_zero`: regular inner ODE
  solution on $[0, r_0]$, $C^2$/$C^3$ regularity, and uniqueness at $r_0$.
* `innerBoundaryA`, `innerBoundaryB`, `innerBoundaryA_sq_add_innerBoundaryB_sq_pos`: zero-energy
  boundary parameters $a, b$ and positivity of $a^2 + b^2$.
* `exists_innerSolution_sub_zero_bound`, `exists_deriv_innerSolution_end_bound`: perturbation
  bounds as $\lambda \to 0$.
* `square_well_innerSolution_eq`, `square_well_innerSolution_lt`: explicit square-well inner
  solutions.
* `matchingLinearSystem`, `vanishingDeterminantLHS`, `matching_branchA`,
  `matchingLinearSystem_of_vanishingDeterminant`, `quantizationRemainder`,
  `vanishingDeterminantLHS_eq_zero_iff`, `tendsto_quantizationRemainder_nhdsGT_zero`,
  `exists_quantizationRemainder_bound`, `exists_deriv_quantizationRemainder_bound`: $C^1$
  matching at $r = r_0$ and asymptotic quantization equation with $O(\lambda)$ remainder.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`, Section 3):
  - Eqs. `\eqref{eq:sWaveEigenvalueProblem}`–`\eqref{eq:exteriorProblem}` (lines 742–774):
    `radial_sWave_ode_iff`, `efimovExponent_sq_add_quarter`, `exterior_effective_potential_eq`.
  - Eq. `\eqref{eq:innerProblem}` (lines 771–781): `innerPropagator`, `innerSolution`,
    `innerSolutionDeriv`, `hasDerivAt_innerSolution`, `hasDerivAt_innerSolutionDeriv`,
    `contDiffOn_two_innerSolution`, `contDiffOn_two_innerSolutionDeriv`,
    `contDiffOn_three_innerSolution`, `exists_innerSolution_sub_zero_bound`,
    `exists_deriv_innerSolution_end_bound`.
  - Lines 782–786: `square_well_innerSolution_eq`, `square_well_innerSolution_lt`.
  - Eqs. `\eqref{eq:linearSystem}`–`\eqref{eq:vanishingDeterminant}` (lines 808–820) and lines
    900–903: `matchingLinearSystem`, `vanishingDeterminantLHS`, `matching_branchA`,
    `matchingLinearSystem_of_vanishingDeterminant`.
  - Eqs. `\eqref{non-vanishingTogether}`–`\eqref{eq:toBeSolved}` (lines 832–843):
    `innerBoundaryA`, `innerBoundaryB`, `innerBoundaryA_sq_add_innerBoundaryB_sq_pos`,
    `quantizationRemainder`, `vanishingDeterminantLHS_eq_zero_iff`,
    `tendsto_quantizationRemainder_nhdsGT_zero`, `exists_quantizationRemainder_bound`,
    `exists_deriv_quantizationRemainder_bound`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Matrix Matrix.Norms.Operator Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Radial $s$-Wave ODE Equivalence and Exterior Inverse-Square Potential -/

/-- Equivalence between the radial $s$-wave eigenvalue ODE
$-\zeta''(r) - \frac{2}{r}\zeta'(r) + \mu\mathcal{E}(r)\zeta(r) = \mu E_{\mathrm{BO}}\zeta(r)$
and the reduced one-dimensional ODE $u''(r) - (\mu\mathcal{E}(r) + \lambda^2) u(r) = 0$ for
$u(r) = r \zeta(r)$ and $\lambda = \sqrt{-\mu E_{\mathrm{BO}}}$ at any $r > 0$ where $\zeta$ is
twice continuously differentiable
(Eqs. `\eqref{eq:sWaveEigenvalueProblem}`–`\eqref{eq:entireProblem}`). -/
theorem radial_sWave_ode_iff {E_pot : ℝ → ℝ} {ζ : ℝ → ℝ} {μ E_BO lam r : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hE : E_BO < 0) (hlam : lam = Real.sqrt (-μ * E_BO))
    (hζ : ContDiffAt ℝ 2 ζ r) :
    -deriv (deriv ζ) r - (2 / r) * deriv ζ r + μ * E_pot r * ζ r = μ * E_BO * ζ r ↔
      deriv (deriv (fun t ↦ t * ζ t)) r - (μ * E_pot r + lam ^ 2) * (r * ζ r) = 0 := by
  obtain ⟨u, hu_nhds, hζ_on⟩ := hζ.contDiffOn le_rfl (by norm_num)
  have hζ_int : ContDiffOn ℝ 2 ζ (interior u) := hζ_on.mono interior_subset
  have hζ_diff : DifferentiableAt ℝ ζ r := hζ.differentiableAt (by norm_num)
  have hζ'_cd : ContDiffAt ℝ 1 (deriv ζ) r :=
    (hζ_int.deriv_of_isOpen isOpen_interior (m := 1) (by norm_num)).contDiffAt
      (interior_mem_nhds.mpr hu_nhds)
  have hζ'_diff : DifferentiableAt ℝ (deriv ζ) r := hζ'_cd.differentiableAt one_ne_zero
  have hζ_ev : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ ζ t := by
    filter_upwards [interior_mem_nhds.mpr hu_nhds] with t ht
    exact (hζ_int.differentiableOn (by norm_num)).differentiableAt (isOpen_interior.mem_nhds ht)
  have hu'_eq : deriv (fun t ↦ t * ζ t) =ᶠ[𝓝 r] fun t ↦ ζ t + t * deriv ζ t := by
    filter_upwards [hζ_ev] with t ht
    have hd : HasDerivAt (fun s ↦ s * ζ s) (1 * ζ t + t * deriv ζ t) t :=
      (hasDerivAt_id t).mul ht.hasDerivAt
    simpa [one_mul] using hd.deriv
  have hu''_at : HasDerivAt (fun t ↦ ζ t + t * deriv ζ t)
      (deriv ζ r + (1 * deriv ζ r + r * deriv (deriv ζ) r)) r :=
    hζ_diff.hasDerivAt.add ((hasDerivAt_id r).mul hζ'_diff.hasDerivAt)
  have hu'' : deriv (deriv (fun t ↦ t * ζ t)) r = 2 * deriv ζ r + r * deriv (deriv ζ) r := by
    rw [hu'_eq.deriv_eq, hu''_at.deriv]
    ring
  have hlam_sq : lam ^ 2 = -μ * E_BO := by
    rw [hlam]
    exact Real.sq_sqrt (by nlinarith)
  rw [hu'', hlam_sq]
  constructor
  · intro h
    have hmul := congrArg (· * (-r)) h
    field_simp [hr.ne'] at hmul
    linarith
  · intro h
    field_simp [hr.ne']
    linear_combination -h

/-- Fundamental identity $\beta^2 + \frac{1}{4} = \frac{\mu}{\nu} W(1)^2$ for the Efimov
exponent $\beta = \sqrt{\frac{\mu}{\nu} W(1)^2 - \frac{1}{4}}$ in the Efimov mass regime. -/
theorem efimovExponent_sq_add_quarter {p : MassParams} (hp : IsEfimovMassRegime p) :
    (efimovExponent p) ^ 2 + 1 / 4 = p.reducedMassY / p.reducedMassX * (Real.lambertW 1) ^ 2 := by
  rw [efimovExponent_def, Real.sq_sqrt (sub_nonneg.mpr hp.le)]
  ring

/-- Outside the cutoff support $r \ge r_0$, the rescaled Born–Oppenheimer effective potential takes
the universal attractive inverse-square Efimov form
$\mu \mathcal{E}(r) = -\frac{\beta^2 + 1/4}{r^2}$ (Eq. `\eqref{eq:exteriorProblem}`). -/
theorem exterior_effective_potential_eq {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {r : ℝ} (hr : c.r₀ ≤ r) :
    p.reducedMassY * boEffectivePotential p.reducedMassX c r =
      -((efimovExponent p) ^ 2 + 1 / 4) / r ^ 2 := by
  have hν : p.reducedMassX ≠ 0 := p.reducedMassX_pos.ne'
  rw [boEffectivePotential_eq_of_ge p.reducedMassX c hr, efimovExponent_sq_add_quarter hp]
  field_simp [hν]

/-! ### Inner Radial ODE on $[0, r_0]$ and Fundamental Solution $w_\lambda$ -/

/-- First-order companion matrix
$A_\lambda(t) = \begin{pmatrix} 0 & 1 \\ v(t) + \lambda^2 & 0 \end{pmatrix}$ for the inner
radial ODE $w_\lambda''(t) = (v(t) + \lambda^2) w_\lambda(t)$. -/
def innerGenMatrix (v : ℝ → ℝ) (lam t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; v t + lam ^ 2, 0]

/-- Continuous clamping extension of `innerGenMatrix v lam` from $[0, \max(r_0, 0)]$ to
$\mathbb{R}$. -/
def clampedInnerGen (v : ℝ → ℝ) (r₀ lam : ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.extendIcc 0 (max r₀ 0) (le_max_right r₀ 0) (innerGenMatrix v lam)

/-- Fundamental matrix propagator $\Phi_\lambda(r, 0) \in M_2(\mathbb{R})$ solving
$\Phi_\lambda'(r) = \begin{pmatrix} 0 & 1 \\ v(r) + \lambda^2 & 0 \end{pmatrix} \Phi_\lambda(r)$
with $\Phi_\lambda(0) = I_2$ on $[0, r_0]$ (clamped continuously outside $[0, \max(r_0, 0)]$). -/
def innerPropagator (v : ℝ → ℝ) (r₀ lam r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r 0

/-- Unfolding formula for `innerPropagator`. -/
theorem innerPropagator_def (v : ℝ → ℝ) (r₀ lam r : ℝ) :
    innerPropagator v r₀ lam r =
      TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r 0 := rfl

/-- Regular inner radial solution $w_\lambda(r)$ solving
$w_\lambda''(r) = (v(r) + \lambda^2)w_\lambda(r)$ on $[0, r_0]$ with initial conditions
$w_\lambda(0) = 0$ and $w_\lambda'(0) = 1$, extracted as the `(0, 1)` entry of
`innerPropagator v r₀ lam r` (Eq. `\eqref{eq:innerProblem}`). -/
def innerSolution (v : ℝ → ℝ) (r₀ lam r : ℝ) : ℝ :=
  innerPropagator v r₀ lam r 0 1

/-- Unfolding formula for `innerSolution`. -/
theorem innerSolution_def (v : ℝ → ℝ) (r₀ lam r : ℝ) :
    innerSolution v r₀ lam r = innerPropagator v r₀ lam r 0 1 := rfl

/-- First radial derivative $w_\lambda'(r)$ of the regular inner solution $w_\lambda(r)$ on
$[0, r_0]$, extracted as the `(1, 1)` entry of `innerPropagator v r₀ lam r`. -/
def innerSolutionDeriv (v : ℝ → ℝ) (r₀ lam r : ℝ) : ℝ :=
  innerPropagator v r₀ lam r 1 1

/-- Unfolding formula for `innerSolutionDeriv`. -/
theorem innerSolutionDeriv_def (v : ℝ → ℝ) (r₀ lam r : ℝ) :
    innerSolutionDeriv v r₀ lam r = innerPropagator v r₀ lam r 1 1 := rfl

/-- Boundary condition $w_\lambda(0) = 0$ at the origin. -/
@[simp]
theorem innerSolution_zero (v : ℝ → ℝ) (r₀ lam : ℝ) :
    innerSolution v r₀ lam 0 = 0 := by
  simp [innerSolution_def, innerPropagator, TauCeti.linearPropagator_zero_right,
    TauCeti.dysonSeriesLeft_zero]

/-- Initial slope normalization $w_\lambda'(0) = 1$ at the origin. -/
@[simp]
theorem innerSolutionDeriv_zero (v : ℝ → ℝ) (r₀ lam : ℝ) :
    innerSolutionDeriv v r₀ lam 0 = 1 := by
  simp [innerSolutionDeriv_def, innerPropagator, TauCeti.linearPropagator_zero_right,
    TauCeti.dysonSeriesLeft_zero]

private lemma continuousOn_innerGenMatrix {v : ℝ → ℝ} {r₀ : ℝ}
    (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) :
    ContinuousOn (innerGenMatrix v lam) (Icc 0 (max r₀ 0)) := by
  by_cases hr₀ : 0 ≤ r₀
  · rw [max_eq_left hr₀]
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hv.add continuousOn_const
    · exact continuousOn_const
  · push Not at hr₀
    rw [max_eq_right hr₀.le, Set.Icc_self]
    exact continuousOn_singleton _ _

private lemma continuous_clampedInnerGen {v : ℝ → ℝ} {r₀ : ℝ}
    (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) :
    Continuous (clampedInnerGen v r₀ lam) :=
  TauCeti.continuous_extendIcc_of_continuousOn (le_max_right r₀ 0)
    (continuousOn_innerGenMatrix hv lam)

private lemma hasDerivAt_innerPropagator {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) {r : ℝ} (hr : r ∈ Icc 0 r₀) :
    HasDerivAt (innerPropagator v r₀ lam)
      (innerGenMatrix v lam r * innerPropagator v r₀ lam r) r := by
  have hr' : r ∈ Icc 0 (max r₀ 0) := by rwa [max_eq_left hr₀.le]
  exact TauCeti.hasDerivAt_linearPropagator_extendIcc_left (le_max_right r₀ 0)
    (continuousOn_innerGenMatrix hv lam) hr' 0

private lemma hasDerivAt_matrix_entry {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (h : HasDerivAt M M' r) (i j : Fin 2) :
    HasDerivAt (fun t ↦ M t i j) (M' i j) r := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact L.hasFDerivAt.comp_hasDerivAt r h

private lemma hasDerivAt_matrix_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun t ↦ M t i j) (M' i j) r) :
    HasDerivAt M M' r := by
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let E11 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  have hM : M = fun t ↦
      M t 0 0 • E00 + M t 0 1 • E01 + M t 1 0 • E10 + M t 1 1 • E11 := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
  have hM' : M' = M' 0 0 • E00 + M' 0 1 • E01 + M' 1 0 • E10 + M' 1 1 • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
  rw [hM, hM']
  exact ((((h 0 0).smul_const E00).add ((h 0 1).smul_const E01)).add
    ((h 1 0).smul_const E10)).add ((h 1 1).smul_const E11)

/-- First derivative relation $w_\lambda'(r) = \mathrm{innerSolutionDeriv}\;v\;r_0\;\lambda\;r$ at
every $r \in [0, r_0]$ when $v$ is continuous on $[0, r_0]$ and $r_0 > 0$. -/
theorem hasDerivAt_innerSolution {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) {r : ℝ} (hr : r ∈ Icc 0 r₀) :
    HasDerivAt (innerSolution v r₀ lam) (innerSolutionDeriv v r₀ lam r) r := by
  have hd := hasDerivAt_innerPropagator hr₀ hv lam hr
  refine (hasDerivAt_matrix_entry hd 0 1).congr_deriv ?_
  simp [innerGenMatrix, innerSolutionDeriv_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Second-order inner ODE $w_\lambda''(r) = (v(r) + \lambda^2) w_\lambda(r)$ at every
$r \in [0, r_0]$ (Eq. `\eqref{eq:innerProblem}`). -/
theorem hasDerivAt_innerSolutionDeriv {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) {r : ℝ} (hr : r ∈ Icc 0 r₀) :
    HasDerivAt (innerSolutionDeriv v r₀ lam)
      ((v r + lam ^ 2) * innerSolution v r₀ lam r) r := by
  have hd := hasDerivAt_innerPropagator hr₀ hv lam hr
  refine (hasDerivAt_matrix_entry hd 1 1).congr_deriv ?_
  simp [innerGenMatrix, innerSolution_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Twice continuous differentiability $w_\lambda \in C^2([0, r_0])$ of the regular inner ODE
solution for $r_0 > 0$ and $v \in C^0([0, r_0])$. -/
theorem contDiffOn_two_innerSolution {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) :
    ContDiffOn ℝ 2 (innerSolution v r₀ lam) (Icc 0 r₀) := by
  have hud : UniqueDiffOn ℝ (Icc 0 r₀) := uniqueDiffOn_Icc hr₀
  have hcont0 : ContinuousOn (innerSolution v r₀ lam) (Icc 0 r₀) :=
    fun r hr ↦ (hasDerivAt_innerSolution hr₀ hv lam hr).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) :=
    fun r hr ↦ (hasDerivAt_innerSolutionDeriv hr₀ hv lam hr).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (fun r ↦ (v r + lam ^ 2) * innerSolution v r₀ lam r) (Icc 0 r₀) :=
    (hv.add continuousOn_const).mul hcont0
  have hderiv0_eq :
      EqOn (derivWithin (innerSolution v r₀ lam) (Icc 0 r₀))
        (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolution hr₀ hv lam hr).hasDerivWithinAt.derivWithin (hud r hr)
  have hderiv1_eq :
      EqOn (derivWithin (innerSolutionDeriv v r₀ lam) (Icc 0 r₀))
        (fun r ↦ (v r + lam ^ 2) * innerSolution v r₀ lam r) (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolutionDeriv hr₀ hv lam hr).hasDerivWithinAt.derivWithin (hud r hr)
  have hcd1 : ContDiffOn ℝ 1 (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) :=
    (contDiffOn_one_iff_derivWithin hud).2
      ⟨fun r hr ↦
          (hasDerivAt_innerSolutionDeriv hr₀ hv lam hr).differentiableAt.differentiableWithinAt,
        hcont2.congr hderiv1_eq⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun r hr ↦
      (hasDerivAt_innerSolution hr₀ hv lam hr).differentiableAt.differentiableWithinAt,
    fun h ↦ False.elim (by norm_num at h), hcd1.congr hderiv0_eq⟩

/-- Twice continuous differentiability $w_\lambda' \in C^2([0, r_0])$ of the derivative of the
regular inner ODE solution for $r_0 > 0$ and $v \in C^1([0, r_0])$. -/
theorem contDiffOn_two_innerSolutionDeriv {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    ContDiffOn ℝ 2 (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) := by
  have hud : UniqueDiffOn ℝ (Icc 0 r₀) := uniqueDiffOn_Icc hr₀
  have hv_cont : ContinuousOn v (Icc 0 r₀) := hv.continuousOn
  have hcd2 : ContDiffOn ℝ 2 (innerSolution v r₀ lam) (Icc 0 r₀) :=
    contDiffOn_two_innerSolution hr₀ hv_cont lam
  have hderiv1_eq :
      EqOn (derivWithin (innerSolutionDeriv v r₀ lam) (Icc 0 r₀))
        (fun r ↦ (v r + lam ^ 2) * innerSolution v r₀ lam r) (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolutionDeriv hr₀ hv_cont lam hr).hasDerivWithinAt.derivWithin (hud r hr)
  have hcd_rhs :
      ContDiffOn ℝ 1 (fun r ↦ (v r + lam ^ 2) * innerSolution v r₀ lam r) (Icc 0 r₀) :=
    (hv.add contDiffOn_const).mul (hcd2.of_le (by decide))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun r hr ↦
      (hasDerivAt_innerSolutionDeriv hr₀ hv_cont lam hr).differentiableAt.differentiableWithinAt,
    fun h ↦ False.elim (by norm_num at h), hcd_rhs.congr hderiv1_eq⟩

/-- Three-times continuous differentiability $w_\lambda \in C^3([0, r_0])$ of the regular inner ODE
solution for $r_0 > 0$ and $v \in C^1([0, r_0])$. -/
theorem contDiffOn_three_innerSolution {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    ContDiffOn ℝ 3 (innerSolution v r₀ lam) (Icc 0 r₀) := by
  have hud : UniqueDiffOn ℝ (Icc 0 r₀) := uniqueDiffOn_Icc hr₀
  have hv_cont : ContinuousOn v (Icc 0 r₀) := hv.continuousOn
  have hderiv0_eq :
      EqOn (derivWithin (innerSolution v r₀ lam) (Icc 0 r₀))
        (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolution hr₀ hv_cont lam hr).hasDerivWithinAt.derivWithin (hud r hr)
  have hcd2 : ContDiffOn ℝ 2 (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) :=
    contDiffOn_two_innerSolutionDeriv hr₀ hv lam
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun r hr ↦
      (hasDerivAt_innerSolution hr₀ hv_cont lam hr).differentiableAt.differentiableWithinAt,
    fun h ↦ False.elim (by norm_num at h), hcd2.congr hderiv0_eq⟩

/-- Non-simultaneous vanishing at $r_0$: if $w_\lambda(r_0) = 0$ and $w_\lambda'(r_0) = 0$ for
$r_0 > 0$ and $v \in C^0([0, r_0])$, then `False` (contradicting $w_\lambda'(0) = 1$ by
invertibility of the fundamental matrix propagator). -/
theorem innerSolution_eq_zero_of_end_zero {v : ℝ → ℝ} {r₀ lam : ℝ}
    (_hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀))
    (hw : innerSolution v r₀ lam r₀ = 0) (hw' : innerSolutionDeriv v r₀ lam r₀ = 0) :
    False := by
  have hP := continuous_clampedInnerGen hv lam
  have hinv := TauCeti.linearPropagator_mul_swap hP 0 r₀
  have h11 := congrFun (congrFun hinv 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
  rw [← innerPropagator_def, ← innerSolution_def, ← innerSolutionDeriv_def, hw, hw',
    mul_zero, mul_zero, add_zero] at h11
  exact zero_ne_one h11

/-- Zero-energy boundary parameter $a = \frac{w_0(r_0)}{2} - r_0 w_0'(r_0)$
(Eq. `\eqref{non-vanishingTogether}`). -/
def innerBoundaryA (v : ℝ → ℝ) (r₀ : ℝ) : ℝ :=
  innerSolution v r₀ 0 r₀ / 2 - r₀ * innerSolutionDeriv v r₀ 0 r₀

/-- Unfolding formula for `innerBoundaryA`. -/
theorem innerBoundaryA_def (v : ℝ → ℝ) (r₀ : ℝ) :
    innerBoundaryA v r₀ = innerSolution v r₀ 0 r₀ / 2 - r₀ * innerSolutionDeriv v r₀ 0 r₀ := rfl

/-- Zero-energy boundary parameter $b = \beta w_0(r_0)$ (Eq. `\eqref{non-vanishingTogether}`). -/
def innerBoundaryB (v : ℝ → ℝ) (r₀ β : ℝ) : ℝ :=
  β * innerSolution v r₀ 0 r₀

/-- Unfolding formula for `innerBoundaryB`. -/
theorem innerBoundaryB_def (v : ℝ → ℝ) (r₀ β : ℝ) :
    innerBoundaryB v r₀ β = β * innerSolution v r₀ 0 r₀ := rfl

/-- Non-vanishing of $a^2 + b^2$ for $r_0 > 0$, $\beta > 0$, and $v \in C^0([0, r_0])$
(Eq. `\eqref{non-vanishingTogether}`). -/
theorem innerBoundaryA_sq_add_innerBoundaryB_sq_pos {v : ℝ → ℝ} {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hv : ContinuousOn v (Icc 0 r₀)) :
    0 < innerBoundaryA v r₀ ^ 2 + innerBoundaryB v r₀ β ^ 2 := by
  by_contra hle
  push Not at hle
  have ha : innerBoundaryA v r₀ = 0 := by
    nlinarith [sq_nonneg (innerBoundaryA v r₀), sq_nonneg (innerBoundaryB v r₀ β)]
  have hb : innerBoundaryB v r₀ β = 0 := by
    nlinarith [sq_nonneg (innerBoundaryA v r₀), sq_nonneg (innerBoundaryB v r₀ β)]
  have hw0 : innerSolution v r₀ 0 r₀ = 0 := by
    rw [innerBoundaryB_def, mul_eq_zero] at hb
    exact hb.resolve_left hβ.ne'
  have hw'0 : innerSolutionDeriv v r₀ 0 r₀ = 0 := by
    rw [innerBoundaryA_def, hw0, zero_div, zero_sub, neg_eq_zero, mul_eq_zero] at ha
    exact ha.resolve_left hr₀.ne'
  exact innerSolution_eq_zero_of_end_zero hr₀ hv hw0 hw'0

/-! ### Perturbation Bounds as $\lambda \to 0$ and Square-Well Witness -/

private lemma abs_matrix_entry_le_norm (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  have hle : ‖M i j‖₊ ≤ ∑ l : Fin 2, ‖M i l‖₊ := by
    rw [Fin.sum_univ_two]
    fin_cases j
    · exact le_self_add
    · exact le_add_self
  exact_mod_cast hle.trans
    (Finset.le_sup (f := fun k ↦ ∑ l : Fin 2, ‖M k l‖₊) (Finset.mem_univ i))

private lemma linfty_opNorm_matrix_le_of_entry_le {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j : Fin 2, |M i j| ≤ c) :
    ‖M‖ ≤ 2 * c := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset (Fin 2)).sup fun i ↦ ∑ j : Fin 2, ‖M i j‖₊) ≤
      2 * Real.toNNReal c := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Fin.sum_univ_two, two_mul]
    have h0 : ‖M i 0‖₊ ≤ Real.toNNReal c :=
      NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal c hc] using h i 0)
    have h1 : ‖M i 1‖₊ ≤ Real.toNNReal c :=
      NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal c hc] using h i 1)
    exact add_le_add h0 h1
  have hcoe : ((2 * Real.toNNReal c : NNReal) : ℝ) = 2 * c := by
    simp [Real.coe_toNNReal c hc]
  exact (NNReal.coe_mono hsup).trans_eq hcoe

private lemma continuousOn_innerGenMatrix_prod {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) :
    ContinuousOn (fun x : ℝ × ℝ ↦ innerGenMatrix v x.1 x.2)
      ((univ : Set ℝ) ×ˢ Icc 0 (max r₀ 0)) := by
  rw [max_eq_left hr₀.le]
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (hv.comp continuousOn_snd fun _ hx ↦ (mem_prod.mp hx).2).add
      ((continuous_fst.pow 2).continuousOn)
  · exact continuousOn_const

private lemma exists_innerPropagator_norm_bound {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ K > 0, ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 r₀,
      ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r s‖ ≤ K := by
  have hcont := TauCeti.continuousOn_parametric_linearPropagator_extendIcc
    (U := (univ : Set ℝ)) (le_max_right r₀ 0) (continuousOn_innerGenMatrix_prod hr₀ hv)
  have hcomp : IsCompact ((Icc (-1 : ℝ) 1) ×ˢ ((Icc 0 r₀) ×ˢ (Icc 0 r₀))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn
    (hcont.mono fun x _ ↦ ⟨mem_univ x.1, mem_univ x.2⟩)
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1), fun lam hlam r hr s hs ↦ ?_⟩
  exact (hK₀ (lam, (r, s)) ⟨hlam, ⟨hr, hs⟩⟩).trans (le_max_left K₀ 1)

/-- Quantitative $O(\lambda^2)$ uniform perturbation bound for $w_\lambda(r) - w_0(r)$ and
$w_\lambda'(r) - w_0'(r)$ on $[0, r_0]$ for $\lambda \in [-1, 1]$. -/
theorem exists_innerSolution_sub_zero_bound {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ C > 0, ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc 0 r₀,
      |innerSolution v r₀ lam r - innerSolution v r₀ 0 r| ≤ C * lam ^ 2 ∧
        |innerSolutionDeriv v r₀ lam r - innerSolutionDeriv v r₀ 0 r| ≤ C * lam ^ 2 := by
  obtain ⟨K, hK, hKbound⟩ := exists_innerPropagator_norm_bound hr₀ hv
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0_r : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀.le⟩
  refine ⟨2 * K ^ 2 * r₀, by positivity, fun lam hlam r hr ↦ ?_⟩
  have hduhamel := TauCeti.linearPropagator_sub_linearPropagator
    (continuous_clampedInnerGen hv 0) (continuous_clampedInnerGen hv lam) r 0
  have hint_bound : ∀ s ∈ uIoc (0 : ℝ) r,
      ‖TauCeti.linearPropagator (clampedInnerGen v r₀ 0) r s *
          (clampedInnerGen v r₀ lam s - clampedInnerGen v r₀ 0 s) *
          TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ ≤
        K * (2 * lam ^ 2) * K := by
    intro s hs
    rw [uIoc_of_le hr.1] at hs
    have hs_mem : s ∈ Icc 0 r₀ := ⟨hs.1.le, hs.2.trans hr.2⟩
    have hs_clamp : s ∈ Icc 0 (max r₀ 0) := by rwa [max_eq_left hr₀.le]
    have hdiff_norm : ‖clampedInnerGen v r₀ lam s - clampedInnerGen v r₀ 0 s‖ ≤ 2 * lam ^ 2 := by
      rw [clampedInnerGen, clampedInnerGen,
        TauCeti.extendIcc_of_mem (le_max_right r₀ 0) _ hs_clamp,
        TauCeti.extendIcc_of_mem (le_max_right r₀ 0) _ hs_clamp]
      refine linfty_opNorm_matrix_le_of_entry_le (by positivity) fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [innerGenMatrix, abs_of_nonneg (sq_nonneg lam),
        sq_nonneg lam]
    calc ‖TauCeti.linearPropagator (clampedInnerGen v r₀ 0) r s *
            (clampedInnerGen v r₀ lam s - clampedInnerGen v r₀ 0 s) *
            TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖
        ≤ ‖TauCeti.linearPropagator (clampedInnerGen v r₀ 0) r s *
              (clampedInnerGen v r₀ lam s - clampedInnerGen v r₀ 0 s)‖ *
            ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ := norm_mul_le _ _
      _ ≤ (‖TauCeti.linearPropagator (clampedInnerGen v r₀ 0) r s‖ *
              ‖clampedInnerGen v r₀ lam s - clampedInnerGen v r₀ 0 s‖) *
            ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ (K * (2 * lam ^ 2)) * K := by
          gcongr
          · exact hKbound 0 h0_mem r hr s hs_mem
          · exact hKbound lam hlam s hs_mem 0 h0_r
  have hnorm_le : ‖innerPropagator v r₀ lam r - innerPropagator v r₀ 0 r‖ ≤
      (2 * K ^ 2 * r₀) * lam ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    rw [← hduhamel] at h1
    have habs_r : |r - 0| ≤ r₀ := by
      rw [sub_zero, abs_of_nonneg hr.1]
      exact hr.2
    calc ‖innerPropagator v r₀ lam r - innerPropagator v r₀ 0 r‖
        ≤ K * (2 * lam ^ 2) * K * |r - 0| := h1
      _ ≤ K * (2 * lam ^ 2) * K * r₀ := by gcongr
      _ = (2 * K ^ 2 * r₀) * lam ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · exact (abs_matrix_entry_le_norm
      (innerPropagator v r₀ lam r - innerPropagator v r₀ 0 r) 0 1).trans hnorm_le
  · exact (abs_matrix_entry_le_norm
      (innerPropagator v r₀ lam r - innerPropagator v r₀ 0 r) 1 1).trans hnorm_le

private def innerGenMatrixFDeriv (lam _t : ℝ) : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight !![0, 0; 2 * lam, 0]

private def clampedInnerGenFDeriv (r₀ lam : ℝ) : ℝ → ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.extendIcc 0 (max r₀ 0) (le_max_right r₀ 0) (innerGenMatrixFDeriv lam)

private lemma continuousOn_innerGenMatrixFDeriv_prod (r₀ : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ ↦ innerGenMatrixFDeriv x.1 x.2)
      ((univ : Set ℝ) ×ˢ Icc 0 (max r₀ 0)) := by
  let C₀ : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  have hfun : (fun x : ℝ × ℝ ↦ innerGenMatrixFDeriv x.1 x.2) =
      fun x : ℝ × ℝ ↦ (2 * x.1) • C₀ := by
    funext x
    refine ContinuousLinearMap.ext fun w ↦ Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [innerGenMatrixFDeriv, C₀]; ring
  rw [hfun]
  exact ((continuous_const.mul continuous_fst).smul continuous_const).continuousOn

private lemma hasFDerivAt_innerPropagator {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam r : ℝ) :
    HasFDerivAt (fun l ↦ innerPropagator v r₀ l r)
      (TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
        (clampedInnerGenFDeriv r₀) lam r 0) lam := by
  refine TauCeti.hasFDerivAt_linearPropagator
    (M := clampedInnerGen v r₀) (DM := clampedInnerGenFDeriv r₀) isOpen_univ
    (TauCeti.continuousOn_extendIcc_prod (le_max_right r₀ 0)
      (continuousOn_innerGenMatrix_prod hr₀ hv))
    (TauCeti.continuousOn_extendIcc_prod (le_max_right r₀ 0)
      (continuousOn_innerGenMatrixFDeriv_prod r₀))
    (fun q _ t ↦ TauCeti.hasFDerivAt_extendIcc (le_max_right r₀ 0) (fun s _ ↦ ?_) t)
    (mem_univ lam) r 0
  have hfun : (fun l : ℝ ↦ innerGenMatrix v l s) =
      fun l : ℝ ↦ !![0, 1; v s, 0] + (l ^ 2) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext l i j
    fin_cases i <;> fin_cases j <;> simp [innerGenMatrix]
  rw [hfun]
  have h1 := (hasDerivAt_pow 2 q).hasFDerivAt.smul_const
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  have h2 : (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * q ^ (2 - 1))).smulRight
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = innerGenMatrixFDeriv q s := by
    refine ContinuousLinearMap.ext fun w ↦ Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [innerGenMatrixFDeriv]
  exact (h1.congr_fderiv h2).const_add _

private lemma norm_clampedInnerGenFDeriv_le {r₀ lam s : ℝ} (hs : s ∈ Icc 0 r₀) :
    ‖clampedInnerGenFDeriv r₀ lam s 1‖ ≤ 4 * |lam| := by
  have hs_clamp : s ∈ Icc 0 (max r₀ 0) := by rwa [max_eq_left (hs.1.trans hs.2)]
  rw [clampedInnerGenFDeriv, TauCeti.extendIcc_of_mem (le_max_right r₀ 0) _ hs_clamp]
  have hle := linfty_opNorm_matrix_le_of_entry_le (M := innerGenMatrixFDeriv lam s 1)
    (c := 2 * |lam|) (by positivity) fun i j ↦ ?_
  · linarith
  · fin_cases i <;> fin_cases j <;> simp [innerGenMatrixFDeriv, abs_mul]

private lemma norm_linearPropagatorFDeriv_integrand_le {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) {K : ℝ} (hK : 0 ≤ K)
    (hKbound : ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 r₀,
      ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r s‖ ≤ K)
    {lam : ℝ} (hlam : lam ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ uIoc (0 : ℝ) r₀) :
    ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r₀ s *
        clampedInnerGenFDeriv r₀ lam s 1 *
        TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ ≤
      K * (4 * |lam|) * K := by
  have h0_r : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀.le⟩
  have hr₀_r : r₀ ∈ Icc 0 r₀ := ⟨hr₀.le, le_rfl⟩
  rw [uIoc_of_le hr₀.le] at hs
  have hs_mem : s ∈ Icc 0 r₀ := ⟨hs.1.le, hs.2⟩
  have h1 : ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r₀ s‖ ≤ K :=
    hKbound lam hlam r₀ hr₀_r s hs_mem
  have h2 : ‖clampedInnerGenFDeriv r₀ lam s 1‖ ≤ 4 * |lam| :=
    norm_clampedInnerGenFDeriv_le hs_mem
  have h3 : ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ ≤ K :=
    hKbound lam hlam s hs_mem 0 h0_r
  calc ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r₀ s *
          clampedInnerGenFDeriv r₀ lam s 1 *
          TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖
      ≤ ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r₀ s *
            clampedInnerGenFDeriv r₀ lam s 1‖ *
          ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ := norm_mul_le _ _
    _ ≤ (‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r₀ s‖ *
            ‖clampedInnerGenFDeriv r₀ lam s 1‖) *
          ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) s 0‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (K * (4 * |lam|)) * K :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hK) h3 (norm_nonneg _) (by positivity)

private lemma norm_linearPropagatorFDeriv_end_le {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {K : ℝ} (hK : 0 ≤ K)
    (hKbound : ∀ lam ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 r₀,
      ‖TauCeti.linearPropagator (clampedInnerGen v r₀ lam) r s‖ ≤ K)
    {lam : ℝ} (hlam : lam ∈ Icc (-1 : ℝ) 1) :
    ‖TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
      (clampedInnerGenFDeriv r₀) lam r₀ 0 1‖ ≤ (4 * K ^ 2 * r₀) * |lam| := by
  have hF_eq := TauCeti.linearPropagatorFDeriv_apply
    (M := clampedInnerGen v r₀) (DM := clampedInnerGenFDeriv r₀)
    (continuous_clampedInnerGen hv lam)
    ((TauCeti.continuousOn_extendIcc_prod (le_max_right r₀ 0)
      (continuousOn_innerGenMatrixFDeriv_prod r₀)).comp_continuous
      (continuous_const.prodMk continuous_id) fun s ↦ ⟨mem_univ lam, trivial⟩)
    r₀ 0 1
  have h1 : ‖(TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
      (clampedInnerGenFDeriv r₀) lam r₀ 0) 1‖ ≤ K * (4 * |lam|) * K * |r₀ - 0| :=
    (congrArg norm hF_eq).trans_le
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ norm_linearPropagatorFDeriv_integrand_le hr₀ hK hKbound hlam hs))
  rw [sub_zero, abs_of_pos hr₀] at h1
  exact h1.trans_eq (show K * (4 * |lam|) * K * r₀ = (4 * K ^ 2 * r₀) * |lam| by ring)

/-- Differentiability in $\lambda$ and quantitative $O(|\lambda|)$ derivative bounds for
$\lambda \mapsto w_\lambda(r_0)$ and $\lambda \mapsto w_\lambda'(r_0)$ on $[-1, 1]$. -/
theorem exists_deriv_innerSolution_end_bound {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ C > 0, ∀ lam ∈ Icc (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun l ↦ innerSolution v r₀ l r₀) lam ∧
        DifferentiableAt ℝ (fun l ↦ innerSolutionDeriv v r₀ l r₀) lam ∧
        |deriv (fun l ↦ innerSolution v r₀ l r₀) lam| ≤ C * |lam| ∧
        |deriv (fun l ↦ innerSolutionDeriv v r₀ l r₀) lam| ≤ C * |lam| := by
  obtain ⟨K, hK, hKbound⟩ := exists_innerPropagator_norm_bound hr₀ hv
  refine ⟨4 * K ^ 2 * r₀, by positivity, fun lam hlam ↦ ?_⟩
  have hderiv_mat : HasDerivAt (fun l ↦ innerPropagator v r₀ l r₀)
      (TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
        (clampedInnerGenFDeriv r₀) lam r₀ 0 1) lam :=
    (hasFDerivAt_innerPropagator hr₀ hv lam r₀).hasDerivAt
  have hd_sol : HasDerivAt (fun l ↦ innerSolution v r₀ l r₀)
      ((TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
        (clampedInnerGenFDeriv r₀) lam r₀ 0 1) 0 1) lam :=
    hasDerivAt_matrix_entry hderiv_mat 0 1
  have hd_sol' : HasDerivAt (fun l ↦ innerSolutionDeriv v r₀ l r₀)
      ((TauCeti.linearPropagatorFDeriv (clampedInnerGen v r₀)
        (clampedInnerGenFDeriv r₀) lam r₀ 0 1) 1 1) lam :=
    hasDerivAt_matrix_entry hderiv_mat 1 1
  have hnorm_le := norm_linearPropagatorFDeriv_end_le hr₀ hv hK.le hKbound hlam
  refine ⟨hd_sol.differentiableAt, hd_sol'.differentiableAt, ?_, ?_⟩
  · rw [hd_sol.deriv]
    exact (abs_matrix_entry_le_norm _ 0 1).trans hnorm_le
  · rw [hd_sol'.deriv]
    exact (abs_matrix_entry_le_norm _ 1 1).trans hnorm_le

/-- Explicit square-well inner solution at resonance $\lambda = \lambda_0$: for
$v \equiv -\lambda_0^2$, $w_{\lambda_0}(r) = r$. -/
theorem square_well_innerSolution_eq (r₀ lam₀ r : ℝ) :
    innerSolution (fun _ ↦ -lam₀ ^ 2) r₀ lam₀ r = r := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hclamp : clampedInnerGen (fun _ ↦ -lam₀ ^ 2) r₀ lam₀ = fun _ ↦ A := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [clampedInnerGen, innerGenMatrix, A]
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ !![1, t; 0, 1]
  have hY0 : Y 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hYd : ∀ t : ℝ, HasDerivAt Y (A * Y t) t := by
    intro t
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [Y, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (1 : ℝ)
    · simpa [Y, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_id' t
    · simpa [Y, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℝ)
    · simpa [Y, A, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (1 : ℝ)
  have hprop := TauCeti.eq_linearPropagator_mul (p := fun _ ↦ A) continuous_const hYd r 0
  rw [hY0, mul_one] at hprop
  rw [innerSolution_def, innerPropagator, hclamp, ← hprop]
  simp [Y]

/-- Explicit square-well inner solution below threshold $0 < \lambda < \lambda_0$: for
$v \equiv -\lambda_0^2$,
$w_\lambda(r) = \frac{\sin(\sqrt{\lambda_0^2 - \lambda^2}\,r)}{\sqrt{\lambda_0^2 - \lambda^2}}$. -/
theorem square_well_innerSolution_lt {lam₀ lam : ℝ} (hlam : 0 < lam) (hlt : lam < lam₀)
    (r₀ r : ℝ) :
    innerSolution (fun _ ↦ -lam₀ ^ 2) r₀ lam r =
      Real.sin (Real.sqrt (lam₀ ^ 2 - lam ^ 2) * r) / Real.sqrt (lam₀ ^ 2 - lam ^ 2) := by
  set ω : ℝ := Real.sqrt (lam₀ ^ 2 - lam ^ 2)
  have hdiff_pos : 0 < lam₀ ^ 2 - lam ^ 2 := by nlinarith
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdiff_pos
  have hω_sq : ω ^ 2 = lam₀ ^ 2 - lam ^ 2 := Real.sq_sqrt hdiff_pos.le
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -(ω ^ 2), 0]
  have hclamp : clampedInnerGen (fun _ ↦ -lam₀ ^ 2) r₀ lam = fun _ ↦ A := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [clampedInnerGen, innerGenMatrix, A, hω_sq]; ring
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![Real.cos (ω * t), Real.sin (ω * t) / ω; -ω * Real.sin (ω * t), Real.cos (ω * t)]
  have hY0 : Y 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hYd : ∀ t : ℝ, HasDerivAt Y (A * Y t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      refine ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv ?_
      ring
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      refine ((Real.hasDerivAt_sin (ω * t)).comp t hlin).congr_deriv ?_
      ring
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine hcos.congr_deriv ?_
      simp [Y, A, Matrix.mul_apply, Fin.sum_univ_two]
    · refine (hsin.div_const ω).congr_deriv ?_
      simp [Y, A, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hω_pos.ne']
    · refine (hsin.const_mul (-ω)).congr_deriv ?_
      simp [Y, A, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · refine hcos.congr_deriv ?_
      simp [Y, A, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hω_pos.ne']
  have hprop := TauCeti.eq_linearPropagator_mul (p := fun _ ↦ A) continuous_const hYd r 0
  rw [hY0, mul_one] at hprop
  rw [innerSolution_def, innerPropagator, hclamp, ← hprop]
  simp [Y, ω]

/-! ### $C^1$ Matching at $r = r_0$, Determinant Equation, and Quantization Remainder -/

/-- Homogeneous $2 \times 2$ linear matching system enforcing $C^1$ continuity at $r = r_0$
between the inner radial mode $A w_\lambda(r)$ and the decaying exterior mode
$B \sqrt{r}\,K_{i\beta}(\lambda r)$ (Eq. `\eqref{eq:linearSystem}`). -/
def matchingLinearSystem (v : ℝ → ℝ) (r₀ β lam A B : ℝ) : Prop :=
  innerSolution v r₀ lam r₀ * A - Real.sqrt r₀ * besselKImag β (lam * r₀) * B = 0 ∧
    innerSolutionDeriv v r₀ lam r₀ * A -
      (1 / (2 * Real.sqrt r₀) * besselKImag β (lam * r₀) +
        lam * Real.sqrt r₀ * deriv (besselKImag β) (lam * r₀)) * B = 0

/-- Characterization of `matchingLinearSystem`. -/
theorem matchingLinearSystem_iff (v : ℝ → ℝ) (r₀ β lam A B : ℝ) :
    matchingLinearSystem v r₀ β lam A B ↔
      innerSolution v r₀ lam r₀ * A - Real.sqrt r₀ * besselKImag β (lam * r₀) * B = 0 ∧
        innerSolutionDeriv v r₀ lam r₀ * A -
          (1 / (2 * Real.sqrt r₀) * besselKImag β (lam * r₀) +
            lam * Real.sqrt r₀ * deriv (besselKImag β) (lam * r₀)) * B = 0 :=
  Iff.rfl

/-- Secular determinant left-hand side
$\big(\frac{w_\lambda(r_0)}{2} - r_0 w_\lambda'(r_0)\big) K_{i\beta}(\lambda r_0) +
\lambda r_0 w_\lambda(r_0) K_{i\beta}'(\lambda r_0)$ whose vanishing is necessary and sufficient for
a nontrivial solution $(A, B) \neq (0, 0)$ to `matchingLinearSystem`
(Eq. `\eqref{eq:vanishingDeterminant}`). -/
def vanishingDeterminantLHS (v : ℝ → ℝ) (r₀ β lam : ℝ) : ℝ :=
  (innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
      besselKImag β (lam * r₀) +
    lam * r₀ * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀)

/-- Unfolding formula for `vanishingDeterminantLHS`. -/
theorem vanishingDeterminantLHS_def (v : ℝ → ℝ) (r₀ β lam : ℝ) :
    vanishingDeterminantLHS v r₀ β lam =
      (innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
          besselKImag β (lam * r₀) +
        lam * r₀ * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀) := rfl

/-- Explicit inner amplitude $A$ determined by a given exterior normalization constant $B$ when
`vanishingDeterminantLHS v r₀ β lam = 0`, splitting according to whether $w_\lambda(r_0) \neq 0$
or $w_\lambda(r_0) = 0$. -/
def matching_branchA (v : ℝ → ℝ) (r₀ β lam B : ℝ) : ℝ :=
  if innerSolution v r₀ lam r₀ ≠ 0 then
    Real.sqrt r₀ / innerSolution v r₀ lam r₀ * besselKImag β (lam * r₀) * B
  else
    (besselKImag β (lam * r₀) +
        2 * lam * r₀ * deriv (besselKImag β) (lam * r₀)) /
      (2 * Real.sqrt r₀ * innerSolutionDeriv v r₀ lam r₀) * B

/-- Unfolding formula for `matching_branchA`. -/
theorem matching_branchA_def (v : ℝ → ℝ) (r₀ β lam B : ℝ) :
    matching_branchA v r₀ β lam B =
      if innerSolution v r₀ lam r₀ ≠ 0 then
        Real.sqrt r₀ / innerSolution v r₀ lam r₀ * besselKImag β (lam * r₀) * B
      else
        (besselKImag β (lam * r₀) +
            2 * lam * r₀ * deriv (besselKImag β) (lam * r₀)) /
          (2 * Real.sqrt r₀ * innerSolutionDeriv v r₀ lam r₀) * B := rfl

/-- Sufficiency of the vanishing determinant condition: when $r_0 > 0$, $v \in C^0([0, r_0])$, and
`vanishingDeterminantLHS v r₀ β lam = 0`, the pair `(matching_branchA v r₀ β lam B, B)` solves
`matchingLinearSystem v r₀ β lam` for every $B \in \mathbb{R}$. -/
theorem matchingLinearSystem_of_vanishingDeterminant {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (β lam B : ℝ)
    (hdet : vanishingDeterminantLHS v r₀ β lam = 0) :
    matchingLinearSystem v r₀ β lam (matching_branchA v r₀ β lam B) B := by
  have hs_pos : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  have hs_ne : Real.sqrt r₀ ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt r₀ ^ 2 = r₀ := Real.sq_sqrt hr₀.le
  by_cases hw : innerSolution v r₀ lam r₀ ≠ 0
  · simp only [matchingLinearSystem, matching_branchA]
    split_ifs
    refine ⟨?_, ?_⟩
    · field_simp [hw]
      ring
    · have hdet' : (innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
          besselKImag β (lam * r₀) +
          lam * r₀ * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀) = 0 :=
        hdet
      field_simp [hw, hs_ne]
      linear_combination
        2 * innerSolutionDeriv v r₀ lam r₀ * besselKImag β (lam * r₀) * B * hs_sq -
        2 * B * lam * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀) * hs_sq -
        2 * B * hdet'
  · push Not at hw
    have hw' : innerSolutionDeriv v r₀ lam r₀ ≠ 0 :=
      fun h0 ↦ innerSolution_eq_zero_of_end_zero hr₀ hv hw h0
    have hK : besselKImag β (lam * r₀) = 0 := by
      have hdet' := hdet
      rw [vanishingDeterminantLHS_def, hw] at hdet'
      simp only [zero_div, zero_sub, mul_zero, zero_mul, add_zero, neg_mul, neg_eq_zero,
        mul_eq_zero] at hdet'
      exact hdet'.resolve_left (not_or.mpr ⟨hr₀.ne', hw'⟩)
    simp only [matchingLinearSystem, matching_branchA]
    split_ifs with hne
    · exact False.elim (hne hw)
    · rw [hw, hK]
      refine ⟨by ring, ?_⟩
      field_simp [hs_ne, hw']
      linear_combination -2 * lam * deriv (besselKImag β) (lam * r₀) * B * hs_sq

/-- Necessity of the vanishing determinant condition: any nontrivial solution $(A, B) \neq (0, 0)$
of `matchingLinearSystem v r₀ β lam A B` for $r_0 > 0$ and $v \in C^0([0, r_0])$ satisfies
`vanishingDeterminantLHS v r₀ β lam = 0`. -/
theorem vanishingDeterminant_eq_zero_of_matchingLinearSystem {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam A B : ℝ}
    (hsys : matchingLinearSystem v r₀ β lam A B) (hAB : A ≠ 0 ∨ B ≠ 0) :
    vanishingDeterminantLHS v r₀ β lam = 0 := by
  have hs_pos : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  have hs_ne : Real.sqrt r₀ ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt r₀ ^ 2 = r₀ := Real.sq_sqrt hr₀.le
  obtain ⟨h1, h2⟩ := hsys
  by_cases hB : B = 0
  · subst hB
    have hA : A ≠ 0 := hAB.resolve_right (not_not.mpr rfl)
    simp only [mul_zero, sub_zero, mul_eq_zero] at h1 h2
    exact False.elim (innerSolution_eq_zero_of_end_zero hr₀ hv
      (h1.resolve_right hA) (h2.resolve_right hA))
  · have hmul : B * vanishingDeterminantLHS v r₀ β lam = 0 := by
      have h1' : innerSolution v r₀ lam r₀ * A = Real.sqrt r₀ * besselKImag β (lam * r₀) * B :=
        sub_eq_zero.mp h1
      have h2' : innerSolutionDeriv v r₀ lam r₀ * A =
          (1 / (2 * Real.sqrt r₀) * besselKImag β (lam * r₀) +
            lam * Real.sqrt r₀ * deriv (besselKImag β) (lam * r₀)) * B :=
        sub_eq_zero.mp h2
      have hcross : Real.sqrt r₀ * innerSolutionDeriv v r₀ lam r₀ *
          (Real.sqrt r₀ * besselKImag β (lam * r₀) * B) =
          Real.sqrt r₀ * innerSolution v r₀ lam r₀ *
            ((1 / (2 * Real.sqrt r₀) * besselKImag β (lam * r₀) +
              lam * Real.sqrt r₀ * deriv (besselKImag β) (lam * r₀)) * B) := by
        rw [← h1', ← h2']
        ring
      rw [vanishingDeterminantLHS_def]
      field_simp [hs_ne] at hcross
      linear_combination -(1 / 2 : ℝ) * B * hcross +
        (B * innerSolutionDeriv v r₀ lam r₀ * besselKImag β (lam * r₀) -
          B * lam * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀)) * hs_sq
    exact (mul_eq_zero.mp hmul).resolve_left hB

/-- Asymptotic quantization remainder $F_{r_0}(\lambda)$ defined so that
`vanishingDeterminantLHS v r₀ β lam = 0` holds if and only if
$-a \sin(\vartheta_\beta - \beta \log(\lambda r_0 / 2)) +
b \cos(\vartheta_\beta - \beta \log(\lambda r_0 / 2)) = F_{r_0}(\lambda)$
(Eq. `\eqref{eq:toBeSolved}`). -/
def quantizationRemainder (v : ℝ → ℝ) (r₀ β lam : ℝ) : ℝ :=
  let a_lam : ℝ := innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀
  let a₀ : ℝ := innerBoundaryA v r₀
  let w_lam : ℝ := innerSolution v r₀ lam r₀
  let w₀ : ℝ := innerSolution v r₀ 0 r₀
  let φ : ℝ := β * Real.log (lam * r₀ / 2) - efimovGammaPhase β
  let c₁ : ℝ := Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  (-(a_lam - a₀) * Real.sin φ - β * (w_lam - w₀) * Real.cos φ +
    (a_lam * besselKImagSmallArgRem β (lam * r₀) +
      w_lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)) / c₁)

/-- Unfolding formula for `quantizationRemainder`. -/
theorem quantizationRemainder_def (v : ℝ → ℝ) (r₀ β lam : ℝ) :
    quantizationRemainder v r₀ β lam =
      let a_lam : ℝ := innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀
      let a₀ : ℝ := innerBoundaryA v r₀
      let w_lam : ℝ := innerSolution v r₀ lam r₀
      let w₀ : ℝ := innerSolution v r₀ 0 r₀
      let φ : ℝ := β * Real.log (lam * r₀ / 2) - efimovGammaPhase β
      let c₁ : ℝ := Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
      (-(a_lam - a₀) * Real.sin φ - β * (w_lam - w₀) * Real.cos φ +
        (a_lam * besselKImagSmallArgRem β (lam * r₀) +
          w_lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)) / c₁) := rfl

private lemma beta_mul_sqrt_pi_div_beta_sinh' {β : ℝ} (hβ : 0 < β) :
    β * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) =
      Real.sqrt (Real.pi * β / Real.sinh (Real.pi * β)) := by
  have hsinh : 0 < Real.sinh (Real.pi * β) := (Real.sinh_pos_iff).mpr (mul_pos Real.pi_pos hβ)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ β * Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))),
    Real.sqrt_inj (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hβ.ne', hsinh.ne']

/-- Exact equivalence between the secular determinant equation `\eqref{eq:vanishingDeterminant}`
and the asymptotic quantization equation `\eqref{eq:toBeSolved}` for all $\beta > 0$, $r_0 > 0$,
and $\lambda > 0$. -/
theorem vanishingDeterminantLHS_eq_zero_iff {v : ℝ → ℝ} {r₀ β lam : ℝ}
    (hβ : 0 < β) (_hr₀ : 0 < r₀) (_hlam : 0 < lam) :
    vanishingDeterminantLHS v r₀ β lam = 0 ↔
      -innerBoundaryA v r₀ * Real.sin (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) +
        innerBoundaryB v r₀ β * Real.cos (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) =
        quantizationRemainder v r₀ β lam := by
  have hsinh : 0 < Real.sinh (Real.pi * β) := (Real.sinh_pos_iff).mpr (mul_pos Real.pi_pos hβ)
  set c₁ : ℝ := Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  set φ : ℝ := β * Real.log (lam * r₀ / 2) - efimovGammaPhase β
  have harg : efimovGammaPhase β - β * Real.log (lam * r₀ / 2) = -φ := by
    dsimp [φ]
    ring
  have hsin : Real.sin (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) = -Real.sin φ := by
    rw [harg, Real.sin_neg]
  have hcos : Real.cos (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) = Real.cos φ := by
    rw [harg, Real.cos_neg]
  have hK : besselKImag β (lam * r₀) =
      besselKImagSmallArgRem β (lam * r₀) - c₁ * Real.sin φ := by
    simp only [besselKImagSmallArgRem_def, c₁, φ]
    ring
  have hzK' : lam * r₀ * deriv (besselKImag β) (lam * r₀) =
      mulDerivBesselKImagSmallArgRem β (lam * r₀) - β * c₁ * Real.cos φ := by
    simp only [mulDerivBesselKImagSmallArgRem_def, c₁, φ, beta_mul_sqrt_pi_div_beta_sinh' hβ]
    ring
  have hrem_eq : quantizationRemainder v r₀ β lam =
      -(innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀ -
          innerBoundaryA v r₀) * Real.sin φ -
        β * (innerSolution v r₀ lam r₀ - innerSolution v r₀ 0 r₀) * Real.cos φ +
        ((innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
            besselKImagSmallArgRem β (lam * r₀) +
          innerSolution v r₀ lam r₀ * mulDerivBesselKImagSmallArgRem β (lam * r₀)) / c₁ := rfl
  have hdet_eq : vanishingDeterminantLHS v r₀ β lam =
      -c₁ * (-innerBoundaryA v r₀ * Real.sin (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) +
        innerBoundaryB v r₀ β * Real.cos (efimovGammaPhase β - β * Real.log (lam * r₀ / 2)) -
        quantizationRemainder v r₀ β lam) := by
    rw [vanishingDeterminantLHS_def, hrem_eq, innerBoundaryB_def, hsin, hcos]
    have hmul : lam * r₀ * innerSolution v r₀ lam r₀ * deriv (besselKImag β) (lam * r₀) =
        innerSolution v r₀ lam r₀ * (lam * r₀ * deriv (besselKImag β) (lam * r₀)) := by
      ring
    rw [hmul, hK, hzK']
    field_simp [hc₁.ne']
    ring
  rw [hdet_eq, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hc₁.ne'), sub_eq_zero]

/-- Quantitative $O(\lambda)$ bound $|F_{r_0}(\lambda)| \le C \lambda$ on $(0, \delta]$ for
$r_0 > 0$, $\beta > 0$, and $v \in C^0([0, r_0])$. -/
theorem exists_quantizationRemainder_bound {v : ℝ → ℝ} {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ δ > 0, ∃ C > 0, ∀ lam ∈ Ioc 0 δ, |quantizationRemainder v r₀ β lam| ≤ C * lam := by
  obtain ⟨Cw, hCw, hw_bound⟩ := exists_innerSolution_sub_zero_bound hr₀ hv
  have hsinh : 0 < Real.sinh (Real.pi * β) := (Real.sinh_pos_iff).mpr (mul_pos Real.pi_pos hβ)
  set c₁ : ℝ := Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := min 1 r₀⁻¹
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hr₀)
  have hr₀_mem : r₀ ∈ Icc 0 r₀ := ⟨hr₀.le, le_rfl⟩
  set w₀ : ℝ := innerSolution v r₀ 0 r₀
  set w'₀ : ℝ := innerSolutionDeriv v r₀ 0 r₀
  set a₀ : ℝ := innerBoundaryA v r₀
  set Ma : ℝ := |a₀| + (1 / 2 + r₀) * Cw
  set Mw : ℝ := |w₀| + Cw
  set C : ℝ := (1 / 2 + r₀) * Cw + β * Cw + (Ma * (2 * r₀ / β) + Mw * (2 * r₀)) / c₁
  refine ⟨δ, hδ, C, by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam.1
  have hlam_le1 : lam ≤ 1 := hlam.2.trans (min_le_left 1 r₀⁻¹)
  have hlam_Icc : lam ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hlam_le1⟩
  have hlam_sq_le : lam ^ 2 ≤ lam := by nlinarith
  have hz_pos : 0 < lam * r₀ := mul_pos hlam_pos hr₀
  have hz_le1 : lam * r₀ ≤ 1 := by
    calc lam * r₀ ≤ r₀⁻¹ * r₀ :=
          mul_le_mul_of_nonneg_right (hlam.2.trans (min_le_right 1 r₀⁻¹)) hr₀.le
      _ = 1 := inv_mul_cancel₀ hr₀.ne'
  have hz_Ioc : lam * r₀ ∈ Ioc 0 1 := ⟨hz_pos, hz_le1⟩
  obtain ⟨hw_sub, hw'_sub⟩ := hw_bound lam hlam_Icc r₀ hr₀_mem
  set a_lam : ℝ := innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀
  set w_lam : ℝ := innerSolution v r₀ lam r₀
  set φ : ℝ := β * Real.log (lam * r₀ / 2) - efimovGammaPhase β
  have ha_sub : |a_lam - a₀| ≤ (1 / 2 + r₀) * Cw * lam ^ 2 := by
    have hsplit : a_lam - a₀ = (w_lam - w₀) / 2 - r₀ * (innerSolutionDeriv v r₀ lam r₀ - w'₀) := by
      dsimp [a_lam, a₀, innerBoundaryA, w_lam, w₀, w'₀]
      ring
    rw [hsplit]
    calc |(w_lam - w₀) / 2 - r₀ * (innerSolutionDeriv v r₀ lam r₀ - w'₀)|
        ≤ |(w_lam - w₀) / 2| + |r₀ * (innerSolutionDeriv v r₀ lam r₀ - w'₀)| := abs_sub _ _
      _ = |w_lam - w₀| / 2 + r₀ * |innerSolutionDeriv v r₀ lam r₀ - w'₀| := by
          rw [abs_div, abs_two, abs_mul, abs_of_pos hr₀]
      _ ≤ (Cw * lam ^ 2) / 2 + r₀ * (Cw * lam ^ 2) := by gcongr
      _ = (1 / 2 + r₀) * Cw * lam ^ 2 := by ring
  have ha_le : |a_lam| ≤ Ma := by
    have htri := abs_sub_abs_le_abs_sub a_lam a₀
    have h2 : (1 / 2 + r₀) * Cw * lam ^ 2 ≤ (1 / 2 + r₀) * Cw := by
      calc (1 / 2 + r₀) * Cw * lam ^ 2 ≤ (1 / 2 + r₀) * Cw * 1 := by gcongr; nlinarith
        _ = (1 / 2 + r₀) * Cw := mul_one _
    dsimp [Ma]
    linarith
  have hw_le : |w_lam| ≤ Mw := by
    have htri := abs_sub_abs_le_abs_sub w_lam w₀
    have h2 : Cw * lam ^ 2 ≤ Cw := by
      calc Cw * lam ^ 2 ≤ Cw * 1 := by gcongr; nlinarith
        _ = Cw := mul_one _
    dsimp [Mw]
    linarith
  have hRK := abs_besselKImagSmallArgRem_le hβ hz_Ioc
  have hRK' := abs_mulDerivBesselKImagSmallArgRem_le hβ hz_Ioc
  have ht1 : |-(a_lam - a₀) * Real.sin φ| ≤ (1 / 2 + r₀) * Cw * lam := by
    rw [abs_mul, abs_neg]
    calc |a_lam - a₀| * |Real.sin φ|
        ≤ ((1 / 2 + r₀) * Cw * lam ^ 2) * 1 :=
          mul_le_mul ha_sub (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ ≤ ((1 / 2 + r₀) * Cw * lam) * 1 := by gcongr
      _ = (1 / 2 + r₀) * Cw * lam := mul_one _
  have ht2 : |β * (w_lam - w₀) * Real.cos φ| ≤ β * Cw * lam := by
    rw [abs_mul, abs_mul, abs_of_pos hβ]
    calc β * |w_lam - w₀| * |Real.cos φ|
        ≤ β * (Cw * lam ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_sub hβ.le)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ ≤ β * (Cw * lam) * 1 := by gcongr
      _ = β * Cw * lam := by ring
  have ht3 : |(a_lam * besselKImagSmallArgRem β (lam * r₀) +
      w_lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)) / c₁| ≤
      ((Ma * (2 * r₀ / β) + Mw * (2 * r₀)) / c₁) * lam := by
    rw [abs_div, abs_of_pos hc₁, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc₁.le
    calc |a_lam * besselKImagSmallArgRem β (lam * r₀) +
            w_lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)|
        ≤ |a_lam * besselKImagSmallArgRem β (lam * r₀)| +
            |w_lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)| := abs_add_le _ _
      _ = |a_lam| * |besselKImagSmallArgRem β (lam * r₀)| +
            |w_lam| * |mulDerivBesselKImagSmallArgRem β (lam * r₀)| := by
          rw [abs_mul, abs_mul]
      _ ≤ Ma * ((2 / β) * (lam * r₀)) + Mw * (2 * (lam * r₀)) := by
          gcongr
      _ = (Ma * (2 * r₀ / β) + Mw * (2 * r₀)) * lam := by ring
  rw [quantizationRemainder_def]
  dsimp only [a_lam, a₀, w_lam, w₀, φ, c₁] at ht1 ht2 ht3 ⊢
  calc |-(innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀ -
            innerBoundaryA v r₀) * Real.sin (β * Real.log (lam * r₀ / 2) - efimovGammaPhase β) -
          β * (innerSolution v r₀ lam r₀ - innerSolution v r₀ 0 r₀) *
            Real.cos (β * Real.log (lam * r₀ / 2) - efimovGammaPhase β) +
          ((innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
              besselKImagSmallArgRem β (lam * r₀) +
            innerSolution v r₀ lam r₀ * mulDerivBesselKImagSmallArgRem β (lam * r₀)) /
            Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))|
      ≤ |-(innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀ -
            innerBoundaryA v r₀) * Real.sin (β * Real.log (lam * r₀ / 2) - efimovGammaPhase β)| +
          |β * (innerSolution v r₀ lam r₀ - innerSolution v r₀ 0 r₀) *
            Real.cos (β * Real.log (lam * r₀ / 2) - efimovGammaPhase β)| +
          |((innerSolution v r₀ lam r₀ / 2 - r₀ * innerSolutionDeriv v r₀ lam r₀) *
              besselKImagSmallArgRem β (lam * r₀) +
            innerSolution v r₀ lam r₀ * mulDerivBesselKImagSmallArgRem β (lam * r₀)) /
            Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (1 / 2 + r₀) * Cw * lam + β * Cw * lam +
          ((Ma * (2 * r₀ / β) + Mw * (2 * r₀)) / c₁) * lam := by linarith
    _ = C * lam := by dsimp [C]; ring

/-- Vanishing of the asymptotic quantization remainder $F_{r_0}(\lambda) \to 0$ as
$\lambda \to 0^+$ (Eq. line 840). -/
theorem tendsto_quantizationRemainder_nhdsGT_zero {v : ℝ → ℝ} {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hv : ContinuousOn v (Icc 0 r₀)) :
    Tendsto (quantizationRemainder v r₀ β) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, C, _, hbound⟩ := exists_quantizationRemainder_bound hr₀ hβ hv
  have hlim : Tendsto (fun lam : ℝ ↦ C * lam) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ C * lam) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT hδ] with lam hlam
  rw [Real.norm_eq_abs]
  exact hbound lam hlam

/-- Differentiability of $F_{r_0}(\lambda)$ and uniform $O(1)$ derivative bound
$|F_{r_0}'(\lambda)| \le C$ on $(0, \delta]$. -/
theorem exists_deriv_quantizationRemainder_bound {v : ℝ → ℝ} {r₀ β : ℝ}
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hv : ContinuousOn v (Icc 0 r₀)) :
    ∃ δ > 0, ∃ C > 0, ∀ lam ∈ Ioc 0 δ,
      DifferentiableAt ℝ (quantizationRemainder v r₀ β) lam ∧
        |deriv (quantizationRemainder v r₀ β) lam| ≤ C := by
  obtain ⟨Cw, hCw, hw_bound⟩ := exists_innerSolution_sub_zero_bound hr₀ hv
  obtain ⟨Cd, hCd, hd_bound⟩ := exists_deriv_innerSolution_end_bound hr₀ hv
  have hsinh : 0 < Real.sinh (Real.pi * β) := (Real.sinh_pos_iff).mpr (mul_pos Real.pi_pos hβ)
  set c₁ : ℝ := Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β)))
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := min 1 r₀⁻¹
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hr₀)
  have hr₀_mem : r₀ ∈ Icc 0 r₀ := ⟨hr₀.le, le_rfl⟩
  set w₀ : ℝ := innerSolution v r₀ 0 r₀
  set a₀ : ℝ := innerBoundaryA v r₀
  set Ma : ℝ := |a₀| + (1 / 2 + r₀) * Cw
  set Mw : ℝ := |w₀| + Cw
  set Mda : ℝ := (1 / 2 + r₀) * Cd
  set CK' : ℝ := 2 / β + Real.sqrt (Real.pi / (β * Real.sinh (Real.pi * β))) + 2 * β
  set C : ℝ := Mda + (1 / 2 + r₀) * Cw * β + β * Cd + β ^ 2 * Cw +
    (Mda * (2 / β) + Ma * (2 * r₀) + Cd * 2 + Mw * (r₀ * CK')) / c₁
  refine ⟨δ, hδ, C, by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam.1
  have hlam_le1 : lam ≤ 1 := hlam.2.trans (min_le_left 1 r₀⁻¹)
  have hlam_Icc : lam ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hlam_le1⟩
  have habs_lam : |lam| ≤ 1 := by
    rw [abs_of_pos hlam_pos]
    exact hlam_le1
  have hz_pos : 0 < lam * r₀ := mul_pos hlam_pos hr₀
  have hz_le1 : lam * r₀ ≤ 1 := by
    calc lam * r₀ ≤ r₀⁻¹ * r₀ :=
          mul_le_mul_of_nonneg_right (hlam.2.trans (min_le_right 1 r₀⁻¹)) hr₀.le
      _ = 1 := inv_mul_cancel₀ hr₀.ne'
  have hz_Ioc : lam * r₀ ∈ Ioc 0 1 := ⟨hz_pos, hz_le1⟩
  obtain ⟨hw_sub, hw'_sub⟩ := hw_bound lam hlam_Icc r₀ hr₀_mem
  obtain ⟨hw_diff, hw'_diff, hdw_le, hdw'_le⟩ := hd_bound lam hlam_Icc
  let w_fn : ℝ → ℝ := fun l ↦ innerSolution v r₀ l r₀
  let w'_fn : ℝ → ℝ := fun l ↦ innerSolutionDeriv v r₀ l r₀
  let a_fn : ℝ → ℝ := fun l ↦ w_fn l / 2 - r₀ * w'_fn l
  let φ_fn : ℝ → ℝ := fun l ↦ β * Real.log (l * r₀ / 2) - efimovGammaPhase β
  have ha_deriv : HasDerivAt a_fn (deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) lam :=
    (hw_diff.hasDerivAt.div_const 2).sub (hw'_diff.hasDerivAt.const_mul r₀)
  have hφ_deriv : HasDerivAt φ_fn (β / lam) lam := by
    have h1 : HasDerivAt (fun l : ℝ ↦ l * r₀ / 2) (r₀ / 2) lam := by
      simpa using ((hasDerivAt_id lam).mul_const r₀).div_const 2
    have h2 : HasDerivAt (fun l : ℝ ↦ Real.log (l * r₀ / 2)) (lam⁻¹) lam := by
      refine ((Real.hasDerivAt_log (half_pos hz_pos).ne').comp lam h1).congr_deriv ?_
      field_simp [hlam_pos.ne', hr₀.ne']
    exact ((h2.const_mul β).sub_const _).congr_deriv (by ring)
  have hsin_deriv : HasDerivAt (fun l ↦ Real.sin (φ_fn l))
      (Real.cos (φ_fn lam) * (β / lam)) lam :=
    (Real.hasDerivAt_sin (φ_fn lam)).comp lam hφ_deriv
  have hcos_deriv : HasDerivAt (fun l ↦ Real.cos (φ_fn l))
      (-Real.sin (φ_fn lam) * (β / lam)) lam :=
    (Real.hasDerivAt_cos (φ_fn lam)).comp lam hφ_deriv
  have hRK_deriv : HasDerivAt (fun l ↦ besselKImagSmallArgRem β (l * r₀))
      (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) lam := by
    have hk := (hasDerivAt_besselKImagSmallArgRem hβ hz_pos).differentiableAt.hasDerivAt
    exact hk.comp lam (((hasDerivAt_id lam).mul_const r₀).congr_deriv (one_mul r₀))
  have hRK'_deriv : HasDerivAt (fun l ↦ mulDerivBesselKImagSmallArgRem β (l * r₀))
      (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀) lam := by
    have hk := (hasDerivAt_mulDerivBesselKImagSmallArgRem hβ hz_pos).differentiableAt.hasDerivAt
    exact hk.comp lam (((hasDerivAt_id lam).mul_const r₀).congr_deriv (one_mul r₀))
  have hterm1_d : HasDerivAt (fun l ↦ -(a_fn l - a₀) * Real.sin (φ_fn l))
      (-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
        -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))) lam :=
    (ha_deriv.sub_const a₀).neg.mul hsin_deriv
  have hterm2_d : HasDerivAt (fun l ↦ β * (w_fn l - w₀) * Real.cos (φ_fn l))
      ((β * deriv w_fn lam) * Real.cos (φ_fn lam) +
        (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))) lam :=
    ((hw_diff.hasDerivAt.sub_const w₀).const_mul β).mul hcos_deriv
  have hterm3_d : HasDerivAt (fun l ↦
      (a_fn l * besselKImagSmallArgRem β (l * r₀) +
        w_fn l * mulDerivBesselKImagSmallArgRem β (l * r₀)) / c₁)
      (((deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
          a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
        (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
          w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))) / c₁) lam :=
    ((ha_deriv.mul hRK_deriv).add (hw_diff.hasDerivAt.mul hRK'_deriv)).div_const c₁
  have htot_d : HasDerivAt (quantizationRemainder v r₀ β)
      ((-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
          -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))) -
        ((β * deriv w_fn lam) * Real.cos (φ_fn lam) +
          (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))) +
        (((deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
            a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
          (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
            w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))) / c₁)) lam := by
    have heq : quantizationRemainder v r₀ β = fun l ↦
        -(a_fn l - a₀) * Real.sin (φ_fn l) - β * (w_fn l - w₀) * Real.cos (φ_fn l) +
          (a_fn l * besselKImagSmallArgRem β (l * r₀) +
            w_fn l * mulDerivBesselKImagSmallArgRem β (l * r₀)) / c₁ :=
      funext (quantizationRemainder_def v r₀ β)
    rw [heq]
    exact (hterm1_d.sub hterm2_d).add hterm3_d
  have hda_le : |deriv w_fn lam / 2 - r₀ * deriv w'_fn lam| ≤ Mda := by
    calc |deriv w_fn lam / 2 - r₀ * deriv w'_fn lam|
        ≤ |deriv w_fn lam / 2| + |r₀ * deriv w'_fn lam| := abs_sub _ _
      _ = |deriv w_fn lam| / 2 + r₀ * |deriv w'_fn lam| := by
          rw [abs_div, abs_two, abs_mul, abs_of_pos hr₀]
      _ ≤ (Cd * |lam|) / 2 + r₀ * (Cd * |lam|) := by gcongr
      _ ≤ (Cd * 1) / 2 + r₀ * (Cd * 1) := by gcongr
      _ = Mda := by dsimp [Mda]; ring
  have ha_sub : |a_fn lam - a₀| ≤ (1 / 2 + r₀) * Cw * lam ^ 2 := by
    have hsplit : a_fn lam - a₀ =
        (w_fn lam - w₀) / 2 - r₀ * (w'_fn lam - innerSolutionDeriv v r₀ 0 r₀) := by
      dsimp [a_fn, a₀, innerBoundaryA, w_fn, w'_fn, w₀]
      ring
    rw [hsplit]
    calc |(w_fn lam - w₀) / 2 - r₀ * (w'_fn lam - innerSolutionDeriv v r₀ 0 r₀)|
        ≤ |(w_fn lam - w₀) / 2| + |r₀ * (w'_fn lam - innerSolutionDeriv v r₀ 0 r₀)| := abs_sub _ _
      _ = |w_fn lam - w₀| / 2 + r₀ * |w'_fn lam - innerSolutionDeriv v r₀ 0 r₀| := by
          rw [abs_div, abs_two, abs_mul, abs_of_pos hr₀]
      _ ≤ (Cw * lam ^ 2) / 2 + r₀ * (Cw * lam ^ 2) := by gcongr
      _ = (1 / 2 + r₀) * Cw * lam ^ 2 := by ring
  have ha_le : |a_fn lam| ≤ Ma := by
    have htri := abs_sub_abs_le_abs_sub (a_fn lam) a₀
    have h2 : (1 / 2 + r₀) * Cw * lam ^ 2 ≤ (1 / 2 + r₀) * Cw := by
      calc (1 / 2 + r₀) * Cw * lam ^ 2 ≤ (1 / 2 + r₀) * Cw * 1 := by gcongr; nlinarith
        _ = (1 / 2 + r₀) * Cw := mul_one _
    dsimp [Ma]
    linarith
  have hw_le : |w_fn lam| ≤ Mw := by
    have htri := abs_sub_abs_le_abs_sub (w_fn lam) w₀
    have h2 : Cw * lam ^ 2 ≤ Cw := by
      calc Cw * lam ^ 2 ≤ Cw * 1 := by gcongr; nlinarith
        _ = Cw := mul_one _
    dsimp [Mw]
    linarith
  have hdw1 : |deriv w_fn lam| ≤ Cd := by
    calc |deriv w_fn lam| ≤ Cd * |lam| := hdw_le
      _ ≤ Cd * 1 := by gcongr
      _ = Cd := mul_one _
  have hb1 : |-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
      -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))| ≤
      Mda + (1 / 2 + r₀) * Cw * β := by
    calc |-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
            -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))|
        ≤ |-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam)| +
            |-(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))| := abs_add_le _ _
      _ = |deriv w_fn lam / 2 - r₀ * deriv w'_fn lam| * |Real.sin (φ_fn lam)| +
            |a_fn lam - a₀| * (|Real.cos (φ_fn lam)| * (β / lam)) := by
          rw [abs_mul, abs_neg, abs_mul, abs_neg, abs_mul,
            abs_of_pos (div_pos hβ hlam_pos)]
      _ ≤ Mda * 1 + ((1 / 2 + r₀) * Cw * lam ^ 2) * (1 * (β / lam)) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = Mda + (1 / 2 + r₀) * Cw * β * lam := by
          field_simp [hlam_pos.ne']
      _ ≤ Mda + (1 / 2 + r₀) * Cw * β * 1 := by gcongr
      _ = Mda + (1 / 2 + r₀) * Cw * β := by ring
  have hb2 : |(β * deriv w_fn lam) * Real.cos (φ_fn lam) +
      (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))| ≤
      β * Cd + β ^ 2 * Cw := by
    calc |(β * deriv w_fn lam) * Real.cos (φ_fn lam) +
            (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))|
        ≤ |(β * deriv w_fn lam) * Real.cos (φ_fn lam)| +
            |(β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))| := abs_add_le _ _
      _ = β * |deriv w_fn lam| * |Real.cos (φ_fn lam)| +
            β * |w_fn lam - w₀| * (|Real.sin (φ_fn lam)| * (β / lam)) := by
          simp only [abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (div_pos hβ hlam_pos)]
      _ ≤ β * Cd * 1 + β * (Cw * lam ^ 2) * (1 * (β / lam)) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = β * Cd + β ^ 2 * Cw * lam := by
          field_simp [hlam_pos.ne']
      _ ≤ β * Cd + β ^ 2 * Cw * 1 := by gcongr
      _ = β * Cd + β ^ 2 * Cw := by ring
  have hRK_le : |besselKImagSmallArgRem β (lam * r₀)| ≤ 2 / β := by
    calc |besselKImagSmallArgRem β (lam * r₀)| ≤ (2 / β) * (lam * r₀) :=
          abs_besselKImagSmallArgRem_le hβ hz_Ioc
      _ ≤ (2 / β) * 1 := by gcongr
      _ = 2 / β := mul_one _
  have hRK'_le : |mulDerivBesselKImagSmallArgRem β (lam * r₀)| ≤ 2 := by
    calc |mulDerivBesselKImagSmallArgRem β (lam * r₀)| ≤ 2 * (lam * r₀) :=
          abs_mulDerivBesselKImagSmallArgRem_le hβ hz_Ioc
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one _
  have hb3 : |((deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
        a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
      (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
        w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))) / c₁| ≤
      (Mda * (2 / β) + Ma * (2 * r₀) + Cd * 2 + Mw * (r₀ * CK')) / c₁ := by
    rw [abs_div, abs_of_pos hc₁]
    refine div_le_div_of_nonneg_right ?_ hc₁.le
    calc |(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
            a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
          (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
            w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))|
        ≤ |(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀)| +
            |a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀)| +
            (|deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀)| +
              |w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀)|) := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ = |deriv w_fn lam / 2 - r₀ * deriv w'_fn lam| * |besselKImagSmallArgRem β (lam * r₀)| +
            |a_fn lam| * (|deriv (besselKImagSmallArgRem β) (lam * r₀)| * r₀) +
            (|deriv w_fn lam| * |mulDerivBesselKImagSmallArgRem β (lam * r₀)| +
              |w_fn lam| * (|deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀)| * r₀)) := by
          simp only [abs_mul, abs_of_pos hr₀]
      _ ≤ Mda * (2 / β) + Ma * (2 * r₀) + (Cd * 2 + Mw * (CK' * r₀)) := by
          gcongr
          · exact abs_deriv_besselKImagSmallArgRem_le hβ hz_Ioc
          · exact abs_deriv_mulDerivBesselKImagSmallArgRem_le hβ hz_Ioc
      _ = Mda * (2 / β) + Ma * (2 * r₀) + Cd * 2 + Mw * (r₀ * CK') := by ring
  refine ⟨htot_d.differentiableAt, ?_⟩
  rw [htot_d.deriv]
  calc |(-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
          -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))) -
        ((β * deriv w_fn lam) * Real.cos (φ_fn lam) +
          (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))) +
        (((deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
            a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
          (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
            w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))) / c₁)|
      ≤ |-(deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * Real.sin (φ_fn lam) +
          -(a_fn lam - a₀) * (Real.cos (φ_fn lam) * (β / lam))| +
        |(β * deriv w_fn lam) * Real.cos (φ_fn lam) +
          (β * (w_fn lam - w₀)) * (-Real.sin (φ_fn lam) * (β / lam))| +
        |((deriv w_fn lam / 2 - r₀ * deriv w'_fn lam) * besselKImagSmallArgRem β (lam * r₀) +
            a_fn lam * (deriv (besselKImagSmallArgRem β) (lam * r₀) * r₀) +
          (deriv w_fn lam * mulDerivBesselKImagSmallArgRem β (lam * r₀) +
            w_fn lam * (deriv (mulDerivBesselKImagSmallArgRem β) (lam * r₀) * r₀))) / c₁| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ C := by dsimp [C]; linarith

end Papers.arxiv_2601_20762

end
