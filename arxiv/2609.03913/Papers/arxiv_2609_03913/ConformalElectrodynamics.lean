module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xin Xie, "Electromechanical Domain Wall
   Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping",
   arXiv:2609.03913 (v1), https://arxiv.org/abs/2609.03913. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.03913/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conformal Kinematics, Boundary Curvature, and Singularity-Free Electrodynamics

This module formalizes Sections II and III (Equations (1)–(5)) of Yu-Xin Xie,
*Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric
Resolution via Conformal Mapping* (`arXiv:2609.03913v1`).

## Main declarations

- `Papers.«arxiv-2609.03913».parametricStrip`: The auxiliary conformal strip
  $\{\zeta = \xi + \mathrm{i}\eta \in \mathbb{C} \mid \eta \in [-1/2, 1/2]\}$.
- `Papers.«arxiv-2609.03913».upperBoundary`, `Papers.«arxiv-2609.03913».lowerBoundary`:
  The upper ($\eta = +1/2$) and lower ($\eta = -1/2$) compliant electrode curves
  $\zeta_0(\xi) = \xi \pm \mathrm{i}/2$.
- `Papers.«arxiv-2609.03913».outOfPlaneStretch`, `Papers.«arxiv-2609.03913».transverseStretch`,
  `Papers.«arxiv-2609.03913».physicalThickness`: Plane-strain incompressibility kinematics
  ($\lambda_3 = 1$, $\lambda_2 = \lambda^{-1}$, $h = H/\lambda$).
- `Papers.«arxiv-2609.03913».boundaryMetricUpper`, `Papers.«arxiv-2609.03913».boundaryMetricLower`,
  `Papers.«arxiv-2609.03913».kinematicPullback_upper`,
  `Papers.«arxiv-2609.03913».kinematicPullback_lower`: The conformal mapping metric
  $|f'(\xi \pm \mathrm{i}/2)|$ and kinematic pull-back relation
  $\mathrm{d}\xi/\mathrm{d}X = \lambda(X) / |f'(\xi \pm \mathrm{i}/2)|$ (Equation (1)).
- `Papers.«arxiv-2609.03913».boundaryCurvature`,
  `Papers.«arxiv-2609.03913».boundaryCurvature_eq_planarSignedCurvature`: The boundary mean
  curvature $\kappa(\xi) = \mathrm{Im}[\overline{f'(\zeta_0)} f''(\zeta_0)] / |f'(\zeta_0)|^3$
  (Equation (2)) and its equivalence to planar curvature of $\xi \mapsto f(\xi + \mathrm{i}/2)$.
- `Papers.«arxiv-2609.03913».complexPotential`, `Papers.«arxiv-2609.03913».electrostaticPotential`,
  `Papers.«arxiv-2609.03913».streamFunction`: The strip complex potential
  $\Omega(\zeta) = V_0 \eta - \mathrm{i} V_0 \xi = -\mathrm{i} V_0 \zeta$ (Equation (3)) and its
  Dirichlet boundary conditions and harmonicity.
- `Papers.«arxiv-2609.03913».physicalComplexElectricField`,
  `Papers.«arxiv-2609.03913».physicalConjugateElectricField`,
  `Papers.«arxiv-2609.03913».physicalElectricField_norm`: The physical electric field relations
  $E_x + \mathrm{i} E_y = -\overline{\mathrm{d}\Omega/\mathrm{d}z} =
  -\mathrm{i} V_0 / \overline{f'(\zeta)}$,
  $E_x - \mathrm{i} E_y = -\mathrm{d}\Omega/\mathrm{d}z = \mathrm{i} V_0 / f'(\zeta)$, the
  Equation (4) sign/conjugation counterexample for $V_0 \ne 0$, and the field magnitude
  $|\mathbf{E}| = |V_0| / |f'(\zeta)|$.
- `Papers.«arxiv-2609.03913».maxwellStressTensor`, `Papers.«arxiv-2609.03913».normalTraction`,
  `Papers.«arxiv-2609.03913».boundaryMaxwellTraction_eq`: The 2D Maxwell stress tensor
  $\boldsymbol{\sigma}_M =
  \varepsilon(\mathbf{E}\otimes\mathbf{E} - \frac{1}{2}|\mathbf{E}|^2\mathbf{I})$
  and normal interface traction $P_M = \frac{1}{2}\varepsilon|\mathbf{E}|^2 =
  \varepsilon V_0^2 / (2|f'(\xi \pm \mathrm{i}/2)|^2)$ (Equation (5)).
-/

public section

namespace Papers.arxiv_2609_03913

open Complex Set

/-! ## Section II.A: Conformal Kinematics and Metric Pull-Back -/

/-- The auxiliary parametric complex strip
$\{\zeta = \xi + \mathrm{i}\eta \in \mathbb{C} \mid \eta \in [-1/2, 1/2]\}$
introduced in Section II.A (`m0903a.tex:44`). -/
def parametricStrip : Set ℂ :=
  {ζ : ℂ | ζ.im ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)}

theorem parametricStrip_def :
    parametricStrip = {ζ : ℂ | ζ.im ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)} := by
  rfl

@[simp]
theorem mem_parametricStrip_iff (ζ : ℂ) :
    ζ ∈ parametricStrip ↔ -1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1 / 2 := by
  rfl

/-- Parametric coordinate $\zeta(\xi, \eta) = \xi + \mathrm{i}\eta$ in the auxiliary strip. -/
noncomputable def stripPoint (ξ η : ℝ) : ℂ :=
  (ξ : ℂ) + (η : ℂ) * I

theorem stripPoint_def (ξ η : ℝ) :
    stripPoint ξ η = (ξ : ℂ) + (η : ℂ) * I := by
  rfl

@[simp]
theorem stripPoint_re (ξ η : ℝ) : (stripPoint ξ η).re = ξ := by
  simp [stripPoint]

@[simp]
theorem stripPoint_im (ξ η : ℝ) : (stripPoint ξ η).im = η := by
  simp [stripPoint]

theorem stripPoint_mem_parametricStrip_iff (ξ η : ℝ) :
    stripPoint ξ η ∈ parametricStrip ↔ -1 / 2 ≤ η ∧ η ≤ 1 / 2 := by
  simp [parametricStrip]

/-- The upper electrode boundary curve $\zeta_0(\xi) = \xi + \mathrm{i}/2$ ($\eta = 1/2$)
of the parametric strip (`m0903a.tex:44, 60`). -/
noncomputable def upperBoundary (ξ : ℝ) : ℂ :=
  (ξ : ℂ) + (1 / 2 : ℂ) * I

theorem upperBoundary_def (ξ : ℝ) :
    upperBoundary ξ = (ξ : ℂ) + (1 / 2 : ℂ) * I := by
  rfl

@[simp]
theorem upperBoundary_re (ξ : ℝ) : (upperBoundary ξ).re = ξ := by
  simp [upperBoundary]

@[simp]
theorem upperBoundary_im (ξ : ℝ) : (upperBoundary ξ).im = 1 / 2 := by
  simp [upperBoundary]

theorem upperBoundary_eq_stripPoint (ξ : ℝ) :
    upperBoundary ξ = stripPoint ξ (1 / 2) := by
  simp [upperBoundary, stripPoint]

theorem upperBoundary_mem_parametricStrip (ξ : ℝ) :
    upperBoundary ξ ∈ parametricStrip := by
  rw [mem_parametricStrip_iff, upperBoundary_im]
  constructor <;> norm_num

/-- The lower electrode boundary curve $\zeta_-(\xi) = \xi - \mathrm{i}/2$ ($\eta = -1/2$)
of the parametric strip (`m0903a.tex:44, 68`). -/
noncomputable def lowerBoundary (ξ : ℝ) : ℂ :=
  (ξ : ℂ) - (1 / 2 : ℂ) * I

theorem lowerBoundary_def (ξ : ℝ) :
    lowerBoundary ξ = (ξ : ℂ) - (1 / 2 : ℂ) * I := by
  rfl

@[simp]
theorem lowerBoundary_re (ξ : ℝ) : (lowerBoundary ξ).re = ξ := by
  simp [lowerBoundary]

@[simp]
theorem lowerBoundary_im (ξ : ℝ) : (lowerBoundary ξ).im = -1 / 2 := by
  simp [lowerBoundary, neg_div]

theorem lowerBoundary_eq_stripPoint (ξ : ℝ) :
    lowerBoundary ξ = stripPoint ξ (-1 / 2) := by
  simp [lowerBoundary, stripPoint]
  ring

theorem lowerBoundary_mem_parametricStrip (ξ : ℝ) :
    lowerBoundary ξ ∈ parametricStrip := by
  rw [mem_parametricStrip_iff, lowerBoundary_im]
  constructor <;> norm_num

/-- Out-of-plane principal stretch $\lambda_3 = 1$ under the plane-strain assumption
(`m0903a.tex:44`). -/
def outOfPlaneStretch : ℝ := 1

@[simp]
theorem outOfPlaneStretch_eq_one : outOfPlaneStretch = 1 := by
  rfl

/-- Transverse principal stretch across the membrane thickness $\lambda_2 = \lambda^{-1}$
dictated by incompressibility (`m0903a.tex:49`). -/
noncomputable def transverseStretch (lam : ℝ) : ℝ :=
  lam⁻¹

theorem transverseStretch_def (lam : ℝ) : transverseStretch lam = lam⁻¹ := by
  rfl

@[simp]
theorem transverseStretch_apply (lam : ℝ) : transverseStretch lam = lam⁻¹ := by
  rfl

/-- Incompressibility volume-conservation identity $\lambda \lambda_2 \lambda_3 = 1$
for any nonzero in-plane stretch $\lambda \ne 0$ (`m0903a.tex:44, 49`). -/
theorem incompressibility_product_eq_one {lam : ℝ} (hlam : lam ≠ 0) :
    lam * transverseStretch lam * outOfPlaneStretch = 1 := by
  simp [transverseStretch, outOfPlaneStretch, mul_inv_cancel₀ hlam]

/-- Physical thickness $h = H / \lambda$ of the incompressible membrane with reference
thickness $H$ and in-plane stretch $\lambda$ (`m0903a.tex:42, 49, 97`). -/
noncomputable def physicalThickness (H lam : ℝ) : ℝ :=
  H / lam

theorem physicalThickness_def (H lam : ℝ) :
    physicalThickness H lam = H / lam := by
  rfl

@[simp]
theorem physicalThickness_apply (H lam : ℝ) :
    physicalThickness H lam = H / lam := by
  rfl

/-- The ratio of deformed physical thickness $h$ to initial reference thickness $H$ equals the
transverse stretch $\lambda_2 = \lambda^{-1}$ (`m0903a.tex:49, 97`). -/
theorem physicalThickness_div_reference (H lam : ℝ) (hH : H ≠ 0) :
    physicalThickness H lam / H = transverseStretch lam := by
  rw [physicalThickness_apply, transverseStretch_apply, div_right_comm, div_self hH, one_div]

/-- Conformal mapping metric $|f'(\xi + \mathrm{i}/2)|$ along the upper boundary
(`m0903a.tex:44–48`). -/
noncomputable def boundaryMetricUpper (f : ℂ → ℂ) (ξ : ℝ) : ℝ :=
  ‖deriv f (upperBoundary ξ)‖

theorem boundaryMetricUpper_def (f : ℂ → ℂ) (ξ : ℝ) :
    boundaryMetricUpper f ξ = ‖deriv f (upperBoundary ξ)‖ := by
  rfl

@[simp]
theorem boundaryMetricUpper_apply (f : ℂ → ℂ) (ξ : ℝ) :
    boundaryMetricUpper f ξ = ‖deriv f (upperBoundary ξ)‖ := by
  rfl

theorem boundaryMetricUpper_nonneg (f : ℂ → ℂ) (ξ : ℝ) :
    0 ≤ boundaryMetricUpper f ξ :=
  norm_nonneg _

theorem boundaryMetricUpper_pos {f : ℂ → ℂ} {ξ : ℝ}
    (hf : deriv f (upperBoundary ξ) ≠ 0) :
    0 < boundaryMetricUpper f ξ :=
  norm_pos_iff.mpr hf

/-- Conformal mapping metric $|f'(\xi - \mathrm{i}/2)|$ along the lower boundary
(`m0903a.tex:44–48`). -/
noncomputable def boundaryMetricLower (f : ℂ → ℂ) (ξ : ℝ) : ℝ :=
  ‖deriv f (lowerBoundary ξ)‖

theorem boundaryMetricLower_def (f : ℂ → ℂ) (ξ : ℝ) :
    boundaryMetricLower f ξ = ‖deriv f (lowerBoundary ξ)‖ := by
  rfl

@[simp]
theorem boundaryMetricLower_apply (f : ℂ → ℂ) (ξ : ℝ) :
    boundaryMetricLower f ξ = ‖deriv f (lowerBoundary ξ)‖ := by
  rfl

theorem boundaryMetricLower_nonneg (f : ℂ → ℂ) (ξ : ℝ) :
    0 ≤ boundaryMetricLower f ξ :=
  norm_nonneg _

theorem boundaryMetricLower_pos {f : ℂ → ℂ} {ξ : ℝ}
    (hf : deriv f (lowerBoundary ξ) ≠ 0) :
    0 < boundaryMetricLower f ξ :=
  norm_pos_iff.mpr hf

/-- The kinematic pull-back relation $\mathrm{d}\xi/\mathrm{d}X = \lambda / |f'|$
(Equation (1), `m0903a.tex:45–48`). -/
noncomputable def kinematicPullbackRate (lam metricMod : ℝ) : ℝ :=
  lam / metricMod

theorem kinematicPullbackRate_def (lam metricMod : ℝ) :
    kinematicPullbackRate lam metricMod = lam / metricMod := by
  rfl

@[simp]
theorem kinematicPullbackRate_apply (lam metricMod : ℝ) :
    kinematicPullbackRate lam metricMod = lam / metricMod := by
  rfl

/-- Derivative of the upper boundary embedding $\xi \mapsto \xi + \mathrm{i}/2$. -/
theorem hasDerivAt_upperBoundary (ξ : ℝ) :
    HasDerivAt upperBoundary (1 : ℂ) ξ := by
  unfold upperBoundary
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := ξ)).add_const ((1 / 2 : ℂ) * I)

/-- Derivative of the lower boundary embedding $\xi \mapsto \xi - \mathrm{i}/2$. -/
theorem hasDerivAt_lowerBoundary (ξ : ℝ) :
    HasDerivAt lowerBoundary (1 : ℂ) ξ := by
  unfold lowerBoundary
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := ξ)).sub_const ((1 / 2 : ℂ) * I)

/-- **Chain rule for the deformed upper surface trace**: if $f : \mathbb{C} \to \mathbb{C}$ is
complex-differentiable at $\zeta_0(\xi(X)) = \xi(X) + \mathrm{i}/2$ and
$\xi : \mathbb{R} \to \mathbb{R}$ is differentiable at $X$, then the physical boundary position
$X \mapsto f(\xi(X) + \mathrm{i}/2)$ has derivative $\xi'(X) \cdot f'(\xi(X) + \mathrm{i}/2)$
(`m0903a.tex:44–48`). -/
theorem hasDerivAt_physicalUpperTrace {f : ℂ → ℂ} {ξ : ℝ → ℝ} {X : ℝ}
    (hf : DifferentiableAt ℂ f (upperBoundary (ξ X)))
    (hξ : DifferentiableAt ℝ ξ X) :
    HasDerivAt (fun x : ℝ => f (upperBoundary (ξ x)))
      (deriv ξ X • deriv f (upperBoundary (ξ X))) X := by
  have h1 := HasDerivAt.scomp X (hasDerivAt_upperBoundary (ξ X)) hξ.hasDerivAt
  have h2 := HasDerivAt.comp X hf.hasDerivAt h1
  exact h2.congr_deriv (by simp [mul_comm])

/-- **Equation (1) (Upper Boundary Kinematic Pull-Back, `m0903a.tex:45–48`)**:
When the deformed arc-length $s(X)$ satisfies $\mathrm{d}s/\mathrm{d}\xi = |f'(\xi + \mathrm{i}/2)|$
along the reparameterization $\xi(X)$ and the in-plane stretch is defined by
$\lambda(X) = \mathrm{d}s/\mathrm{d}X$, the kinematic pull-back from physical space to reference
space satisfies
$$\frac{\mathrm{d}\xi}{\mathrm{d}X} = \frac{\lambda(X)}{|f'(\xi(X) + \mathrm{i}/2)|}.$$ -/
theorem kinematicPullback_upper {f : ℂ → ℂ} {ξ s lam : ℝ → ℝ} {X : ℝ}
    (hs : HasDerivAt s (boundaryMetricUpper f (ξ X) * deriv ξ X) X)
    (hlam : lam X = deriv s X)
    (hf : deriv f (upperBoundary (ξ X)) ≠ 0) :
    deriv ξ X = lam X / boundaryMetricUpper f (ξ X) := by
  have hds : deriv s X = boundaryMetricUpper f (ξ X) * deriv ξ X := hs.deriv
  have hpos : boundaryMetricUpper f (ξ X) ≠ 0 :=
    ne_of_gt (boundaryMetricUpper_pos hf)
  rw [hlam, hds, mul_div_cancel_left₀ _ hpos]

/-- **Equation (1) (Lower Boundary Kinematic Pull-Back, `m0903a.tex:45–48`)**:
The kinematic pull-back along the lower electrode surface $\eta = -1/2$ satisfies
$$\frac{\mathrm{d}\xi}{\mathrm{d}X} = \frac{\lambda(X)}{|f'(\xi(X) - \mathrm{i}/2)|}.$$ -/
theorem kinematicPullback_lower {f : ℂ → ℂ} {ξ s lam : ℝ → ℝ} {X : ℝ}
    (hs : HasDerivAt s (boundaryMetricLower f (ξ X) * deriv ξ X) X)
    (hlam : lam X = deriv s X)
    (hf : deriv f (lowerBoundary (ξ X)) ≠ 0) :
    deriv ξ X = lam X / boundaryMetricLower f (ξ X) := by
  have hds : deriv s X = boundaryMetricLower f (ξ X) * deriv ξ X := hs.deriv
  have hpos : boundaryMetricLower f (ξ X) ≠ 0 :=
    ne_of_gt (boundaryMetricLower_pos hf)
  rw [hlam, hds, mul_div_cancel_left₀ _ hpos]

/-! ## Section II.B: Geometric Curvature at the Boundary -/

/-- **Equation (2) (Boundary Mean Curvature, `m0903a.tex:61–63`)**:
For the upper phase boundary curve $z(\xi) = f(\zeta_0)$ with $\zeta_0 = \xi + \mathrm{i}/2$,
the surface mean curvature $\kappa(\xi)$ is given by
$$\kappa(\xi) =
\frac{\mathrm{Im}\left[\overline{f'(\zeta_0)} f''(\zeta_0)\right]}{|f'(\zeta_0)|^3}.$$ -/
noncomputable def boundaryCurvature (f : ℂ → ℂ) (ξ : ℝ) : ℝ :=
  ((starRingEnd ℂ (deriv f (upperBoundary ξ))) *
    deriv (deriv f) (upperBoundary ξ)).im /
    ‖deriv f (upperBoundary ξ)‖ ^ 3

theorem boundaryCurvature_def (f : ℂ → ℂ) (ξ : ℝ) :
    boundaryCurvature f ξ =
      ((starRingEnd ℂ (deriv f (upperBoundary ξ))) *
        deriv (deriv f) (upperBoundary ξ)).im /
        ‖deriv f (upperBoundary ξ)‖ ^ 3 := by
  rfl

/-- Classical signed curvature $\kappa = (x' y'' - y' x'') / ((x')^2 + (y')^2)^{3/2}$ of a
planar curve $\xi \mapsto (x(\xi), y(\xi))$ in $\mathbb{R}^2$. -/
noncomputable def planarSignedCurvature (x y : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (deriv x ξ * deriv (deriv y) ξ - deriv y ξ * deriv (deriv x) ξ) /
    (Real.sqrt (deriv x ξ ^ 2 + deriv y ξ ^ 2)) ^ 3

theorem planarSignedCurvature_def (x y : ℝ → ℝ) (ξ : ℝ) :
    planarSignedCurvature x y ξ =
      (deriv x ξ * deriv (deriv y) ξ - deriv y ξ * deriv (deriv x) ξ) /
        (Real.sqrt (deriv x ξ ^ 2 + deriv y ξ ^ 2)) ^ 3 := by
  rfl

/-- Algebraic identity equating the imaginary part of $\overline{w_1} w_2$ to the 2D cross
product $x_1 y_2 - y_1 x_2$ of their real and imaginary parts. -/
theorem im_conj_mul_eq_cross (w₁ w₂ : ℂ) :
    ((starRingEnd ℂ w₁) * w₂).im = w₁.re * w₂.im - w₁.im * w₂.re := by
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Equivalence of Equation (2) and Planar Signed Curvature (`m0903a.tex:60–63`)**:
When $f : \mathbb{C} \to \mathbb{C}$ is twice complex-differentiable along the upper boundary
$\zeta_0(\xi) = \xi + \mathrm{i}/2$, the complex curvature formula
$\kappa(\xi) = \mathrm{Im}[\overline{f'(\zeta_0)} f''(\zeta_0)] / |f'(\zeta_0)|^3$
of Equation (2) coincides with the classical planar signed curvature of the curve
$\xi \mapsto (\mathrm{Re}\,f(\xi + \mathrm{i}/2), \mathrm{Im}\,f(\xi + \mathrm{i}/2))$. -/
theorem boundaryCurvature_eq_planarSignedCurvature {f : ℂ → ℂ} {ξ : ℝ}
    (hf₁ : ∀ᶠ t in nhds ξ, DifferentiableAt ℂ f (upperBoundary t))
    (hf₂ : DifferentiableAt ℂ (deriv f) (upperBoundary ξ)) :
    boundaryCurvature f ξ =
      planarSignedCurvature
        (fun t => (f (upperBoundary t)).re)
        (fun t => (f (upperBoundary t)).im) ξ := by
  have hx₁_ev :
      (deriv (fun s : ℝ => (f (upperBoundary s)).re)) =ᶠ[nhds ξ]
        (fun t => (deriv f (upperBoundary t)).re) := by
    filter_upwards [hf₁] with t ht
    have hcurve₁ := HasDerivAt.comp t ht.hasDerivAt (hasDerivAt_upperBoundary t)
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcurve₁).deriv
    exact h.trans (by simp)
  have hy₁_ev :
      (deriv (fun s : ℝ => (f (upperBoundary s)).im)) =ᶠ[nhds ξ]
        (fun t => (deriv f (upperBoundary t)).im) := by
    filter_upwards [hf₁] with t ht
    have hcurve₁ := HasDerivAt.comp t ht.hasDerivAt (hasDerivAt_upperBoundary t)
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcurve₁).deriv
    exact h.trans (by simp)
  have hx₁ : deriv (fun s : ℝ => (f (upperBoundary s)).re) ξ =
      (deriv f (upperBoundary ξ)).re := hx₁_ev.self_of_nhds
  have hy₁ : deriv (fun s : ℝ => (f (upperBoundary s)).im) ξ =
      (deriv f (upperBoundary ξ)).im := hy₁_ev.self_of_nhds
  have hcurve₂ :=
    HasDerivAt.comp ξ hf₂.hasDerivAt (hasDerivAt_upperBoundary ξ)
  have hx₂ :
      deriv (deriv (fun s : ℝ => (f (upperBoundary s)).re)) ξ =
        (deriv (deriv f) (upperBoundary ξ)).re := by
    rw [hx₁_ev.deriv_eq]
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hcurve₂).deriv
    exact h.trans (by simp)
  have hy₂ :
      deriv (deriv (fun s : ℝ => (f (upperBoundary s)).im)) ξ =
        (deriv (deriv f) (upperBoundary ξ)).im := by
    rw [hy₁_ev.deriv_eq]
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hcurve₂).deriv
    exact h.trans (by simp)
  rw [boundaryCurvature_def, planarSignedCurvature_def,
    im_conj_mul_eq_cross, hx₁, hy₁, hx₂, hy₂]
  congr 2
  rw [Complex.norm_def, Complex.normSq_apply]
  ring_nf

/-- For a flat horizontal boundary $f(\zeta) = c \zeta$ with constant scaling $c \in \mathbb{C}$,
the boundary curvature $\kappa(\xi)$ vanishes identically. -/
theorem boundaryCurvature_const_mul (c : ℂ) (ξ : ℝ) :
    boundaryCurvature (fun ζ : ℂ => c * ζ) ξ = 0 := by
  have hderiv : deriv (fun ζ : ℂ => c * ζ) = fun _ => c := by
    ext ζ
    simp
  simp [boundaryCurvature, hderiv]

/-! ## Section III.A: Complex Potential and True Electric Field -/

/-- **Equation (3) (Complex Electrostatic Potential in the Parametric Strip, `m0903a.tex:69–71`)**:
$$\Omega(\zeta) = -\mathrm{i} V_0 \zeta.$$ -/
noncomputable def complexPotential (V₀ : ℝ) (ζ : ℂ) : ℂ :=
  -I * (V₀ : ℂ) * ζ

theorem complexPotential_def (V₀ : ℝ) (ζ : ℂ) :
    complexPotential V₀ ζ = -I * (V₀ : ℂ) * ζ := by
  rfl

@[simp]
theorem complexPotential_apply (V₀ : ℝ) (ζ : ℂ) :
    complexPotential V₀ ζ = -I * (V₀ : ℂ) * ζ := by
  rfl

/-- Real electrostatic potential $\varphi(\zeta) = \mathrm{Re}\,\Omega(\zeta)$
in the parametric strip (`m0903a.tex:68–71`). -/
noncomputable def electrostaticPotential (V₀ : ℝ) (ζ : ℂ) : ℝ :=
  (complexPotential V₀ ζ).re

theorem electrostaticPotential_def (V₀ : ℝ) (ζ : ℂ) :
    electrostaticPotential V₀ ζ = (complexPotential V₀ ζ).re := by
  rfl

@[simp]
theorem electrostaticPotential_apply (V₀ : ℝ) (ζ : ℂ) :
    electrostaticPotential V₀ ζ = V₀ * ζ.im := by
  simp [electrostaticPotential, complexPotential]

/-- Conjugate harmonic stream function $\psi(\zeta) = \mathrm{Im}\,\Omega(\zeta)$
in the parametric strip (`m0903a.tex:68–71`). -/
noncomputable def streamFunction (V₀ : ℝ) (ζ : ℂ) : ℝ :=
  (complexPotential V₀ ζ).im

theorem streamFunction_def (V₀ : ℝ) (ζ : ℂ) :
    streamFunction V₀ ζ = (complexPotential V₀ ζ).im := by
  rfl

@[simp]
theorem streamFunction_apply (V₀ : ℝ) (ζ : ℂ) :
    streamFunction V₀ ζ = -V₀ * ζ.re := by
  simp [streamFunction, complexPotential]

/-- **Equation (3) Real-Imaginary Decomposition (`m0903a.tex:70`)**:
For $\zeta = \xi + \mathrm{i}\eta$, the complex potential satisfies
$$\Omega(\xi + \mathrm{i}\eta) = V_0 \eta - \mathrm{i} V_0 \xi =
-\mathrm{i} V_0 (\xi + \mathrm{i}\eta).$$ -/
theorem complexPotential_stripPoint (V₀ ξ η : ℝ) :
    complexPotential V₀ (stripPoint ξ η) =
      ((V₀ * η : ℝ) : ℂ) - I * ((V₀ * ξ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [complexPotential, stripPoint]

/-- **Upper Electrode Dirichlet Boundary Condition (`m0903a.tex:68`)**:
Along the upper compliant electrode $\eta = 1/2$, the electrostatic potential is maintained at
$\varphi(\xi + \mathrm{i}/2) = V_0 / 2$. -/
theorem electrostaticPotential_upperBoundary (V₀ ξ : ℝ) :
    electrostaticPotential V₀ (upperBoundary ξ) = V₀ / 2 := by
  simp [upperBoundary]
  ring

/-- **Lower Electrode Dirichlet Boundary Condition (`m0903a.tex:68`)**:
Along the lower compliant electrode $\eta = -1/2$, the electrostatic potential is maintained at
$\varphi(\xi - \mathrm{i}/2) = -V_0 / 2$. -/
theorem electrostaticPotential_lowerBoundary (V₀ ξ : ℝ) :
    electrostaticPotential V₀ (lowerBoundary ξ) = -V₀ / 2 := by
  simp [lowerBoundary]
  ring

/-- The voltage difference across the parametric strip between $\eta = 1/2$ and $\eta = -1/2$
equals the applied direct-current voltage $V_0$. -/
theorem electrostaticPotential_drop (V₀ ξ : ℝ) :
    electrostaticPotential V₀ (upperBoundary ξ) -
      electrostaticPotential V₀ (lowerBoundary ξ) = V₀ := by
  rw [electrostaticPotential_upperBoundary, electrostaticPotential_lowerBoundary]
  ring

/-- The complex potential $\Omega(\zeta) = -\mathrm{i} V_0 \zeta$ is holomorphic on $\mathbb{C}$
with complex derivative $\Omega'(\zeta) = -\mathrm{i} V_0$. -/
theorem hasDerivAt_complexPotential (V₀ : ℝ) (ζ : ℂ) :
    HasDerivAt (complexPotential V₀) (-I * (V₀ : ℂ)) ζ := by
  unfold complexPotential
  simpa using (hasDerivAt_id ζ).const_mul (-I * (V₀ : ℂ))

@[simp]
theorem deriv_complexPotential (V₀ : ℝ) (ζ : ℂ) :
    deriv (complexPotential V₀) ζ = -I * (V₀ : ℂ) :=
  (hasDerivAt_complexPotential V₀ ζ).deriv

/-- **Two-Dimensional Laplace Equation in the Parametric Strip (`m0903a.tex:68`)**:
The electrostatic potential $\varphi(\xi, \eta) = V_0 \eta$ satisfies
$\nabla^2 \varphi = \partial_\xi^2 \varphi + \partial_\eta^2 \varphi = 0$. -/
theorem electrostaticPotential_harmonic (V₀ ξ η : ℝ) :
    deriv (deriv (fun ξ' : ℝ => electrostaticPotential V₀ (stripPoint ξ' η))) ξ +
      deriv (deriv (fun η' : ℝ => electrostaticPotential V₀ (stripPoint ξ η'))) η = 0 := by
  have hξ : (fun ξ' : ℝ => electrostaticPotential V₀ (stripPoint ξ' η)) =
      fun _ => V₀ * η := by
    ext ξ'
    simp
  have hη : deriv (fun η' : ℝ => electrostaticPotential V₀ (stripPoint ξ η')) =
      fun _ => V₀ := by
    ext η'
    simp [electrostaticPotential_apply, stripPoint_im]
  rw [hξ, hη]
  simp

/-- **Cauchy-Riemann Relations in the Parametric Strip (`m0903a.tex:72`)**:
In the auxiliary $(\xi, \eta)$-plane, $\partial_\xi \varphi = \partial_\eta \psi = 0$ and
$\partial_\eta \varphi = -\partial_\xi \psi = V_0$. -/
theorem cauchyRiemann_strip (V₀ ξ η : ℝ) :
    deriv (fun ξ' : ℝ => electrostaticPotential V₀ (stripPoint ξ' η)) ξ =
      deriv (fun η' : ℝ => streamFunction V₀ (stripPoint ξ η')) η ∧
    deriv (fun η' : ℝ => electrostaticPotential V₀ (stripPoint ξ η')) η =
      -deriv (fun ξ' : ℝ => streamFunction V₀ (stripPoint ξ' η)) ξ := by
  have hφξ : (fun ξ' : ℝ => electrostaticPotential V₀ (stripPoint ξ' η)) =
      fun _ => V₀ * η := by ext ξ'; simp
  have hψη : (fun η' : ℝ => streamFunction V₀ (stripPoint ξ η')) =
      fun _ => -V₀ * ξ := by ext η'; simp
  have hφη : (fun η' : ℝ => electrostaticPotential V₀ (stripPoint ξ η')) =
      fun η' => V₀ * η' := by ext η'; simp
  have hψξ : (fun ξ' : ℝ => streamFunction V₀ (stripPoint ξ' η)) =
      fun ξ' => -V₀ * ξ' := by ext ξ'; simp
  rw [hφξ, hψη, hφη, hψξ]
  refine ⟨by simp, ?_⟩
  have d1 : deriv (fun η' : ℝ => V₀ * η') η = V₀ := by simp
  have d2 : deriv (fun ξ' : ℝ => -V₀ * ξ') ξ = -V₀ := by simp
  rw [d1, d2, neg_neg]

/-- Physical-space complex derivative $\mathrm{d}\Omega/\mathrm{d}z = -\mathrm{i} V_0 / f'(\zeta)$
obtained from $\Omega(\zeta) = -\mathrm{i} V_0 \zeta$ and $z = f(\zeta)$ by the chain rule
(`m0903a.tex:72–75`). -/
noncomputable def physicalComplexPotentialDeriv (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  -I * (V₀ : ℂ) / deriv f ζ

theorem physicalComplexPotentialDeriv_def (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    physicalComplexPotentialDeriv V₀ f ζ = -I * (V₀ : ℂ) / deriv f ζ := by
  rfl

/-- **Chain Rule for the Physical Complex Potential (`m0903a.tex:72–75`)**:
If $g : \mathbb{C} \to \mathbb{C}$ is a local inverse of $z = f(\zeta)$ at $z = f(\zeta)$ with
$g'(f(\zeta)) = (f'(\zeta))^{-1}$, then the pulled-back physical complex potential
$\Omega_{\mathrm{phys}}(z) = \Omega(g(z))$ has complex derivative
$\mathrm{d}\Omega_{\mathrm{phys}}/\mathrm{d}z = -\mathrm{i} V_0 / f'(\zeta)$. -/
theorem hasDerivAt_physicalComplexPotential {V₀ : ℝ} {f g : ℂ → ℂ} {ζ : ℂ}
    (hg : HasDerivAt g (deriv f ζ)⁻¹ (f ζ)) :
    HasDerivAt (fun z : ℂ => complexPotential V₀ (g z))
      (physicalComplexPotentialDeriv V₀ f ζ) (f ζ) := by
  have hc := HasDerivAt.comp (f ζ) (hasDerivAt_complexPotential V₀ (g (f ζ))) hg
  rw [physicalComplexPotentialDeriv_def, div_eq_mul_inv]
  exact hc

/-- True complex electric field vector $\mathbf{E} = E_x + \mathrm{i} E_y =
-\overline{\mathrm{d}\Omega/\mathrm{d}z} = -\mathrm{i} V_0 / \overline{f'(\zeta)}$ in physical
space (`m0903a.tex:72–75`). -/
noncomputable def physicalComplexElectricField (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  -I * (V₀ : ℂ) / starRingEnd ℂ (deriv f ζ)

theorem physicalComplexElectricField_def (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    physicalComplexElectricField V₀ f ζ =
      -I * (V₀ : ℂ) / starRingEnd ℂ (deriv f ζ) := by
  rfl

/-- Conjugate complex electric field $E_x - \mathrm{i} E_y = -\mathrm{d}\Omega/\mathrm{d}z =
\mathrm{i} V_0 / f'(\zeta)$ (`m0903a.tex:72–75`). -/
noncomputable def physicalConjugateElectricField (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  I * (V₀ : ℂ) / deriv f ζ

theorem physicalConjugateElectricField_def (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    physicalConjugateElectricField V₀ f ζ = I * (V₀ : ℂ) / deriv f ζ := by
  rfl

/-- **Equation (4) Middle-to-Right Algebraic Identity (`m0903a.tex:74`)**:
For any real voltage $V_0 \in \mathbb{R}$,
$$-\overline{\left(\frac{\mathrm{d}\Omega}{\mathrm{d}z}\right)} =
-\overline{\left(\frac{-\mathrm{i} V_0}{f'(\zeta)}\right)} =
\frac{-\mathrm{i} V_0}{\overline{f'(\zeta)}}.$$ -/
theorem neg_conj_physicalComplexPotentialDeriv (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    -(starRingEnd ℂ (physicalComplexPotentialDeriv V₀ f ζ)) =
      physicalComplexElectricField V₀ f ζ := by
  simp [physicalComplexPotentialDeriv, physicalComplexElectricField, neg_div]

/-- **Cauchy-Riemann Relations for Any Holomorphic Physical Complex Potential (`m0903a.tex:72`)**:
If $\Omega_{\mathrm{phys}} : \mathbb{C} \to \mathbb{C}$ is complex-differentiable at
$z = x + \mathrm{i} y$ with complex derivative $w = \Omega_{\mathrm{phys}}'(z)$ and real
electrostatic potential $\varphi(x, y) = \mathrm{Re}\,\Omega_{\mathrm{phys}}(x + \mathrm{i} y)$,
then $\partial_x \varphi = \mathrm{Re}\,w$ and $\partial_y \varphi = -\mathrm{Im}\,w$, so the
physical electric field $\mathbf{E} = -\nabla \varphi$ satisfies
$E_x = -\partial_x \varphi = -\mathrm{Re}\,w$ and $E_y = -\partial_y \varphi = \mathrm{Im}\,w$. -/
theorem cauchyRiemann_physicalPotential {Ω_phys : ℂ → ℂ} {w : ℂ} {x y : ℝ}
    (hΩ : HasDerivAt Ω_phys w (stripPoint x y)) :
    -deriv (fun x' : ℝ => (Ω_phys (stripPoint x' y)).re) x = -w.re ∧
    -deriv (fun y' : ℝ => (Ω_phys (stripPoint x y')).re) y = w.im := by
  have hx_pt : HasDerivAt (fun x' : ℝ => stripPoint x' y) (1 : ℂ) x := by
    unfold stripPoint
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hy_pt : HasDerivAt (fun y' : ℝ => stripPoint x y') I y := by
    unfold stripPoint
    have h1 := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).mul_const I
    have h2 := h1.const_add (x : ℂ)
    exact h2.congr_deriv (by simp)
  have hdx : deriv (fun x' : ℝ => (Ω_phys (stripPoint x' y)).re) x = w.re := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hΩ.comp x hx_pt)).deriv
    simpa [Function.comp_def] using h
  have hdy : deriv (fun y' : ℝ => (Ω_phys (stripPoint x y')).re) y = -w.im := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hΩ.comp y hy_pt)).deriv
    simpa [Function.comp_def] using h
  constructor
  · rw [hdx]
  · rw [hdy, neg_neg]

/-- **Equation (4) Cauchy-Riemann Derivation of the Complex Electric Field (`m0903a.tex:72–75`)**:
For any holomorphic complex potential
$\Omega_{\mathrm{phys}}(z) = \varphi(x, y) + \mathrm{i}\psi(x, y)$
with $\Omega_{\mathrm{phys}}'(f(\zeta)) = -\mathrm{i} V_0 / f'(\zeta)$ and electrostatic field
components $E_x = -\partial_x \varphi = -\mathrm{Re}\,\Omega_{\mathrm{phys}}'(f(\zeta))$ and
$E_y = -\partial_y \varphi = \mathrm{Im}\,\Omega_{\mathrm{phys}}'(f(\zeta))$ (by Cauchy-Riemann
$\Omega_{\mathrm{phys}}' = \partial_x \varphi - \mathrm{i}\partial_y \varphi$), the complex
electric field vector $\mathbf{E} = E_x + \mathrm{i} E_y$ satisfies
$$E_x + \mathrm{i} E_y = -\overline{\left(\frac{\mathrm{d}\Omega}{\mathrm{d}z}\right)} =
\frac{-\mathrm{i} V_0}{\overline{f'(\zeta)}},$$
while its complex conjugate $E_x - \mathrm{i} E_y$ satisfies
$$E_x - \mathrm{i} E_y = -\frac{\mathrm{d}\Omega}{\mathrm{d}z} =
\frac{\mathrm{i} V_0}{f'(\zeta)}.$$ -/
theorem physicalElectricField_cauchyRiemann (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ)
    {E_x E_y : ℝ}
    (hEx : E_x = -(physicalComplexPotentialDeriv V₀ f ζ).re)
    (hEy : E_y = (physicalComplexPotentialDeriv V₀ f ζ).im) :
    ((E_x : ℂ) + I * (E_y : ℂ) =
        -(starRingEnd ℂ (physicalComplexPotentialDeriv V₀ f ζ)) ∧
      -(starRingEnd ℂ (physicalComplexPotentialDeriv V₀ f ζ)) =
        physicalComplexElectricField V₀ f ζ) ∧
    ((E_x : ℂ) - I * (E_y : ℂ) = -physicalComplexPotentialDeriv V₀ f ζ ∧
      -physicalComplexPotentialDeriv V₀ f ζ =
        physicalConjugateElectricField V₀ f ζ) := by
  refine ⟨⟨?_, neg_conj_physicalComplexPotentialDeriv V₀ f ζ⟩, ⟨?_, ?_⟩⟩
  · apply Complex.ext <;> simp [hEx, hEy]
  · apply Complex.ext <;> simp [hEx, hEy]
  · simp [physicalComplexPotentialDeriv, physicalConjugateElectricField, neg_div]

/-- **Counterexample for the Left-Hand Side Conjugation Sign in Equation (4)
(`m0903a.tex:74`, documented in `README.md#formalization-notes`)**:
For the identity conformal map $f(\zeta) = \zeta$ ($f'(\zeta) = 1$) and any nonzero voltage
$V_0 \ne 0$, the physical potential is $\varphi(x, y) = V_0 y$, so $E_x = -\partial_x \varphi = 0$
and $E_y = -\partial_y \varphi = -V_0$. Then $E_x - \mathrm{i} E_y = +\mathrm{i} V_0$, whereas
$-\overline{(\mathrm{d}\Omega/\mathrm{d}z)} =
-\mathrm{i} V_0 / \overline{f'(\zeta)} = -\mathrm{i} V_0$
(which equals $E_x + \mathrm{i} E_y$ rather than $E_x - \mathrm{i} E_y$). -/
theorem eq4_lhs_conjugation_counterexample {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (ζ : ℂ) :
    let f : ℂ → ℂ := id
    let E_x : ℝ := -(physicalComplexPotentialDeriv V₀ f ζ).re
    let E_y : ℝ := (physicalComplexPotentialDeriv V₀ f ζ).im
    (E_x : ℂ) - I * (E_y : ℂ) ≠
      -(starRingEnd ℂ (physicalComplexPotentialDeriv V₀ f ζ)) := by
  intro f E_x E_y hEq
  have h1 : (E_x : ℂ) - I * (E_y : ℂ) = I * (V₀ : ℂ) := by
    apply Complex.ext <;> simp [E_x, E_y, f, physicalComplexPotentialDeriv]
  have h2 : -(starRingEnd ℂ (physicalComplexPotentialDeriv V₀ f ζ)) = -I * (V₀ : ℂ) := by
    simp [f, physicalComplexPotentialDeriv]
  rw [h1, h2] at hEq
  have him := congrArg Complex.im hEq
  simp at him
  have hzero : V₀ = 0 := by linarith
  exact hV₀ hzero

/-- **Magnitude of the Local True Electric Field (`m0903a.tex:76`)**:
Whether evaluated on $\mathbf{E} = E_x + \mathrm{i} E_y$ or its conjugate $E_x - \mathrm{i} E_y$,
the local true electric field magnitude is
$$|\mathbf{E}| = \frac{|V_0|}{|f'(\zeta)|}.$$ -/
theorem physicalElectricField_norm (V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    ‖physicalComplexElectricField V₀ f ζ‖ = |V₀| / ‖deriv f ζ‖ ∧
    ‖physicalConjugateElectricField V₀ f ζ‖ = |V₀| / ‖deriv f ζ‖ := by
  constructor
  · simp [physicalComplexElectricField]
  · simp [physicalConjugateElectricField]

/-- For non-negative applied voltage $V_0 \ge 0$, $|\mathbf{E}| = V_0 / |f'(\zeta)|$
(`m0903a.tex:76`). -/
theorem physicalElectricField_norm_of_nonneg {V₀ : ℝ} (hV₀ : 0 ≤ V₀) (f : ℂ → ℂ) (ζ : ℂ) :
    ‖physicalComplexElectricField V₀ f ζ‖ = V₀ / ‖deriv f ζ‖ := by
  rw [(physicalElectricField_norm V₀ f ζ).1, abs_of_nonneg hV₀]

/-! ## Section III.B: Maxwell Stress on the Highly Deformed Interface -/

/-- **Two-Dimensional True Maxwell Stress Tensor (`m0903a.tex:79`)**:
$$\boldsymbol{\sigma}_M = \varepsilon\left(\mathbf{E}\otimes\mathbf{E} -
\frac{1}{2}|\mathbf{E}|^2\mathbf{I}\right)$$
represented as a $2 \times 2$ real matrix for electric field vector
$\mathbf{E} = (E_0, E_1) \in \mathbb{R}^2$. -/
noncomputable def maxwellStressTensor (ε : ℝ) (E : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    ε * (E i * E j - (1 / 2 : ℝ) * (E 0 ^ 2 + E 1 ^ 2) * if i = j then 1 else 0)

theorem maxwellStressTensor_def (ε : ℝ) (E : Fin 2 → ℝ) (i j : Fin 2) :
    maxwellStressTensor ε E i j =
      ε * (E i * E j - (1 / 2 : ℝ) * (E 0 ^ 2 + E 1 ^ 2) * if i = j then 1 else 0) := by
  rfl

/-- The Maxwell stress tensor $\boldsymbol{\sigma}_M$ is symmetric
($(\boldsymbol{\sigma}_M)^{\mathsf{T}} = \boldsymbol{\sigma}_M$) and traceless in 2D
($\mathrm{tr}\,\boldsymbol{\sigma}_M = 0$). -/
theorem maxwellStressTensor_transpose (ε : ℝ) (E : Fin 2 → ℝ) :
    (maxwellStressTensor ε E).transpose = maxwellStressTensor ε E := by
  ext i j
  simp [Matrix.transpose_apply, maxwellStressTensor, mul_comm (E j) (E i), eq_comm]

theorem maxwellStressTensor_trace_eq_zero (ε : ℝ) (E : Fin 2 → ℝ) :
    maxwellStressTensor ε E 0 0 + maxwellStressTensor ε E 1 1 = 0 := by
  simp [maxwellStressTensor]
  ring

/-- Normal traction $P_M = \mathbf{n} \cdot \boldsymbol{\sigma}_M \mathbf{n}$ exerted by a
$2 \times 2$ stress tensor $\boldsymbol{\sigma}$ along a surface unit normal
$\mathbf{n} \in \mathbb{R}^2$ (`m0903a.tex:79–82`). -/
def normalTraction (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) : ℝ :=
  n 0 * σ 0 0 * n 0 + n 0 * σ 0 1 * n 1 + n 1 * σ 1 0 * n 0 + n 1 * σ 1 1 * n 1

theorem normalTraction_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) :
    normalTraction σ n =
      n 0 * σ 0 0 * n 0 + n 0 * σ 0 1 * n 1 + n 1 * σ 1 0 * n 0 + n 1 * σ 1 1 * n 1 := by
  rfl

/-- **Projection of Maxwell Stress onto the Equipotential Surface Normal (`m0903a.tex:79–82`)**:
Because the compliant electrode boundary is an equipotential surface, the electric field
$\mathbf{E} = c \mathbf{n}$ is parallel to the unit surface normal $\mathbf{n}$
($n_0^2 + n_1^2 = 1$). Projecting $\boldsymbol{\sigma}_M$ onto $\mathbf{n}$ yields
$$P_M = \mathbf{n} \cdot \boldsymbol{\sigma}_M \mathbf{n} =
\frac{1}{2} \varepsilon |\mathbf{E}|^2.$$ -/
theorem normalTraction_maxwellStressTensor_of_parallel {ε c : ℝ} {E n : Fin 2 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1)
    (hE0 : E 0 = c * n 0)
    (hE1 : E 1 = c * n 1) :
    normalTraction (maxwellStressTensor ε E) n =
      (1 / 2 : ℝ) * ε * (E 0 ^ 2 + E 1 ^ 2) := by
  unfold normalTraction maxwellStressTensor
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  rw [hE0, hE1]
  have hpoly :
      n 0 * (ε * (c * n 0 * (c * n 0) -
          1 / 2 * ((c * n 0) ^ 2 + (c * n 1) ^ 2) * 1)) * n 0 +
        n 0 * (ε * (c * n 0 * (c * n 1) -
          1 / 2 * ((c * n 0) ^ 2 + (c * n 1) ^ 2) * 0)) * n 1 +
        n 1 * (ε * (c * n 1 * (c * n 0) -
          1 / 2 * ((c * n 0) ^ 2 + (c * n 1) ^ 2) * 0)) * n 0 +
        n 1 * (ε * (c * n 1 * (c * n 1) -
          1 / 2 * ((c * n 0) ^ 2 + (c * n 1) ^ 2) * 1)) * n 1 =
      (1 / 2 : ℝ) * ε * ((c * n 0) ^ 2 + (c * n 1) ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by
    ring
  rw [hpoly, hn, mul_one]

/-- Normal electrostatic traction $P_M$ on the upper or lower deformed interface
(Equation (5), `m0903a.tex:80–82`). -/
noncomputable def boundaryMaxwellTraction (ε V₀ : ℝ) (metricMod : ℝ) : ℝ :=
  ε * V₀ ^ 2 / (2 * metricMod ^ 2)

theorem boundaryMaxwellTraction_def (ε V₀ metricMod : ℝ) :
    boundaryMaxwellTraction ε V₀ metricMod = ε * V₀ ^ 2 / (2 * metricMod ^ 2) := by
  rfl

@[simp]
theorem boundaryMaxwellTraction_apply (ε V₀ metricMod : ℝ) :
    boundaryMaxwellTraction ε V₀ metricMod = ε * V₀ ^ 2 / (2 * metricMod ^ 2) := by
  rfl

/-- **Equation (5) (Maxwell Normal Traction on the Deformed Boundary, `m0903a.tex:80–83`)**:
Substituting the true electric field magnitude $|\mathbf{E}| = |V_0| / |f'(\xi \pm \mathrm{i}/2)|$
into $P_M = \frac{1}{2}\varepsilon |\mathbf{E}|^2$ yields
$$P_M = \frac{1}{2}\varepsilon |\mathbf{E}|^2 =
\frac{\varepsilon V_0^2}{2 |f'(\xi \pm \mathrm{i}/2)|^2},$$
proving algebraically that the local electromechanical coupling strength is inversely
proportional to the square of the conformal metric $|f'|$. -/
theorem boundaryMaxwellTraction_eq (ε V₀ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f ζ‖ ^ 2 =
      boundaryMaxwellTraction ε V₀ ‖deriv f ζ‖ := by
  rw [(physicalElectricField_norm V₀ f ζ).1, boundaryMaxwellTraction_apply,
    div_pow, sq_abs]
  ring

/-- **Normal Alignment of the Conformal Electric Field (`m0903a.tex:74–82`)**:
Along an equipotential boundary curve $z(\xi) = f(\xi \pm \mathrm{i}/2)$ with nonzero tangent
$w = f'(\zeta)$, the unit surface normal is $\mathbf{n} = \mathrm{i} w / |w| =
(-\mathrm{Im}\,w / |w|,\, \mathrm{Re}\,w / |w|)$. The true electric field
$\mathbf{E} = -\mathrm{i} V_0 / \overline{w} = (-V_0 / |w|) \mathbf{n}$ is strictly parallel
to $\mathbf{n}$, so projecting $\boldsymbol{\sigma}_M$ onto $\mathbf{n}$ yields Equation (5):
$$\mathbf{n} \cdot \boldsymbol{\sigma}_M \mathbf{n} =
\frac{\varepsilon V_0^2}{2 |f'(\zeta)|^2}.$$ -/
theorem normalTraction_physicalElectricField_eq {ε V₀ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (hf : deriv f ζ ≠ 0) :
    let E_c := physicalComplexElectricField V₀ f ζ
    let E : Fin 2 → ℝ := ![E_c.re, E_c.im]
    let w := deriv f ζ
    let n : Fin 2 → ℝ := ![-w.im / ‖w‖, w.re / ‖w‖]
    normalTraction (maxwellStressTensor ε E) n = boundaryMaxwellTraction ε V₀ ‖w‖ := by
  intro E_c E w n
  have hw_nz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hn : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    dsimp [n]
    field_simp [hw_nz]
    linarith
  have hE_eq : E_c = ((-V₀ / ‖w‖ ^ 2 : ℝ) : ℂ) * (I * w) := by
    have hmul : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have hconj_nz : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hf
    have hnorm_c : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hw_nz
    dsimp [E_c, physicalComplexElectricField]
    rw [div_eq_iff hconj_nz]
    calc
      -I * (V₀ : ℂ) = (-I * (V₀ : ℂ)) * (((‖w‖ ^ 2 : ℝ) : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
        rw [div_self hnorm_c, mul_one]
      _ = ((-V₀ / ‖w‖ ^ 2 : ℝ) : ℂ) * (I * (starRingEnd ℂ w * w)) := by
        rw [hmul]
        push_cast
        ring
      _ = ((-V₀ / ‖w‖ ^ 2 : ℝ) : ℂ) * (I * w) * starRingEnd ℂ w := by ring
  have hE0 : E 0 = (-V₀ / ‖w‖) * n 0 := by
    dsimp [E, n]
    rw [hE_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hw_nz]
    ring
  have hE1 : E 1 = (-V₀ / ‖w‖) * n 1 := by
    dsimp [E, n]
    rw [hE_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re]
    field_simp [hw_nz]
    ring
  rw [normalTraction_maxwellStressTensor_of_parallel hn hE0 hE1]
  have hEnorm : E 0 ^ 2 + E 1 ^ 2 = V₀ ^ 2 / ‖w‖ ^ 2 := by
    rw [hE0, hE1]
    dsimp [n]
    field_simp [hw_nz]
    nlinarith
  rw [hEnorm, boundaryMaxwellTraction_apply]
  ring

theorem boundaryMaxwellTraction_upper_eq (ε V₀ : ℝ) (f : ℂ → ℂ) (ξ : ℝ) :
    (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (upperBoundary ξ)‖ ^ 2 =
      boundaryMaxwellTraction ε V₀ (boundaryMetricUpper f ξ) :=
  boundaryMaxwellTraction_eq ε V₀ f (upperBoundary ξ)

theorem boundaryMaxwellTraction_lower_eq (ε V₀ : ℝ) (f : ℂ → ℂ) (ξ : ℝ) :
    (1 / 2 : ℝ) * ε * ‖physicalComplexElectricField V₀ f (lowerBoundary ξ)‖ ^ 2 =
      boundaryMaxwellTraction ε V₀ (boundaryMetricLower f ξ) :=
  boundaryMaxwellTraction_eq ε V₀ f (lowerBoundary ξ)

end Papers.arxiv_2609_03913

end
