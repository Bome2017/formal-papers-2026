module

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Richmond $\mathrm{TE}_z$ Dyadic Green's Tensor, Incident Plane Waves, and Dipole Focusing Targets

Analytical wave-propagation, dyadic Green's tensor, and time-reversed dipole focusing target
foundations of Section 4 of `arXiv:2603.15210v1` on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℂ (Fin 2)` under the $e^{j \omega t}$ ($j = i$) time-harmonic convention:

1. **Incoming cylindrical potential** (`Papers.arxiv_2603_15210.incomingHankelZero`):
   $\Phi_k(x, y) = H_0^{(2)}(k \|x - y\|)$, conjugation bridge to $H_0^{(1)}$ and
   `Elasticity.helmholtzFundSol`, $C^\infty$ smoothness, strict nonvanishing, off-diagonal 2D
   Helmholtz PDE $(\Delta_x + k^2)\Phi_k = 0$, and closed-form first and second partial derivatives.
2. **Richmond (1966) $\mathrm{TE}_z$ dyadic Green's tensor and dipole fields**
   (`Papers.arxiv_2603_15210.richmondGreenTensor`,
   `Papers.arxiv_2603_15210.richmondDipoleElectric`,
   `Papers.arxiv_2603_15210.richmondDipoleMagnetic`,
   `Papers.arxiv_2603_15210.richmondAdjointIncidentField`):
   exact entries $G_{11}, G_{12}, G_{21}, G_{22}$, the fundamental operator-Hessian identity
   $G(x, y) = -(4 \omega \varepsilon_0)^{-1} (k^2 + \nabla_x \nabla_x) \Phi_k(x, y)$,
   reciprocity symmetries, $C^\infty$ smoothness, trace nonvanishing, off-diagonal $\mathrm{TE}_z$
   Maxwell equations, and the Bochner integral representation of the adjoint incident field.
3. **$\mathrm{TE}_z$ incident plane wave and longitudinal non-solution**
   (`Papers.arxiv_2603_15210.tezIncidentPlaneWave`,
   `Papers.arxiv_2603_15210.tezIncidentMagnetic`,
   `Papers.arxiv_2603_15210.longitudinalXWave_not_tezMaxwell`):
   the $y$-polarized plane wave $E^i(x) = E_{\mathrm{amp}} e^{-i k_0 x_0} \hat{i}_y$ and its
   associated axial magnetic field solving the free-space $\mathrm{TE}_z$ Maxwell system, contrasted
   with the literal $x$-polarized wave $E_{\mathrm{amp}} e^{-i k_0 x_0} \hat{i}_x$ which admits no
   compatible $\mathrm{TE}_z$ magnetic field for $E_{\mathrm{amp}} \neq 0$.
4. **Time-reversed single-spot and multi-spot dipole focusing targets**
   (`Papers.arxiv_2603_15210.timeReversedDipoleTarget`,
   `Papers.arxiv_2603_15210.multiSpotDipoleTarget`):
   complex-conjugate dipole focusing fields and finite multi-spot superpositions.

## Main declarations

* Incoming cylindrical potential: `Papers.arxiv_2603_15210.incomingHankelZero`,
  `Papers.arxiv_2603_15210.incomingHankelZero_symm`,
  `Papers.arxiv_2603_15210.incomingHankelZero_eq_star_hankelH1Int`,
  `Papers.arxiv_2603_15210.contDiffAt_incomingHankelZero_left`,
  `Papers.arxiv_2603_15210.contDiffAt_incomingHankelZero_right`,
  `Papers.arxiv_2603_15210.incomingHankelZero_ne_zero`,
  `Papers.arxiv_2603_15210.planarScalarLaplacian_incomingHankelZero_add_sq_eq_zero`,
  `Papers.arxiv_2603_15210.planarPartial_incomingHankelZero`,
  `Papers.arxiv_2603_15210.planarHessian_incomingHankelZero_apply`.
* Richmond $\mathrm{TE}_z$ dyadic Green's tensor and dipole fields:
  `Papers.arxiv_2603_15210.richmondGreenTensor`,
  `Papers.arxiv_2603_15210.richmondGreenTensor_eq_neg_inv_mul_add_planarHessian`,
  `Papers.arxiv_2603_15210.transpose_richmondGreenTensor`,
  `Papers.arxiv_2603_15210.richmondGreenTensor_symm`,
  `Papers.arxiv_2603_15210.transpose_richmondGreenTensor_eq_swap`,
  `Papers.arxiv_2603_15210.contDiffAt_richmondGreenTensor_left`,
  `Papers.arxiv_2603_15210.contDiffAt_richmondGreenTensor_right`,
  `Papers.arxiv_2603_15210.richmondGreenTensor_ne_zero`,
  `Papers.arxiv_2603_15210.richmondDipoleElectric`,
  `Papers.arxiv_2603_15210.richmondDipoleMagnetic`,
  `Papers.arxiv_2603_15210.planarCurl_richmondDipoleElectric`,
  `Papers.arxiv_2603_15210.planarRotGrad_richmondDipoleMagnetic`,
  `Papers.arxiv_2603_15210.richmondAdjointIncidentField`.
* Incident plane wave and longitudinal obstruction:
  `Papers.arxiv_2603_15210.tezIncidentPlaneWave`, `Papers.arxiv_2603_15210.tezIncidentMagnetic`,
  `Papers.arxiv_2603_15210.contDiff_tezIncidentPlaneWave`,
  `Papers.arxiv_2603_15210.contDiff_tezIncidentMagnetic`,
  `Papers.arxiv_2603_15210.planarCurl_tezIncidentPlaneWave`,
  `Papers.arxiv_2603_15210.planarRotGrad_tezIncidentMagnetic`,
  `Papers.arxiv_2603_15210.longitudinalXWave_not_tezMaxwell`.
* Time-reversed dipole focusing targets and non-vacuity witness:
  `Papers.arxiv_2603_15210.timeReversedDipoleTarget`,
  `Papers.arxiv_2603_15210.multiSpotDipoleTarget`,
  `Papers.arxiv_2603_15210.multiSpotDipoleTarget_eq_sum_timeReversedDipoleTarget`,
  `Papers.arxiv_2603_15210.multiSpotDipoleTarget_fin_two`,
  `Papers.arxiv_2603_15210.exists_richmondGreen_tez_witness`.

## Source correspondence

* `Main_ArXiv.tex` (`arXiv:2603.15210v1`):
  * Section 4.1 (`\label{sec_geo_sim}`, lines 561–565):
    `Papers.arxiv_2603_15210.tezIncidentPlaneWave`,
    `Papers.arxiv_2603_15210.tezIncidentMagnetic`,
    `Papers.arxiv_2603_15210.planarCurl_tezIncidentPlaneWave`,
    `Papers.arxiv_2603_15210.planarRotGrad_tezIncidentMagnetic`,
    `Papers.arxiv_2603_15210.longitudinalXWave_not_tezMaxwell`.
  * Section 4.2 (`\label{sec_num}`, lines 576–592):
    `Papers.arxiv_2603_15210.incomingHankelZero`, `Papers.arxiv_2603_15210.richmondGreenTensor`,
    `Papers.arxiv_2603_15210.richmondGreenTensor_eq_neg_inv_mul_add_planarHessian`,
    `Papers.arxiv_2603_15210.richmondDipoleElectric`,
    `Papers.arxiv_2603_15210.richmondDipoleMagnetic`,
    `Papers.arxiv_2603_15210.planarCurl_richmondDipoleElectric`,
    `Papers.arxiv_2603_15210.planarRotGrad_richmondDipoleMagnetic`,
    `Papers.arxiv_2603_15210.richmondAdjointIncidentField`.
  * Section 4.3–4.4 (`\label{sec_grad_acc}`, lines 597, 655–667):
    `Papers.arxiv_2603_15210.timeReversedDipoleTarget`,
    `Papers.arxiv_2603_15210.multiSpotDipoleTarget`,
    `Papers.arxiv_2603_15210.multiSpotDipoleTarget_eq_sum_timeReversedDipoleTarget`,
    `Papers.arxiv_2603_15210.multiSpotDipoleTarget_fin_two`,
    `Papers.arxiv_2603_15210.exists_richmondGreen_tez_witness`.

## Formalization Notes

* In Section 4.1 (`Main_ArXiv.tex`, line 561), the prose preceding `\label{eqn_inc}` describes the
  incident field $\mathbf{E}^i(\mathbf{x}) = E^i e^{-j k_0 x} \hat{\mathbf{i}}_y$ as "polarized in
  the $x$ direction", whereas the displayed formula is polarized along $\hat{\mathbf{i}}_y$ and
  propagates in the positive $x$-direction (as stated in Section 4.4, line 635). We formalize the
  displayed $\hat{\mathbf{i}}_y$-polarized wave in
  `Papers.arxiv_2603_15210.tezIncidentPlaneWave` and show
  in `Papers.arxiv_2603_15210.longitudinalXWave_not_tezMaxwell` that a nonzero
  $\hat{\mathbf{i}}_x$-polarized wave of the form $E_{\mathrm{amp}} e^{-j k_0 x} \hat{\mathbf{i}}_x$
  admits no compatible $\mathrm{TE}_z$ magnetic field for nonzero $\omega, \varepsilon_0, \mu_0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_15210

open Filter InnerProductSpace Matrix MeasureTheory
open scoped RealInnerProductSpace Topology

/-! ### Incoming Zero-Order Cylindrical Hankel Potential -/

section IncomingHankelZero

/-- Incoming zero-order cylindrical Hankel potential $\Phi_k(x, y) = H_0^{(2)}(k \|x - y\|)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def incomingHankelZero (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.hankelH2Int 0 (k * ‖x - y‖)

/-- Definitional unfolding of `incomingHankelZero`. -/
lemma incomingHankelZero_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    incomingHankelZero k x y = Complex.hankelH2Int 0 (k * ‖x - y‖) := rfl

/-- Symmetry $\Phi_k(y, x) = \Phi_k(x, y)$. -/
theorem incomingHankelZero_symm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    incomingHankelZero k y x = incomingHankelZero k x y := by
  rw [incomingHankelZero_def, incomingHankelZero_def, norm_sub_rev]

/-- Conjugation bridge $\Phi_k(x, y) = \overline{H_0^{(1)}(k \|x - y\|)}$. -/
theorem incomingHankelZero_eq_star_hankelH1Int (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    incomingHankelZero k x y = star (Complex.hankelH1Int 0 (k * ‖x - y‖)) :=
  (Complex.star_hankelH1Int 0 (k * ‖x - y‖)).symm

private lemma incomingHankelZero_eq_star_helmholtzFundSol (k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    incomingHankelZero k x y = star (-4 * Complex.I * Elasticity.helmholtzFundSol k x y) := by
  rw [incomingHankelZero_eq_star_hankelH1Int, Elasticity.helmholtzFundSol_def]
  congr 1
  have hI : (-4 * Complex.I) * (Complex.I / 4) = 1 := by linear_combination -Complex.I_sq
  linear_combination -hI * Complex.hankelH1Int 0 (k * ‖x - y‖)

/-- Smoothness ($C^\infty$) of $z \mapsto \Phi_k(z, y)$ away from the diagonal $x \neq y$ for
$0 < k$. -/
theorem contDiffAt_incomingHankelZero_left {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ incomingHankelZero k z y) x := by
  rw [funext fun z ↦ incomingHankelZero_eq_star_helmholtzFundSol k z y]
  exact Complex.conjCLE.contDiff.contDiffAt.comp x
    (contDiffAt_const.mul (Elasticity.contDiffAt_helmholtzFundSol_left hk hxy))

/-- Smoothness ($C^\infty$) of $z \mapsto \Phi_k(x, z)$ away from the diagonal $x \neq y$ for
$0 < k$. -/
theorem contDiffAt_incomingHankelZero_right {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ incomingHankelZero k x z) y := by
  rw [funext fun z ↦ incomingHankelZero_symm k z x]
  exact contDiffAt_incomingHankelZero_left hk hxy.symm

/-- Strict nonvanishing $\Phi_k(x, y) \neq 0$ away from the diagonal $x \neq y$ for $0 < k$. -/
theorem incomingHankelZero_ne_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    incomingHankelZero k x y ≠ 0 :=
  Complex.hankelH2Int_ne_zero 0 (mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))

/-- Off-diagonal two-dimensional Helmholtz PDE $(\Delta_x + k^2)\Phi_k(x, y) = 0$ for $0 < k$ and
$x \neq y$. -/
theorem planarScalarLaplacian_incomingHankelZero_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Elasticity.planarScalarLaplacian (fun z ↦ incomingHankelZero k z y) x +
      (k : ℂ) ^ 2 * incomingHankelZero k x y = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ -4 * Complex.I * Elasticity.helmholtzFundSol k z y
  have hfun : (fun z ↦ incomingHankelZero k z y) = fun z ↦ star (g z) :=
    funext fun z ↦ incomingHankelZero_eq_star_helmholtzFundSol k z y
  have hpart (j : Fin 2) : Elasticity.planarPartial j (fun z ↦ star (g z)) =
      fun z ↦ star (Elasticity.planarPartial j g z) :=
    funext fun z ↦ Elasticity.planarPartial_star j g z
  have hlap_star : Elasticity.planarScalarLaplacian (fun z ↦ star (g z)) x =
      star (Elasticity.planarScalarLaplacian g x) := by
    rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def,
      hpart 0, hpart 1, Elasticity.planarPartial_star, Elasticity.planarPartial_star, star_add]
  have hp (j : Fin 2) : Elasticity.planarPartial j g =
      fun z ↦ (-4 * Complex.I) *
        Elasticity.planarPartial j (fun w ↦ Elasticity.helmholtzFundSol k w y) z :=
    funext fun z ↦ Elasticity.planarPartial_const_mul j (-4 * Complex.I) _ z
  have hlap_g : Elasticity.planarScalarLaplacian g x =
      (-4 * Complex.I) *
        Elasticity.planarScalarLaplacian (fun z ↦ Elasticity.helmholtzFundSol k z y) x := by
    rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def,
      hp 0, hp 1, Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul]; ring
  have hhelm := congrArg star (congrArg ((-4 * Complex.I) * ·)
    (Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy))
  rw [hfun, hlap_star, hlap_g, incomingHankelZero_eq_star_helmholtzFundSol]
  rw [show (k : ℂ) ^ 2 = star ((k : ℂ) ^ 2) by simp, ← star_mul, ← star_add]
  convert hhelm using 2
  · ring
  · simp

private lemma hasFDerivAt_norm_sub {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - y‖)
      ((‖x - y‖)⁻¹ • innerSL ℝ (x - y)) x := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const y x)))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg (z - y))).symm)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_zero, smul_apply,
    innerSL_apply_apply, Real.sqrt_sq hpos.le, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma inner_sub_planarBasis (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ⟪x - y, Elasticity.planarBasis i⟫_ℝ = x i - y i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp

/-- Explicit first partial derivatives of $\Phi_k(\cdot, y)$ away from the diagonal:
$\partial_{x_i} \Phi_k(x, y) = -(k (x_i - y_i) / \|x - y\|) H_1^{(2)}(k \|x - y\|)$. -/
theorem planarPartial_incomingHankelZero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (i : Fin 2) :
    Elasticity.planarPartial i (fun z ↦ incomingHankelZero k z y) x =
      -(k : ℂ) * ((x i - y i : ℝ) : ℂ) / (‖x - y‖ : ℂ) * Complex.hankelH2Int 1 (k * ‖x - y‖) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdH : HasDerivAt (Complex.hankelH2Int 0) (-Complex.hankelH2Int 1 (k * ‖x - y‖))
      (k * ‖x - y‖) := by simpa using Complex.hasDerivAt_hankelH2Int 0 (mul_pos hk hpos)
  have hdf : HasFDerivAt (fun z ↦ incomingHankelZero k z y) _ x :=
    (hdH.hasFDerivAt.comp x ((hasFDerivAt_norm_sub hxy).const_mul k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hdf.planarPartial i]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    inner_sub_planarBasis, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hnorm_c : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp [hnorm_c]

private lemma hasFDerivAt_hankelH2Int_div_norm {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Complex.hankelH2Int 1 (k * ‖z - y‖) / (‖z - y‖ : ℂ))
      (((k : ℂ) * Complex.hankelH2Int 0 (k * ‖x - y‖) / (‖x - y‖ : ℂ) ^ 2 -
          2 * Complex.hankelH2Int 1 (k * ‖x - y‖) / (‖x - y‖ : ℂ) ^ 3) •
        (Complex.ofRealCLM.comp (innerSL ℝ (x - y)))) x := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm_c : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hdH1 : HasDerivAt (Complex.hankelH2Int 1)
      (Complex.hankelH2Int 0 (k * ‖x - y‖) -
        ((1 : ℂ) / ((k * ‖x - y‖ : ℝ) : ℂ)) * Complex.hankelH2Int 1 (k * ‖x - y‖))
      (k * ‖x - y‖) := by simpa using Complex.hasDerivAt_hankelH2Int_sub_div 1 (mul_pos hk hpos)
  have hd_num : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.hankelH2Int 1 (k * ‖z - y‖)) _ x :=
    (hdH1.hasFDerivAt.comp x ((hasFDerivAt_norm_sub hxy).const_mul k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_inv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((‖z - y‖ : ℂ))⁻¹)
      (Complex.ofRealCLM.comp (-((‖x - y‖ ^ 2)⁻¹ • ((‖x - y‖)⁻¹ • innerSL ℝ (x - y))))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_sub hxy)).congr_fderiv
        (by ext v; simp [mul_comm]))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)
  refine ((hd_num.mul hd_inv).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Complex.real_smul, map_neg, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  field_simp [hnorm_c, hk_c]; ring

/-- Explicit entries of the planar Hessian $\nabla_x \nabla_x \Phi_k(x, y)$ away from the diagonal
$x \neq y$ for $0 < k$, matching the radial-cartesian factors in Richmond's Green's tensor:
* $(0, 0)$: $(k / \rho^3)[(dx^2 - dy^2) H_1^{(2)}(k\rho) - k\rho\,dx^2 H_0^{(2)}(k\rho)]$,
* $(0, 1), (1, 0)$: $(k / \rho^3)[2 H_1^{(2)}(k\rho) - k\rho H_0^{(2)}(k\rho)]\,dx\,dy$,
* $(1, 1)$: $(k / \rho^3)[(dy^2 - dx^2) H_1^{(2)}(k\rho) - k\rho\,dy^2 H_0^{(2)}(k\rho)]$. -/
theorem planarHessian_incomingHankelZero_apply {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (i j : Fin 2) :
    Elasticity.planarHessian (fun z ↦ incomingHankelZero k z y) x i j =
      ((k : ℂ) / (‖x - y‖ : ℂ) ^ 3) *
        (if i = j then
          (2 * ((x i - y i : ℝ) : ℂ) ^ 2 -
              (((x 0 - y 0 : ℝ) : ℂ) ^ 2 + ((x 1 - y 1 : ℝ) : ℂ) ^ 2)) *
              Complex.hankelH2Int 1 (k * ‖x - y‖) -
            (k : ℂ) * (‖x - y‖ : ℂ) * ((x j - y j : ℝ) : ℂ) ^ 2 *
              Complex.hankelH2Int 0 (k * ‖x - y‖)
        else
          (2 * Complex.hankelH2Int 1 (k * ‖x - y‖) -
              (k : ℂ) * (‖x - y‖ : ℂ) * Complex.hankelH2Int 0 (k * ‖x - y‖)) *
            ((x 0 - y 0 : ℝ) : ℂ) * ((x 1 - y 1 : ℝ) : ℂ)) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm_c : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm_sq : (‖x - y‖ : ℂ) ^ 2 =
      ((x 0 - y 0 : ℝ) : ℂ) ^ 2 + ((x 1 - y 1 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp :
        ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
  have hev : Elasticity.planarPartial j (fun z ↦ incomingHankelZero k z y) =ᶠ[𝓝 x]
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ -(k : ℂ) * ((z j - y j : ℝ) : ℂ)) *
        fun z ↦ Complex.hankelH2Int 1 (k * ‖z - y‖) / (‖z - y‖ : ℂ)) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    dsimp only [Pi.mul_apply]; rw [planarPartial_incomingHankelZero hk hz j]; ring
  let L_j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hd_coord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -(k : ℂ) * ((z j - y j : ℝ) : ℂ)) (-(k : ℂ) • L_j) x :=
    (((L_j.hasFDerivAt (x := x)).sub_const (y j : ℂ)).const_mul (-(k : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [L_j])
  have hd_prod := hd_coord.mul (hasFDerivAt_hankelH2Int_div_norm hk hxy)
  rw [Elasticity.planarHessian_apply, Elasticity.planarPartial_congr_nhds i hev,
    hd_prod.planarPartial i]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.proj_apply, innerSL_apply_apply, inner_sub_planarBasis, Elasticity.planarBasis_apply,
    smul_eq_mul, L_j]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.ofReal_one, Complex.ofReal_zero];
     field_simp [hnorm_c]; rw [hnorm_sq]; ring)

end IncomingHankelZero

/-! ### Richmond (1966) $\mathrm{TE}_z$ Dyadic Green's Tensor and Dipole Fields -/

section RichmondGreenTensor

/-- Richmond (1966) two-dimensional $\mathrm{TE}_z$ dyadic Green's tensor $\mathbf{G}(x, y)$ with
entries $G_{11}, G_{12}, G_{21}, G_{22}$ for $x \neq y$, extended by $0$ on the diagonal $x = y$. -/
def richmondGreenTensor (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if x = y then 0
  else
    let ρ : ℂ := (‖y - x‖ : ℂ)
    let dx : ℂ := ((x 0 - y 0 : ℝ) : ℂ)
    let dy : ℂ := ((x 1 - y 1 : ℝ) : ℂ)
    let pref : ℂ := -(k : ℂ) / (4 * (ω : ℂ) * (ε₀ : ℂ) * ρ ^ 3)
    let h0 : ℂ := Complex.hankelH2Int 0 (k * ‖y - x‖)
    let h1 : ℂ := Complex.hankelH2Int 1 (k * ‖y - x‖)
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => pref * ((k : ℂ) * ρ * dy ^ 2 * h0 + (dx ^ 2 - dy ^ 2) * h1)
      | 0, 1 => pref * (2 * h1 - (k : ℂ) * ρ * h0) * dx * dy
      | 1, 0 => pref * (2 * h1 - (k : ℂ) * ρ * h0) * dx * dy
      | 1, 1 => pref * ((k : ℂ) * ρ * dx ^ 2 * h0 + (dy ^ 2 - dx ^ 2) * h1)

/-- Definitional unfolding of `richmondGreenTensor`. -/
lemma richmondGreenTensor_def (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    richmondGreenTensor ω ε₀ k x y =
      if x = y then 0
      else
        let ρ : ℂ := (‖y - x‖ : ℂ)
        let dx : ℂ := ((x 0 - y 0 : ℝ) : ℂ)
        let dy : ℂ := ((x 1 - y 1 : ℝ) : ℂ)
        let pref : ℂ := -(k : ℂ) / (4 * (ω : ℂ) * (ε₀ : ℂ) * ρ ^ 3)
        let h0 : ℂ := Complex.hankelH2Int 0 (k * ‖y - x‖)
        let h1 : ℂ := Complex.hankelH2Int 1 (k * ‖y - x‖)
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => pref * ((k : ℂ) * ρ * dy ^ 2 * h0 + (dx ^ 2 - dy ^ 2) * h1)
          | 0, 1 => pref * (2 * h1 - (k : ℂ) * ρ * h0) * dx * dy
          | 1, 0 => pref * (2 * h1 - (k : ℂ) * ρ * h0) * dx * dy
          | 1, 1 => pref * ((k : ℂ) * ρ * dx ^ 2 * h0 + (dy ^ 2 - dx ^ 2) * h1) := rfl

@[simp, grind =] lemma richmondGreenTensor_self (ω ε₀ k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    richmondGreenTensor ω ε₀ k x x = 0 := by simp [richmondGreenTensor]

/-- **Fundamental operator–Hessian identity** for Richmond's $\mathrm{TE}_z$ Green's tensor: for
$0 < k$ and $x \neq y$,
$$\mathbf{G}(x, y) = -\frac{1}{4 \omega \varepsilon_0}\bigl(k^2 H_0^{(2)}(k \|x - y\|) I_2 +
  \nabla_x \nabla_x H_0^{(2)}(k \|x - y\|)\bigr).$$ -/
theorem richmondGreenTensor_eq_neg_inv_mul_add_planarHessian (ω ε₀ : ℝ) {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    richmondGreenTensor ω ε₀ k x y =
      -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) •
        (((k : ℂ) ^ 2 * incomingHankelZero k x y) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Elasticity.planarHessian (fun z ↦ incomingHankelZero k z y) x) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm_c : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm_sq : (‖x - y‖ : ℂ) ^ 2 =
      ((x 0 - y 0 : ℝ) : ℂ) ^ 2 + ((x 1 - y 1 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp :
        ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
  have hnorm_cube : (‖x - y‖ : ℂ) ^ 3 =
      (‖x - y‖ : ℂ) * (((x 0 - y 0 : ℝ) : ℂ) ^ 2 + ((x 1 - y 1 : ℝ) : ℂ) ^ 2) := by
    rw [pow_succ', hnorm_sq]
  have hid : (‖x - y‖ : ℂ) ^ 3 * ((‖x - y‖ : ℂ)⁻¹) ^ 3 = 1 := by
    rw [inv_pow]; exact mul_inv_cancel₀ (pow_ne_zero 3 hnorm_c)
  ext i j
  rw [richmondGreenTensor_def, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim), norm_sub_rev]
  have hH := planarHessian_incomingHankelZero_apply hk hxy i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Elasticity.planarHessian_apply,
    incomingHankelZero_def, smul_eq_mul] at hH ⊢
  rw [hH]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, ↓reduceIte];
     rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow])
  · linear_combination
      -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (k : ℂ) ^ 2 * Complex.hankelH2Int 0 (k * ‖x - y‖)) * hid +
      ((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (k : ℂ) ^ 2 * Complex.hankelH2Int 0 (k * ‖x - y‖) *
        ((‖x - y‖ : ℂ)⁻¹) ^ 3) * hnorm_cube
  · ring
  · ring
  · linear_combination
      -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (k : ℂ) ^ 2 * Complex.hankelH2Int 0 (k * ‖x - y‖)) * hid +
      ((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (k : ℂ) ^ 2 * Complex.hankelH2Int 0 (k * ‖x - y‖) *
        ((‖x - y‖ : ℂ)⁻¹) ^ 3) * hnorm_cube

/-- Matrix transpose symmetry $\mathbf{G}(x, y)^T = \mathbf{G}(x, y)$. -/
@[simp, grind =] theorem transpose_richmondGreenTensor (ω ε₀ k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    (richmondGreenTensor ω ε₀ k x y).transpose = richmondGreenTensor ω ε₀ k x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · ext i j
    rw [Matrix.transpose_apply, richmondGreenTensor_def,
      ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
    fin_cases i <;> fin_cases j <;> rfl

/-- Spatial reciprocity symmetry $\mathbf{G}(x, y) = \mathbf{G}(y, x)$. -/
theorem richmondGreenTensor_symm (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    richmondGreenTensor ω ε₀ k x y = richmondGreenTensor ω ε₀ k y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · ext i j
    rw [richmondGreenTensor_def, richmondGreenTensor_def,
      ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Ne.symm hxy h).elim), norm_sub_rev y x]
    have hdx : ((y 0 - x 0 : ℝ) : ℂ) = -((x 0 - y 0 : ℝ) : ℂ) := by push_cast; ring
    have hdy : ((y 1 - x 1 : ℝ) : ℂ) = -((x 1 - y 1 : ℝ) : ℂ) := by push_cast; ring
    fin_cases i <;> fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]; rw [hdx, hdy]; ring)

/-- Combined Lorentz transpose-exchange reciprocity $\mathbf{G}(x, y)^T = \mathbf{G}(y, x)$. -/
theorem transpose_richmondGreenTensor_eq_swap (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (richmondGreenTensor ω ε₀ k x y).transpose = richmondGreenTensor ω ε₀ k y x := by
  rw [transpose_richmondGreenTensor, richmondGreenTensor_symm]

/-- Entrywise $C^\infty$ smoothness of $z \mapsto \mathbf{G}(z, y)_{ij}$ at every $x \neq y$ when
$0 < k$. -/
theorem contDiffAt_richmondGreenTensor_left (ω ε₀ : ℝ) {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (i j : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ richmondGreenTensor ω ε₀ k z y i j) x := by
  have hev : (fun z ↦ richmondGreenTensor ω ε₀ k z y i j) =ᶠ[𝓝 x]
      fun z ↦ -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) *
        ((k : ℂ) ^ 2 * incomingHankelZero k z y * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
          Elasticity.planarPartial i
            (Elasticity.planarPartial j (fun w ↦ incomingHankelZero k w y)) z) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    rw [richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hz]
    simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hΦ := contDiffAt_incomingHankelZero_left hk hxy
  exact (contDiffAt_const.mul (((contDiffAt_const.mul hΦ).mul contDiffAt_const).add
    ((hΦ.planarPartial (m := (⊤ : ℕ∞)) (by simp) j).planarPartial
      (m := (⊤ : ℕ∞)) (by simp) i)))
    |>.congr_of_eventuallyEq hev

/-- Entrywise $C^\infty$ smoothness of $z \mapsto \mathbf{G}(x, z)_{ij}$ at every $x \neq y$ when
$0 < k$. -/
theorem contDiffAt_richmondGreenTensor_right (ω ε₀ : ℝ) {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (i j : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ richmondGreenTensor ω ε₀ k x z i j) y := by
  rw [show (fun z ↦ richmondGreenTensor ω ε₀ k x z i j) =
      fun z ↦ richmondGreenTensor ω ε₀ k z x i j from
    funext fun z ↦ by rw [richmondGreenTensor_symm]]
  exact contDiffAt_richmondGreenTensor_left ω ε₀ hk hxy.symm i j

/-- Strict nonvanishing $\mathbf{G}(x, y) \neq 0$ away from the diagonal $x \neq y$ for $0 < k$,
$\omega \neq 0$, and $\varepsilon_0 \neq 0$, proved via the matrix trace
$G_{11} + G_{22} = -(4 \omega \varepsilon_0)^{-1} k^2 H_0^{(2)}(k \|x - y\|)$. -/
theorem richmondGreenTensor_ne_zero {ω ε₀ k : ℝ} (hk : 0 < k) (hω : ω ≠ 0) (hε₀ : ε₀ ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    richmondGreenTensor ω ε₀ k x y ≠ 0 := by
  intro hzero
  have htr : (richmondGreenTensor ω ε₀ k x y).trace =
      -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) * ((k : ℂ) ^ 2 * incomingHankelZero k x y) := by
    rw [richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hxy,
      neg_smul, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Elasticity.trace_planarHessian]
    have hlap := planarScalarLaplacian_incomingHankelZero_add_sq_eq_zero hk hxy
    simp only [Nat.cast_ofNat, smul_eq_mul]
    linear_combination -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) * hlap
  rw [hzero, Matrix.trace_zero] at htr
  have h4ωε : 4 * (ω : ℂ) * (ε₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hω))
      (Complex.ofReal_ne_zero.mpr hε₀)
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h4ωε))
    (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne'))
      (incomingHankelZero_ne_zero hk hxy)) htr.symm

/-- Electric field $\mathbf{E}^{\mathrm{dip}}(x, y; J_0) = \mathbf{G}(x, y) J_0$ radiated at $x$ by
an in-plane line dipole $J_0 \in \mathbb{C}^2$ placed at $y$. -/
def richmondDipoleElectric (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2))
    (J₀ : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk
    (richmondGreenTensor ω ε₀ k x y 0 0 * J₀ 0 + richmondGreenTensor ω ε₀ k x y 0 1 * J₀ 1)
    (richmondGreenTensor ω ε₀ k x y 1 0 * J₀ 0 + richmondGreenTensor ω ε₀ k x y 1 1 * J₀ 1)

/-- Definitional unfolding of `richmondDipoleElectric`. -/
lemma richmondDipoleElectric_def (ω ε₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2))
    (J₀ : EuclideanSpace ℂ (Fin 2)) :
    richmondDipoleElectric ω ε₀ k x y J₀ =
      Elasticity.planarVecMk
        (richmondGreenTensor ω ε₀ k x y 0 0 * J₀ 0 + richmondGreenTensor ω ε₀ k x y 0 1 * J₀ 1)
        (richmondGreenTensor ω ε₀ k x y 1 0 * J₀ 0 +
          richmondGreenTensor ω ε₀ k x y 1 1 * J₀ 1) := rfl

@[simp, grind =] lemma richmondDipoleElectric_zero_apply (ω ε₀ k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (J₀ : EuclideanSpace ℂ (Fin 2)) :
    richmondDipoleElectric ω ε₀ k x y J₀ 0 =
      richmondGreenTensor ω ε₀ k x y 0 0 * J₀ 0 + richmondGreenTensor ω ε₀ k x y 0 1 * J₀ 1 := rfl

@[simp, grind =] lemma richmondDipoleElectric_one_apply (ω ε₀ k : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (J₀ : EuclideanSpace ℂ (Fin 2)) :
    richmondDipoleElectric ω ε₀ k x y J₀ 1 =
      richmondGreenTensor ω ε₀ k x y 1 0 * J₀ 0 + richmondGreenTensor ω ε₀ k x y 1 1 * J₀ 1 := rfl

/-- Axial magnetic field $H_z^{\mathrm{dip}}(x, y; J_0) = \frac{i}{4}(\partial_{x_1}\Phi_k J_{0,0} -
\partial_{x_0}\Phi_k J_{0,1})$ radiated at $x$ by an in-plane line dipole $J_0 \in \mathbb{C}^2$ at
$y$. -/
def richmondDipoleMagnetic (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2))
    (J₀ : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (Complex.I / 4) *
    (Elasticity.planarPartial 1 (fun z ↦ incomingHankelZero k z y) x * J₀ 0 -
      Elasticity.planarPartial 0 (fun z ↦ incomingHankelZero k z y) x * J₀ 1)

/-- Definitional unfolding of `richmondDipoleMagnetic`. -/
lemma richmondDipoleMagnetic_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2))
    (J₀ : EuclideanSpace ℂ (Fin 2)) :
    richmondDipoleMagnetic k x y J₀ =
      (Complex.I / 4) *
        (Elasticity.planarPartial 1 (fun z ↦ incomingHankelZero k z y) x * J₀ 0 -
          Elasticity.planarPartial 0 (fun z ↦ incomingHankelZero k z y) x * J₀ 1) := rfl

/-- Off-diagonal Faraday Maxwell equation for Richmond's dipole fields: for $0 < k$,
$\omega \neq 0$, $\varepsilon_0 \neq 0$, $k^2 = \omega^2 \varepsilon_0 \mu_0$, and $x \neq y$,
$$\mathrm{curl}_2\,\mathbf{E}^{\mathrm{dip}}(\cdot, y; J_0)(x) =
  -i \omega \mu_0 H_z^{\mathrm{dip}}(x, y; J_0).$$ -/
theorem planarCurl_richmondDipoleElectric {ω ε₀ μ₀ k : ℝ} (hk : 0 < k) (hω : ω ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hdisp : k ^ 2 = ω ^ 2 * ε₀ * μ₀)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (J₀ : EuclideanSpace ℂ (Fin 2)) :
    Elasticity.planarCurl (fun z ↦ richmondDipoleElectric ω ε₀ k z y J₀) x =
      -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * richmondDipoleMagnetic k x y J₀ := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ incomingHankelZero k z y
  have hΦ := contDiffAt_incomingHankelZero_left hk hxy
  have hle21 : ((2 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hε_c : (ε₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₀
  have hdisp_c : (k : ℂ) ^ 2 = (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) := by exact_mod_cast hdisp
  have hev0 : (fun z ↦ richmondDipoleElectric ω ε₀ k z y J₀ 0) =ᶠ[𝓝 x]
      fun z ↦ -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) *
        (((k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 0 (Elasticity.planarPartial 0 Φ) z) * J₀ 0 +
          Elasticity.planarPartial 0 (Elasticity.planarPartial 1 Φ) z * J₀ 1) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    rw [richmondDipoleElectric_zero_apply,
      richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hz]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, Elasticity.planarHessian_apply,
      smul_eq_mul]; dsimp only [Φ]; ring
  have hev1 : (fun z ↦ richmondDipoleElectric ω ε₀ k z y J₀ 1) =ᶠ[𝓝 x]
      fun z ↦ -((4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹) *
        (Elasticity.planarPartial 1 (Elasticity.planarPartial 0 Φ) z * J₀ 0 +
          ((k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 1 (Elasticity.planarPartial 1 Φ) z) *
            J₀ 1) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    rw [richmondDipoleElectric_one_apply,
      richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hz]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, Elasticity.planarHessian_apply,
      smul_eq_mul]; dsimp only [Φ]; ring
  have hdΦ : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by simp)
  have hd2 (a b : Fin 2) :
      DifferentiableAt ℝ (Elasticity.planarPartial a (Elasticity.planarPartial b Φ)) x :=
    ((hΦ.planarPartial (m := (⊤ : ℕ∞)) (by simp) b).planarPartial
      (m := (⊤ : ℕ∞)) (by simp) a).differentiableAt (by simp)
  have hmix0 := (hΦ.planarPartial (m := 2) hle21 0).planarPartial_comm_gen 0 1
  have hmix1 := (hΦ.planarPartial (m := 2) hle21 1).planarPartial_comm_gen 1 0
  have hd_s0 : DifferentiableAt ℝ
      (fun z ↦ (k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 0 (Elasticity.planarPartial 0 Φ) z) x :=
    (hdΦ.const_mul _).add (hd2 0 0)
  have hd_s1 : DifferentiableAt ℝ
      (fun z ↦ (k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 1 (Elasticity.planarPartial 1 Φ) z) x :=
    (hdΦ.const_mul _).add (hd2 1 1)
  have hp0 : Elasticity.planarPartial 0
      (fun z ↦ Elasticity.planarPartial 1 (Elasticity.planarPartial 0 Φ) z * J₀ 0 +
        ((k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 1 (Elasticity.planarPartial 1 Φ) z) *
          J₀ 1) x =
      Elasticity.planarPartial 0 (Elasticity.planarPartial 1 (Elasticity.planarPartial 0 Φ)) x *
          J₀ 0 +
        ((k : ℂ) ^ 2 * Elasticity.planarPartial 0 Φ x +
          Elasticity.planarPartial 0 (Elasticity.planarPartial 1 (Elasticity.planarPartial 1 Φ))
            x) * J₀ 1 := by
    rw [Elasticity.planarPartial_add 0 ((hd2 1 0).mul_const _) (hd_s1.mul_const _),
      Elasticity.planarPartial_mul_const, Elasticity.planarPartial_mul_const,
      Elasticity.planarPartial_add 0 (hdΦ.const_mul _) (hd2 1 1),
      Elasticity.planarPartial_const_mul]
  have hp1 : Elasticity.planarPartial 1
      (fun z ↦
        ((k : ℂ) ^ 2 * Φ z + Elasticity.planarPartial 0 (Elasticity.planarPartial 0 Φ) z) * J₀ 0 +
          Elasticity.planarPartial 0 (Elasticity.planarPartial 1 Φ) z * J₀ 1) x =
      ((k : ℂ) ^ 2 * Elasticity.planarPartial 1 Φ x +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 Φ))
            x) * J₀ 0 +
        Elasticity.planarPartial 1 (Elasticity.planarPartial 0 (Elasticity.planarPartial 1 Φ)) x *
          J₀ 1 := by
    rw [Elasticity.planarPartial_add 1 (hd_s0.mul_const _) ((hd2 0 1).mul_const _),
      Elasticity.planarPartial_mul_const, Elasticity.planarPartial_mul_const,
      Elasticity.planarPartial_add 1 (hdΦ.const_mul _) (hd2 0 0),
      Elasticity.planarPartial_const_mul]
  rw [Elasticity.planarCurl_def, Elasticity.planarPartial_congr_nhds 0 hev1,
    Elasticity.planarPartial_congr_nhds 1 hev0,
    Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
    hp0, hp1, hmix0, hmix1, richmondDipoleMagnetic_def]
  dsimp only [Φ] at hmix0 hmix1 ⊢
  have h4ωε : 4 * (ω : ℂ) * (ε₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hω_c) hε_c
  have hinv : (4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (4 * (ω : ℂ) * (ε₀ : ℂ)) = 1 :=
    inv_mul_cancel₀ h4ωε
  apply mul_right_cancel₀ h4ωε
  linear_combination
    (-(Elasticity.planarPartial 1
        (Elasticity.planarPartial 0 (Elasticity.planarPartial 0 fun z ↦ incomingHankelZero k z y))
        x * J₀ 0) +
      Elasticity.planarPartial 0
        (Elasticity.planarPartial 1 (Elasticity.planarPartial 1 fun z ↦ incomingHankelZero k z y))
        x * J₀ 1 -
      ((k : ℂ) ^ 2 * Elasticity.planarPartial 0 (fun z ↦ incomingHankelZero k z y) x +
        Elasticity.planarPartial 0
          (Elasticity.planarPartial 1
            (Elasticity.planarPartial 1 fun z ↦ incomingHankelZero k z y)) x) * J₀ 1 +
      ((k : ℂ) ^ 2 * Elasticity.planarPartial 1 (fun z ↦ incomingHankelZero k z y) x +
        Elasticity.planarPartial 1
          (Elasticity.planarPartial 0
            (Elasticity.planarPartial 0 fun z ↦ incomingHankelZero k z y)) x) * J₀ 0) * hinv +
    (Elasticity.planarPartial 1 (fun z ↦ incomingHankelZero k z y) x * J₀ 0 -
      Elasticity.planarPartial 0 (fun z ↦ incomingHankelZero k z y) x * J₀ 1) * hdisp_c +
    (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) *
      (Elasticity.planarPartial 1 (fun z ↦ incomingHankelZero k z y) x * J₀ 0 -
        Elasticity.planarPartial 0 (fun z ↦ incomingHankelZero k z y) x * J₀ 1) * Complex.I_sq

/-- Off-diagonal Ampère–Maxwell equation for Richmond's dipole fields: for $0 < k$, $\omega \neq 0$,
$\varepsilon_0 \neq 0$, and $x \neq y$,
$$\nabla^\perp H_z^{\mathrm{dip}}(\cdot, y; J_0)(x) =
  i \omega \varepsilon_0\,\mathbf{E}^{\mathrm{dip}}(x, y; J_0).$$ -/
theorem planarRotGrad_richmondDipoleMagnetic {ω ε₀ k : ℝ} (hk : 0 < k) (hω : ω ≠ 0)
    (hε₀ : ε₀ ≠ 0) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (J₀ : EuclideanSpace ℂ (Fin 2)) :
    Elasticity.planarRotGrad (fun z ↦ richmondDipoleMagnetic k z y J₀) x =
      (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) • richmondDipoleElectric ω ε₀ k x y J₀ := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ incomingHankelZero k z y
  have hle2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hΦ2 : ContDiffAt ℝ 2 Φ x := (contDiffAt_incomingHankelZero_left hk hxy).of_le hle2
  have h4ωε : 4 * (ω : ℂ) * (ε₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hω))
      (Complex.ofReal_ne_zero.mpr hε₀)
  have hinv : (4 * (ω : ℂ) * (ε₀ : ℂ))⁻¹ * (4 * (ω : ℂ) * (ε₀ : ℂ)) = 1 :=
    inv_mul_cancel₀ h4ωε
  have hd1 (a : Fin 2) : DifferentiableAt ℝ (Elasticity.planarPartial a Φ) x :=
    hΦ2.differentiableAt_planarPartial a
  have hlap : Elasticity.planarPartial 0 (Elasticity.planarPartial 0 Φ) x +
      Elasticity.planarPartial 1 (Elasticity.planarPartial 1 Φ) x + (k : ℂ) ^ 2 * Φ x = 0 :=
    planarScalarLaplacian_incomingHankelZero_add_sq_eq_zero hk hxy
  have hcomm := hΦ2.planarPartial_comm
  apply Elasticity.euclideanFinTwo_ext
  · rw [Elasticity.planarRotGrad_zero_apply, PiLp.smul_apply, smul_eq_mul,
      richmondDipoleElectric_zero_apply,
      richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hxy]
    simp only [richmondDipoleMagnetic_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      Elasticity.planarHessian_apply, smul_eq_mul, Elasticity.planarPartial_const_mul]
    rw [Elasticity.planarPartial_sub 1 ((hd1 1).mul_const _) ((hd1 0).mul_const _),
      Elasticity.planarPartial_mul_const, Elasticity.planarPartial_mul_const]
    dsimp only [Φ] at hlap hcomm ⊢
    rw [hcomm]
    linear_combination
      (Complex.I / 4) * J₀ 0 * hlap +
      (Complex.I / 4) *
        (((k : ℂ) ^ 2 * incomingHankelZero k x y +
            Elasticity.planarPartial 0 (Elasticity.planarPartial 0 fun z ↦ incomingHankelZero k z y)
              x) * J₀ 0 +
          Elasticity.planarPartial 1 (Elasticity.planarPartial 0 fun z ↦ incomingHankelZero k z y)
            x * J₀ 1) * hinv
  · rw [Elasticity.planarRotGrad_one_apply, PiLp.smul_apply, smul_eq_mul,
      richmondDipoleElectric_one_apply,
      richmondGreenTensor_eq_neg_inv_mul_add_planarHessian ω ε₀ hk hxy]
    simp only [richmondDipoleMagnetic_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
      Elasticity.planarHessian_apply, smul_eq_mul, Elasticity.planarPartial_const_mul]
    rw [Elasticity.planarPartial_sub 0 ((hd1 1).mul_const _) ((hd1 0).mul_const _),
      Elasticity.planarPartial_mul_const, Elasticity.planarPartial_mul_const]
    dsimp only [Φ] at hlap hcomm ⊢
    rw [hcomm]
    linear_combination
      (Complex.I / 4) * J₀ 1 * hlap +
      (Complex.I / 4) *
        (Elasticity.planarPartial 1 (Elasticity.planarPartial 0 fun z ↦ incomingHankelZero k z y)
            x * J₀ 0 +
          ((k : ℂ) ^ 2 * incomingHankelZero k x y +
            Elasticity.planarPartial 1 (Elasticity.planarPartial 1 fun z ↦ incomingHankelZero k z y)
              x) * J₀ 1) * hinv

/-- Incident electric field $\mathbf{E}_a^i(x) = \int_S \mathbf{G}(x, y) \mathbf{J}_a(y)\,d\mu_S(y)$
generated by an adjoint surface current density $\mathbf{J}_a$ supported on a measure $\mu_S$. -/
def richmondAdjointIncidentField (ω ε₀ k : ℝ)
    (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (J_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  ∫ y, richmondDipoleElectric ω ε₀ k x y (J_a y) ∂μ_S

/-- Definitional unfolding of `richmondAdjointIncidentField`. -/
lemma richmondAdjointIncidentField_def (ω ε₀ k : ℝ)
    (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (J_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    richmondAdjointIncidentField ω ε₀ k μ_S J_a x =
      ∫ y, richmondDipoleElectric ω ε₀ k x y (J_a y) ∂μ_S := rfl

@[simp] lemma richmondAdjointIncidentField_zero_source (ω ε₀ k : ℝ)
    (μ_S : Measure (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    richmondAdjointIncidentField ω ε₀ k μ_S 0 x = 0 := by
  simp [richmondAdjointIncidentField, richmondDipoleElectric]

end RichmondGreenTensor

/-! ### $\mathrm{TE}_z$ Incident Plane Wave and Longitudinal Obstruction -/

section IncidentPlaneWave

/-- $\mathrm{TE}_z$ incident electric plane wave
$\mathbf{E}^i(x) = E_{\mathrm{amp}} e^{-i k_0 x_0} \hat{\mathbf{i}}_y$ propagating along $+x$ and
polarized along $\hat{\mathbf{i}}_y$. -/
def tezIncidentPlaneWave (E_amp : ℂ) (k₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk 0 (E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)))

/-- Definitional unfolding of `tezIncidentPlaneWave`. -/
lemma tezIncidentPlaneWave_def (E_amp : ℂ) (k₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tezIncidentPlaneWave E_amp k₀ x =
      Elasticity.planarVecMk 0 (E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ))) := rfl

@[simp, grind =] lemma tezIncidentPlaneWave_zero_apply (E_amp : ℂ) (k₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : tezIncidentPlaneWave E_amp k₀ x 0 = 0 := rfl

@[simp, grind =] lemma tezIncidentPlaneWave_one_apply (E_amp : ℂ) (k₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    tezIncidentPlaneWave E_amp k₀ x 1 =
      E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)) := rfl

/-- Associated $\mathrm{TE}_z$ incident axial magnetic field
$H_z^i(x) = (k_0 / (\omega \mu_0)) E_{\mathrm{amp}} e^{-i k_0 x_0}$. -/
def tezIncidentMagnetic (E_amp : ℂ) (ω μ₀ k₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((k₀ / (ω * μ₀) : ℝ) : ℂ) * E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ))

/-- Definitional unfolding of `tezIncidentMagnetic`. -/
lemma tezIncidentMagnetic_def (E_amp : ℂ) (ω μ₀ k₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tezIncidentMagnetic E_amp ω μ₀ k₀ x =
      ((k₀ / (ω * μ₀) : ℝ) : ℂ) * E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)) := rfl

private lemma planarPartial_exp_neg_I_mul_coord0 (k₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) :
    Elasticity.planarPartial j
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-Complex.I * (k₀ : ℂ) * (z 0 : ℂ))) x =
      if j = 0 then -Complex.I * (k₀ : ℂ) * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ))
      else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (k₀ : ℂ) * (z 0 : ℂ)))
      (Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)) •
        ((-Complex.I * (k₀ : ℂ)) • (Complex.ofRealCLM.comp p0))) x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x p0.hasFDerivAt).const_mul
      (-Complex.I * (k₀ : ℂ))).cexp)
  rw [hd.planarPartial j]; fin_cases j <;> simp [p0, mul_comm]

/-- Global $C^\infty$ smoothness of `tezIncidentPlaneWave`. -/
theorem contDiff_tezIncidentPlaneWave (E_amp : ℂ) (k₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tezIncidentPlaneWave E_amp k₀) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [show tezIncidentPlaneWave E_amp k₀ =
      fun x ↦ (E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (p0 x : ℂ))) •
        Elasticity.planarVecMk 0 1 by ext x i; fin_cases i <;> simp [tezIncidentPlaneWave, p0]]
  exact (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp p0.contDiff)))).smul contDiff_const

/-- Global $C^\infty$ smoothness of `tezIncidentMagnetic`. -/
theorem contDiff_tezIncidentMagnetic (E_amp : ℂ) (ω μ₀ k₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tezIncidentMagnetic E_amp ω μ₀ k₀) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp p0.contDiff)))

/-- Faraday Maxwell relation $\mathrm{curl}_2\,\mathbf{E}^i(x) = -i \omega \mu_0 H_z^i(x)$ for
$\omega \neq 0$ and $\mu_0 \neq 0$. -/
theorem planarCurl_tezIncidentPlaneWave (E_amp : ℂ) {ω μ₀ : ℝ} (k₀ : ℝ) (hω : ω ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarCurl (tezIncidentPlaneWave E_amp k₀) x =
      -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * tezIncidentMagnetic E_amp ω μ₀ k₀ x := by
  rw [Elasticity.planarCurl_def, tezIncidentMagnetic_def]
  simp only [tezIncidentPlaneWave_zero_apply, tezIncidentPlaneWave_one_apply,
    Elasticity.planarPartial_const, sub_zero, Elasticity.planarPartial_const_mul,
    planarPartial_exp_neg_I_mul_coord0, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hω, Complex.ofReal_ne_zero.mpr hμ₀]

/-- Ampère–Maxwell relation $\nabla^\perp H_z^i(x) = i \omega \varepsilon_0\,\mathbf{E}^i(x)$ when
$\omega \neq 0$, $\mu_0 \neq 0$, and $k_0^2 = \omega^2 \varepsilon_0 \mu_0$. -/
theorem planarRotGrad_tezIncidentMagnetic (E_amp : ℂ) {ω ε₀ μ₀ k₀ : ℝ} (hω : ω ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (hdisp : k₀ ^ 2 = ω ^ 2 * ε₀ * μ₀) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarRotGrad (tezIncidentMagnetic E_amp ω μ₀ k₀) x =
      (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) • tezIncidentPlaneWave E_amp k₀ x := by
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hμ₀_c : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  have hdisp_c : (k₀ : ℂ) ^ 2 = (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) := by exact_mod_cast hdisp
  apply Elasticity.euclideanFinTwo_ext
  · rw [Elasticity.planarRotGrad_zero_apply, PiLp.smul_apply, tezIncidentPlaneWave_zero_apply,
      smul_zero]
    change Elasticity.planarPartial 1
        (fun z ↦ (((k₀ / (ω * μ₀) : ℝ) : ℂ) * E_amp) *
          Complex.exp (-Complex.I * (k₀ : ℂ) * (z 0 : ℂ))) x = 0
    rw [Elasticity.planarPartial_const_mul, planarPartial_exp_neg_I_mul_coord0]; simp
  · rw [Elasticity.planarRotGrad_one_apply, PiLp.smul_apply, smul_eq_mul,
      tezIncidentPlaneWave_one_apply]
    change -Elasticity.planarPartial 0
        (fun z ↦ (((k₀ / (ω * μ₀) : ℝ) : ℂ) * E_amp) *
          Complex.exp (-Complex.I * (k₀ : ℂ) * (z 0 : ℂ))) x = _
    rw [Elasticity.planarPartial_const_mul, planarPartial_exp_neg_I_mul_coord0]
    simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul]
    apply mul_right_cancel₀ (mul_ne_zero hω_c hμ₀_c)
    have hdiv : ((k₀ : ℂ) / ((ω : ℂ) * (μ₀ : ℂ))) * ((ω : ℂ) * (μ₀ : ℂ)) = (k₀ : ℂ) :=
      div_mul_cancel₀ _ (mul_ne_zero hω_c hμ₀_c)
    linear_combination
      Complex.I * (k₀ : ℂ) * E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)) * hdiv +
      Complex.I * E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)) * hdisp_c

/-- Non-existence of a compatible $\mathrm{TE}_z$ magnetic field for the longitudinal $x$-polarized
wave $E_{\mathrm{long}}(x) = E_{\mathrm{amp}} e^{-i k_0 x_0} \hat{\mathbf{i}}_x$ when
$E_{\mathrm{amp}} \neq 0$, $\omega \neq 0$, $\varepsilon_0 \neq 0$, and $\mu_0 \neq 0$. -/
theorem longitudinalXWave_not_tezMaxwell {E_amp : ℂ} {ω ε₀ μ₀ : ℝ} (k₀ : ℝ)
    (hE : E_amp ≠ 0) (hω : ω ≠ 0) (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0) :
    ¬ ∃ H : EuclideanSpace ℝ (Fin 2) → ℂ,
      (∀ x, Elasticity.planarCurl
        (fun z ↦ Elasticity.planarVecMk
          (E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (z 0 : ℂ))) 0) x =
        -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * H x) ∧
      (∀ x, Elasticity.planarRotGrad H x =
        (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) •
          Elasticity.planarVecMk (E_amp * Complex.exp (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ))) 0) := by
  rintro ⟨H, hcurl, hrot⟩
  have hωμ_ne : -Complex.I * (ω : ℂ) * (μ₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hω)) (Complex.ofReal_ne_zero.mpr hμ₀)
  have hH_zero : H = 0 := funext fun x ↦ by
    have hx := hcurl x
    rw [Elasticity.planarCurl_def] at hx
    simp only [Elasticity.planarVecMk_one_apply, Elasticity.planarVecMk_zero_apply,
      Elasticity.planarPartial_const, Elasticity.planarPartial_const_mul,
      planarPartial_exp_neg_I_mul_coord0, one_ne_zero, ↓reduceIte, mul_zero, sub_self] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_left hωμ_ne
  have hrot0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hrot 0)
  rw [hH_zero, Elasticity.planarRotGrad_zero, PiLp.zero_apply, PiLp.smul_apply,
    Elasticity.planarVecMk_zero_apply, smul_eq_mul] at hrot0
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hrot0
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
      (Complex.ofReal_ne_zero.mpr hε₀))
    hE hrot0.symm

end IncidentPlaneWave

/-! ### Time-Reversed Single-Spot and Multi-Spot Dipole Focusing Targets -/

section DipoleFocusingTargets

/-- Time-reversed $y$-directed dipole focusing target field
$\mathbf{E}_d(x) = (\mathbf{G}(x, x_0) (J_0 \hat{\mathbf{i}}_y))^*$ on an observation plane. -/
def timeReversedDipoleTarget (ω ε₀ k : ℝ) (J₀ : ℂ) (x x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Elasticity.conjPlanarVec (richmondDipoleElectric ω ε₀ k x x₀ (Elasticity.planarVecMk 0 J₀))

/-- Definitional unfolding of `timeReversedDipoleTarget`. -/
lemma timeReversedDipoleTarget_def (ω ε₀ k : ℝ) (J₀ : ℂ) (x x₀ : EuclideanSpace ℝ (Fin 2)) :
    timeReversedDipoleTarget ω ε₀ k J₀ x x₀ =
      Elasticity.conjPlanarVec
        (richmondDipoleElectric ω ε₀ k x x₀ (Elasticity.planarVecMk 0 J₀)) := rfl

@[simp, grind =] lemma timeReversedDipoleTarget_apply (ω ε₀ k : ℝ) (J₀ : ℂ)
    (x x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    timeReversedDipoleTarget ω ε₀ k J₀ x x₀ i =
      star (richmondGreenTensor ω ε₀ k x x₀ i 1 * J₀) := by
  fin_cases i <;> simp [timeReversedDipoleTarget_def]

/-- Multi-spot time-reversed dipole superposition target field
$\mathbf{E}_d(x) =
  \bigl(\sum_{m=0}^{M-1} \mathbf{E}^{\mathrm{dip}}(x, \mathrm{spots}_m)\bigr)^*$. -/
def multiSpotDipoleTarget {M : ℕ} (ω ε₀ k : ℝ) (J₀ : ℂ)
    (spots : Fin M → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Elasticity.conjPlanarVec
    (∑ m : Fin M, richmondDipoleElectric ω ε₀ k x (spots m) (Elasticity.planarVecMk 0 J₀))

/-- Definitional unfolding of `multiSpotDipoleTarget`. -/
lemma multiSpotDipoleTarget_def {M : ℕ} (ω ε₀ k : ℝ) (J₀ : ℂ)
    (spots : Fin M → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    multiSpotDipoleTarget ω ε₀ k J₀ spots x =
      Elasticity.conjPlanarVec
        (∑ m : Fin M,
          richmondDipoleElectric ω ε₀ k x (spots m) (Elasticity.planarVecMk 0 J₀)) := rfl

/-- Additivity of conjugation distributes `multiSpotDipoleTarget` into the sum of single-spot
`timeReversedDipoleTarget` fields over the focal spots. -/
theorem multiSpotDipoleTarget_eq_sum_timeReversedDipoleTarget {M : ℕ} (ω ε₀ k : ℝ) (J₀ : ℂ)
    (spots : Fin M → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    multiSpotDipoleTarget ω ε₀ k J₀ spots x =
      ∑ m : Fin M, timeReversedDipoleTarget ω ε₀ k J₀ x (spots m) := by
  have heval (i : Fin 2) (f : Fin M → EuclideanSpace ℂ (Fin 2)) :
      (∑ m : Fin M, f m) i = ∑ m : Fin M, f m i :=
    map_sum (EuclideanSpace.proj (𝕜 := ℂ) i) f Finset.univ
  ext i
  rw [multiSpotDipoleTarget_def, Elasticity.conjPlanarVec_apply, heval, heval, star_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [timeReversedDipoleTarget_def, Elasticity.conjPlanarVec_apply]

/-- Two-spot specialization ($M = 2$) of `multiSpotDipoleTarget`, matching the two-focus dipole
superposition $\mathbf{E}_d(x) = (\mathbf{E}^{\mathrm{dip}}(x, x_0) +
\mathbf{E}^{\mathrm{dip}}(x, x_1))^*$. -/
theorem multiSpotDipoleTarget_fin_two (ω ε₀ k : ℝ) (J₀ : ℂ)
    (spots : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    multiSpotDipoleTarget ω ε₀ k J₀ spots x =
      Elasticity.conjPlanarVec
        (richmondDipoleElectric ω ε₀ k x (spots 0) (Elasticity.planarVecMk 0 J₀) +
          richmondDipoleElectric ω ε₀ k x (spots 1) (Elasticity.planarVecMk 0 J₀)) ∧
      multiSpotDipoleTarget ω ε₀ k J₀ spots x =
        timeReversedDipoleTarget ω ε₀ k J₀ x (spots 0) +
          timeReversedDipoleTarget ω ε₀ k J₀ x (spots 1) :=
  ⟨by rw [multiSpotDipoleTarget_def, Fin.sum_univ_two],
    by rw [multiSpotDipoleTarget_eq_sum_timeReversedDipoleTarget, Fin.sum_univ_two]⟩

end DipoleFocusingTargets

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness at $\omega = \varepsilon_0 = \mu_0 = k = 1$, $x = e_0$, $y = 0$,
$E_{\mathrm{amp}} = 1$, $J_0 = \hat{\mathbf{i}}_y$, verifying $x \neq y$, strict nonvanishing of
$\mathbf{G}(x, y)$, the off-diagonal 2D Helmholtz PDE for $\Phi_k$, and the $\mathrm{TE}_z$
Faraday and Ampère–Maxwell equations for both the Richmond dipole field and the incident plane
wave. -/
theorem exists_richmondGreen_tez_witness :
    ∃ (ω ε₀ μ₀ k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) (E_amp : ℂ) (J₀ : EuclideanSpace ℂ (Fin 2)),
      0 < k ∧ ω ≠ 0 ∧ ε₀ ≠ 0 ∧ μ₀ ≠ 0 ∧ k ^ 2 = ω ^ 2 * ε₀ * μ₀ ∧ x ≠ y ∧ E_amp ≠ 0 ∧
      richmondGreenTensor ω ε₀ k x y ≠ 0 ∧
      Elasticity.planarScalarLaplacian (fun z ↦ incomingHankelZero k z y) x +
        (k : ℂ) ^ 2 * incomingHankelZero k x y = 0 ∧
      Elasticity.planarCurl (fun z ↦ richmondDipoleElectric ω ε₀ k z y J₀) x =
        -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * richmondDipoleMagnetic k x y J₀ ∧
      Elasticity.planarRotGrad (fun z ↦ richmondDipoleMagnetic k z y J₀) x =
        (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) • richmondDipoleElectric ω ε₀ k x y J₀ ∧
      Elasticity.planarCurl (tezIncidentPlaneWave E_amp k) x =
        -Complex.I * (ω : ℂ) * (μ₀ : ℂ) * tezIncidentMagnetic E_amp ω μ₀ k x ∧
      Elasticity.planarRotGrad (tezIncidentMagnetic E_amp ω μ₀ k) x =
        (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) • tezIncidentPlaneWave E_amp k x := by
  have hxy : Elasticity.planarBasis 0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  exact ⟨1, 1, 1, 1, Elasticity.planarBasis 0, 0, 1, Elasticity.planarVecMk 0 1,
    one_pos, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, hxy, one_ne_zero,
    richmondGreenTensor_ne_zero one_pos one_ne_zero one_ne_zero hxy,
    planarScalarLaplacian_incomingHankelZero_add_sq_eq_zero one_pos hxy,
    planarCurl_richmondDipoleElectric one_pos one_ne_zero one_ne_zero (by norm_num) hxy _,
    planarRotGrad_richmondDipoleMagnetic one_pos one_ne_zero one_ne_zero hxy _,
    planarCurl_tezIncidentPlaneWave 1 1 one_ne_zero one_ne_zero _,
    planarRotGrad_tezIncidentMagnetic 1 one_ne_zero one_ne_zero (by norm_num) _⟩

end NonVacuityWitness

end Papers.arxiv_2603_15210

end
