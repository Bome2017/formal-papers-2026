module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuutti Hyvönen, Lisa Schätzle, "Direct
   reconstruction for acoustic inverse Born scattering", arXiv:2606.05977 (v2),
   https://arxiv.org/abs/2606.05977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PolarDiskBasis
public import PaperLib.Analysis.IntegralOperator.RegularKernel

import PaperLib.Analysis.Fourier.OpenBallUniqueness
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Forward Born Scattering Operator and Inverse Born Uniqueness

Formalizes two-dimensional forward acoustic Born scattering, the homogeneous Helmholtz equation for
incident plane waves, Hilbert–Schmidt boundedness of the linear Born forward map
$T_B : L^2(\Omega) \to \mathrm{HS}(L^2(S^1))$, Ewald frequency-disk geometry, and inverse Born
scattering uniqueness on bounded measurable domains under standard Lean axioms.

## Main declarations

- `incidentPlaneWave`, `norm_incidentPlaneWave`, `contDiff_incidentPlaneWave`,
  `sum_deriv_deriv_incidentPlaneWave_add_sq_mul`, `laplacian_incidentPlaneWave_add_sq_mul`
- `bornFarFieldPattern`, `integrable_bornKernel`, `continuous_bornFarFieldPattern`,
  `norm_integral_bornKernel_sq_le`, `norm_bornFarFieldPattern_le`, `bornFarFieldPattern_reciprocity`
- `bornFarFieldCLM`, `isHilbertSchmidt_bornFarFieldCLM`,
  `sq_norm_ofIsHilbertSchmidt_bornFarFieldCLM`, `bornForwardMap`, `sq_norm_bornForwardMap_apply_le`,
  `norm_bornForwardMap_le`
- `ewaldFrequencySet`, `ewaldFrequencySet_eq_closedBall`, `ball_subset_ewaldFrequencySet`,
  `bornForwardMap_injective`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Section 1, Eq. `(1.1a)` (`\label{eq:scatteringProblem}`): `incidentPlaneWave`,
    `sum_deriv_deriv_incidentPlaneWave_add_sq_mul`, `laplacian_incidentPlaneWave_add_sq_mul`.
  - Section 1, Eqs. `(1.5)`–`(1.7)` (`\label{eq:BornFF}`, `\label{eq:BornffO}`,
    `\label{eq:forward_kernel}`), Proposition 1.1 (`\label{prop:boundedness}`), and Remark 2.1(ii)
    reciprocity: `bornFarFieldPattern`, `bornFarFieldPattern_reciprocity`, `bornFarFieldCLM`,
    `bornForwardMap`, `sq_norm_bornForwardMap_apply_le`, `norm_bornForwardMap_le`.
  - Section 1, Ewald disk and Paley–Wiener uniqueness: `ewaldFrequencySet`,
    `ewaldFrequencySet_eq_closedBall`, `ball_subset_ewaldFrequencySet`, `bornForwardMap_injective`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_05977

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### 1. Incident Plane Wave and Two-Dimensional Helmholtz Equation -/

/-- Time-harmonic acoustic incident plane wave
$\exp(i \kappa \langle x, d \rangle_{\mathbb{R}})$. -/
def incidentPlaneWave (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (⟪x, (d : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ))

/-- Unapplied definitional equality for `incidentPlaneWave`. -/
theorem incidentPlaneWave_def :
    incidentPlaneWave = fun (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
      (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
        Complex.exp (Complex.I * (κ : ℂ) * (⟪x, (d : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) := by rfl

/-- Pointwise evaluation of `incidentPlaneWave`. -/
@[simp, grind =]
theorem incidentPlaneWave_apply (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    incidentPlaneWave κ x d =
      Complex.exp (Complex.I * (κ : ℂ) * (⟪x, (d : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) := by rfl

/-- Every incident plane wave has unit complex modulus everywhere on $\mathbb{R}^2 \times S^1$. -/
theorem norm_incidentPlaneWave (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖incidentPlaneWave κ x d‖ = 1 := by
  rw [incidentPlaneWave_apply, show Complex.I * (κ : ℂ) * (⟪x, (d : E2)⟫_ℝ : ℂ) =
    ((κ * ⟪x, (d : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Spatial smoothness of `incidentPlaneWave κ · d` of arbitrary regularity order `n`. -/
@[fun_prop]
theorem contDiff_incidentPlaneWave {n : WithTop ℕ∞} (κ : ℝ)
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiff ℝ n (fun x ↦ incidentPlaneWave κ x d) :=
  ((Complex.differentiable_exp.contDiff (n := n)).restrict_scalars ℝ).comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (ContDiff.inner ℝ contDiff_id contDiff_const)))

private theorem hasDerivAt_coord_incidentPlaneWave (κ : ℝ) (x : E2) (d : S1) (i : Fin 2)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i s)) d)
      ((Complex.I * (κ : ℂ) * ((d : E2) i : ℂ)) *
        incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i t)) d) t := by
  have hinner (s : ℝ) : ⟪WithLp.toLp 2 (Function.update x.ofLp i s), (d : E2)⟫_ℝ =
      ⟪x, (d : E2)⟫_ℝ + (s - x i) * (d : E2) i := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp <;> ring
  have hfn : (fun s : ℝ ↦ incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i s)) d) =
      Complex.exp ∘ fun s : ℝ ↦ Complex.I * (κ : ℂ) *
        ((⟪x, (d : E2)⟫_ℝ : ℂ) + ((s - x i : ℝ) : ℂ) * ((d : E2) i : ℂ)) := by
    ext s; simp only [Function.comp_apply, incidentPlaneWave_apply, hinner s]; push_cast; ring_nf
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - (x i : ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (x i : ℂ)
  have hlin : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (κ : ℂ) *
        ((⟪x, (d : E2)⟫_ℝ : ℂ) + ((s - x i : ℝ) : ℂ) * ((d : E2) i : ℂ)))
      (Complex.I * (κ : ℂ) * ((d : E2) i : ℂ)) t := by
    convert ((by simpa using (h1.mul_const ((d : E2) i : ℂ)).const_add (⟪x, (d : E2)⟫_ℝ : ℂ) :
      HasDerivAt (fun s : ℝ ↦ (⟪x, (d : E2)⟫_ℝ : ℂ) + ((s : ℂ) - (x i : ℂ)) * ((d : E2) i : ℂ))
        ((d : E2) i : ℂ) t).const_mul (Complex.I * (κ : ℂ))) using 2 with s
    push_cast; ring
  rw [hfn]
  have hexp := (Complex.hasDerivAt_exp _).comp t hlin
  rwa [show Complex.exp (Complex.I * (κ : ℂ) *
        ((⟪x, (d : E2)⟫_ℝ : ℂ) + ((t - x i : ℝ) : ℂ) * ((d : E2) i : ℂ))) *
        (Complex.I * (κ : ℂ) * ((d : E2) i : ℂ)) =
      (Complex.I * (κ : ℂ) * ((d : E2) i : ℂ)) *
        incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i t)) d by
    rw [incidentPlaneWave_apply, hinner t]; push_cast; ring] at hexp

/-- Coordinate-derivative 2D homogeneous Helmholtz equation for `incidentPlaneWave`. -/
theorem sum_deriv_deriv_incidentPlaneWave_add_sq_mul (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (∑ i : Fin 2, deriv (fun t : ℝ ↦ deriv
      (fun s : ℝ ↦ incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i s)) d) t) (x i)) +
        (κ : ℂ) ^ 2 * incidentPlaneWave κ x d = 0 := by
  have hderiv2 (i : Fin 2) :
      deriv (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i s)) d) t) (x i) =
        -(κ : ℂ) ^ 2 * ((d : E2) i : ℂ) ^ 2 * incidentPlaneWave κ x d := by
    rw [show (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i s)) d) t) =
      fun t : ℝ ↦ (Complex.I * (κ : ℂ) * ((d : E2) i : ℂ)) *
        incidentPlaneWave κ (WithLp.toLp 2 (Function.update x.ofLp i t)) d from
      funext fun t ↦ (hasDerivAt_coord_incidentPlaneWave κ x d i t).deriv,
      ((hasDerivAt_coord_incidentPlaneWave κ x d i (x i)).const_mul _).deriv,
      show WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x by
        ext j; by_cases hji : j = i; · subst hji; simp
        · simp [Function.update_of_ne hji]]
    linear_combination (κ : ℂ) ^ 2 * ((d : E2) i : ℂ) ^ 2 * incidentPlaneWave κ x d * Complex.I_sq
  simp_rw [hderiv2]
  have hunit : (((d : E2) 0) ^ 2 + ((d : E2) 1) ^ 2 : ℝ) = 1 := by
    have hnorm : ‖(d : E2)‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp d.2]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have hunitC : (((d : E2) 0 : ℂ) ^ 2 + ((d : E2) 1 : ℂ) ^ 2) = 1 := by exact_mod_cast hunit
  rw [Fin.sum_univ_two]
  linear_combination -(κ : ℂ) ^ 2 * incidentPlaneWave κ x d * hunitC

/-- Intrinsic Laplacian 2D homogeneous Helmholtz equation $\Delta u^i + \kappa^2 u^i = 0$. -/
theorem laplacian_incidentPlaneWave_add_sq_mul (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Δ (fun y ↦ incidentPlaneWave κ y d) x + (κ : ℂ) ^ 2 * incidentPlaneWave κ x d = 0 := by
  let f : E2 → ℂ := fun y ↦ incidentPlaneWave κ y d
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  have hiter (i : Fin 2) :
      iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
      deriv (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x.ofLp i s))) t) (x i) := by
    let v : E2 := EuclideanSpace.basisFun (Fin 2) ℝ i
    let γ : ℝ → E2 := fun s ↦ x + (s - x i) • v
    have hline (s : ℝ) : WithLp.toLp 2 (Function.update x.ofLp i s) = γ s := by
      ext j; dsimp only [γ, v]; rw [EuclideanSpace.basisFun_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hline]
    have hγ (t : ℝ) : HasDerivAt γ v t := by
      simpa [γ] using (((hasDerivAt_id t).sub_const (x i)).smul_const v).const_add x
    have hw : ContDiffAt ℝ 2 f (γ (x i)) :=
      (contDiff_incidentPlaneWave (n := 2) κ d).contDiffAt
    rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (γ s)) t) = fun t : ℝ ↦ fderiv ℝ f (γ t) v from
      funext fun t ↦ (((contDiff_incidentPlaneWave (n := 2) κ d).contDiffAt.differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv]
    have h1 := ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt (x i) (hγ (x i))
    have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (γ t) v)
        (iteratedFDeriv ℝ 2 f x ![v, v]) (x i) := by
      simpa [iteratedFDeriv_two_apply, γ] using h1.clm_apply (hasDerivAt_const (x i) v)
    exact h2.deriv.symm
  simp_rw [hiter]
  exact sum_deriv_deriv_incidentPlaneWave_add_sq_mul κ x d

/-! ### 2. Born Far-Field Pattern, Continuity, Bounds, and Reciprocity -/

/-- Born far-field pattern
$u_B^\infty(\widehat{x}, d) = \kappa^2 \int_\Omega q(y)
\exp(-i \kappa \langle \widehat{x} - d, y \rangle)\,dy$. -/
def bornFarFieldPattern (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  (κ : ℂ) ^ 2 * ∫ y, q y * Complex.exp
    (-Complex.I * (κ : ℂ) * (⟪(xhat : EuclideanSpace ℝ (Fin 2)) -
      (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω)

/-- Definitional formula for `bornFarFieldPattern`. -/
theorem bornFarFieldPattern_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ q xhat d =
      (κ : ℂ) ^ 2 * ∫ y, q y * Complex.exp
        (-Complex.I * (κ : ℂ) * (⟪(xhat : EuclideanSpace ℝ (Fin 2)) -
          (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω) := by rfl

private theorem norm_bornPhase_eq_one (κ : ℝ) (ξ y : E2) :
    ‖Complex.exp (-Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ) =
    ((-κ * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Integrability of the Born plane-wave phase kernel against `q ∈ L²(Ω)` when `|Ω| < ∞`. -/
theorem integrable_bornKernel {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Integrable (fun y ↦ q y * Complex.exp
      (-Complex.I * (κ : ℂ) * (⟪(xhat : EuclideanSpace ℝ (Fin 2)) -
        (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ))) (volume.restrict Ω) := by
  have : Fact (volume Ω < ⊤) := ⟨hΩ.lt_top⟩
  refine (((Lp.memLp q).integrable one_le_two).norm).mono' ((Lp.aestronglyMeasurable q).mul ?_)
    (Eventually.of_forall fun y ↦ by rw [norm_mul, norm_bornPhase_eq_one, mul_one])
  exact (by fun_prop : Continuous fun y : E2 ↦ Complex.exp
    (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))).aestronglyMeasurable

/-- Vanishing contrast produces an identically zero Born far-field pattern. -/
@[simp, grind =]
theorem bornFarFieldPattern_zero_contrast (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ 0 xhat d = 0 := by
  rw [bornFarFieldPattern_def, (integral_congr_ae ((Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).mono
    fun y hy ↦ by rw [hy, Pi.zero_apply, zero_mul])).trans (integral_zero _ _), mul_zero]

/-- Zero wavenumber produces an identically zero Born far-field pattern. -/
@[simp, grind =]
theorem bornFarFieldPattern_zero_wavenumber (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω 0 q xhat d = 0 := by simp [bornFarFieldPattern_def]

/-- Complex scalar homogeneity of `bornFarFieldPattern` in the contrast `q`. -/
theorem bornFarFieldPattern_smul (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) (c : ℂ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ (c • q) xhat d = c * bornFarFieldPattern Ω κ q xhat d := by
  rw [bornFarFieldPattern_def, bornFarFieldPattern_def, show (∫ y, (c • q) y * Complex.exp
      (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω)) =
    c * ∫ y, q y * Complex.exp
      (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω) by
    rw [← integral_const_mul]
    exact integral_congr_ae ((Lp.coeFn_smul c q).mono fun y hy ↦ by simp [hy, mul_assoc])]
  ring

/-- Negation linearity of `bornFarFieldPattern` in the contrast `q`. -/
theorem bornFarFieldPattern_neg (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ (-q) xhat d = -bornFarFieldPattern Ω κ q xhat d := by
  simpa using bornFarFieldPattern_smul Ω κ (-1 : ℂ) q xhat d

/-- Additivity of `bornFarFieldPattern` in the contrast `q` on finite-measure scatterers. -/
theorem bornFarFieldPattern_add {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q₁ q₂ : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ (q₁ + q₂) xhat d =
      bornFarFieldPattern Ω κ q₁ xhat d + bornFarFieldPattern Ω κ q₂ xhat d := by
  rw [bornFarFieldPattern_def, bornFarFieldPattern_def, bornFarFieldPattern_def,
    ← mul_add, ← integral_add (integrable_bornKernel hΩ κ q₁ xhat d)
      (integrable_bornKernel hΩ κ q₂ xhat d)]
  congr 1
  exact integral_congr_ae ((Lp.coeFn_add q₁ q₂).mono fun y hy ↦ by
    dsimp only; rw [hy, Pi.add_apply, add_mul])

/-- Subtraction linearity of `bornFarFieldPattern` in the contrast `q`. -/
theorem bornFarFieldPattern_sub {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q₁ q₂ : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ (q₁ - q₂) xhat d =
      bornFarFieldPattern Ω κ q₁ xhat d - bornFarFieldPattern Ω κ q₂ xhat d := by
  rw [sub_eq_add_neg, bornFarFieldPattern_add hΩ, bornFarFieldPattern_neg, sub_eq_add_neg]

/-- Joint continuity of `bornFarFieldPattern Ω κ q` on $S^1 \times S^1$ when $|\Omega| < \infty$. -/
@[fun_prop]
theorem continuous_bornFarFieldPattern {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ bornFarFieldPattern Ω κ q p.1 p.2) := by
  have : Fact (volume Ω < ⊤) := ⟨hΩ.lt_top⟩
  refine continuous_const.mul (continuous_of_dominated
    (fun p ↦ (integrable_bornKernel hΩ κ q p.1 p.2).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun y ↦ by rw [norm_mul, norm_bornPhase_eq_one, mul_one])
    (((Lp.memLp q).integrable one_le_two).norm) (Eventually.of_forall fun _ ↦ by fun_prop))

/-- Cauchy–Schwarz bound
$\left|\int_\Omega q(y) e^{-i \kappa (\widehat{x} - d) \cdot y}\,dy\right|^2 \le
|\Omega|\,\|q\|_{L^2(\Omega)}^2$. -/
theorem norm_integral_bornKernel_sq_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖∫ y, q y * Complex.exp
      (-Complex.I * (κ : ℂ) * (⟪(xhat : EuclideanSpace ℝ (Fin 2)) -
        (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω)‖ ^ 2 ≤
      volume.real Ω * ‖q‖ ^ 2 := by
  have : Fact (volume Ω < ⊤) := ⟨hΩ.lt_top⟩
  let μ := volume.restrict Ω
  let φ : E2 → ℂ := fun y ↦
    Complex.exp (Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))
  have hφ_norm (y : E2) : ‖φ y‖ = 1 := by
    dsimp only [φ]
    rw [show Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ) =
      ((κ * ⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hφ_lp : MemLp φ 2 μ := MemLp.of_bound (by fun_prop : Continuous φ).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by rw [hφ_norm])
  have hinner : ⟪hφ_lp.toLp φ, q⟫_ℂ = ∫ y, q y * Complex.exp
      (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hφ_lp.coeFn_toLp.mono fun y hy ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, hy]; dsimp only [φ]
    rw [← Complex.exp_conj]; simp [mul_comm]
  have hφ_sq : ‖hφ_lp.toLp φ‖ ^ 2 = volume.real Ω := by
    have hself : ⟪hφ_lp.toLp φ, hφ_lp.toLp φ⟫_ℂ = ((‖hφ_lp.toLp φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hint : ⟪hφ_lp.toLp φ, hφ_lp.toLp φ⟫_ℂ = ((volume.real Ω : ℝ) : ℂ) := by
      rw [L2.inner_def, (integral_congr_ae (hφ_lp.coeFn_toLp.mono fun y hy ↦ by
        dsimp only; rw [hy, inner_self_eq_norm_sq_to_K, hφ_norm]; norm_num) :
        (∫ y, ⟪(hφ_lp.toLp φ) y, (hφ_lp.toLp φ) y⟫_ℂ ∂μ) = ∫ _, (1 : ℂ) ∂μ), integral_const]
      simp [μ, Measure.real, Complex.real_smul]
    exact Complex.ofReal_inj.mp (hself.symm.trans hint)
  calc
    ‖∫ y, q y * Complex.exp
        (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) ∂μ‖ ^ 2
      ≤ (‖hφ_lp.toLp φ‖ * ‖q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hinner ▸ norm_inner_le_norm (hφ_lp.toLp φ) q) 2
    _ = volume.real Ω * ‖q‖ ^ 2 := by rw [mul_pow, hφ_sq]

/-- Pointwise Cauchy–Schwarz bound
$|u_B^\infty(\widehat{x}, d)| \le \kappa^2 \sqrt{|\Omega|}\,\|q\|_{L^2(\Omega)}$. -/
theorem norm_bornFarFieldPattern_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖bornFarFieldPattern Ω κ q xhat d‖ ≤ κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖ := by
  rw [bornFarFieldPattern_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
  have hsq := norm_integral_bornKernel_sq_le hΩ κ q xhat d
  rw [show volume.real Ω * ‖q‖ ^ 2 = (Real.sqrt (volume.real Ω) * ‖q‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]] at hsq
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))).2

/-- Acoustic reciprocity $u_B^\infty(\widehat{x}, d) = u_B^\infty(-d, -\widehat{x})$. -/
theorem bornFarFieldPattern_reciprocity (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω))
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ q xhat d = bornFarFieldPattern Ω κ q (-d) (-xhat) := by
  rw [bornFarFieldPattern_def, bornFarFieldPattern_def,
    show (xhat : E2) - (d : E2) = ((-d : S1) : E2) - ((-xhat : S1) : E2) by
      simp [sub_eq_add_neg, add_comm]]

/-! ### 3. Born Far-Field Operator and Hilbert–Schmidt Forward Map -/

private def bornSchurBound (Ω : Set E2) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) : ℝ≥0 :=
  ⟨2 * Real.pi * (κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖), by positivity⟩

private theorem lintegral_bornFarFieldPattern_le {Ω : Set E2} (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) (f : S1 → ℂ)
    (hf : ∀ u, ‖f u‖ ≤ κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖) :
    ∫⁻ u, ‖f u‖ₑ ∂unitCircleMeasure ≤ bornSchurBound Ω κ q := by
  calc
    ∫⁻ u, ‖f u‖ₑ ∂unitCircleMeasure
      ≤ ∫⁻ _, ENNReal.ofReal (κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖) ∂unitCircleMeasure :=
        lintegral_mono fun u ↦ ofReal_norm (f u) ▸ ENNReal.ofReal_le_ofReal (hf u)
    _ = bornSchurBound Ω κ q := by
        rw [lintegral_const, mul_comm, unitCircleMeasure_univ,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_eq_coe_nnreal (by positivity)

/-- Bounded Born far-field integral operator $F_B : L^2(S^1) \to L^2(S^1)$. -/
def bornFarFieldCLM (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) :
    Lp ℂ 2 MeasureTheory.unitCircleMeasure →L[ℂ] Lp ℂ 2 MeasureTheory.unitCircleMeasure :=
  MeasureTheory.scalarKernelCLM (bornFarFieldPattern Ω κ q) 2
    (continuous_bornFarFieldPattern hΩ κ q).aestronglyMeasurable
    (Eventually.of_forall fun xhat ↦ lintegral_bornFarFieldPattern_le κ q _
      (norm_bornFarFieldPattern_le hΩ κ q xhat))
    (Eventually.of_forall fun d ↦ lintegral_bornFarFieldPattern_le κ q _
      (fun xhat ↦ norm_bornFarFieldPattern_le hΩ κ q xhat d))

/-- Almost-everywhere integral evaluation of `bornFarFieldCLM Ω hΩ κ q`. -/
theorem coeFn_bornFarFieldCLM (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) (g : Lp ℂ 2 MeasureTheory.unitCircleMeasure) :
    bornFarFieldCLM Ω hΩ κ q g =ᵐ[MeasureTheory.unitCircleMeasure]
      fun xhat ↦ ∫ d, bornFarFieldPattern Ω κ q xhat d * g d ∂MeasureTheory.unitCircleMeasure :=
  MeasureTheory.coeFn_scalarKernelCLM g

/-- Vanishing contrast yields the zero Born far-field operator. -/
@[simp, grind =]
theorem bornFarFieldCLM_zero_contrast (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) : bornFarFieldCLM Ω hΩ κ 0 = 0 := by
  ext g : 1; refine Lp.ext ?_
  filter_upwards [coeFn_bornFarFieldCLM Ω hΩ κ 0 g,
    Lp.coeFn_zero ℂ 2 unitCircleMeasure] with xhat hx h0
  rw [hx, zero_apply, h0, Pi.zero_apply]; simp

/-- Complex scalar homogeneity of `bornFarFieldCLM` in the contrast `q`. -/
theorem bornFarFieldCLM_smul (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (c : ℂ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    bornFarFieldCLM Ω hΩ κ (c • q) = c • bornFarFieldCLM Ω hΩ κ q := by
  ext g : 1; refine Lp.ext ?_; rw [smul_apply]
  filter_upwards [coeFn_bornFarFieldCLM Ω hΩ κ (c • q) g,
    Lp.coeFn_smul c (bornFarFieldCLM Ω hΩ κ q g),
    coeFn_bornFarFieldCLM Ω hΩ κ q g] with xhat hcq hsmul hq
  rw [hcq, hsmul, Pi.smul_apply, smul_eq_mul, hq, ← integral_const_mul]
  congr 1 with d; rw [bornFarFieldPattern_smul, mul_assoc]

/-- Additivity of `bornFarFieldCLM` in the contrast `q`. -/
theorem bornFarFieldCLM_add (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q₁ q₂ : Lp ℂ 2 (volume.restrict Ω)) :
    bornFarFieldCLM Ω hΩ κ (q₁ + q₂) = bornFarFieldCLM Ω hΩ κ q₁ + bornFarFieldCLM Ω hΩ κ q₂ := by
  ext g : 1; refine Lp.ext ?_; rw [add_apply]
  have hint (q : Lp ℂ 2 (volume.restrict Ω)) (xhat : S1) :
      Integrable (fun d ↦ bornFarFieldPattern Ω κ q xhat d * g d) unitCircleMeasure :=
    ((((Lp.memLp g).integrable one_le_two).norm).const_mul
      (κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖)).mono'
      (((continuous_bornFarFieldPattern hΩ κ q).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun d ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_bornFarFieldPattern_le hΩ κ q xhat d)
          (norm_nonneg _))
  filter_upwards [coeFn_bornFarFieldCLM Ω hΩ κ (q₁ + q₂) g,
    Lp.coeFn_add (bornFarFieldCLM Ω hΩ κ q₁ g) (bornFarFieldCLM Ω hΩ κ q₂ g),
    coeFn_bornFarFieldCLM Ω hΩ κ q₁ g, coeFn_bornFarFieldCLM Ω hΩ κ q₂ g] with xhat h12 hadd h1 h2
  rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add (hint q₁ xhat) (hint q₂ xhat)]
  congr 1 with d; rw [bornFarFieldPattern_add hΩ, add_mul]

private theorem lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  have h1 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪v, v⟫_ℂ = ((∫ x, ‖v x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, show (∫ x, ⟪v x, v x⟫_ℂ ∂μ) = ∫ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) ∂μ by
      congr 1 with x; rw [inner_self_eq_norm_sq_to_K]; norm_cast]
    exact Complex.ofRealLI.integral_comp_comm (fun x ↦ ‖v x‖ ^ 2)
  exact Complex.ofReal_inj.mp (h1.symm.trans h2)

private theorem hasSum_norm_sq_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (f : H) :
    HasSum (fun m : ι ↦ ‖b.repr f m‖ ^ 2) (‖f‖ ^ 2) := by
  have hsum := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner f f)
  rw [show Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 by
    change Complex.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; norm_cast] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [b.repr_apply_apply]
  set z : ℂ := ⟪b m, f⟫_ℂ
  have hz : ⟪f, b m⟫_ℂ = conj z := by rw [← inner_conj_symm]
  rw [hz]
  change ‖z‖ ^ 2 = Complex.re (conj z * z)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem continuous_integral_norm_sq_bornFarFieldPattern {Ω : Set E2} (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    Continuous (fun xhat : S1 ↦
      ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2 ∂unitCircleMeasure) := by
  have hK := continuous_bornFarFieldPattern hΩ κ q
  refine continuous_of_dominated
    (fun _ ↦ ((hK.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable)
    (fun xhat ↦ Eventually.of_forall fun d ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_bornFarFieldPattern_le hΩ κ q xhat d) 2)
    (integrable_const ((κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖) ^ 2))
    (Eventually.of_forall fun _ ↦ (hK.comp (continuous_id.prodMk continuous_const)).norm.pow 2)

private theorem hilbertSchmidtEnergy_bornFarFieldCLM {Ω : Set E2} (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) :
    (bornFarFieldCLM Ω hΩ κ q).hilbertSchmidtEnergy circleFourierBasis =
      ENNReal.ofReal (∫ xhat, ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2
        ∂unitCircleMeasure ∂unitCircleMeasure) := by
  let K := bornFarFieldPattern Ω κ q
  let C : ℝ := κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖
  let colFun (n : ℤ) (xhat : S1) : ℂ := ∫ d, K xhat d * circleFourierFun n d ∂unitCircleMeasure
  have hK_cont : Continuous (Function.uncurry K) := continuous_bornFarFieldPattern hΩ κ q
  have hcol_cont (n : ℤ) : Continuous (colFun n) :=
    continuous_of_dominated
      (fun _ ↦ ((hK_cont.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_circleFourierFun n)).aestronglyMeasurable)
      (fun xhat ↦ Eventually.of_forall fun d ↦ by
        rw [norm_mul, norm_circleFourierFun]
        exact mul_le_mul_of_nonneg_right (norm_bornFarFieldPattern_le hΩ κ q xhat d)
          (by positivity))
      (integrable_const (C * (Real.sqrt (2 * Real.pi))⁻¹))
      (Eventually.of_forall fun _ ↦
        (hK_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have hcol_norm (n : ℤ) :
      ‖bornFarFieldCLM Ω hΩ κ q (circleFourierBasis n)‖ ^ 2 =
        ∫ xhat, ‖colFun n xhat‖ ^ 2 ∂unitCircleMeasure := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ((coeFn_bornFarFieldCLM Ω hΩ κ q (circleFourierBasis n)).mono
      fun xhat hxhat ↦ ?_)
    dsimp only; rw [hxhat]; congr 2
    exact integral_congr_ae ((coeFn_circleFourierBasis n).mono fun d hd ↦ by dsimp only; rw [hd])
  have hparseval (xhat : S1) :
      HasSum (fun n : ℤ ↦ ‖colFun n xhat‖ ^ 2) (∫ d, ‖K xhat d‖ ^ 2 ∂unitCircleMeasure) := by
    have hKx_lp : MemLp (K xhat) 2 unitCircleMeasure :=
      MemLp.of_bound (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
        (Eventually.of_forall fun d ↦ norm_bornFarFieldPattern_le hΩ κ q xhat d)
    let f := hKx_lp.toLp (K xhat)
    have hrepr (n : ℤ) : circleFourierBasis.repr f (-n) = colFun n xhat := by
      rw [circleFourierBasis_repr_apply]
      exact integral_congr_ae (hKx_lp.coeFn_toLp.mono fun d hd ↦ by
        dsimp only
        rw [circleFourierFun_neg_mode, RingHomCompTriple.comp_apply, RingHom.id_apply, hd,
          mul_comm])
    have hf_sq : ‖f‖ ^ 2 = ∫ d, ‖K xhat d‖ ^ 2 ∂unitCircleMeasure := by
      rw [lp_norm_sq_eq_integral]
      exact integral_congr_ae (hKx_lp.coeFn_toLp.mono fun d hd ↦ by dsimp only [f]; rw [hd])
    rw [← hf_sq]
    exact ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_norm_sq_repr circleFourierBasis f)).congr_fun
      fun n ↦ by simp [Equiv.neg_apply, hrepr n]
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm (n : ℤ) : ‖bornFarFieldCLM Ω hΩ κ q (circleFourierBasis n)‖ₑ ^ 2 =
      ∫⁻ xhat, ENNReal.ofReal (‖colFun n xhat‖ ^ 2) ∂unitCircleMeasure := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hcol_norm n]
    exact ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _) :
        Integrable (fun xhat ↦ ‖colFun n xhat‖ ^ 2) unitCircleMeasure))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  simp_rw [hterm]
  rw [← lintegral_tsum fun n ↦
    (((hcol_cont n).norm.measurable.pow_const 2).ennreal_ofReal).aemeasurable]
  simp_rw [show ∀ xhat : S1, (∑' n : ℤ, ENNReal.ofReal (‖colFun n xhat‖ ^ 2)) =
      ENNReal.ofReal (∫ d, ‖K xhat d‖ ^ 2 ∂unitCircleMeasure) from fun xhat ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hparseval xhat).summable,
      (hparseval xhat).tsum_eq]]
  exact (ofReal_integral_eq_lintegral_ofReal
    (((continuous_integral_norm_sq_bornFarFieldPattern hΩ κ q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) :
      Integrable (fun xhat ↦ ∫ d, ‖K xhat d‖ ^ 2 ∂unitCircleMeasure) unitCircleMeasure))
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm

/-- `bornFarFieldCLM Ω hΩ κ q` is Hilbert–Schmidt on $L^2(S^1)$. -/
theorem isHilbertSchmidt_bornFarFieldCLM (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : volume Ω ≠ ⊤) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    (bornFarFieldCLM Ω hΩ κ q).IsHilbertSchmidt := by
  rw [(bornFarFieldCLM Ω hΩ κ q).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
    circleFourierBasis, hilbertSchmidtEnergy_bornFarFieldCLM]
  exact ENNReal.ofReal_ne_top

/-- Exact Hilbert–Schmidt norm-square identity for `bornFarFieldCLM Ω hΩ κ q`. -/
theorem sq_norm_ofIsHilbertSchmidt_bornFarFieldCLM (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : volume Ω ≠ ⊤) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    ‖TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (bornFarFieldCLM Ω hΩ κ q)
      (isHilbertSchmidt_bornFarFieldCLM Ω hΩ κ q)‖ ^ 2 =
      ∫ xhat, ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2
        ∂MeasureTheory.unitCircleMeasure ∂MeasureTheory.unitCircleMeasure := by
  rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
    (bornFarFieldCLM Ω hΩ κ q).sq_hilbertSchmidtNorm circleFourierBasis,
    hilbertSchmidtEnergy_bornFarFieldCLM,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]

private def bornForwardLinearMap (Ω : Set E2) (hΩ : volume Ω ≠ ⊤) (κ : ℝ) :
    Lp ℂ 2 (volume.restrict Ω) →ₗ[ℂ]
      TauCeti.HilbertSchmidtOp ℂ (Lp ℂ 2 unitCircleMeasure) (Lp ℂ 2 unitCircleMeasure) where
  toFun q := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (bornFarFieldCLM Ω hΩ κ q)
    (isHilbertSchmidt_bornFarFieldCLM Ω hΩ κ q)
  map_add' _ _ := TauCeti.OperatorGauge.Carrier.ext <| by simp [bornFarFieldCLM_add]
  map_smul' _ _ := TauCeti.OperatorGauge.Carrier.ext <| by simp [bornFarFieldCLM_smul]

private theorem norm_bornForwardLinearMap_le {Ω : Set E2} (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) :
    ‖bornForwardLinearMap Ω hΩ κ q‖ ≤ 2 * Real.pi * κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖ := by
  have hsq : ‖bornForwardLinearMap Ω hΩ κ q‖ ^ 2 ≤
      (2 * Real.pi * κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖) ^ 2 := by
    rw [bornForwardLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      sq_norm_ofIsHilbertSchmidt_bornFarFieldCLM]
    let B : ℝ := κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖
    have hK_cont := continuous_bornFarFieldPattern hΩ κ q
    have hinner_le (xhat : S1) :
        (∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2 ∂unitCircleMeasure) ≤
          2 * Real.pi * B ^ 2 := by
      calc
        (∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2 ∂unitCircleMeasure)
          ≤ ∫ _, B ^ 2 ∂unitCircleMeasure :=
            integral_mono (((hK_cont.comp (continuous_const.prodMk continuous_id)).norm.pow 2
              ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
              Integrable _ unitCircleMeasure) (integrable_const _) fun d ↦
                pow_le_pow_left₀ (norm_nonneg _) (norm_bornFarFieldPattern_le hΩ κ q xhat d) 2
        _ = 2 * Real.pi * B ^ 2 := by rw [integral_const, unitCircleMeasure_real_univ, smul_eq_mul]
    calc
      (∫ xhat, ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2
          ∂unitCircleMeasure ∂unitCircleMeasure)
        ≤ ∫ _, 2 * Real.pi * B ^ 2 ∂unitCircleMeasure :=
          integral_mono (((continuous_integral_norm_sq_bornFarFieldPattern hΩ κ q
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
            Integrable _ unitCircleMeasure)) (integrable_const _) hinner_le
      _ = (2 * Real.pi) * (2 * Real.pi * B ^ 2) := by
          rw [integral_const, unitCircleMeasure_real_univ, smul_eq_mul]
      _ = (2 * Real.pi * κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖) ^ 2 := by dsimp only [B]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Bounded linear Born forward map $T_B : L^2(\Omega) \to \mathrm{HS}(L^2(S^1))$. -/
def bornForwardMap (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ]
      TauCeti.HilbertSchmidtOp ℂ (Lp ℂ 2 MeasureTheory.unitCircleMeasure)
        (Lp ℂ 2 MeasureTheory.unitCircleMeasure) :=
  (bornForwardLinearMap Ω hΩ κ).mkContinuous
    (2 * Real.pi * κ ^ 2 * Real.sqrt (volume.real Ω)) (norm_bornForwardLinearMap_le hΩ κ)

/-- Evaluation of `bornForwardMap Ω hΩ κ` into `TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt`. -/
theorem bornForwardMap_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) :
    bornForwardMap Ω hΩ κ q =
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (bornFarFieldCLM Ω hΩ κ q)
        (isHilbertSchmidt_bornFarFieldCLM Ω hΩ κ q) := by rfl

/-- Underlying continuous linear map of `bornForwardMap Ω hΩ κ q` is `bornFarFieldCLM Ω hΩ κ q`. -/
@[simp, grind =]
theorem toContinuousLinearMap_bornForwardMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : volume Ω ≠ ⊤) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    (bornForwardMap Ω hΩ κ q).toContinuousLinearMap = bornFarFieldCLM Ω hΩ κ q := by rfl

/-- Squared Hilbert–Schmidt norm of `bornForwardMap Ω hΩ κ q`. -/
theorem sq_norm_bornForwardMap_apply (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    ‖bornForwardMap Ω hΩ κ q‖ ^ 2 =
      ∫ xhat, ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2
        ∂MeasureTheory.unitCircleMeasure ∂MeasureTheory.unitCircleMeasure :=
  sq_norm_ofIsHilbertSchmidt_bornFarFieldCLM Ω hΩ κ q

/-- Kernel-norm bound on `‖bornForwardMap Ω hΩ κ q‖ ^ 2` in terms of the Born Fourier integral. -/
theorem sq_norm_bornForwardMap_apply_le (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤)
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) :
    ‖bornForwardMap Ω hΩ κ q‖ ^ 2 ≤
      κ ^ 4 * ∫ xhat, ∫ d, ‖∫ y, q y * Complex.exp
        (-Complex.I * (κ : ℂ) * (⟪(xhat : EuclideanSpace ℝ (Fin 2)) -
          (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ)) ∂(volume.restrict Ω)‖ ^ 2
        ∂MeasureTheory.unitCircleMeasure ∂MeasureTheory.unitCircleMeasure := by
  rw [sq_norm_bornForwardMap_apply]
  refine le_of_eq ?_
  rw [← integral_const_mul]; congr 1 with xhat; rw [← integral_const_mul]; congr 1 with d
  rw [bornFarFieldPattern_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl,
    show |κ| ^ 4 = κ ^ 4 by calc |κ| ^ 4 = (|κ| ^ 2) ^ 2 := by ring
      _ = (κ ^ 2) ^ 2 := by rw [sq_abs]
      _ = κ ^ 4 := by ring]

/-- Operator-norm bound $\|T_B\| \le 2 \pi \kappa^2 \sqrt{|\Omega|}$ for `bornForwardMap`. -/
theorem norm_bornForwardMap_le (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤) (κ : ℝ) :
    ‖bornForwardMap Ω hΩ κ‖ ≤ 2 * Real.pi * κ ^ 2 * Real.sqrt (volume.real Ω) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### 4. Ewald Disk Geometry and Inverse Born Scattering Uniqueness -/

/-- Ewald frequency set $\{\kappa(\widehat{x} - d) : \widehat{x}, d \in S^1\} \subseteq
\mathbb{R}^2$. -/
def ewaldFrequencySet (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ : EuclideanSpace ℝ (Fin 2) |
    ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ξ = κ • (xhat - d)}

/-- Definitional characterization of `ewaldFrequencySet`. -/
theorem ewaldFrequencySet_def (κ : ℝ) :
    ewaldFrequencySet κ =
      {ξ : EuclideanSpace ℝ (Fin 2) |
        ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∃ d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ξ = κ • (xhat - d)} := by rfl

/-- Membership characterization for `ewaldFrequencySet`. -/
@[simp, grind =]
theorem mem_ewaldFrequencySet_iff (κ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ∈ ewaldFrequencySet κ ↔
      ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ξ = κ • (xhat - d) := by rfl

/-- In 2D, `ewaldFrequencySet κ` equals the closed origin-centered disk $\overline{B_{2\kappa}(0)}$.
-/
theorem ewaldFrequencySet_eq_closedBall {κ : ℝ} (hκ : 0 ≤ κ) :
    ewaldFrequencySet κ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * κ) :=
  EuclideanSpace.image_smul_sphere_sub_sphere (by decide : 2 ≤ 2) hκ

/-- Open frequency ball $B_{2\kappa}(0)$ is contained in `ewaldFrequencySet κ` for $\kappa \ge 0$.
-/
theorem ball_subset_ewaldFrequencySet {κ : ℝ} (hκ : 0 ≤ κ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * κ) ⊆ ewaldFrequencySet κ :=
  EuclideanSpace.ball_subset_image_smul_sphere_sub_sphere (by decide : 2 ≤ 2) hκ

private theorem eq_zero_of_continuous_nonneg_integral_unitCircleMeasure_eq_zero {g : S1 → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : ∫ u, g u ∂unitCircleMeasure = 0) : ∀ u, g u = 0 := by
  intro u₀; by_contra hu₀
  have hpos : 0 < g u₀ := lt_of_le_of_ne (hg_nonneg u₀) (Ne.symm hu₀)
  let θ₀ : ℝ := InnerProductSpace.planarArg (u₀ : E2)
  let G : ℝ → ℝ := fun θ ↦ g (InnerProductSpace.polarUnitSphere θ)
  have hG_cont : Continuous G := hg_cont.comp InnerProductSpace.continuous_polarUnitSphere
  have hG₀ : G θ₀ = g u₀ := by dsimp only [G, θ₀]; rw [InnerProductSpace.polarUnitSphere_planarArg]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hG_cont.continuousAt.eventually (Ici_mem_nhds (by linarith [hG₀] : g u₀ / 2 < G θ₀)))
  let ε : ℝ := min (δ / 2) (Real.pi / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
  have hlow_on : ∀ θ ∈ Ioc (θ₀ - ε) (θ₀ + ε), g u₀ / 2 ≤ G θ := fun θ hθ ↦ by
    refine hδ (Real.dist_eq θ θ₀ ▸ abs_lt.mpr ?_)
    have hlt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hint_eq := integral_unitCircleMeasure_eq_intervalIntegral (θ₀ - Real.pi) g
  rw [hg_int, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hint_eq
  have hsub : Ioc (θ₀ - ε) (θ₀ + ε) ⊆ Ioc (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi) :=
    fun θ hθ ↦ ⟨by linarith [hθ.1, min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos],
      by linarith [hθ.2, min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]⟩
  have hle1 : (∫ θ in Ioc (θ₀ - ε) (θ₀ + ε), G θ) ≤
      ∫ θ in Ioc (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi), G θ :=
    setIntegral_mono_set hG_cont.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ hg_nonneg _) (Eventually.of_forall hsub)
  have hle2 : (∫ _ in Ioc (θ₀ - ε) (θ₀ + ε), g u₀ / 2) ≤ ∫ θ in Ioc (θ₀ - ε) (θ₀ + ε), G θ :=
    setIntegral_mono_on ((continuous_const : Continuous fun _ : ℝ ↦ g u₀ / 2).integrableOn_Ioc)
      hG_cont.integrableOn_Ioc measurableSet_Ioc hlow_on
  have hconst : (∫ _ in Ioc (θ₀ - ε) (θ₀ + ε), g u₀ / 2) = ε * g u₀ := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  linarith [mul_pos hε_pos hpos]

/-- Uniqueness of inverse Born scattering at fixed positive wavenumber $\kappa > 0$ on any bounded
measurable domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem bornForwardMap_injective {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) :
    Function.Injective (bornForwardMap Ω hΩb.measure_lt_top.ne κ) := by
  let hΩ : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  intro q₁ q₂ hq12
  let q := q₁ - q₂
  have hnorm_zero : ∫ xhat, ∫ d, ‖bornFarFieldPattern Ω κ q xhat d‖ ^ 2
      ∂unitCircleMeasure ∂unitCircleMeasure = 0 := by
    rw [← sq_norm_bornForwardMap_apply Ω hΩ κ q, show q = q₁ - q₂ from rfl, map_sub, hq12,
      sub_self, norm_zero, zero_pow two_ne_zero]
  have hK_cont := continuous_bornFarFieldPattern hΩ κ q
  have houter_zero := eq_zero_of_continuous_nonneg_integral_unitCircleMeasure_eq_zero
    (continuous_integral_norm_sq_bornFarFieldPattern hΩ κ q)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hnorm_zero
  refine sub_eq_zero.mp (MeasureTheory.eq_zero_of_bornKernel_eq_zero_lp (by decide : 2 ≤ 2)
    hΩm hΩb q hκ fun xhat hxhat dir hdir ↦ ?_)
  have h0 : bornFarFieldPattern Ω κ q ⟨xhat, hxhat⟩ ⟨dir, hdir⟩ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (eq_zero_of_continuous_nonneg_integral_unitCircleMeasure_eq_zero
        (((hK_cont.comp (continuous_const.prodMk continuous_id)).norm).pow 2)
        (fun _ ↦ sq_nonneg _) (houter_zero ⟨xhat, hxhat⟩) ⟨dir, hdir⟩))
  rw [bornFarFieldPattern_def] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ.ne'))

end Papers.arxiv_2606_05977

end
