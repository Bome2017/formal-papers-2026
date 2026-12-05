module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2608_22903.PMLMaxwell

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Green-Tensor Validation, Benchmark Media, and Scaling Metrics

Formalizes under standard Lean axioms Sections 5 and 6 of `arXiv:2608.22903v1`:
physical domain $\Omega_{\mathrm{ph}} = [-1, 1]^3$, outgoing scalar and $z$-directed Maxwell
dipole Green fields (smoothness, Helmholtz PDE, exterior Maxwell satisfaction, Silver--Müller
radiation), distance-gained error $\mathrm{Err}$, all four Section 6 isotropic media with
`IsRegularEMMedium` regularity proofs, discretization protocol, and scaling efficiencies.

Corresponds to `maxwell3g.tex` (`arXiv:2608.22903v1`),
Sections 5--6 (lines 1082--1793). Source discrepancies: none.
-/

public section
namespace Papers.arxiv_2608_22903
open Matrix Electromagnetism
open scoped Matrix

/-! ### Physical Domain, Point Sources, and Homogeneous Wavenumber -/

/-- Physical domain $\Omega_{\mathrm{ph}} = [-1, 1]^3 \subset \mathbb{R}^3$. -/
def physicalCube : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1
lemma physicalCube_def : physicalCube = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := by rfl
@[simp, grind =] lemma mem_physicalCube_iff {x : Vec3R} :
    x ∈ physicalCube ↔ ∀ i : Fin 3, -1 ≤ x i ∧ x i ≤ 1 := by
  rw [physicalCube_def]; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
theorem zero_mem_physicalCube : (0 : Vec3R) ∈ physicalCube := by simp
theorem isCompact_physicalCube : IsCompact physicalCube :=
  physicalCube_def ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Discrete Nédélec point-source location $\bm{x}_s = (0.00134333, 0.50134295, 0.00134333)$. -/
def pointSourceLoc : Vec3R := ![0.00134333, 0.50134295, 0.00134333]
lemma pointSourceLoc_def : pointSourceLoc = ![0.00134333, 0.50134295, 0.00134333] := by rfl
@[simp, grind =] lemma pointSourceLoc_apply (i : Fin 3) :
    pointSourceLoc i = ![0.00134333, 0.50134295, 0.00134333] i := by rfl
theorem pointSourceLoc_mem_physicalCube : pointSourceLoc ∈ physicalCube := by
  rw [mem_physicalCube_iff]; intro i; fin_cases i <;> norm_num

/-- Source center $(0, 0.5, 0)$ used for the heterogeneous benchmark media. -/
def sweepingSourceCenter : Vec3R := ![0, 0.5, 0]
lemma sweepingSourceCenter_def : sweepingSourceCenter = ![0, 0.5, 0] := by rfl
@[simp, grind =] lemma sweepingSourceCenter_apply (i : Fin 3) :
    sweepingSourceCenter i = ![0, 0.5, 0] i := by rfl
theorem sweepingSourceCenter_mem_physicalCube : sweepingSourceCenter ∈ physicalCube := by
  rw [mem_physicalCube_iff]; intro i; fin_cases i <;> norm_num

/-- Homogeneous medium wavenumber $k = k_0 \sqrt{\varepsilon_r \mu_r}$. -/
noncomputable def homogWavenumber (k₀ ε_r μ_r : ℝ) : ℝ := k₀ * Real.sqrt (ε_r * μ_r)
lemma homogWavenumber_def (k₀ ε_r μ_r : ℝ) :
    homogWavenumber k₀ ε_r μ_r = k₀ * Real.sqrt (ε_r * μ_r) := by rfl
@[simp, grind =] lemma homogWavenumber_apply (k₀ ε_r μ_r : ℝ) :
    homogWavenumber k₀ ε_r μ_r = k₀ * Real.sqrt (ε_r * μ_r) := by rfl
theorem homogWavenumber_pos {k₀ ε_r μ_r : ℝ} (hk₀ : 0 < k₀) (hε : 0 < ε_r) (hμ : 0 < μ_r) :
    0 < homogWavenumber k₀ ε_r μ_r := mul_pos hk₀ (Real.sqrt_pos.mpr (mul_pos hε hμ))
theorem homogWavenumber_nonneg {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (ε_r μ_r : ℝ) :
    0 ≤ homogWavenumber k₀ ε_r μ_r := mul_nonneg hk₀ (Real.sqrt_nonneg _)
theorem homogWavenumber_ne_zero {k₀ ε_r μ_r : ℝ} (hk₀ : k₀ ≠ 0) (hε : 0 < ε_r) (hμ : 0 < μ_r) :
    homogWavenumber k₀ ε_r μ_r ≠ 0 := mul_ne_zero hk₀ (Real.sqrt_pos.mpr (mul_pos hε hμ)).ne'
theorem homogWavenumber_sq (k₀ : ℝ) {ε_r μ_r : ℝ} (hε : 0 ≤ ε_r) (hμ : 0 ≤ μ_r) :
    homogWavenumber k₀ ε_r μ_r ^ 2 = k₀ ^ 2 * ε_r * μ_r := by
  rw [homogWavenumber_def, mul_pow, Real.sq_sqrt (mul_nonneg hε hμ)]; ring

/-! ### Outgoing Scalar Helmholtz Green Function and PDE -/

/-- Outgoing scalar Helmholtz Green function
$G_k(x, x_s) = \frac{\exp(i k |x - x_s|)}{4 \pi |x - x_s|}$. -/
noncomputable def helmholtzGreen (k : ℝ) (x_s x : Vec3R) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ)) /
    (4 * (Real.pi : ℂ) * (euclidNormR (x - x_s) : ℂ))
lemma helmholtzGreen_def (k : ℝ) (x_s x : Vec3R) :
    helmholtzGreen k x_s x = Complex.exp (Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ)) /
      (4 * (Real.pi : ℂ) * (euclidNormR (x - x_s) : ℂ)) := by rfl
@[grind =] lemma helmholtzGreen_apply (k : ℝ) (x_s x : Vec3R) :
    helmholtzGreen k x_s x = Complex.exp (Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ)) /
      (4 * (Real.pi : ℂ) * (euclidNormR (x - x_s) : ℂ)) := by rfl

theorem norm_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s) :
    ‖helmholtzGreen k x_s x‖ = (4 * Real.pi * euclidNormR (x - x_s))⁻¹ := by
  have hr : 0 < euclidNormR (x - x_s) := euclidNormR_pos (sub_ne_zero.mpr hx)
  rw [helmholtzGreen_def, norm_div, show Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ) =
      ((k * euclidNormR (x - x_s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, show (4 : ℂ) * (Real.pi : ℂ) * (euclidNormR (x - x_s) : ℂ) =
      ((4 * Real.pi * euclidNormR (x - x_s) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]

private noncomputable def greenFactor1 (k r : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) * (r : ℂ) - 1) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
    (4 * (Real.pi : ℂ) * (r : ℂ) ^ 3)
private noncomputable def greenFactor2 (k r : ℝ) : ℂ :=
  (-(k : ℂ) ^ 2 * (r : ℂ) ^ 2 - 3 * Complex.I * (k : ℂ) * (r : ℂ) + 3) *
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ) ^ 5)

private lemma green_ne_zero {x_s x : Vec3R} (hx : x ≠ x_s) :
    (euclidNormR (x - x_s) : ℂ) ≠ 0 ∧ (Real.pi : ℂ) ≠ 0 :=
  ⟨Complex.ofReal_ne_zero.mpr (euclidNormR_pos (sub_ne_zero.mpr hx)).ne',
   Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'⟩

private theorem contDiffAt_ofReal_euclidNormR_sub {x_s x : Vec3R} (hx : x ≠ x_s)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun y ↦ (euclidNormR (y - x_s) : ℂ)) x := by
  have hc (m : Fin 3) : ContDiff ℝ n (fun y : Vec3R ↦ (y m - x_s m) ^ 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).contDiff.sub
      contDiff_const).pow 2
  have hsq : ContDiff ℝ n (fun y : Vec3R ↦ normSqR (y - x_s)) := by
    simpa [normSqR_eq_sum_sq, Pi.sub_apply] using ((hc 0).add (hc 1)).add (hc 2)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hsq.contDiffAt.sqrt (normSqR_pos (sub_ne_zero.mpr hx)).ne')

private theorem contDiffAt_greenFactor_div {x_s x : Vec3R} (hx : x ≠ x_s) {n : WithTop ℕ∞}
    (m : ℕ) {num : Vec3R → ℂ} (hnum : ContDiffAt ℝ n num x) : ContDiffAt ℝ n
      (fun y ↦ num y / (4 * (Real.pi : ℂ) * (euclidNormR (y - x_s) : ℂ) ^ m)) x := by
  rcases green_ne_zero hx with ⟨hrne, hpi⟩; simp only [div_eq_mul_inv]
  exact hnum.mul (((contDiffAt_const (c := 4 * (Real.pi : ℂ))).mul
    ((contDiffAt_ofReal_euclidNormR_sub hx).pow m)).inv
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi) (pow_ne_zero m hrne)))

private theorem contDiffAt_greenFactor1_comp (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun y ↦ greenFactor1 k (euclidNormR (y - x_s))) x :=
  contDiffAt_greenFactor_div hx 3 ((((contDiffAt_const (c := Complex.I * (k : ℂ))).mul
    (contDiffAt_ofReal_euclidNormR_sub hx)).sub (contDiffAt_const (c := (1 : ℂ)))).mul
    (((contDiffAt_const (c := Complex.I * (k : ℂ))).mul
      (contDiffAt_ofReal_euclidNormR_sub hx)).cexp))

/-- `helmholtzGreen k x_s` is `C^n` (including analytic `⊤`) at every `x ≠ x_s`. -/
theorem contDiffAt_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (helmholtzGreen k x_s) x :=
  (contDiffAt_greenFactor_div hx 1 (((contDiffAt_const (c := Complex.I * (k : ℂ))).mul
    (contDiffAt_ofReal_euclidNormR_sub hx)).cexp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp only [helmholtzGreen_def, pow_one])

private theorem hasDerivAt_ofReal_id (r : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).congr_deriv (by simp)

private theorem hasDerivAt_cexp_mul (k r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      ((Complex.I * (k : ℂ)) • Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) r :=
  (Complex.hasDerivAt_exp _).scomp r
    (((hasDerivAt_ofReal_id r).const_mul (Complex.I * (k : ℂ))).congr_deriv (mul_one _))

private theorem hasDerivAt_greenFactor0 (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) /
      (4 * (Real.pi : ℂ) * (t : ℂ))) ((r : ℂ) * greenFactor1 k r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ((hasDerivAt_cexp_mul k r).div ((hasDerivAt_ofReal_id r).const_mul (4 * (Real.pi : ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hrC)).congr_deriv ?_
  simp only [greenFactor1, smul_eq_mul, mul_one]; field_simp [hrC, hpi]

private theorem hasDerivAt_greenFactor1 (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (greenFactor1 k) ((r : ℂ) * greenFactor2 k r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hid := hasDerivAt_ofReal_id r
  refine (((((hid.const_mul (Complex.I * (k : ℂ))).sub_const 1).congr_deriv (mul_one _)).mul
    (hasDerivAt_cexp_mul k r)).div ((hid.pow 3).const_mul (4 * (Real.pi : ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi) (pow_ne_zero 3 hrC))).congr_deriv ?_
  simp only [greenFactor2, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, mul_one]
  field_simp [hrC, hpi]; ring_nf; rw [Complex.I_sq]; ring

private theorem partialDerivC_radial {f : ℝ → ℂ} {f₁ : ℂ} {x_s x : Vec3R} (hx : x ≠ x_s)
    (hf : HasDerivAt f ((euclidNormR (x - x_s) : ℂ) * f₁) (euclidNormR (x - x_s))) (i : Fin 3) :
    partialDerivC i (fun y ↦ f (euclidNormR (y - x_s))) x = ((x i - x_s i : ℝ) : ℂ) * f₁ := by
  let pr := fun m : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m
  have hsq : HasFDerivAt (fun y : Vec3R ↦ normSqR (y - x_s))
      (∑ m : Fin 3, (2 * (x m - x_s m)) • pr m) x := by
    rw [show (fun y : Vec3R ↦ normSqR (y - x_s)) = fun y ↦ ∑ m : Fin 3, (y m - x_s m) ^ 2 from
      funext fun y ↦ by simp [normSqR_eq_sum_sq, Fin.sum_univ_three]]
    exact HasFDerivAt.fun_sum fun m _ ↦
      ((pr m).hasFDerivAt.sub_const (x_s m)).pow 2 |>.congr_fderiv (by ext v; simp [pr])
  have hnorm : HasFDerivAt (fun y ↦ euclidNormR (y - x_s))
      ((1 / (2 * euclidNormR (x - x_s))) • ∑ m : Fin 3, (2 * (x m - x_s m)) • pr m) x := by
    simpa [euclidNormR_def] using hsq.sqrt (normSqR_pos (sub_ne_zero.mpr hx)).ne'
  have hcomp : HasFDerivAt (fun y ↦ f (euclidNormR (y - x_s))) _ x := hf.hasFDerivAt.comp x hnorm
  rcases green_ne_zero hx with ⟨hrC, _⟩
  rw [partialDerivC_def, hcomp.fderiv]; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, stdBasisR_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, pr]; field_simp [hrC]

private theorem partialDerivC_helmholtzGreen_aux (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s)
    (i : Fin 3) : partialDerivC i (helmholtzGreen k x_s) x =
      ((x i - x_s i : ℝ) : ℂ) * greenFactor1 k (euclidNormR (x - x_s)) :=
  partialDerivC_radial hx (hasDerivAt_greenFactor0 k (euclidNormR_pos (sub_ne_zero.mpr hx)).ne') i

/-- Closed-form first partial derivative of `helmholtzGreen k x_s` away from `x_s`. -/
theorem partialDerivC_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s) (i : Fin 3) :
    partialDerivC i (helmholtzGreen k x_s) x =
      ((x i - x_s i : ℝ) : ℂ) * ((Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ) - 1) /
        (euclidNormR (x - x_s) : ℂ) ^ 2) * helmholtzGreen k x_s x := by
  rcases green_ne_zero hx with ⟨hrne, hpi⟩
  rw [partialDerivC_helmholtzGreen_aux k hx i, greenFactor1, helmholtzGreen_def]
  field_simp [hrne, hpi]

private theorem partialDerivC_partialDerivC_helmholtzGreen_aux (k : ℝ) {x_s x : Vec3R}
    (hx : x ≠ x_s) (i j : Fin 3) : partialDerivC j (partialDerivC i (helmholtzGreen k x_s)) x =
      (if i = j then (1 : ℂ) else 0) * greenFactor1 k (euclidNormR (x - x_s)) +
        ((x i - x_s i : ℝ) : ℂ) * ((x j - x_s j : ℝ) : ℂ) *
          greenFactor2 k (euclidNormR (x - x_s)) := by
  have hev : partialDerivC i (helmholtzGreen k x_s) =ᶠ[nhds x] fun y ↦
      ((y i - x_s i : ℝ) : ℂ) * greenFactor1 k (euclidNormR (y - x_s)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact partialDerivC_helmholtzGreen_aux k hy i
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hf : HasFDerivAt (fun y : Vec3R ↦ ((y i - x_s i : ℝ) : ℂ)) (Complex.ofRealCLM.comp pr) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (pr.hasFDerivAt.sub_const (x_s i))
  have hdiff2 : DifferentiableAt ℝ (fun y : Vec3R ↦ greenFactor1 k (euclidNormR (y - x_s))) x :=
    (contDiffAt_greenFactor1_comp k hx (n := 1)).differentiableAt one_ne_zero
  have hcoord : partialDerivC j (fun y : Vec3R ↦ ((y i - x_s i : ℝ) : ℂ)) x =
      if i = j then 1 else 0 := by
    rw [partialDerivC_def, hf.fderiv]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, stdBasisR_apply, Complex.ofRealCLM_apply, pr]
    by_cases hij : i = j <;> simp [hij]
  rw [partialDerivC_congr_nhds hev j, partialDerivC_smul_field hf.differentiableAt hdiff2 j,
    hcoord, partialDerivC_radial hx
      (hasDerivAt_greenFactor1 k (euclidNormR_pos (sub_ne_zero.mpr hx)).ne') j]; ring

/-- Closed-form second partial derivative of `helmholtzGreen k x_s` away from `x_s`. -/
theorem partialDerivC_partialDerivC_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s)
    (i j : Fin 3) : partialDerivC j (partialDerivC i (helmholtzGreen k x_s)) x =
      ((if i = j then (1 : ℂ) else 0) * ((Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ) - 1) /
            (euclidNormR (x - x_s) : ℂ) ^ 2) +
        ((x i - x_s i : ℝ) : ℂ) * ((x j - x_s j : ℝ) : ℂ) *
          ((-(k : ℂ) ^ 2 * (euclidNormR (x - x_s) : ℂ) ^ 2 -
            3 * Complex.I * (k : ℂ) * (euclidNormR (x - x_s) : ℂ) + 3) /
            (euclidNormR (x - x_s) : ℂ) ^ 4)) * helmholtzGreen k x_s x := by
  rcases green_ne_zero hx with ⟨hrne, hpi⟩
  rw [partialDerivC_partialDerivC_helmholtzGreen_aux k hx i j, greenFactor1, greenFactor2,
    helmholtzGreen_def]; field_simp [hrne, hpi]

/-- Scalar Helmholtz PDE $(\Delta + k^2) G_k(x, x_s) = 0$ for all $x \ne x_s$. -/
theorem laplacian_helmholtzGreen_eq_zero (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s) :
    partialDerivC 0 (partialDerivC 0 (helmholtzGreen k x_s)) x +
      partialDerivC 1 (partialDerivC 1 (helmholtzGreen k x_s)) x +
      partialDerivC 2 (partialDerivC 2 (helmholtzGreen k x_s)) x +
      (k ^ 2 : ℂ) * helmholtzGreen k x_s x = 0 := by
  rcases green_ne_zero hx with ⟨hrne, hpi⟩
  have hsq : ((x 0 - x_s 0 : ℝ) : ℂ) ^ 2 + ((x 1 - x_s 1 : ℝ) : ℂ) ^ 2 +
      ((x 2 - x_s 2 : ℝ) : ℂ) ^ 2 = (euclidNormR (x - x_s) : ℂ) ^ 2 := by
    symm; rw [← Complex.ofReal_pow, euclidNormR_sq, normSqR_eq_sum_sq]
    simp [Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_pow]
  rw [partialDerivC_partialDerivC_helmholtzGreen_aux k hx 0 0,
    partialDerivC_partialDerivC_helmholtzGreen_aux k hx 1 1,
    partialDerivC_partialDerivC_helmholtzGreen_aux k hx 2 2]; simp only [↓reduceIte]
  rw [show ∀ a b c g1 g2 s : ℂ, (1 * g1 + a * a * g2) + (1 * g1 + b * b * g2) +
    (1 * g1 + c * c * g2) + s = 3 * g1 + (a ^ 2 + b ^ 2 + c ^ 2) * g2 + s from
    fun _ _ _ _ _ _ ↦ by ring, hsq]
  simp only [greenFactor1, greenFactor2, helmholtzGreen_def]; field_simp [hrne, hpi]; ring

/-! ### Maxwell Dipole Green Electric Field, Exterior Maxwell PDE, and Silver--Müller -/

/-- Full $z$-directed Maxwell dipole Green electric field
$E(x) = (I + k^{-2} \nabla \nabla \cdot)(c_{\mathrm{src}} G_k(x, x_s) e_z)$. -/
noncomputable def maxwellDipoleElectricField (k : ℝ) (c_src : ℂ) (x_s x : Vec3R) : Vec3C :=
  fun i ↦ c_src * ((if i = 2 then helmholtzGreen k x_s x else 0) +
    ((k ^ 2 : ℝ) : ℂ)⁻¹ * partialDerivC i (partialDerivC 2 (helmholtzGreen k x_s)) x)
lemma maxwellDipoleElectricField_def (k : ℝ) (c_src : ℂ) (x_s x : Vec3R) :
    maxwellDipoleElectricField k c_src x_s x = fun i ↦ c_src * ((if i = 2 then
      helmholtzGreen k x_s x else 0) + ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        partialDerivC i (partialDerivC 2 (helmholtzGreen k x_s)) x) := by rfl
@[simp, grind =] lemma maxwellDipoleElectricField_apply (k : ℝ) (c_src : ℂ) (x_s x : Vec3R)
    (i : Fin 3) : maxwellDipoleElectricField k c_src x_s x i = c_src * ((if i = 2 then
      helmholtzGreen k x_s x else 0) + ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        partialDerivC i (partialDerivC 2 (helmholtzGreen k x_s)) x) := by rfl

/-- Reference $z$-component $E_z^{\mathrm{ref}} = c_{\mathrm{src}} (1 + k^{-2} \partial_{zz})
G_k(x, x_s)$ of the $z$-directed Maxwell dipole Green tensor. -/
noncomputable def maxwellDipoleEz (k : ℝ) (c_src : ℂ) (x_s x : Vec3R) : ℂ :=
  maxwellDipoleElectricField k c_src x_s x 2
lemma maxwellDipoleEz_def (k : ℝ) (c_src : ℂ) (x_s x : Vec3R) :
    maxwellDipoleEz k c_src x_s x = maxwellDipoleElectricField k c_src x_s x 2 := by rfl
@[simp, grind =] lemma maxwellDipoleEz_apply (k : ℝ) (c_src : ℂ) (x_s x : Vec3R) :
    maxwellDipoleEz k c_src x_s x = c_src * (helmholtzGreen k x_s x +
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * partialDerivC 2 (partialDerivC 2 (helmholtzGreen k x_s)) x) := by
  simp [maxwellDipoleEz_def]

private theorem contDiffAt_partialDerivC_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s)
    (i : Fin 3) {n : WithTop ℕ∞} : ContDiffAt ℝ n (partialDerivC i (helmholtzGreen k x_s)) x :=
  ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.sub contDiff_const).contDiffAt)).mul
    (contDiffAt_greenFactor1_comp k hx)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact partialDerivC_helmholtzGreen_aux k hy i)

private theorem contDiffAt_partialDerivC2_helmholtzGreen (k : ℝ) {x_s x : Vec3R} (hx : x ≠ x_s)
    (i j : Fin 3) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (partialDerivC j (partialDerivC i (helmholtzGreen k x_s))) x :=
  (ContinuousLinearMap.apply ℝ ℂ (stdBasisR j)).contDiff.contDiffAt.comp x
    ((contDiffAt_partialDerivC_helmholtzGreen k hx i (n := n + 1)).fderiv_right (le_refl _))

/-- Smoothness of `maxwellDipoleElectricField k c_src x_s` away from `x_s`. -/
theorem contDiffAt_maxwellDipoleElectricField (k : ℝ) (c_src : ℂ) {x_s x : Vec3R}
    (hx : x ≠ x_s) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (maxwellDipoleElectricField k c_src x_s) x := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_const.mul ((?_: ContDiffAt ℝ n _ x).add
    (contDiffAt_const.mul (contDiffAt_partialDerivC2_helmholtzGreen k hx 2 i)))
  by_cases hi : i = 2 <;> simp only [hi, ↓reduceIte]
  · exact contDiffAt_helmholtzGreen k hx
  · exact contDiffAt_const

/-- Exact curl of the $z$-directed Maxwell dipole field away from `x_s`:
$\nabla \times E(x) = c_{\mathrm{src}} (\nabla G_k(x) \times e_z)$. -/
theorem curl3DC_maxwellDipoleElectricField (k : ℝ) (c_src : ℂ) {x_s x : Vec3R} (hx : x ≠ x_s) :
    curl3DC (maxwellDipoleElectricField k c_src x_s) x =
      c_src • (grad3DC (helmholtzGreen k x_s) x ⨯₃ realToComplexVec (stdBasisR 2)) := by
  let e2C := realToComplexVec (stdBasisR 2)
  have hev : maxwellDipoleElectricField k c_src x_s =ᶠ[nhds x]
      fun y ↦ c_src • (helmholtzGreen k x_s y • e2C) +
        (c_src * ((k ^ 2 : ℝ) : ℂ)⁻¹) • grad3DC (partialDerivC 2 (helmholtzGreen k x_s)) y := by
    filter_upwards with y; ext i; fin_cases i <;>
      simp [e2C, maxwellDipoleElectricField_apply, grad3DC_apply, stdBasisR_apply] <;> ring
  have hg := (contDiffAt_helmholtzGreen k hx (n := 1)).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ (grad3DC (partialDerivC 2 (helmholtzGreen k x_s))) x :=
    differentiableAt_pi.mpr fun i ↦
      (contDiffAt_partialDerivC2_helmholtzGreen k hx 2 i (n := 1)).differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun y ↦ c_src • (helmholtzGreen k x_s y • e2C)) x :=
    (hg.smul (differentiableAt_const _)).const_smul c_src
  have hv : DifferentiableAt ℝ (fun y ↦ (c_src * ((k ^ 2 : ℝ) : ℂ)⁻¹) •
      grad3DC (partialDerivC 2 (helmholtzGreen k x_s)) y) x :=
    hgd.const_smul (c_src * ((k ^ 2 : ℝ) : ℂ)⁻¹)
  have h1 : curl3DC (fun y ↦ c_src • (helmholtzGreen k x_s y • e2C)) x =
      c_src • curl3DC (fun y ↦ helmholtzGreen k x_s y • e2C) x :=
    curl3DC_smul c_src (hg.smul (differentiableAt_const (c := e2C)))
  rw [curl3DC_congr_nhds hev, curl3DC_add hu hv, curl3DC_smul (c_src * ((k ^ 2 : ℝ) : ℂ)⁻¹) hgd,
    curl3DC_grad3DC (contDiffAt_partialDerivC_helmholtzGreen k hx 2), smul_zero, add_zero, h1,
    curl3DC_smul_field hg (differentiableAt_const (c := e2C)), curl3DC_const, smul_zero, add_zero]

private theorem curl3DC_maxwellDipole_eventuallyEq (k : ℝ) (c_src : ℂ) {x_s x : Vec3R}
    (hx : x ≠ x_s) : curl3DC (maxwellDipoleElectricField k c_src x_s) =ᶠ[nhds x] fun y ↦
      ![c_src * partialDerivC 1 (helmholtzGreen k x_s) y,
        -(c_src * partialDerivC 0 (helmholtzGreen k x_s) y), 0] := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [curl3DC_maxwellDipoleElectricField k c_src hy]
  ext i; fin_cases i <;> simp [cross_apply, grad3DC_apply, stdBasisR_apply]

/-- Double-curl Helmholtz identity away from `x_s`:
$\nabla \times (\nabla \times E) - k^2 E = 0$. -/
theorem curlCurl3DC_maxwellDipoleElectricField_sub {k : ℝ} (hk : k ≠ 0) (c_src : ℂ)
    {x_s x : Vec3R} (hx : x ≠ x_s) : curlCurl3DC (maxwellDipoleElectricField k c_src x_s) x -
      (k ^ 2 : ℂ) • maxwellDipoleElectricField k c_src x_s x = 0 := by
  rw [curlCurl3DC_def, curl3DC_congr_nhds (curl3DC_maxwellDipole_eventuallyEq k c_src hx)]
  have hmul (i j : Fin 3) :
      partialDerivC i (fun y ↦ c_src * partialDerivC j (helmholtzGreen k x_s) y) x =
        c_src * partialDerivC i (partialDerivC j (helmholtzGreen k x_s)) x := by
    simpa [smul_eq_mul] using partialDerivC_smul_complex c_src
      ((contDiffAt_partialDerivC_helmholtzGreen k hx j (n := 1)).differentiableAt one_ne_zero) i
  have hneg (i : Fin 3) :
      partialDerivC i (fun y ↦ -(c_src * partialDerivC 0 (helmholtzGreen k x_s) y)) x =
        -(c_src * partialDerivC i (partialDerivC 0 (helmholtzGreen k x_s)) x) := by
    rw [partialDerivC_neg, hmul i 0]
  have hc2 : ContDiffAt ℝ 2 (helmholtzGreen k x_s) x := contDiffAt_helmholtzGreen k hx
  have hcomm0 := partialDerivC_comm hc2 2 0; have hcomm1 := partialDerivC_comm hc2 2 1
  have hpde := laplacian_helmholtzGreen_eq_zero k hx
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, curl3DC_apply_zero, curl3DC_apply_one,
    curl3DC_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, partialDerivC_const, zero_sub, sub_zero, hneg 2,
    hneg 0, neg_neg, hmul 2 1, hmul 1 1, hcomm0, hcomm1, maxwellDipoleElectricField_apply,
    ↓reduceIte, Complex.ofReal_pow]
  · norm_num; field_simp [hkC]; ring
  · norm_num; field_simp [hkC]; ring
  · field_simp [hkC]; linear_combination -c_src * hpde

/-- Exterior electric curl-curl satisfaction for `maxwellDipoleElectricField` in any constant
positive homogeneous medium $(\varepsilon_c, \mu_c)$ away from `x_s`. -/
theorem satisfiesElectricCurlCurl_maxwellDipoleElectricField {k₀ ε_c μ_c : ℝ}
    (hk₀ : k₀ ≠ 0) (hε : 0 < ε_c) (hμ : 0 < μ_c) (c_src : ℂ) (x_s : Vec3R) :
    SatisfiesElectricCurlCurl {x | x ≠ x_s} k₀ (fun _ ↦ ε_c) (fun _ ↦ μ_c) 0
      (maxwellDipoleElectricField (homogWavenumber k₀ ε_c μ_c) c_src x_s) := by
  intro x hx
  let k := homogWavenumber k₀ ε_c μ_c; let E := maxwellDipoleElectricField k c_src x_s
  have hdiff : DifferentiableAt ℝ (curl3DC E) x := by
    refine (ContDiffAt.congr_of_eventuallyEq (contDiffAt_pi.mpr fun j ↦ ?_)
      (curl3DC_maxwellDipole_eventuallyEq k c_src hx)).differentiableAt (n := 1) one_ne_zero
    fin_cases j
    · exact contDiffAt_const.mul (contDiffAt_partialDerivC_helmholtzGreen k hx 1)
    · exact (contDiffAt_const.mul (contDiffAt_partialDerivC_helmholtzGreen k hx 0)).neg
    · exact contDiffAt_const
  have hsub := sub_eq_zero.mp
    (curlCurl3DC_maxwellDipoleElectricField_sub (homogWavenumber_ne_zero hk₀ hε hμ) c_src hx)
  change curl3DC (fun y ↦ ((μ_c : ℂ)⁻¹) • curl3DC E y) x - ((k₀ ^ 2 * ε_c : ℝ) : ℂ) • E x = 0
  rw [curl3DC_smul ((μ_c : ℂ)⁻¹) hdiff, ← curlCurl3DC_def]
  dsimp only [E]; rw [hsub, smul_smul, ← Complex.ofReal_pow, homogWavenumber_sq k₀ hε.le hμ.le,
    Complex.ofReal_mul, show ((μ_c : ℂ)⁻¹) * ((k₀ ^ 2 * ε_c : ℝ) * (μ_c : ℂ)) =
      ((k₀ ^ 2 * ε_c : ℝ) : ℂ) by field_simp [Complex.ofReal_ne_zero.mpr hμ.ne'], sub_self]

/-- Exterior first-order isotropic Maxwell satisfaction for `maxwellDipoleElectricField` and its
reconstructed magnetic field away from `x_s`. -/
theorem satisfiesIsotropicMaxwell_maxwellDipoleElectricField {ω ε₀ μ₀ ε_c μ_c : ℝ}
    (hω : 0 < ω) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεc : 0 < ε_c) (hμc : 0 < μ_c)
    (c_src : ℂ) (x_s : Vec3R) :
    let k := homogWavenumber (freeSpaceWavenumber ω ε₀ μ₀) ε_c μ_c
    let E := maxwellDipoleElectricField k c_src x_s
    let H := fun y ↦ ((Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (μ_c : ℂ))⁻¹) • curl3DC E y
    SatisfiesIsotropicMaxwell {x | x ≠ x_s} ω ε₀ μ₀ (fun _ ↦ ε_c) (fun _ ↦ μ_c) 0 E H := by
  intro k E H
  have hcc := satisfiesElectricCurlCurl_maxwellDipoleElectricField
    (freeSpaceWavenumber_ne_zero hω hε₀ hμ₀) hεc hμc c_src x_s
  rw [show (0 : Vec3R → Vec3C) = electricSource ω μ₀ 0 from
    funext fun y ↦ (electricSource_zero ω μ₀ y).symm] at hcc
  exact satisfiesIsotropicMaxwell_of_satisfiesElectricCurlCurl
    hω hε₀.le hμ₀ (fun _ _ ↦ hμc.ne') hcc

private theorem abs_euclidNormR_sub_le (x x_s : Vec3R) :
    |euclidNormR x - euclidNormR (x - x_s)| ≤ euclidNormR x_s := by
  have add_le (u v : Vec3R) : euclidNormR (u + v) ≤ euclidNormR u + euclidNormR v := by
    have hsq : euclidNormR (u + v) ^ 2 ≤ (euclidNormR u + euclidNormR v) ^ 2 := by
      rw [euclidNormR_sq]
      calc normSqR (u + v)
          = euclidNormR u ^ 2 + 2 * (u ⬝ᵥ v) + euclidNormR v ^ 2 := by
            simp only [normSqR_def, euclidNormR_sq, dotProduct_add, add_dotProduct,
              dotProduct_comm v u]; ring
        _ ≤ (euclidNormR u + euclidNormR v) ^ 2 := by
            linarith [abs_dotProduct_le_euclidNormR u v, le_abs_self (u ⬝ᵥ v)]
    nlinarith [euclidNormR_nonneg (u + v), euclidNormR_nonneg u, euclidNormR_nonneg v]
  have h1 := add_le (x - x_s) x_s; rw [sub_add_cancel] at h1
  have h2 := add_le x (-x_s); rw [← sub_eq_add_neg, euclidNormR_neg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_coord_le_euclidNormR (v : Vec3R) (i : Fin 3) : |v i| ≤ euclidNormR v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNormR_def, normSqR_eq_sum_sq]
  exact Real.sqrt_le_sqrt
    (by fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])

private theorem norm_realToComplexVec_unitRadialNormal {v : Vec3R} (hv : v ≠ 0) :
    ‖realToComplexVec (unitRadialNormal v)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    simpa only [realToComplexVec_apply, Complex.norm_real, Real.norm_eq_abs] using
      (abs_coord_le_euclidNormR _ j).trans_eq (euclidNormR_unitRadialNormal hv)

private theorem norm_cross_le (a b : Vec3C) : ‖a ⨯₃ b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  have hp (i k : Fin 3) : ‖a i * b k - a k * b i‖ ≤ 2 * ‖a‖ * ‖b‖ := by
    have h1 := mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b k)
      (norm_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul (norm_le_pi_norm a k) (norm_le_pi_norm b i)
      (norm_nonneg _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by simpa only [norm_mul] using add_le_add h1 h2) |>.trans
      (by linarith)
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> exact hp _ _

/-- Silver--Müller outgoing radiation condition for the Maxwell dipole Green pair `(E, H)` with
medium impedance `η > 0` and wavenumber `k ≠ 0`. -/
theorem satisfiesSilverMuller_maxwellDipoleElectricField {k η : ℝ} (hk : k ≠ 0) (hη : 0 < η)
    (c_src : ℂ) (x_s : Vec3R) :
    let E := maxwellDipoleElectricField k c_src x_s
    let H := fun y ↦ ((Complex.I * (k : ℂ) * (η : ℂ))⁻¹) • curl3DC E y
    SatisfiesSilverMuller η E H := by
  intro E H
  let B₀ : ℝ := 8 * euclidNormR x_s + 4 / |k| + (4 * |k| + 8) / k ^ 2
  let C : ℝ := 4 * (‖c_src‖ / (4 * Real.pi * η) * B₀)
  refine satisfiesSilverMuller_of_radial_bound (g := fun R ↦ C / R)
    (tendsto_const_nhds.div_atTop Filter.tendsto_id) ⟨2 * euclidNormR x_s + 1, fun x hx ↦ ?_⟩
  let r := euclidNormR (x - x_s); let xhat := unitRadialNormal x
  let yhat := unitRadialNormal (x - x_s); let xC := realToComplexVec xhat
  let yC := realToComplexVec yhat; let e2C := realToComplexVec (stdBasisR 2)
  have hR_pos : 0 < euclidNormR x := by linarith [euclidNormR_nonneg x_s]
  have hdiff := abs_le.mp (abs_euclidNormR_sub_le x x_s)
  have hr_ge : euclidNormR x / 2 ≤ r := by dsimp only [r]; linarith
  have hr1 : 1 ≤ r := by dsimp only [r]; linarith [euclidNormR_nonneg x_s]
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hxne : x ≠ x_s := sub_ne_zero.mp (ne_zero_of_euclidNormR_pos hr_pos)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hr_eq : euclidNormR (x - x_s) = r := rfl
  have hxy_norm : ‖xC - yC‖ ≤ 2 * euclidNormR x_s / r :=
    (pi_norm_le_iff_of_nonneg (by have := euclidNormR_nonneg x_s; positivity)).mpr fun i ↦ by
      have hid : xhat i - yhat i = (x_s i + (r - euclidNormR x) * xhat i) / r := by
        simp only [xhat, yhat, unitRadialNormal_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hr_eq]; field_simp [hR_pos.ne', hr_pos.ne']; ring
      simp only [Pi.sub_apply, xC, yC, realToComplexVec_apply, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, hid, abs_div, abs_of_pos hr_pos]
      refine div_le_div_of_nonneg_right ?_ hr_pos.le
      have h2 : |r - euclidNormR x| ≤ euclidNormR x_s := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |xhat i| ≤ 1 := (abs_coord_le_euclidNormR xhat i).trans_eq
        (euclidNormR_unitRadialNormal (ne_zero_of_euclidNormR_pos hR_pos))
      exact (abs_add_le (x_s i) ((r - euclidNormR x) * xhat i)).trans (by
        rw [abs_mul]; nlinarith [abs_coord_le_euclidNormR x_s i, abs_nonneg (r - euclidNormR x),
          euclidNormR_nonneg x_s])
  have hH_eq : H x = (c_src / (η : ℂ) * helmholtzGreen k x_s x *
      (1 - (Complex.I * (k : ℂ) * (r : ℂ))⁻¹)) • (yC ⨯₃ e2C) := by
    have hgrad : grad3DC (helmholtzGreen k x_s) x =
        ((Complex.I * (k : ℂ) - (r : ℂ)⁻¹) * helmholtzGreen k x_s x) • yC := by
      ext j; rw [grad3DC_apply, partialDerivC_helmholtzGreen k hxne j, hr_eq, Pi.smul_apply,
        smul_eq_mul]; simp only [yC, yhat, realToComplexVec_apply, unitRadialNormal_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_inv, hr_eq]
      field_simp [hrC]
    dsimp only [H, E]; rw [curl3DC_maxwellDipoleElectricField k c_src hxne, hgrad,
      LinearMap.map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
    congr 1; field_simp [hrC, hkC, hηC]
  let rem : Vec3C := fun j ↦ ((if j = 2 then (1 : ℂ) else 0) *
    (Complex.I * (k : ℂ) * (r : ℂ) - 1)) + yC j * yC 2 * (-3 * Complex.I * (k : ℂ) * (r : ℂ) + 3)
  have hE_eq : ((η : ℂ)⁻¹) • E x = (c_src / (η : ℂ) * helmholtzGreen k x_s x) •
      (e2C - (yC ⬝ᵥ e2C) • yC) +
      (c_src / (η : ℂ) * helmholtzGreen k x_s x * ((k : ℂ) ^ 2 * (r : ℂ) ^ 2)⁻¹) • rem := by
    have hydef (m : Fin 3) : ((x m - x_s m : ℝ) : ℂ) = (r : ℂ) * (yhat m : ℂ) := by
      simp only [yhat, unitRadialNormal_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Complex.ofReal_mul, Complex.ofReal_inv, hr_eq]; field_simp [hrC]
    ext j; simp only [E, rem, maxwellDipoleElectricField_apply, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, partialDerivC_partialDerivC_helmholtzGreen k hxne 2 j, hr_eq,
      yC, e2C, realToComplexVec_apply, dotProduct, Fin.sum_univ_three, stdBasisR_apply,
      Complex.ofReal_pow]
    rw [hydef j, hydef 2]; fin_cases j <;> simp <;> field_simp [hrC, hkC, hηC] <;> ring
  have hbac : (yC ⨯₃ e2C) ⨯₃ yC = e2C - (yC ⬝ᵥ e2C) • yC := by
    rw [cross_cross_eq_smul_sub_smul, realToComplexVec_dotProduct, ← normSqR_def,
      normSqR_unitRadialNormal (sub_ne_zero.mpr hxne), Complex.ofReal_one, one_smul,
      dotProduct_comm]
  let V : Vec3C := ((yC ⨯₃ e2C) ⨯₃ (xC - yC)) -
    (Complex.I * (k : ℂ) * (r : ℂ))⁻¹ • ((yC ⨯₃ e2C) ⨯₃ xC) - ((k : ℂ) ^ 2 * (r : ℂ) ^ 2)⁻¹ • rem
  have hsplit : H x ⨯₃ xC - ((η : ℂ)⁻¹) • E x =
      (c_src / (η : ℂ) * helmholtzGreen k x_s x) • V := by
    have hlin : (yC ⨯₃ e2C) ⨯₃ xC = (yC ⨯₃ e2C) ⨯₃ (xC - yC) + (yC ⨯₃ e2C) ⨯₃ yC := by
      rw [← map_add]; congr 1; simp
    rw [hH_eq, hE_eq]; ext j; simp only [V, LinearMap.map_smul, LinearMap.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlj := congr_fun hlin j; have hbj := congr_fun hbac j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hlj hbj
    rw [hlj, hbj]; ring
  have hy_norm : ‖yC‖ ≤ 1 := norm_realToComplexVec_unitRadialNormal (sub_ne_zero.mpr hxne)
  have hx_norm : ‖xC‖ ≤ 1 :=
    norm_realToComplexVec_unitRadialNormal (ne_zero_of_euclidNormR_pos hR_pos)
  have he2C : ‖e2C‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    fin_cases j <;> simp [e2C, stdBasisR_apply]
  have hye2 : ‖yC ⨯₃ e2C‖ ≤ 2 := (norm_cross_le _ _).trans
    (by nlinarith [mul_le_mul hy_norm he2C (norm_nonneg _) zero_le_one])
  have hV1 : ‖(yC ⨯₃ e2C) ⨯₃ (xC - yC)‖ ≤ 8 * euclidNormR x_s / r := (norm_cross_le _ _).trans (by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hye2 hxy_norm (norm_nonneg _) zero_le_two) zero_le_two).trans_eq (by ring))
  have hV2 : ‖(Complex.I * (k : ℂ) * (r : ℂ))⁻¹ • ((yC ⨯₃ e2C) ⨯₃ xC)‖ ≤ 4 / |k| / r := by
    rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hc : ‖(yC ⨯₃ e2C) ⨯₃ xC‖ ≤ 4 := (norm_cross_le _ _).trans
      (by nlinarith [mul_le_mul hye2 hx_norm (norm_nonneg _) zero_le_two])
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
      (by have := abs_ne_zero.mpr hk; field_simp [hr_pos.ne'])
  have hV3 : ‖((k : ℂ) ^ 2 * (r : ℂ) ^ 2)⁻¹ • rem‖ ≤ (4 * |k| + 8) / k ^ 2 / r := by
    rw [norm_smul, norm_inv, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, sq_abs]
    have hrem : ‖rem‖ ≤ (4 * |k| + 8) * r :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        have h1 : ‖(if j = 2 then (1 : ℂ) else 0) * (Complex.I * (k : ℂ) * (r : ℂ) - 1)‖ ≤
            |k| * r + 1 := by
          by_cases hj : j = 2 <;> simp only [hj, ↓reduceIte, one_mul, zero_mul, norm_zero]
          · exact (norm_sub_le _ 1).trans_eq (by simp [abs_of_pos hr_pos])
          · positivity
        have hy2 : ‖yC j * yC 2‖ ≤ 1 := by
          rw [norm_mul]
          have hj1 : ‖yC j‖ ≤ 1 := (norm_le_pi_norm yC j).trans hy_norm
          have h21 : ‖yC 2‖ ≤ 1 := (norm_le_pi_norm yC 2).trans hy_norm
          nlinarith [norm_nonneg (yC j), norm_nonneg (yC 2)]
        have hl2 : ‖-3 * Complex.I * (k : ℂ) * (r : ℂ) + 3‖ ≤ 3 * |k| * r + 3 :=
          (norm_add_le _ 3).trans_eq (by simp [abs_of_pos hr_pos])
        have h2 : ‖yC j * yC 2 * (-3 * Complex.I * (k : ℂ) * (r : ℂ) + 3)‖ ≤ 3 * |k| * r + 3 := by
          rw [norm_mul]
          exact (mul_le_mul hy2 hl2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq
      (by field_simp [hk, hr_pos.ne'])
  have ha_norm :
      ‖c_src / (η : ℂ) * helmholtzGreen k x_s x‖ = ‖c_src‖ / (4 * Real.pi * η * r) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      norm_helmholtzGreen k hxne, hr_eq]
    have hpi := Real.pi_pos.ne'; field_simp [hη.ne', hr_pos.ne', hpi]
  have hV : ‖V‖ ≤ B₀ / r := ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hV1 hV2) hV3).trans_eq (by dsimp only [B₀]; ring))
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; have := euclidNormR_nonneg x_s; positivity
  have hR_le : euclidNormR x ^ 2 ≤ 4 * r ^ 2 := by nlinarith [hR_pos, hr_pos]
  have hpi := Real.pi_pos.ne'
  change ‖(euclidNormR x : ℂ) • (H x ⨯₃ xC - ((η : ℂ)⁻¹) • E x)‖ ≤ C / euclidNormR x
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, hsplit, norm_smul,
    ha_norm]
  calc euclidNormR x * (‖c_src‖ / (4 * Real.pi * η * r) * ‖V‖)
      ≤ euclidNormR x * (‖c_src‖ / (4 * Real.pi * η * r) * (B₀ / r)) := by gcongr
    _ = (‖c_src‖ / (4 * Real.pi * η) * B₀) * euclidNormR x ^ 2 / (r ^ 2 * euclidNormR x) := by
          field_simp [hη.ne', hr_pos.ne', hR_pos.ne', hpi]
    _ ≤ (‖c_src‖ / (4 * Real.pi * η) * B₀) * (4 * r ^ 2) / (r ^ 2 * euclidNormR x) := by gcongr
    _ = C / euclidNormR x := by dsimp only [C]; field_simp [hr_pos.ne', hR_pos.ne']

/-! ### Wavelength Exclusion Ball and Distance-Gained Error -/

/-- Physical wavelength $\lambda_{\mathrm{w}} = 2 \pi / k$. -/
noncomputable def wavelength (k : ℝ) : ℝ := 2 * Real.pi / k
lemma wavelength_def (k : ℝ) : wavelength k = 2 * Real.pi / k := by rfl
@[grind =] lemma wavelength_apply (k : ℝ) : wavelength k = 2 * Real.pi / k := by rfl
theorem wavelength_pos {k : ℝ} (hk : 0 < k) : 0 < wavelength k := div_pos (by positivity) hk

/-- One-wavelength exclusion ball $\mathcal{B}_{\lambda_{\mathrm{w}}}(x_s)$. -/
def wavelengthExclusionBall (k : ℝ) (x_s : Vec3R) : Set Vec3R :=
  {x | euclidNormR (x - x_s) < wavelength k}
lemma wavelengthExclusionBall_def (k : ℝ) (x_s : Vec3R) :
    wavelengthExclusionBall k x_s = {x | euclidNormR (x - x_s) < wavelength k} := by rfl
@[simp, grind =] lemma mem_wavelengthExclusionBall_iff {k : ℝ} {x_s x : Vec3R} :
    x ∈ wavelengthExclusionBall k x_s ↔ euclidNormR (x - x_s) < wavelength k := by rfl
theorem euclidNormR_sub_pos_of_mem_diff_wavelengthExclusionBall {k : ℝ} (hk : 0 < k)
    {x_s x : Vec3R} (hx : x ∈ physicalCube \ wavelengthExclusionBall k x_s) :
    0 < euclidNormR (x - x_s) := lt_of_lt_of_le (wavelength_pos hk) (not_lt.mp hx.2)

/-- Active sampling points in
$\Omega_{\mathrm{ph}} \setminus \mathcal{B}_{\lambda_{\mathrm{w}}}(x_s)$. -/
noncomputable def activeValidationPoints (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R) :
    Finset Vec3R := @Finset.filter _
  (fun y ↦ y ∈ physicalCube ∧ y ∉ wavelengthExclusionBall k x_s) (Classical.decPred _) pts
lemma activeValidationPoints_def (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R) :
    activeValidationPoints k x_s pts = @Finset.filter _ (fun y ↦
      y ∈ physicalCube ∧ y ∉ wavelengthExclusionBall k x_s) (Classical.decPred _) pts := by rfl
@[grind =] lemma mem_activeValidationPoints_iff {k : ℝ} {x_s x : Vec3R} {pts : Finset Vec3R} :
    x ∈ activeValidationPoints k x_s pts ↔
      x ∈ pts ∧ x ∈ physicalCube ∧ x ∉ wavelengthExclusionBall k x_s :=
  @Finset.mem_filter _ _ (Classical.decPred _) pts x

private noncomputable def weightedAbsSum (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R)
    (f : Vec3R → ℝ) : ℝ :=
  ∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |f x|

/-- Distance-gained relative error $\mathrm{Err}$ over active sampling points. -/
noncomputable def distanceGainedError (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R)
    (eNum eRef : Vec3R → ℂ) : ℝ :=
  weightedAbsSum k x_s pts (fun x ↦ (eNum x - eRef x).re) /
    weightedAbsSum k x_s pts (fun x ↦ (eRef x).re) +
  weightedAbsSum k x_s pts (fun x ↦ (eNum x - eRef x).im) /
    weightedAbsSum k x_s pts (fun x ↦ (eRef x).im)
lemma distanceGainedError_def (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R) (eNum eRef : Vec3R → ℂ) :
    distanceGainedError k x_s pts eNum eRef =
      (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eNum x - eRef x).re|) /
        (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eRef x).re|) +
      (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eNum x - eRef x).im|) /
        (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eRef x).im|) := by rfl
@[simp, grind =] lemma distanceGainedError_apply (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R)
    (eNum eRef : Vec3R → ℂ) : distanceGainedError k x_s pts eNum eRef =
      (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eNum x - eRef x).re|) /
        (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eRef x).re|) +
      (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eNum x - eRef x).im|) /
        (∑ x ∈ activeValidationPoints k x_s pts, euclidNormR (x - x_s) * |(eRef x).im|) := by rfl

theorem distanceGainedError_nonneg (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R)
    (eNum eRef : Vec3R → ℂ) : 0 ≤ distanceGainedError k x_s pts eNum eRef := by
  have h (f : Vec3R → ℝ) : 0 ≤ weightedAbsSum k x_s pts f :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (euclidNormR_nonneg _) (abs_nonneg _)
  exact add_nonneg (div_nonneg (h _) (h _)) (div_nonneg (h _) (h _))

theorem distanceGainedError_eq_zero_of_eq (k : ℝ) (x_s : Vec3R) (pts : Finset Vec3R)
    {eNum eRef : Vec3R → ℂ}
    (heq : ∀ x ∈ pts, x ∈ physicalCube → x ∉ wavelengthExclusionBall k x_s → eNum x = eRef x) :
    distanceGainedError k x_s pts eNum eRef = 0 := by
  have h0 (g : ℂ → ℝ) (hg : g 0 = 0) :
      weightedAbsSum k x_s pts (fun x ↦ g (eNum x - eRef x)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases mem_activeValidationPoints_iff.mp hx with ⟨h1, h2, h3⟩; simp [heq x h1 h2 h3, hg]
  rw [distanceGainedError, h0 Complex.re rfl, h0 Complex.im rfl, zero_div, zero_div, add_zero]

/-! ### Isotropic Benchmark Media and Regularity -/

private theorem isRegularEMMedium_of_isotropic_bounds (Ω : Set Vec3R) {perm : Vec3R → ℝ}
    {c_m c_M : ℝ} (hcm : 0 < c_m) (hcM : 0 < c_M) (hbd : ∀ x ∈ Ω, c_m ≤ perm x ∧ perm x ≤ c_M) :
    IsRegularEMMedium Ω (fun x ↦ perm x • 1) (fun x ↦ perm x • 1) (fun _ ↦ 0) c_m c_M := by
  refine ⟨hcm, hcM, fun x hx ξ ↦ ?_⟩; rcases hbd x hx with ⟨hlo, hhi⟩; have hξ := normSqR_nonneg ξ
  simp only [quadFormR_smul, quadFormR_one, quadFormR_zero]
  exact ⟨mul_le_mul_of_nonneg_right hlo hξ, mul_le_mul_of_nonneg_right hhi hξ,
    mul_le_mul_of_nonneg_right hlo hξ, mul_le_mul_of_nonneg_right hhi hξ, le_rfl,
    mul_nonneg hcM.le hξ⟩

/-- Homogeneous medium relative permittivity and permeability $\varepsilon_r = \mu_r = 1$. -/
def homogeneousPermittivity (_ : Vec3R) : ℝ := 1
lemma homogeneousPermittivity_def (x : Vec3R) : homogeneousPermittivity x = 1 := by rfl
@[simp, grind =] lemma homogeneousPermittivity_apply (x : Vec3R) :
    homogeneousPermittivity x = 1 := by rfl
theorem homogeneousPermittivity_bounds (x : Vec3R) :
    1 ≤ homogeneousPermittivity x ∧ homogeneousPermittivity x ≤ 1 := ⟨le_rfl, le_rfl⟩
theorem isRegularEMMedium_homogeneous : IsRegularEMMedium physicalCube
    (fun x ↦ homogeneousPermittivity x • 1) (fun x ↦ homogeneousPermittivity x • 1)
    (fun _ ↦ 0) 1 1 :=
  isRegularEMMedium_of_isotropic_bounds physicalCube one_pos one_pos
    fun x _ ↦ homogeneousPermittivity_bounds x

/-- Smooth converging-lens relative permittivity and permeability. -/
noncomputable def convergingLensPermittivity (x : Vec3R) : ℝ :=
  ((3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) * Real.exp (-8 * normSqR x)))⁻¹
lemma convergingLensPermittivity_def (x : Vec3R) : convergingLensPermittivity x =
    ((3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) * Real.exp (-8 * normSqR x)))⁻¹ := by rfl
@[simp, grind =] lemma convergingLensPermittivity_apply (x : Vec3R) :
    convergingLensPermittivity x =
      ((3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) * Real.exp (-8 * normSqR x)))⁻¹ := by rfl
theorem convergingLensPermittivity_bounds (x : Vec3R) :
    (4 / 3 : ℝ) ≤ convergingLensPermittivity x ∧ convergingLensPermittivity x ≤ (8 / 3 : ℝ) := by
  have h1 : 0 < Real.exp (-8 * normSqR x) := Real.exp_pos _
  have h2 : Real.exp (-8 * normSqR x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [normSqR_nonneg x])
  rw [convergingLensPermittivity_def]
  exact ⟨(by norm_num : (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹) ▸ inv_anti₀ (by linarith) (by linarith),
    (inv_anti₀ (by norm_num) (by linarith :
      (3 / 8 : ℝ) ≤ (3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) * Real.exp (-8 * normSqR x)))).trans_eq
      (by norm_num)⟩
theorem isRegularEMMedium_convergingLens : IsRegularEMMedium physicalCube
    (fun x ↦ convergingLensPermittivity x • 1) (fun x ↦ convergingLensPermittivity x • 1)
    (fun _ ↦ 0) (4 / 3) (8 / 3) :=
  isRegularEMMedium_of_isotropic_bounds physicalCube (by norm_num) (by norm_num)
    fun x _ ↦ convergingLensPermittivity_bounds x

/-- Periodic modulation function $m_{\mathrm{per}}(x, y)$. -/
noncomputable def periodicModulation (x : Vec3R) : ℝ :=
  1 + (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 + x 1 / Real.sqrt 2)) +
    (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 - x 1 / Real.sqrt 2))
lemma periodicModulation_def (x : Vec3R) : periodicModulation x =
    1 + (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 + x 1 / Real.sqrt 2)) +
      (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 - x 1 / Real.sqrt 2)) := by rfl
@[grind =] lemma periodicModulation_apply (x : Vec3R) : periodicModulation x =
    1 + (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 + x 1 / Real.sqrt 2)) +
      (1 / 4 : ℝ) * Real.cos (20 * (x 0 / Real.sqrt 2 - x 1 / Real.sqrt 2)) := by rfl
theorem periodicModulation_bounds (x : Vec3R) :
    (1 / 2 : ℝ) ≤ periodicModulation x ∧ periodicModulation x ≤ (3 / 2 : ℝ) := by
  rw [periodicModulation_def]
  exact ⟨by linarith [Real.neg_one_le_cos (20 * (x 0 / Real.sqrt 2 + x 1 / Real.sqrt 2)),
      Real.neg_one_le_cos (20 * (x 0 / Real.sqrt 2 - x 1 / Real.sqrt 2))],
    by linarith [Real.cos_le_one (20 * (x 0 / Real.sqrt 2 + x 1 / Real.sqrt 2)),
      Real.cos_le_one (20 * (x 0 / Real.sqrt 2 - x 1 / Real.sqrt 2))]⟩

/-- Periodic medium relative permittivity and permeability $\sqrt{m_{\mathrm{per}}(x, y)}$. -/
noncomputable def periodicPermittivity (x : Vec3R) : ℝ := Real.sqrt (periodicModulation x)
lemma periodicPermittivity_def (x : Vec3R) :
    periodicPermittivity x = Real.sqrt (periodicModulation x) := by rfl
@[simp, grind =] lemma periodicPermittivity_apply (x : Vec3R) :
    periodicPermittivity x = Real.sqrt (periodicModulation x) := by rfl
theorem periodicPermittivity_bounds (x : Vec3R) :
    Real.sqrt (1 / 2) ≤ periodicPermittivity x ∧ periodicPermittivity x ≤ Real.sqrt (3 / 2) :=
  ⟨Real.sqrt_le_sqrt (periodicModulation_bounds x).1,
   Real.sqrt_le_sqrt (periodicModulation_bounds x).2⟩
theorem isRegularEMMedium_periodic : IsRegularEMMedium physicalCube
    (fun x ↦ periodicPermittivity x • 1) (fun x ↦ periodicPermittivity x • 1)
    (fun _ ↦ 0) (Real.sqrt (1 / 2)) (Real.sqrt (3 / 2)) :=
  isRegularEMMedium_of_isotropic_bounds physicalCube (by positivity) (by positivity)
    fun x _ ↦ periodicPermittivity_bounds x

/-- Deterministic three-dimensional oscillatory field $\rho(\bm{x})$. -/
noncomputable def randomIsotropicRho (x : Vec3R) : ℝ :=
  0.71 * Real.cos (2 * Real.pi * (0.50 * x 0 + x 1 - 0.25 * x 2) + 0.37) +
    0.53 * Real.sin (2 * Real.pi * (1.25 * x 0 - 0.50 * x 1 + 0.75 * x 2) + 1.11) +
    0.47 * Real.cos (2 * Real.pi * (-0.75 * x 0 + 1.50 * x 1 + 0.50 * x 2) + 2.23) +
    0.41 * Real.sin (2 * Real.pi * (1.50 * x 0 + 0.25 * x 1 - x 2) + 3.17) +
    0.37 * Real.cos (2 * Real.pi * (0.25 * x 0 - 1.25 * x 1 + 1.50 * x 2) + 4.03) +
    0.31 * Real.sin (2 * Real.pi * (-1.50 * x 0 + 0.75 * x 1 + 1.25 * x 2) + 5.19) +
    0.29 * Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) + 0.83) +
    0.23 * Real.sin (2 * Real.pi * (-1.25 * x 0 - 0.75 * x 1 + 0.50 * x 2) + 2.71)
lemma randomIsotropicRho_def (x : Vec3R) : randomIsotropicRho x =
    0.71 * Real.cos (2 * Real.pi * (0.50 * x 0 + x 1 - 0.25 * x 2) + 0.37) +
      0.53 * Real.sin (2 * Real.pi * (1.25 * x 0 - 0.50 * x 1 + 0.75 * x 2) + 1.11) +
      0.47 * Real.cos (2 * Real.pi * (-0.75 * x 0 + 1.50 * x 1 + 0.50 * x 2) + 2.23) +
      0.41 * Real.sin (2 * Real.pi * (1.50 * x 0 + 0.25 * x 1 - x 2) + 3.17) +
      0.37 * Real.cos (2 * Real.pi * (0.25 * x 0 - 1.25 * x 1 + 1.50 * x 2) + 4.03) +
      0.31 * Real.sin (2 * Real.pi * (-1.50 * x 0 + 0.75 * x 1 + 1.25 * x 2) + 5.19) +
      0.29 * Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) + 0.83) +
      0.23 * Real.sin (2 * Real.pi * (-1.25 * x 0 - 0.75 * x 1 + 0.50 * x 2) + 2.71) := by rfl
@[grind =] lemma randomIsotropicRho_apply (x : Vec3R) : randomIsotropicRho x =
    0.71 * Real.cos (2 * Real.pi * (0.50 * x 0 + x 1 - 0.25 * x 2) + 0.37) +
      0.53 * Real.sin (2 * Real.pi * (1.25 * x 0 - 0.50 * x 1 + 0.75 * x 2) + 1.11) +
      0.47 * Real.cos (2 * Real.pi * (-0.75 * x 0 + 1.50 * x 1 + 0.50 * x 2) + 2.23) +
      0.41 * Real.sin (2 * Real.pi * (1.50 * x 0 + 0.25 * x 1 - x 2) + 3.17) +
      0.37 * Real.cos (2 * Real.pi * (0.25 * x 0 - 1.25 * x 1 + 1.50 * x 2) + 4.03) +
      0.31 * Real.sin (2 * Real.pi * (-1.50 * x 0 + 0.75 * x 1 + 1.25 * x 2) + 5.19) +
      0.29 * Real.cos (2 * Real.pi * (x 0 + x 1 + x 2) + 0.83) +
      0.23 * Real.sin (2 * Real.pi * (-1.25 * x 0 - 0.75 * x 1 + 0.50 * x 2) + 2.71) := by rfl

theorem abs_randomIsotropicRho_le (x : Vec3R) : |randomIsotropicRho x| ≤ 3.32 := by
  have hc (a θ : ℝ) (ha : 0 ≤ a) : |a * Real.cos θ| ≤ a :=
    abs_le.mpr ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩
  have hs (a θ : ℝ) (ha : 0 ≤ a) : |a * Real.sin θ| ≤ a :=
    abs_le.mpr ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
  have ha {u v a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u + v| ≤ a + b :=
    (abs_add_le u v).trans (add_le_add hu hv)
  rw [randomIsotropicRho_def]; exact (ha (ha (ha (ha (ha (ha (ha (hc _ _ (by norm_num))
    (hs _ _ (by norm_num))) (hc _ _ (by norm_num))) (hs _ _ (by norm_num)))
    (hc _ _ (by norm_num))) (hs _ _ (by norm_num))) (hc _ _ (by norm_num)))
    (hs _ _ (by norm_num))).trans (by norm_num)

/-- Normalized modulation $\chi(\bm{x}) = 0.5 + 0.45\, \rho(\bm{x}) / 3.32$. -/
noncomputable def randomIsotropicChi (x : Vec3R) : ℝ := 0.5 + 0.45 * randomIsotropicRho x / 3.32
lemma randomIsotropicChi_def (x : Vec3R) :
    randomIsotropicChi x = 0.5 + 0.45 * randomIsotropicRho x / 3.32 := by rfl
@[grind =] lemma randomIsotropicChi_apply (x : Vec3R) :
    randomIsotropicChi x = 0.5 + 0.45 * randomIsotropicRho x / 3.32 := by rfl
theorem randomIsotropicChi_bounds (x : Vec3R) :
    (0.05 : ℝ) ≤ randomIsotropicChi x ∧ randomIsotropicChi x ≤ (0.95 : ℝ) := by
  have hrho := abs_le.mp (abs_randomIsotropicRho_le x)
  have h1 : (-0.45 : ℝ) ≤ 0.45 * randomIsotropicRho x / 3.32 := by
    rw [le_div_iff₀ (by norm_num)]; linarith [hrho.1]
  have h2 : 0.45 * randomIsotropicRho x / 3.32 ≤ 0.45 := by
    rw [div_le_iff₀ (by norm_num)]; linarith [hrho.2]
  rw [randomIsotropicChi_def]; constructor <;> linarith

/-- Random isotropic medium relative permittivity and permeability
$(4 / 3) / (1 - \chi(\bm{x}) / 2)$. -/
noncomputable def randomIsotropicPermittivity (x : Vec3R) : ℝ :=
  (4 / 3 : ℝ) / (1 - randomIsotropicChi x / 2)
lemma randomIsotropicPermittivity_def (x : Vec3R) :
    randomIsotropicPermittivity x = (4 / 3 : ℝ) / (1 - randomIsotropicChi x / 2) := by rfl
@[simp, grind =] lemma randomIsotropicPermittivity_apply (x : Vec3R) :
    randomIsotropicPermittivity x = (4 / 3 : ℝ) / (1 - randomIsotropicChi x / 2) := by rfl
theorem randomIsotropicPermittivity_bounds (x : Vec3R) :
    (160 / 117 : ℝ) ≤ randomIsotropicPermittivity x ∧
      randomIsotropicPermittivity x ≤ (160 / 63 : ℝ) := by
  rcases randomIsotropicChi_bounds x with ⟨hlo, hhi⟩; rw [randomIsotropicPermittivity_def]
  exact ⟨(by norm_num : (160 / 117 : ℝ) = (4 / 3 : ℝ) / 0.975) ▸
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith),
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith : (0.525 : ℝ) ≤ 1 - randomIsotropicChi x / 2)).trans_eq (by norm_num)⟩
theorem isRegularEMMedium_randomIsotropic : IsRegularEMMedium physicalCube
    (fun x ↦ randomIsotropicPermittivity x • 1) (fun x ↦ randomIsotropicPermittivity x • 1)
    (fun _ ↦ 0) (160 / 117) (160 / 63) :=
  isRegularEMMedium_of_isotropic_bounds physicalCube (by norm_num) (by norm_num)
    fun x _ ↦ randomIsotropicPermittivity_bounds x

/-! ### Discretization Protocol and Parallel Scaling Efficiencies -/

/-- Discretization resolution and stopping-tolerance protocol for numerical experiments. -/
@[ext] structure DiscretizationProtocol where
  /-- Fine-grid points per physical wavelength (`ppw`). -/
  ppw : ℕ
  /-- Number of fine-grid PML cells per layer (`n_pml`). -/
  nPml : ℕ
  /-- Outer relative residual stopping tolerance. -/
  outerTol : ℝ

/-- Fixed experimental protocol (`ppw = 8`, `n_pml = 12`, outer tolerance `1e-3`). -/
def protocolResolution : DiscretizationProtocol where ppw := 8; nPml := 12; outerTol := 1e-3
lemma protocolResolution_def :
    protocolResolution = { ppw := 8, nPml := 12, outerTol := 1e-3 } := by rfl
@[simp, grind =] lemma protocolResolution_ppw : protocolResolution.ppw = 8 := by rfl
@[simp, grind =] lemma protocolResolution_nPml : protocolResolution.nPml = 12 := by rfl
@[simp, grind =] lemma protocolResolution_outerTol : protocolResolution.outerTol = 1e-3 := by rfl
theorem protocolResolution_outerTol_pos : 0 < protocolResolution.outerTol := by
  rw [protocolResolution_outerTol]; norm_num

/-- Solve-only weak-scaling efficiency $\eta_{\mathrm{weak}}$ per preconditioner application. -/
noncomputable def weakScalingEfficiency (tSolve0 : ℝ) (nPc0 : ℕ) (tSolve : ℝ) (nPc : ℕ) : ℝ :=
  (tSolve0 / (nPc0 : ℝ)) / (tSolve / (nPc : ℝ))
lemma weakScalingEfficiency_def (tSolve0 : ℝ) (nPc0 : ℕ) (tSolve : ℝ) (nPc : ℕ) :
    weakScalingEfficiency tSolve0 nPc0 tSolve nPc =
      (tSolve0 / (nPc0 : ℝ)) / (tSolve / (nPc : ℝ)) := by rfl
@[simp, grind =] lemma weakScalingEfficiency_apply (tSolve0 : ℝ) (nPc0 : ℕ)
    (tSolve : ℝ) (nPc : ℕ) : weakScalingEfficiency tSolve0 nPc0 tSolve nPc =
      (tSolve0 / (nPc0 : ℝ)) / (tSolve / (nPc : ℝ)) := by rfl
theorem weakScalingEfficiency_pos {tSolve0 tSolve : ℝ} {nPc0 nPc : ℕ}
    (ht0 : 0 < tSolve0) (hn0 : 0 < nPc0) (ht : 0 < tSolve) (hn : 0 < nPc) :
    0 < weakScalingEfficiency tSolve0 nPc0 tSolve nPc := weakScalingEfficiency_def .. ▸
  div_pos (div_pos ht0 (Nat.cast_pos.mpr hn0)) (div_pos ht (Nat.cast_pos.mpr hn))
theorem weakScalingEfficiency_self {tSolve0 : ℝ} {nPc0 : ℕ} (ht0 : tSolve0 ≠ 0) (hn0 : nPc0 ≠ 0) :
    weakScalingEfficiency tSolve0 nPc0 tSolve0 nPc0 = 1 :=
  weakScalingEfficiency_def .. ▸ div_self (div_ne_zero ht0 (Nat.cast_ne_zero.mpr hn0))

/-- Solve-only strong-scaling efficiency $\eta_{\mathrm{strong}}$ across GPU allocations. -/
noncomputable def strongScalingEfficiency (nGpu0 : ℕ) (tSolve0 : ℝ) (nGpu : ℕ) (tSolve : ℝ) : ℝ :=
  ((nGpu0 : ℝ) * tSolve0) / ((nGpu : ℝ) * tSolve)
lemma strongScalingEfficiency_def (nGpu0 : ℕ) (tSolve0 : ℝ) (nGpu : ℕ) (tSolve : ℝ) :
    strongScalingEfficiency nGpu0 tSolve0 nGpu tSolve =
      ((nGpu0 : ℝ) * tSolve0) / ((nGpu : ℝ) * tSolve) := by rfl
@[simp, grind =] lemma strongScalingEfficiency_apply (nGpu0 : ℕ) (tSolve0 : ℝ)
    (nGpu : ℕ) (tSolve : ℝ) : strongScalingEfficiency nGpu0 tSolve0 nGpu tSolve =
      ((nGpu0 : ℝ) * tSolve0) / ((nGpu : ℝ) * tSolve) := by rfl
theorem strongScalingEfficiency_pos {nGpu0 nGpu : ℕ} {tSolve0 tSolve : ℝ}
    (hn0 : 0 < nGpu0) (ht0 : 0 < tSolve0) (hn : 0 < nGpu) (ht : 0 < tSolve) :
    0 < strongScalingEfficiency nGpu0 tSolve0 nGpu tSolve := strongScalingEfficiency_def .. ▸
  div_pos (mul_pos (Nat.cast_pos.mpr hn0) ht0) (mul_pos (Nat.cast_pos.mpr hn) ht)
theorem strongScalingEfficiency_self {nGpu0 : ℕ} {tSolve0 : ℝ}
    (hn0 : nGpu0 ≠ 0) (ht0 : tSolve0 ≠ 0) :
    strongScalingEfficiency nGpu0 tSolve0 nGpu0 tSolve0 = 1 :=
  strongScalingEfficiency_def .. ▸ div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) ht0)

/-! ### Joint Non-Vacuity Verification -/

/-- Joint non-vacuity check verifying all four isotropic benchmark media satisfy
`IsRegularEMMedium`, source locations belong to `physicalCube`, and the dipole Green tensor solves
`SatisfiesIsotropicMaxwell` away from `pointSourceLoc` and satisfies `SatisfiesSilverMuller`. -/
theorem exists_validationMedia_nonVacuity :
    pointSourceLoc ∈ physicalCube ∧ sweepingSourceCenter ∈ physicalCube ∧
    IsRegularEMMedium physicalCube (fun x ↦ homogeneousPermittivity x • 1)
      (fun x ↦ homogeneousPermittivity x • 1) (fun _ ↦ 0) 1 1 ∧
    IsRegularEMMedium physicalCube (fun x ↦ convergingLensPermittivity x • 1)
      (fun x ↦ convergingLensPermittivity x • 1) (fun _ ↦ 0) (4 / 3) (8 / 3) ∧
    IsRegularEMMedium physicalCube (fun x ↦ periodicPermittivity x • 1)
      (fun x ↦ periodicPermittivity x • 1) (fun _ ↦ 0)
      (Real.sqrt (1 / 2)) (Real.sqrt (3 / 2)) ∧
    IsRegularEMMedium physicalCube (fun x ↦ randomIsotropicPermittivity x • 1)
      (fun x ↦ randomIsotropicPermittivity x • 1) (fun _ ↦ 0) (160 / 117) (160 / 63) ∧
    let E := maxwellDipoleElectricField (homogWavenumber (freeSpaceWavenumber 10 1 1) 1 1) 1
      pointSourceLoc
    let H := fun y ↦ ((Complex.I * (10 : ℂ) * 1 * 1)⁻¹) • curl3DC E y
    SatisfiesIsotropicMaxwell {x | x ≠ pointSourceLoc} 10 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 E H ∧
    SatisfiesSilverMuller 1 E H ∧
    (0 < euclidNormR ((![0, -1, 0] : Vec3R) - pointSourceLoc) ∧
      ![0, -1, 0] ∈ physicalCube \ wavelengthExclusionBall 10 pointSourceLoc) ∧
    distanceGainedError 10 pointSourceLoc {![0, -1, 0]}
      (maxwellDipoleEz 10 1 pointSourceLoc) (maxwellDipoleEz 10 1 pointSourceLoc) = 0 := by
  refine ⟨pointSourceLoc_mem_physicalCube, sweepingSourceCenter_mem_physicalCube,
    isRegularEMMedium_homogeneous, isRegularEMMedium_convergingLens,
    isRegularEMMedium_periodic, isRegularEMMedium_randomIsotropic, ?_⟩; dsimp only
  have hk10 : homogWavenumber (freeSpaceWavenumber 10 1 1) 1 1 = 10 := by
    simp only [homogWavenumber_apply, freeSpaceWavenumber_apply]; norm_num
  have hpt :
      (![0, -1, 0] : Vec3R) ∈ physicalCube \ wavelengthExclusionBall 10 pointSourceLoc := by
    refine ⟨by rw [mem_physicalCube_iff]; intro i; fin_cases i <;> norm_num, ?_⟩
    rw [mem_wavelengthExclusionBall_iff, not_lt, wavelength_def]
    have hlam : 2 * Real.pi / 10 < 1 := by linarith [Real.pi_lt_four]
    refine hlam.le.trans ((euclidNormR_def _).symm ▸ Real.le_sqrt_of_sq_le (by
      rw [normSqR_eq_sum_sq, pointSourceLoc_def]; norm_num))
  have hmax := satisfiesIsotropicMaxwell_maxwellDipoleElectricField (ω := 10) (ε₀ := 1)
    (μ₀ := 1) (ε_c := 1) (μ_c := 1) (by norm_num) one_pos one_pos one_pos one_pos 1 pointSourceLoc
  have hsm := satisfiesSilverMuller_maxwellDipoleElectricField (k := 10) (η := 1)
    (by norm_num) one_pos 1 pointSourceLoc
  refine ⟨by simpa [hk10] using hmax, by simpa [hk10] using hsm,
    ⟨euclidNormR_sub_pos_of_mem_diff_wavelengthExclusionBall (by norm_num) hpt, hpt⟩,
    distanceGainedError_eq_zero_of_eq 10 pointSourceLoc {![0, -1, 0]} fun _ _ _ _ ↦ rfl⟩

end Papers.arxiv_2608_22903
