module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hybrid Cylindrical--Spherical Coordinates in Three Dimensions

This module formalizes the nonorthogonal hybrid coordinates `(r, φ, z)` of Appendix D
(`app:coordinates`, `TDLPT-revised_v2.tex`, lines 1340–1416; Figure 4, `fig:hybrid`,
`4-Hybrid.pdf`, lines 1354–1358) in del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`):

* Coordinate transformation `hybridToCart` / `hybridToCartVec`:
  `(r, φ, z) ↦ (√(r² - z²) cos φ, √(r² - z²) sin φ, z)`, smooth on `{0 < r ∧ |z| < r}` and
  bijective from `hybridOpenDomain = {0 < r ∧ |z| < r ∧ -π < φ ∧ φ < π}` onto the open slit
  domain `cartSlitDomain = {x | 0 < ‖x‖ ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0)}`, whose complement has
  Lebesgue measure zero in `ℝ³`.
* Explicit inverse `cartToHybrid` using `‖x‖`, `Complex.arg ⟨x 0, x 1⟩`, and `x 2`, together
  with smoothness and left/right inverse identities.
* Explicit Jacobian linear map `hybridJacobianCLM`, Jacobian determinant `det J = r`, and the
  3D change-of-variables volume integral `integral_euclidean3_eq_hybrid`.
* Directional hybrid partial derivatives (`partialR`, `partialPhi`, `partialZ`, and second
  partials), gradient dot product pullback `gradDot_hybrid` (`eq:grad_dot_grad`), Laplacian
  pullback `laplacian_hybrid` (`eq:Laplacian`), and axisymmetric reduction
  `laplacian_hybrid_axisymmetric`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory

section CoordinateMap

/-- Hybrid-to-Cartesian coordinate map `(r, φ, z) ↦ (√(r² - z²) cos φ, √(r² - z²) sin φ, z)`
in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hybridToCart (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
    (Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 +
    z • stdBasis 2

theorem hybridToCart_def (r φ z : ℝ) :
    hybridToCart r φ z =
      (Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 +
        z • stdBasis 2 :=
  (rfl)

@[simp]
theorem hybridToCart_apply_zero (r φ z : ℝ) :
    hybridToCart r φ z 0 = Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ := by
  simp [hybridToCart_def]

@[simp]
theorem hybridToCart_apply_one (r φ z : ℝ) :
    hybridToCart r φ z 1 = Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ := by
  simp [hybridToCart_def]

@[simp]
theorem hybridToCart_apply_two (r φ z : ℝ) :
    hybridToCart r φ z 2 = z := by
  simp [hybridToCart_def]

/-- Vector-argument version of `hybridToCart` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hybridToCartVec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  hybridToCart (p 0) (p 1) (p 2)

theorem hybridToCartVec_def (p : EuclideanSpace ℝ (Fin 3)) :
    hybridToCartVec p = hybridToCart (p 0) (p 1) (p 2) :=
  (rfl)

@[simp]
theorem hybridToCartVec_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    hybridToCartVec p 0 = Real.sqrt (p 0 ^ 2 - p 2 ^ 2) * Real.cos (p 1) := by
  simp [hybridToCartVec_def]

@[simp]
theorem hybridToCartVec_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    hybridToCartVec p 1 = Real.sqrt (p 0 ^ 2 - p 2 ^ 2) * Real.sin (p 1) := by
  simp [hybridToCartVec_def]

@[simp]
theorem hybridToCartVec_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    hybridToCartVec p 2 = p 2 := by
  simp [hybridToCartVec_def]

/-- Squared Euclidean norm of `hybridToCart r φ z` equals `r ^ 2` when `|z| ≤ r`. -/
theorem norm_sq_hybridToCart {r φ z : ℝ} (hz : |z| ≤ r) :
    ‖hybridToCart r φ z‖ ^ 2 = r ^ 2 := by
  have hnonneg : 0 ≤ r ^ 2 - z ^ 2 := by
    have hsq : z ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg z |>.trans hz)])
    linarith
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hybridToCart_apply_zero,
    hybridToCart_apply_one, hybridToCart_apply_two]
  have hsqrt : Real.sqrt (r ^ 2 - z ^ 2) ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hnonneg
  calc
    (Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) ^ 2 +
        (Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) ^ 2 + z ^ 2
      = Real.sqrt (r ^ 2 - z ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + z ^ 2 := by ring
    _ = (r ^ 2 - z ^ 2) * 1 + z ^ 2 := by rw [hsqrt, Real.cos_sq_add_sin_sq]
    _ = r ^ 2 := by ring

/-- Euclidean norm of `hybridToCart r φ z` equals `r` when `|z| ≤ r`. -/
theorem norm_hybridToCart {r φ z : ℝ} (hz : |z| ≤ r) :
    ‖hybridToCart r φ z‖ = r := by
  have hr : 0 ≤ r := (abs_nonneg z).trans hz
  have hsq : ‖hybridToCart r φ z‖ ^ 2 = r ^ 2 := norm_sq_hybridToCart hz
  nlinarith [norm_nonneg (hybridToCart r φ z)]

/-- Open parameter domain `{p | 0 < p 0 ∧ |p 2| < p 0}` where `hybridToCartVec` is smooth. -/
def hybridSmoothDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ∧ |p 2| < p 0}

theorem hybridSmoothDomain_def :
    hybridSmoothDomain = {p : EuclideanSpace ℝ (Fin 3) | 0 < p 0 ∧ |p 2| < p 0} :=
  (rfl)

/-- Open injective parameter domain `0 < r`, `|z| < r`, `-π < φ < π`. -/
def hybridOpenDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ∧ |p 2| < p 0 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi}

theorem hybridOpenDomain_def :
    hybridOpenDomain =
      {p : EuclideanSpace ℝ (Fin 3) | 0 < p 0 ∧ |p 2| < p 0 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi} :=
  (rfl)

/-- `hybridOpenDomain` is contained in `hybridSmoothDomain`. -/
theorem hybridOpenDomain_subset_smooth : hybridOpenDomain ⊆ hybridSmoothDomain :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Open Cartesian slit domain omitting the half-plane `{x | x 1 = 0 ∧ x 0 ≤ 0}` (including the
`z`-axis and negative `x`-half-plane). -/
def cartSlitDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < ‖x‖ ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0)}

theorem cartSlitDomain_def :
    cartSlitDomain = {x : EuclideanSpace ℝ (Fin 3) | 0 < ‖x‖ ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0)} :=
  (rfl)

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def xyComplexCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coordCLM 0) +
    (Complex.I • Complex.ofRealCLM).comp (coordCLM 1)

@[simp]
private theorem xyComplexCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    xyComplexCLM x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [xyComplexCLM, coordCLM]

private theorem xyComplex_mem_slitPlane_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (⟨x 0, x 1⟩ : ℂ) ∈ Complex.slitPlane ↔ ¬ (x 1 = 0 ∧ x 0 ≤ 0) := by
  simp only [Complex.mem_slitPlane_iff_not_le_zero, not_and]
  constructor
  · intro h hx1 hx0
    exact h ⟨hx0, hx1⟩
  · intro h ⟨hx0, hx1⟩
    exact h hx1 hx0

/-- `hybridSmoothDomain` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_hybridSmoothDomain : IsOpen hybridSmoothDomain := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) := (coordCLM 0).continuous
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) := (coordCLM 2).continuous
  exact (isOpen_lt continuous_zero h0).inter (isOpen_lt h2.abs h0)

/-- `hybridOpenDomain` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_hybridOpenDomain : IsOpen hybridOpenDomain := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := (coordCLM 1).continuous
  have hφ : IsOpen {p : EuclideanSpace ℝ (Fin 3) | -Real.pi < p 1 ∧ p 1 < Real.pi} :=
    (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have heq : hybridOpenDomain =
      hybridSmoothDomain ∩ {p : EuclideanSpace ℝ (Fin 3) | -Real.pi < p 1 ∧ p 1 < Real.pi} := by
    ext p
    simp [hybridOpenDomain_def, hybridSmoothDomain_def, and_assoc]
  rw [heq]
  exact isOpen_hybridSmoothDomain.inter hφ

/-- `cartSlitDomain` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_cartSlitDomain : IsOpen cartSlitDomain := by
  have hslit : IsOpen {x : EuclideanSpace ℝ (Fin 3) | ¬ (x 1 = 0 ∧ x 0 ≤ 0)} := by
    have heq : {x : EuclideanSpace ℝ (Fin 3) | ¬ (x 1 = 0 ∧ x 0 ≤ 0)} =
        xyComplexCLM ⁻¹' Complex.slitPlane := by
      ext x
      simp [xyComplex_mem_slitPlane_iff]
    rw [heq]
    exact Complex.isOpen_slitPlane.preimage xyComplexCLM.continuous
  exact (isOpen_lt continuous_zero continuous_norm).inter hslit

/-- The complement of `cartSlitDomain` has Lebesgue measure zero in `EuclideanSpace ℝ (Fin 3)`. -/
theorem volume_cartSlitDomain_compl :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) cartSlitDomainᶜ = 0 := by
  let ker1 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (coordCLM 1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  have hsub : cartSlitDomainᶜ ⊆ (ker1 : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    simp only [Set.mem_compl_iff, cartSlitDomain_def, Set.mem_ofPred_eq] at hx
    change x 1 = 0
    by_cases hnorm : 0 < ‖x‖
    · by_contra h1
      exact hx ⟨hnorm, fun h ↦ h1 h.1⟩
    · have hx0 : x = 0 := norm_le_zero_iff.mp (le_of_not_gt hnorm)
      simp [hx0]
  have hne : ker1 ≠ ⊤ := by
    intro htop
    have hmem : stdBasis 1 ∈ ker1 := htop ▸ Submodule.mem_top
    have h1 : (stdBasis (d := 3) 1) 1 = 0 := hmem
    simp at h1
  exact measure_mono_null hsub (Measure.addHaar_submodule volume ker1 hne)

/-- Inverse coordinate map `cartToHybrid (x, y, z) = (‖(x, y, z)‖, arg(x + i y), z)` on `ℝ³`. -/
noncomputable def cartToHybrid (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖x‖ • stdBasis 0 + Complex.arg ⟨x 0, x 1⟩ • stdBasis 1 + x 2 • stdBasis 2

theorem cartToHybrid_def (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybrid x = ‖x‖ • stdBasis 0 + Complex.arg ⟨x 0, x 1⟩ • stdBasis 1 + x 2 • stdBasis 2 :=
  (rfl)

@[simp]
theorem cartToHybrid_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybrid x 0 = ‖x‖ := by
  simp [cartToHybrid_def]

@[simp]
theorem cartToHybrid_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybrid x 1 = Complex.arg ⟨x 0, x 1⟩ := by
  simp [cartToHybrid_def]

@[simp]
theorem cartToHybrid_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    cartToHybrid x 2 = x 2 := by
  simp [cartToHybrid_def]

private theorem sq_sub_sq_pos_of_abs_lt {r z : ℝ} (hz : |z| < r) : 0 < r ^ 2 - z ^ 2 := by
  have hsq : z ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg z).trans hz.le)])
  linarith

/-- On `hybridOpenDomain`, `hybridToCart` lands in `cartSlitDomain`. -/
theorem hybridToCart_mem_cartDomain {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hφ0 : -Real.pi < φ) (hφ1 : φ < Real.pi) :
    hybridToCart r φ z ∈ cartSlitDomain := by
  have hρpos : 0 < Real.sqrt (r ^ 2 - z ^ 2) := Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)
  refine ⟨?_, ?_⟩
  · rw [norm_hybridToCart hz.le]
    exact hr
  · rintro ⟨hy, hx⟩
    simp only [hybridToCart_apply_one, hybridToCart_apply_zero, mul_eq_zero] at hy hx
    rcases hy with hρ0 | hsin
    · exact hρpos.ne' hρ0
    · have hmul : Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ ≤ 0 := hx
      have hcos : Real.cos φ ≤ 0 := nonpos_of_mul_nonpos_right hmul hρpos
      have hcos_sq : Real.cos φ ^ 2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      have hcos_eq : Real.cos φ = -1 := by nlinarith
      have hφ_ne : φ ≠ 0 := by
        intro h0
        rw [h0, Real.cos_zero] at hcos_eq
        norm_num at hcos_eq
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk1 : -1 < (k : ℝ) := by
        have : -Real.pi < (k : ℝ) * Real.pi := hk ▸ hφ0
        nlinarith [Real.pi_pos]
      have hk2 : (k : ℝ) < 1 := by
        have : (k : ℝ) * Real.pi < Real.pi := hk ▸ hφ1
        nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have hk_int : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
        omega
      exact hφ_ne (by simp [← hk, hk0])

/-- Vector-argument version of `hybridToCart_mem_cartDomain`. -/
theorem hybridToCartVec_mem_cartDomain {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridOpenDomain) :
    hybridToCartVec p ∈ cartSlitDomain :=
  hybridToCart_mem_cartDomain hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- On `cartSlitDomain`, `cartToHybrid` lands in `hybridOpenDomain`. -/
theorem cartToHybrid_mem_hybridOpenDomain {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cartSlitDomain) :
    cartToHybrid x ∈ hybridOpenDomain := by
  have hslit : (⟨x 0, x 1⟩ : ℂ) ∈ Complex.slitPlane :=
    (xyComplex_mem_slitPlane_iff x).mpr hx.2
  have hxy_ne : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hxy_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hxy_ne (Complex.ext h0 h1)
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hz_lt : |x 2| < ‖x‖ := by
    have hlt : |x 2| < |‖x‖| := by rw [← sq_lt_sq, hnorm_sq]; linarith
    rwa [abs_of_nonneg (norm_nonneg x)] at hlt
  have harg_ne : Complex.arg ⟨x 0, x 1⟩ ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
  have harg_lt : Complex.arg ⟨x 0, x 1⟩ < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne
  rw [hybridOpenDomain_def, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cartToHybrid_apply_zero]; exact hx.1
  · rw [cartToHybrid_apply_two, cartToHybrid_apply_zero]; exact hz_lt
  · rw [cartToHybrid_apply_one]; exact Complex.neg_pi_lt_arg (⟨x 0, x 1⟩ : ℂ)
  · rw [cartToHybrid_apply_one]; exact harg_lt

/-- Left inverse: `cartToHybrid (hybridToCart r φ z) = (r, φ, z)` on `hybridOpenDomain`. -/
theorem cartToHybrid_hybridToCart {r φ z : ℝ} (_hr : 0 < r) (hz : |z| < r)
    (hφ0 : -Real.pi < φ) (hφ1 : φ < Real.pi) :
    cartToHybrid (hybridToCart r φ z) =
      r • stdBasis 0 + φ • stdBasis 1 + z • stdBasis 2 := by
  have hρpos : 0 < Real.sqrt (r ^ 2 - z ^ 2) := Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)
  have hnorm : ‖hybridToCart r φ z‖ = r := norm_hybridToCart hz.le
  have hcomplex :
      (⟨hybridToCart r φ z 0, hybridToCart r φ z 1⟩ : ℂ) =
        (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  have harg : Complex.arg ⟨hybridToCart r φ z 0, hybridToCart r φ z 1⟩ = φ := by
    rw [hcomplex, Complex.arg_real_mul _ hρpos, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hφ0, by linarith⟩
  ext i
  fin_cases i
  · simp [hnorm]
  · change cartToHybrid (hybridToCart r φ z) 1 =
      (r • stdBasis (d := 3) 0 + φ • stdBasis (d := 3) 1 + z • stdBasis (d := 3) 2) 1
    rw [cartToHybrid_apply_one, harg]
    simp
  · simp

/-- Vector-argument left inverse on `hybridOpenDomain`. -/
theorem cartToHybrid_hybridToCartVec {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridOpenDomain) :
    cartToHybrid (hybridToCartVec p) = p := by
  rw [hybridToCartVec_def, cartToHybrid_hybridToCart hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  ext i
  fin_cases i <;> simp

/-- Right inverse: `hybridToCartVec (cartToHybrid x) = x` on `cartSlitDomain`. -/
theorem hybridToCartVec_cartToHybrid {x : EuclideanSpace ℝ (Fin 3)}
    (_hx : x ∈ cartSlitDomain) :
    hybridToCartVec (cartToHybrid x) = x := by
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hsub : ‖x‖ ^ 2 - x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by linarith
  let w : ℂ := ⟨x 0, x 1⟩
  have hw_norm : ‖w‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [w, sq]
  have hpolar : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hx0 : Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) * Real.cos (Complex.arg w) = x 0 := by
    rw [hsub, ← hw_norm]
    have hre := congrArg Complex.re hpolar
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at hre
    exact hre
  have hx1 : Real.sqrt (‖x‖ ^ 2 - x 2 ^ 2) * Real.sin (Complex.arg w) = x 1 := by
    rw [hsub, ← hw_norm]
    have him := congrArg Complex.im hpolar
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    exact him
  ext i
  fin_cases i
  · simpa using hx0
  · simpa using hx1
  · simp

/-- `hybridToCartVec` is injective on `hybridOpenDomain`. -/
theorem hybridToCartVec_injOn : Set.InjOn hybridToCartVec hybridOpenDomain := by
  intro p hp q hq hpq
  have hp' := cartToHybrid_hybridToCartVec hp
  have hq' := cartToHybrid_hybridToCartVec hq
  rw [← hp', ← hq', hpq]

/-- The image of `hybridOpenDomain` under `hybridToCartVec` is `cartSlitDomain`. -/
theorem hybridToCartVec_image_hybridOpenDomain :
    hybridToCartVec '' hybridOpenDomain = cartSlitDomain := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hybridToCartVec_mem_cartDomain hp
  · intro hx
    exact ⟨cartToHybrid x, cartToHybrid_mem_hybridOpenDomain hx,
      hybridToCartVec_cartToHybrid hx⟩

/-- `hybridToCartVec` is smooth at every point of `hybridSmoothDomain`. -/
theorem contDiffAt_hybridToCartVec {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridSmoothDomain) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n hybridToCartVec p := by
  have h0 : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p :=
    (coordCLM 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p :=
    (coordCLM 1).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) p :=
    (coordCLM 2).contDiff.contDiffAt
  have hne : p 0 ^ 2 - p 2 ^ 2 ≠ 0 := (sq_sub_sq_pos_of_abs_lt hp.2).ne'
  have hρ : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Real.sqrt (q 0 ^ 2 - q 2 ^ 2)) p :=
    ((h0.pow 2).sub (h2.pow 2)).sqrt hne
  have hcos : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (q 1)) p :=
    Real.contDiff_cos.contDiffAt.comp p h1
  have hsin : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (q 1)) p :=
    Real.contDiff_sin.contDiffAt.comp p h1
  have hfun : hybridToCartVec = fun q ↦
      (Real.sqrt (q 0 ^ 2 - q 2 ^ 2) * Real.cos (q 1)) • stdBasis 0 +
        (Real.sqrt (q 0 ^ 2 - q 2 ^ 2) * Real.sin (q 1)) • stdBasis 1 +
        q 2 • stdBasis 2 := rfl
  rw [hfun]
  exact (((hρ.mul hcos).smul contDiffAt_const).add
    ((hρ.mul hsin).smul contDiffAt_const)).add (h2.smul contDiffAt_const)

/-- `hybridToCartVec` is smooth on `hybridSmoothDomain`. -/
theorem contDiffOn_hybridToCartVec {n : WithTop ℕ∞} :
    ContDiffOn ℝ n hybridToCartVec hybridSmoothDomain :=
  fun _ hp ↦ (contDiffAt_hybridToCartVec hp).contDiffWithinAt

/-- `cartToHybrid` is smooth at every point of `cartSlitDomain`. -/
theorem contDiffAt_cartToHybrid {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ cartSlitDomain) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n cartToHybrid x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx.1
  have hnorm : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hslit : xyComplexCLM x ∈ Complex.slitPlane := by
    rw [xyComplexCLM_apply]
    exact (xyComplex_mem_slitPlane_iff x).mpr hx.2
  have hlog : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Complex.log (xyComplexCLM y)) x :=
    ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp x xyComplexCLM.contDiff.contDiffAt
  have harg : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Complex.arg ⟨y 0, y 1⟩) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.arg ⟨y 0, y 1⟩) =
        fun y ↦ Complex.imCLM (Complex.log (xyComplexCLM y)) := by
      funext y
      simp [Complex.log_im]
    rw [hfun]
    exact Complex.imCLM.contDiff.contDiffAt.comp x hlog
  have h2 : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) x :=
    (coordCLM 2).contDiff.contDiffAt
  have hfun : cartToHybrid = fun y ↦
      ‖y‖ • stdBasis 0 + Complex.arg ⟨y 0, y 1⟩ • stdBasis 1 + y 2 • stdBasis 2 := rfl
  rw [hfun]
  exact ((hnorm.smul contDiffAt_const).add (harg.smul contDiffAt_const)).add
    (h2.smul contDiffAt_const)

end CoordinateMap

section JacobianAndVolume

/-- Explicit Fréchet derivative of `hybridToCartVec` at `(r, φ, z)`. -/
noncomputable def hybridJacobianCLM (r φ z : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let ρ := Real.sqrt (r ^ 2 - z ^ 2)
  let c0 := (r / ρ * Real.cos φ) • stdBasis 0 + (r / ρ * Real.sin φ) • stdBasis 1
  let c1 := (-ρ * Real.sin φ) • stdBasis 0 + (ρ * Real.cos φ) • stdBasis 1
  let c2 := (-z / ρ * Real.cos φ) • stdBasis 0 + (-z / ρ * Real.sin φ) • stdBasis 1 +
    stdBasis 2
  (EuclideanSpace.proj 0).smulRight c0 + (EuclideanSpace.proj 1).smulRight c1 +
    (EuclideanSpace.proj 2).smulRight c2

theorem hybridJacobianCLM_def (r φ z : ℝ) :
    hybridJacobianCLM r φ z =
      let ρ := Real.sqrt (r ^ 2 - z ^ 2)
      let c0 := (r / ρ * Real.cos φ) • stdBasis 0 + (r / ρ * Real.sin φ) • stdBasis 1
      let c1 := (-ρ * Real.sin φ) • stdBasis 0 + (ρ * Real.cos φ) • stdBasis 1
      let c2 := (-z / ρ * Real.cos φ) • stdBasis 0 + (-z / ρ * Real.sin φ) • stdBasis 1 +
        stdBasis 2
      (EuclideanSpace.proj 0).smulRight c0 + (EuclideanSpace.proj 1).smulRight c1 +
        (EuclideanSpace.proj 2).smulRight c2 :=
  (rfl)

@[simp]
theorem hybridJacobianCLM_apply_stdBasis_zero (r φ z : ℝ) :
    hybridJacobianCLM r φ z (stdBasis 0) =
      (r / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (r / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 := by
  simp [hybridJacobianCLM_def]

@[simp]
theorem hybridJacobianCLM_apply_stdBasis_one (r φ z : ℝ) :
    hybridJacobianCLM r φ z (stdBasis 1) =
      (-Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 0 +
        (Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 1 := by
  simp [hybridJacobianCLM_def]

@[simp]
theorem hybridJacobianCLM_apply_stdBasis_two (r φ z : ℝ) :
    hybridJacobianCLM r φ z (stdBasis 2) =
      (-z / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (-z / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 +
        stdBasis 2 := by
  simp [hybridJacobianCLM_def]

private theorem hasFDerivAt_rho {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ hybridSmoothDomain) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (q 0 ^ 2 - q 2 ^ 2))
      ((p 0 / Real.sqrt (p 0 ^ 2 - p 2 ^ 2)) • coordCLM 0 +
        (-p 2 / Real.sqrt (p 0 ^ 2 - p 2 ^ 2)) • coordCLM 2) p := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) (coordCLM 0) p :=
    (coordCLM 0).hasFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) (coordCLM 2) p :=
    (coordCLM 2).hasFDerivAt
  have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 ^ 2 - q 2 ^ 2)
      (((2 : ℝ) * p 0) • coordCLM 0 - ((2 : ℝ) * p 2) • coordCLM 2) p := by
    convert (h0.pow 2).fun_sub (h2.pow 2) using 1
    ext v
    simp [smul_apply, smul_eq_mul, pow_one]
  have hne : p 0 ^ 2 - p 2 ^ 2 ≠ 0 := (sq_sub_sq_pos_of_abs_lt hp.2).ne'
  convert hsq.sqrt hne using 1
  ext v
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, coordCLM]
  ring

/-- `hybridToCartVec` has explicit Fréchet derivative `hybridJacobianCLM` on `hybridSmoothDomain`.
-/
theorem hasFDerivAt_hybridToCartVec {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridSmoothDomain) :
    HasFDerivAt hybridToCartVec (hybridJacobianCLM (p 0) (p 1) (p 2)) p := by
  have hρ := hasFDerivAt_rho hp
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) (coordCLM 1) p :=
    (coordCLM 1).hasFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) (coordCLM 2) p :=
    (coordCLM 2).hasFDerivAt
  have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (q 1))
      ((-Real.sin (p 1)) • coordCLM 1) p :=
    h1.cos
  have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (q 1))
      ((Real.cos (p 1)) • coordCLM 1) p :=
    h1.sin
  have hmul0 := ((hρ.mul hcos).smul_const (stdBasis (d := 3) 0)).fun_add
    ((hρ.mul hsin).smul_const (stdBasis (d := 3) 1))
  have hall := hmul0.fun_add (h2.smul_const (stdBasis (d := 3) 2))
  convert hall using 1
  · ext q i; fin_cases i <;> simp
  · ext v i
    fin_cases i <;> simp [hybridJacobianCLM_def, coordCLM] <;> ring

/-- The Jacobian determinant of `hybridToCartVec` at `(r, φ, z)` equals `r` on
`hybridSmoothDomain`. -/
theorem hybridToCartVec_det_fderiv {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ hybridSmoothDomain) :
    (fderiv ℝ hybridToCartVec p).det = p 0 := by
  have hfd : fderiv ℝ hybridToCartVec p = hybridJacobianCLM (p 0) (p 1) (p 2) :=
    (hasFDerivAt_hybridToCartVec hp).fderiv
  rw [hfd]
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (hybridJacobianCLM (p 0) (p 1) (p 2)).toLinearMap = p 0
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b (hybridJacobianCLM (p 0) (p 1) (p 2)).toLinearMap
  have hM : ∀ i j : Fin 3, M i j = hybridJacobianCLM (p 0) (p 1) (p 2) (stdBasis j) i := by
    intro i j
    simp [M, LinearMap.toMatrix_apply, b]
  rw [Matrix.det_fin_three]
  simp only [hM, hybridJacobianCLM_apply_stdBasis_zero, hybridJacobianCLM_apply_stdBasis_one,
    hybridJacobianCLM_apply_stdBasis_two]
  have hρ_ne : Real.sqrt (p 0 ^ 2 - p 2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hp.2)).ne'
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hρ_ne]
  have hcs : Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 1)
  linear_combination p 0 * hcs

private noncomputable def tripleToEuclidean :
    (ℝ × ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private theorem volume_preserving_tripleToEuclidean :
    MeasurePreserving tripleToEuclidean volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  exact (h3.comp h2).comp h1

private theorem tripleToEuclidean_coord_zero (q : ℝ × ℝ × ℝ) :
    tripleToEuclidean q 0 = q.1 := by
  simp [tripleToEuclidean, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

private theorem tripleToEuclidean_coord_one (q : ℝ × ℝ × ℝ) :
    tripleToEuclidean q 1 = q.2.1 := by
  simp [tripleToEuclidean, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

private theorem tripleToEuclidean_coord_two (q : ℝ × ℝ × ℝ) :
    tripleToEuclidean q 2 = q.2.2 := by
  simp [tripleToEuclidean, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

private theorem tripleToEuclidean_apply (r φ z : ℝ) :
    hybridToCartVec (tripleToEuclidean (r, φ, z)) = hybridToCart r φ z := by
  rw [hybridToCartVec_def, tripleToEuclidean_coord_zero, tripleToEuclidean_coord_one,
    tripleToEuclidean_coord_two]

private theorem tripleToEuclidean_mem_iff (q : ℝ × ℝ × ℝ) :
    tripleToEuclidean q ∈ hybridOpenDomain ↔
      0 < q.1 ∧ q.2.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ q.2.2 ∈ Set.Ioo (-q.1) q.1 := by
  simp only [hybridOpenDomain_def, Set.mem_ofPred_eq, tripleToEuclidean_coord_zero,
    tripleToEuclidean_coord_one, tripleToEuclidean_coord_two, Set.mem_Ioo, abs_lt]
  tauto

/-- 3D Euclidean integral in hybrid coordinates (`dV = r dr dφ dz`). -/
theorem integral_euclidean3_eq_hybrid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 3) → E} (hF : Integrable F) :
    ∫ x : EuclideanSpace ℝ (Fin 3), F x =
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫ z in Set.Ioo (-r) r, r • F (hybridToCart r φ z) := by
  classical
  have hrest : (volume.restrict cartSlitDomain : Measure (EuclideanSpace ℝ (Fin 3))) = volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr volume_cartSlitDomain_compl)
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin 3), F x =
      ∫ p in hybridOpenDomain, p 0 • F (hybridToCartVec p) := by
    conv_lhs =>
      rw [← hrest, ← hybridToCartVec_image_hybridOpenDomain,
        integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_hybridOpenDomain.measurableSet
          (fun p hp ↦ (hasFDerivAt_hybridToCartVec
            (hybridOpenDomain_subset_smooth hp)).hasFDerivWithinAt)
          hybridToCartVec_injOn F]
    refine setIntegral_congr_fun (E := E) isOpen_hybridOpenDomain.measurableSet fun p hp ↦ ?_
    have hfd := (hasFDerivAt_hybridToCartVec (hybridOpenDomain_subset_smooth hp)).fderiv
    rw [← hfd, hybridToCartVec_det_fderiv (hybridOpenDomain_subset_smooth hp), abs_of_pos hp.1]
  have hint_open : IntegrableOn (fun p ↦ p 0 • F (hybridToCartVec p)) hybridOpenDomain := by
    have hint_det : IntegrableOn
        (fun p ↦ |(hybridJacobianCLM (p 0) (p 1) (p 2)).det| • F (hybridToCartVec p))
        hybridOpenDomain := by
      rw [← MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        isOpen_hybridOpenDomain.measurableSet
        (fun p hp ↦ (hasFDerivAt_hybridToCartVec
          (hybridOpenDomain_subset_smooth hp)).hasFDerivWithinAt)
        hybridToCartVec_injOn F, hybridToCartVec_image_hybridOpenDomain, IntegrableOn, hrest]
      exact hF
    refine hint_det.congr_fun (fun p hp ↦ ?_) isOpen_hybridOpenDomain.measurableSet
    have hfd := (hasFDerivAt_hybridToCartVec (hybridOpenDomain_subset_smooth hp)).fderiv
    dsimp only
    rw [← hfd, hybridToCartVec_det_fderiv (hybridOpenDomain_subset_smooth hp), abs_of_pos hp.1]
  have hint_ind : Integrable
      (hybridOpenDomain.indicator (fun p ↦ p 0 • F (hybridToCartVec p))) :=
    (integrable_indicator_iff isOpen_hybridOpenDomain.measurableSet).mpr hint_open
  let H : ℝ × ℝ × ℝ → E := fun q ↦
    (tripleToEuclidean ⁻¹' hybridOpenDomain).indicator
      (fun q' ↦ q'.1 • F (hybridToCart q'.1 q'.2.1 q'.2.2)) q
  have hH_eq : H =
      (hybridOpenDomain.indicator (fun p ↦ p 0 • F (hybridToCartVec p))) ∘ tripleToEuclidean := by
    funext ⟨r, φ, z⟩
    simp only [H, Function.comp_apply]
    by_cases hq : tripleToEuclidean (r, φ, z) ∈ hybridOpenDomain
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hq), Set.indicator_of_mem hq,
        tripleToEuclidean_coord_zero, tripleToEuclidean_apply]
    · rw [Set.indicator_of_notMem fun h ↦ hq (Set.mem_preimage.mp h),
        Set.indicator_of_notMem hq]
  have hH_int : Integrable H (volume.prod volume) := by
    rw [hH_eq, ← show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume from rfl]
    exact (volume_preserving_tripleToEuclidean.integrable_comp_emb
      tripleToEuclidean.measurableEmbedding).mpr hint_ind
  have hmp : ∫ p in hybridOpenDomain, p 0 • F (hybridToCartVec p) =
      ∫ q : ℝ × ℝ × ℝ, H q := by
    rw [← integral_indicator isOpen_hybridOpenDomain.measurableSet,
      ← volume_preserving_tripleToEuclidean.integral_comp tripleToEuclidean.measurableEmbedding]
    simp only [hH_eq, Function.comp_apply]
  rw [hsplit, hmp]
  have hprod1 : ∫ q : ℝ × ℝ × ℝ, H q = ∫ r : ℝ, ∫ φz : ℝ × ℝ, H (r, φz) :=
    integral_prod H hH_int
  rw [hprod1]
  have hae_r : ∀ᵐ r ∂(volume : Measure ℝ), Integrable (fun φz : ℝ × ℝ ↦ H (r, φz)) :=
    hH_int.prod_right_ae
  have hcongr : ∫ r : ℝ, ∫ φz : ℝ × ℝ, H (r, φz) =
      ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun r' ↦
        ∫ φ in Set.Ioo (-Real.pi) Real.pi,
          ∫ z in Set.Ioo (-r') r', r' • F (hybridToCart r' φ z)) r := by
    refine integral_congr_ae ?_
    filter_upwards [hae_r] with r hr_int
    by_cases hr0 : 0 < r
    · rw [Set.indicator_of_mem hr0]
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hr_int ⊢
      rw [integral_prod _ hr_int]
      have hinner : ∀ φ : ℝ, ∫ z : ℝ, H (r, (φ, z)) =
          (Set.Ioo (-Real.pi) Real.pi).indicator
            (fun φ' ↦ ∫ z in Set.Ioo (-r) r, r • F (hybridToCart r φ' z)) φ := by
        intro φ
        by_cases hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hφ, ← integral_indicator measurableSet_Ioo]
          congr 1
          funext z
          simp only [H]
          rw [Set.indicator_apply, Set.indicator_apply]
          by_cases hz_mem : z ∈ Set.Ioo (-r) r
          · have hq : tripleToEuclidean (r, φ, z) ∈ hybridOpenDomain :=
              (tripleToEuclidean_mem_iff (r, φ, z)).mpr ⟨hr0, hφ, hz_mem⟩
            simp [Set.mem_preimage, hq, hz_mem]
          · have hq : tripleToEuclidean (r, φ, z) ∉ hybridOpenDomain := fun hmem ↦
              hz_mem ((tripleToEuclidean_mem_iff (r, φ, z)).mp hmem).2.2
            simp [Set.mem_preimage, hq, hz_mem]
        · rw [Set.indicator_of_notMem hφ]
          have hzero : (fun z : ℝ ↦ H (r, (φ, z))) = 0 := by
            funext z
            simp only [H, Pi.zero_apply]
            rw [Set.indicator_apply]
            split_ifs with h1
            · exact absurd ((tripleToEuclidean_mem_iff (r, φ, z)).mp h1).2.1 hφ
            · rfl
          simp [hzero]
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem hr0]
      have hzero : (fun φz : ℝ × ℝ ↦ H (r, φz)) = 0 := by
        funext φz
        simp only [H, Pi.zero_apply]
        rw [Set.indicator_apply]
        split_ifs with h1
        · exact absurd ((tripleToEuclidean_mem_iff (r, φz)).mp h1).1 hr0
        · rfl
      simp [hzero]
  rw [hcongr, integral_indicator measurableSet_Ioi]

end JacobianAndVolume

section HybridPartialDerivatives

/-- First-order partial derivative `∂_r F(r, φ, z)` along `r`. -/
noncomputable def partialR (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  deriv (fun r' ↦ F r' φ z) r

theorem partialR_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialR F r φ z = deriv (fun r' ↦ F r' φ z) r :=
  (rfl)

/-- First-order partial derivative `∂_φ F(r, φ, z)` along `φ`. -/
noncomputable def partialPhi (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  deriv (fun φ' ↦ F r φ' z) φ

theorem partialPhi_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialPhi F r φ z = deriv (fun φ' ↦ F r φ' z) φ :=
  (rfl)

/-- First-order partial derivative `∂_z F(r, φ, z)` along `z`. -/
noncomputable def partialZ (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  deriv (fun z' ↦ F r φ z') z

theorem partialZ_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialZ F r φ z = deriv (fun z' ↦ F r φ z') z :=
  (rfl)

/-- Second-order partial derivative `∂_r² F(r, φ, z)`. -/
noncomputable def partialRR (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  partialR (partialR F) r φ z

theorem partialRR_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialRR F r φ z = partialR (partialR F) r φ z :=
  (rfl)

/-- Mixed second-order partial derivative `∂_{rz} F(r, φ, z) = ∂_r (∂_z F)(r, φ, z)`. -/
noncomputable def partialRZ (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  partialR (partialZ F) r φ z

theorem partialRZ_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialRZ F r φ z = partialR (partialZ F) r φ z :=
  (rfl)

/-- Second-order partial derivative `∂_z² F(r, φ, z)`. -/
noncomputable def partialZZ (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  partialZ (partialZ F) r φ z

theorem partialZZ_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialZZ F r φ z = partialZ (partialZ F) r φ z :=
  (rfl)

/-- Second-order partial derivative `∂_φ² F(r, φ, z)`. -/
noncomputable def partialPhiPhi (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) : ℂ :=
  partialPhi (partialPhi F) r φ z

theorem partialPhiPhi_def (F : ℝ → ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialPhiPhi F r φ z = partialPhi (partialPhi F) r φ z :=
  (rfl)

/-- `partialPhi` vanishes identically on `φ`-independent functions. -/
@[simp]
theorem partialPhi_of_indep (U : ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialPhi (fun r' _ z' ↦ U r' z') r φ z = 0 := by
  simp [partialPhi_def]

/-- `partialPhiPhi` vanishes identically on `φ`-independent functions. -/
@[simp]
theorem partialPhiPhi_of_indep (U : ℝ → ℝ → ℂ) (r φ z : ℝ) :
    partialPhiPhi (fun r' _ z' ↦ U r' z') r φ z = 0 := by
  simp [partialPhiPhi_def, partialPhi_def]

private theorem deriv_congr_smoothDomain_r {f g : ℝ → ℂ} {r z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r', 0 < r' → |z| < r' → f r' = g r') :
    deriv f r = deriv g r := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hmem : {r' : ℝ | 0 < r' ∧ |z| < r'} ∈ nhds r :=
    (isOpen_lt continuous_zero continuous_id |>.inter
      (isOpen_lt continuous_const continuous_id)).mem_nhds ⟨hr, hz⟩
  filter_upwards [hmem] with r' hr'
  exact hfg r' hr'.1 hr'.2

/-- Congruence of `partialR` for functions agreeing on `{0 < r' ∧ |z'| < r'}`. -/
theorem partialR_congr_smoothDomain {F G : ℝ → ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r' φ' z', 0 < r' → |z'| < r' → F r' φ' z' = G r' φ' z') :
    partialR F r φ z = partialR G r φ z :=
  deriv_congr_smoothDomain_r hr hz fun r' hr' hz' ↦ hfg r' φ z hr' hz'

/-- Congruence of `partialZ` for functions agreeing on `{0 < r' ∧ |z'| < r'}`. -/
theorem partialZ_congr_smoothDomain {F G : ℝ → ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r' φ' z', 0 < r' → |z'| < r' → F r' φ' z' = G r' φ' z') :
    partialZ F r φ z = partialZ G r φ z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hmem : {z' : ℝ | |z'| < r} ∈ nhds z :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hz
  filter_upwards [hmem] with z' hz'
  exact hfg r φ z' hr hz'

/-- Congruence of `partialRR` for functions agreeing on `{0 < r' ∧ |z'| < r'}`. -/
theorem partialRR_congr_smoothDomain {F G : ℝ → ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r' φ' z', 0 < r' → |z'| < r' → F r' φ' z' = G r' φ' z') :
    partialRR F r φ z = partialRR G r φ z :=
  deriv_congr_smoothDomain_r hr hz fun _ hr' hz' ↦ partialR_congr_smoothDomain hr' hz' hfg

/-- Congruence of `partialRZ` for functions agreeing on `{0 < r' ∧ |z'| < r'}`. -/
theorem partialRZ_congr_smoothDomain {F G : ℝ → ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r' φ' z', 0 < r' → |z'| < r' → F r' φ' z' = G r' φ' z') :
    partialRZ F r φ z = partialRZ G r φ z :=
  deriv_congr_smoothDomain_r hr hz fun _ hr' hz' ↦ partialZ_congr_smoothDomain hr' hz' hfg

/-- Congruence of `partialZZ` for functions agreeing on `{0 < r' ∧ |z'| < r'}`. -/
theorem partialZZ_congr_smoothDomain {F G : ℝ → ℝ → ℝ → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hfg : ∀ r' φ' z', 0 < r' → |z'| < r' → F r' φ' z' = G r' φ' z') :
    partialZZ F r φ z = partialZZ G r φ z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hmem : {z' : ℝ | |z'| < r} ∈ nhds z :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hz
  filter_upwards [hmem] with z' hz'
  exact partialZ_congr_smoothDomain hr hz' hfg

private noncomputable def mkVec (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  r • stdBasis 0 + φ • stdBasis 1 + z • stdBasis 2

@[simp]
private theorem mkVec_apply_zero (r φ z : ℝ) : mkVec r φ z 0 = r := by
  simp [mkVec]

@[simp]
private theorem mkVec_apply_one (r φ z : ℝ) : mkVec r φ z 1 = φ := by
  simp [mkVec]

@[simp]
private theorem mkVec_apply_two (r φ z : ℝ) : mkVec r φ z 2 = z := by
  simp [mkVec]

@[simp]
private theorem hybridToCartVec_mkVec (r φ z : ℝ) :
    hybridToCartVec (mkVec r φ z) = hybridToCart r φ z := by
  simp [hybridToCartVec_def]

private theorem hasDerivAt_mkVec_r (r φ z : ℝ) :
    HasDerivAt (fun r' ↦ mkVec r' φ z) (stdBasis 0) r := by
  simpa [mkVec, one_smul] using
    (((hasDerivAt_id r).smul_const (stdBasis (d := 3) 0)).add_const
      (φ • stdBasis 1)).add_const (z • stdBasis 2)

private theorem hasDerivAt_mkVec_phi (r φ z : ℝ) :
    HasDerivAt (fun φ' ↦ mkVec r φ' z) (stdBasis 1) φ := by
  simpa [mkVec, one_smul] using
    (((hasDerivAt_id φ).smul_const (stdBasis (d := 3) 1)).const_add
      (r • stdBasis 0)).add_const (z • stdBasis 2)

private theorem hasDerivAt_mkVec_z (r φ z : ℝ) :
    HasDerivAt (fun z' ↦ mkVec r φ z') (stdBasis 2) z := by
  simpa [mkVec, one_smul] using
    ((hasDerivAt_id z).smul_const (stdBasis (d := 3) 2)).const_add
      (r • stdBasis 0 + φ • stdBasis 1)

private theorem hasFDerivAt_comp_hybridToCartVec {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    HasFDerivAt (fun q ↦ f (hybridToCartVec q))
      ((fderiv ℝ f (hybridToCart r φ z)).comp (hybridJacobianCLM r φ z)) (mkVec r φ z) := by
  have hp : mkVec r φ z ∈ hybridSmoothDomain := by simp [hybridSmoothDomain_def, hr, hz]
  have hf' : HasFDerivAt f (fderiv ℝ f (hybridToCartVec (mkVec r φ z)))
      (hybridToCartVec (mkVec r φ z)) := by
    rw [hybridToCartVec_mkVec]
    exact hf.hasFDerivAt
  simpa [Function.comp_def] using hf'.comp (mkVec r φ z) (hasFDerivAt_hybridToCartVec hp)

private theorem partialR_eq_fderiv {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 0)) := by
  have hd : HasDerivAt (fun r' ↦ f (hybridToCart r' φ z))
      (fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 0))) r := by
    simpa [Function.comp_def] using
      (hasFDerivAt_comp_hybridToCartVec hr hz hf).comp_hasDerivAt r (hasDerivAt_mkVec_r r φ z)
  exact hd.deriv

private theorem partialPhi_eq_fderiv {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 1)) := by
  have hd : HasDerivAt (fun φ' ↦ f (hybridToCart r φ' z))
      (fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 1))) φ := by
    simpa [Function.comp_def] using
      (hasFDerivAt_comp_hybridToCartVec hr hz hf).comp_hasDerivAt φ (hasDerivAt_mkVec_phi r φ z)
  exact hd.deriv

private theorem partialZ_eq_fderiv {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 2)) := by
  have hd : HasDerivAt (fun z' ↦ f (hybridToCart r φ z'))
      (fderiv ℝ f (hybridToCart r φ z) (hybridJacobianCLM r φ z (stdBasis 2))) z := by
    simpa [Function.comp_def] using
      (hasFDerivAt_comp_hybridToCartVec hr hz hf).comp_hasDerivAt z (hasDerivAt_mkVec_z r φ z)
  exact hd.deriv

private theorem fderiv_smul_add_smul {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ f x (a • u + b • v) =
      (a : ℂ) * fderiv ℝ f x u + (b : ℂ) * fderiv ℝ f x v := by
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- Cartesian `x`-partial derivative `∂_0 f` expressed in hybrid coordinates. -/
theorem partialDir_hybrid_zero {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialDir 0 f (hybridToCart r φ z) =
      ((Real.sqrt (r ^ 2 - z ^ 2) / r * Real.cos φ : ℝ) : ℂ) *
          partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z -
        ((Real.sin φ / Real.sqrt (r ^ 2 - z ^ 2) : ℝ) : ℂ) *
          partialPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)).ne'
  rw [partialR_eq_fderiv hr hz hf, partialPhi_eq_fderiv hr hz hf]
  simp only [hybridJacobianCLM_apply_stdBasis_zero, hybridJacobianCLM_apply_stdBasis_one,
    fderiv_smul_add_smul, ← partialDir_def]
  have hcs : ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq φ
  have hsin_sq : (Real.sin φ : ℂ) ^ 2 = 1 - (Real.cos φ : ℂ) ^ 2 := by linear_combination hcs
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
  field_simp [hr.ne', hρ_ne]
  ring_nf
  simp only [hsin_sq]
  ring

/-- Cartesian `y`-partial derivative `∂_1 f` expressed in hybrid coordinates. -/
theorem partialDir_hybrid_one {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialDir 1 f (hybridToCart r φ z) =
      ((Real.sqrt (r ^ 2 - z ^ 2) / r * Real.sin φ : ℝ) : ℂ) *
          partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        ((Real.cos φ / Real.sqrt (r ^ 2 - z ^ 2) : ℝ) : ℂ) *
          partialPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)).ne'
  rw [partialR_eq_fderiv hr hz hf, partialPhi_eq_fderiv hr hz hf]
  simp only [hybridJacobianCLM_apply_stdBasis_zero, hybridJacobianCLM_apply_stdBasis_one,
    fderiv_smul_add_smul, ← partialDir_def]
  have hcs : ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq φ
  have hsin_sq : (Real.sin φ : ℂ) ^ 2 = 1 - (Real.cos φ : ℂ) ^ 2 := by linear_combination hcs
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
  field_simp [hr.ne', hρ_ne]
  ring_nf
  simp only [hsin_sq]
  ring

/-- Cartesian `z`-partial derivative `∂_2 f` expressed in hybrid coordinates. -/
theorem partialDir_hybrid_two {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    partialDir 2 f (hybridToCart r φ z) =
      ((z / r : ℝ) : ℂ) * partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)).ne'
  rw [partialR_eq_fderiv hr hz hf, partialZ_eq_fderiv hr hz hf]
  simp only [hybridJacobianCLM_apply_stdBasis_zero, hybridJacobianCLM_apply_stdBasis_two,
    map_add, map_smul, Complex.real_smul, ← partialDir_def]
  push_cast
  field_simp [hr.ne', hρ_ne]
  ring

end HybridPartialDerivatives

section GradDotAndLaplacian

/-- Gradient dot product `∇f · ∇g` in hybrid coordinates `(r, φ, z)`. -/
theorem gradDot_hybrid {f g : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z))
    (hg : DifferentiableAt ℝ g (hybridToCart r φ z)) :
    gradDot f g (hybridToCart r φ z) =
      partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z *
          partialR (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z +
        (z / r : ℂ) *
          (partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z *
              partialZ (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z +
            partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z *
              partialR (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z) +
        partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z *
          partialZ (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z +
        (partialPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z *
            partialPhi (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z) /
          ((r ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  have hnonneg : 0 ≤ r ^ 2 - z ^ 2 := (sq_sub_sq_pos_of_abs_lt hz).le
  have hρ_sq : Real.sqrt (r ^ 2 - z ^ 2) ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hnonneg
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hz)).ne'
  have hrz_ne : (r : ℂ) ^ 2 - (z : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (sq_sub_sq_pos_of_abs_lt hz).ne'
  rw [gradDot_def, Fin.sum_univ_three,
    partialDir_hybrid_zero hr hz hf, partialDir_hybrid_zero hr hz hg,
    partialDir_hybrid_one hr hz hf, partialDir_hybrid_one hr hz hg,
    partialDir_hybrid_two hr hz hf, partialDir_hybrid_two hr hz hg]
  have hcs : ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq φ
  have hsin_sq : (Real.sin φ : ℂ) ^ 2 = 1 - (Real.cos φ : ℂ) ^ 2 := by linear_combination hcs
  have hρ_sq_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2) = (r : ℂ) ^ 2 - (z : ℂ) ^ 2 := by
    norm_cast
  have hρ4_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 4) = ((r : ℂ) ^ 2 - (z : ℂ) ^ 2) ^ 2 := by
    rw [show (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 4 =
        ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2) ^ 2 by ring, hρ_sq_c]
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
  field_simp [hr.ne', hρ_ne, hrz_ne]
  ring_nf
  simp only [hρ4_c, hρ_sq_c, hsin_sq]
  ring

/-- Axisymmetric (`φ`-independent) gradient dot product in hybrid coordinates. -/
theorem gradDot_hybrid_axisymmetric {f g : EuclideanSpace ℝ (Fin 3) → ℂ} {U V : ℝ → ℝ → ℂ}
    {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hf : DifferentiableAt ℝ f (hybridToCart r φ z))
    (hg : DifferentiableAt ℝ g (hybridToCart r φ z))
    (hU : ∀ r' φ' z', 0 < r' → |z'| < r' → f (hybridToCart r' φ' z') = U r' z')
    (hV : ∀ r' φ' z', 0 < r' → |z'| < r' → g (hybridToCart r' φ' z') = V r' z') :
    gradDot f g (hybridToCart r φ z) =
      deriv (fun r' ↦ U r' z) r * deriv (fun r' ↦ V r' z) r +
        (z / r : ℂ) *
          (deriv (fun r' ↦ U r' z) r * deriv (fun z' ↦ V r z') z +
            deriv (fun z' ↦ U r z') z * deriv (fun r' ↦ V r' z) r) +
        deriv (fun z' ↦ U r z') z * deriv (fun z' ↦ V r z') z := by
  rw [gradDot_hybrid hr hz hf hg]
  have hpR_f : partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun r' ↦ U r' z) r :=
    partialR_congr_smoothDomain hr hz hU
  have hpR_g : partialR (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z =
      deriv (fun r' ↦ V r' z) r :=
    partialR_congr_smoothDomain hr hz hV
  have hpZ_f : partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun z' ↦ U r z') z :=
    partialZ_congr_smoothDomain hr hz hU
  have hpZ_g : partialZ (fun r' φ' z' ↦ g (hybridToCart r' φ' z')) r φ z =
      deriv (fun z' ↦ V r z') z :=
    partialZ_congr_smoothDomain hr hz hV
  have hpPhi_f : partialPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z = 0 := by
    rw [partialPhi_def]
    refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const φ (U r z))
    filter_upwards [Filter.Eventually.of_forall fun φ' : ℝ ↦ hU r φ' z hr hz] with φ' hφ'
    exact hφ'
  rw [hpR_f, hpR_g, hpZ_f, hpZ_g, hpPhi_f]
  simp

private noncomputable def tangentR (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  hybridJacobianCLM r φ z (stdBasis 0)

private noncomputable def tangentPhi (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  hybridJacobianCLM r φ z (stdBasis 1)

private noncomputable def tangentZ (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  hybridJacobianCLM r φ z (stdBasis 2)

private theorem hasDerivAt_tangentR_r {r φ z : ℝ} (hz : |z| < r) :
    HasDerivAt (fun r' ↦ tangentR r' φ z)
      ((-z ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
        (-z ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) r := by
  have hpos : 0 < r ^ 2 - z ^ 2 := sq_sub_sq_pos_of_abs_lt hz
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (r ^ 2 - z ^ 2) ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
  have hρ : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 - z ^ 2))
      (r / Real.sqrt (r ^ 2 - z ^ 2)) r := by
    have hinner : HasDerivAt (fun r' ↦ r' ^ 2 - z ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).sub_const (z ^ 2))
    convert hinner.sqrt hpos.ne' using 1
    ring
  have hdiv : HasDerivAt (fun r' ↦ r' / Real.sqrt (r' ^ 2 - z ^ 2))
      (-z ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3) r := by
    refine ((hasDerivAt_id r).fun_div hρ hρ_ne).congr_deriv ?_
    field_simp [hρ_ne]
    simp only [id_eq, hsq]
    ring
  have h0 := (hdiv.mul_const (Real.cos φ)).smul_const (stdBasis (d := 3) 0)
  have h1 := (hdiv.mul_const (Real.sin φ)).smul_const (stdBasis (d := 3) 1)
  have hfun : (fun r' ↦ tangentR r' φ z) = fun r' ↦
      (r' / Real.sqrt (r' ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (r' / Real.sqrt (r' ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 := by
    funext r'
    simp [tangentR, hybridJacobianCLM_apply_stdBasis_zero]
  rw [hfun]
  exact h0.fun_add h1

private theorem hasDerivAt_tangentZ_r {r φ z : ℝ} (hz : |z| < r) :
    HasDerivAt (fun r' ↦ tangentZ r' φ z)
      ((r * z / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
        (r * z / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) r := by
  have hpos : 0 < r ^ 2 - z ^ 2 := sq_sub_sq_pos_of_abs_lt hz
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρ : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 - z ^ 2))
      (r / Real.sqrt (r ^ 2 - z ^ 2)) r := by
    have hinner : HasDerivAt (fun r' ↦ r' ^ 2 - z ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).sub_const (z ^ 2))
    convert hinner.sqrt hpos.ne' using 1
    ring
  have hdiv : HasDerivAt (fun r' ↦ -z / Real.sqrt (r' ^ 2 - z ^ 2))
      (r * z / Real.sqrt (r ^ 2 - z ^ 2) ^ 3) r := by
    refine ((hasDerivAt_const r (-z)).fun_div hρ hρ_ne).congr_deriv ?_
    field_simp [hρ_ne]
    ring
  have h0 := (hdiv.mul_const (Real.cos φ)).smul_const (stdBasis (d := 3) 0)
  have h1 := (hdiv.mul_const (Real.sin φ)).smul_const (stdBasis (d := 3) 1)
  have hfun : (fun r' ↦ tangentZ r' φ z) = fun r' ↦
      (-z / Real.sqrt (r' ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (-z / Real.sqrt (r' ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1 + stdBasis 2 := by
    funext r'
    simp [tangentZ, hybridJacobianCLM_apply_stdBasis_two]
  rw [hfun]
  exact (h0.fun_add h1).add_const (stdBasis (d := 3) 2)

private theorem hasDerivAt_tangentZ_z {r φ z : ℝ} (hz : |z| < r) :
    HasDerivAt (fun z' ↦ tangentZ r φ z')
      ((-r ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
        (-r ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) z := by
  have hpos : 0 < r ^ 2 - z ^ 2 := sq_sub_sq_pos_of_abs_lt hz
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (r ^ 2 - z ^ 2) ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
  have hρ : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 - z' ^ 2))
      (-z / Real.sqrt (r ^ 2 - z ^ 2)) z := by
    have hinner : HasDerivAt (fun z' ↦ r ^ 2 - z' ^ 2) (-2 * z) z := by
      convert (hasDerivAt_const z (r ^ 2)).fun_sub (hasDerivAt_pow 2 z) using 1
      ring
    convert hinner.sqrt hpos.ne' using 1
    ring
  have hdiv : HasDerivAt (fun z' ↦ -(z' / Real.sqrt (r ^ 2 - z' ^ 2)))
      (-r ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3) z := by
    refine (((hasDerivAt_id z).fun_div hρ hρ_ne).neg).congr_deriv ?_
    field_simp [hρ_ne]
    simp only [id_eq, hsq]
    ring
  have h0 := (hdiv.mul_const (Real.cos φ)).smul_const (stdBasis (d := 3) 0)
  have h1 := (hdiv.mul_const (Real.sin φ)).smul_const (stdBasis (d := 3) 1)
  have hfun : (fun z' ↦ tangentZ r φ z') = fun z' ↦
      (-(z' / Real.sqrt (r ^ 2 - z' ^ 2)) * Real.cos φ) • stdBasis 0 +
        (-(z' / Real.sqrt (r ^ 2 - z' ^ 2)) * Real.sin φ) • stdBasis 1 + stdBasis 2 := by
    funext z'
    simp [tangentZ, hybridJacobianCLM_apply_stdBasis_two, neg_div]
  rw [hfun]
  exact (h0.fun_add h1).add_const (stdBasis (d := 3) 2)

private theorem hasDerivAt_tangentPhi_phi (r φ z : ℝ) :
    HasDerivAt (fun φ' ↦ tangentPhi r φ' z)
      ((-Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
        (-Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1) φ := by
  have h0 : HasDerivAt (fun φ' ↦ -Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ')
      (-Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) φ := by
    simpa using (Real.hasDerivAt_sin φ).const_mul (-Real.sqrt (r ^ 2 - z ^ 2))
  have h1 : HasDerivAt (fun φ' ↦ Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ')
      (-Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) φ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt (r ^ 2 - z ^ 2))
  have hfun : (fun φ' ↦ tangentPhi r φ' z) = fun φ' ↦
      (-Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ') • stdBasis 0 +
        (Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ') • stdBasis 1 := by
    funext φ'
    simp [tangentPhi, hybridJacobianCLM_apply_stdBasis_one]
  rw [hfun]
  exact (h0.smul_const (stdBasis (d := 3) 0)).fun_add (h1.smul_const (stdBasis (d := 3) 1))

private theorem hasDerivAt_fderiv_comp_tangent {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {γ' V' : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f (γ t))
    (hγ : HasDerivAt γ γ' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ fderiv ℝ f (γ s) (V s))
      (fderiv ℝ (fderiv ℝ f) (γ t) γ' (V t) + fderiv ℝ f (γ t) V') t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (γ t) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (hfd.hasFDerivAt.comp_hasDerivAt t hγ).clm_apply hV

private theorem hasDerivAt_hybridToCart_r {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) :
    HasDerivAt (fun r' ↦ hybridToCart r' φ z) (tangentR r φ z) r := by
  have hp : mkVec r φ z ∈ hybridSmoothDomain := by simp [hybridSmoothDomain_def, hr, hz]
  simpa [tangentR, Function.comp_def] using
    (hasFDerivAt_hybridToCartVec hp).comp_hasDerivAt r (hasDerivAt_mkVec_r r φ z)

private theorem hasDerivAt_hybridToCart_phi {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) :
    HasDerivAt (fun φ' ↦ hybridToCart r φ' z) (tangentPhi r φ z) φ := by
  have hp : mkVec r φ z ∈ hybridSmoothDomain := by simp [hybridSmoothDomain_def, hr, hz]
  simpa [tangentPhi, Function.comp_def] using
    (hasFDerivAt_hybridToCartVec hp).comp_hasDerivAt φ (hasDerivAt_mkVec_phi r φ z)

private theorem hasDerivAt_hybridToCart_z {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) :
    HasDerivAt (fun z' ↦ hybridToCart r φ z') (tangentZ r φ z) z := by
  have hp : mkVec r φ z ∈ hybridSmoothDomain := by simp [hybridSmoothDomain_def, hr, hz]
  simpa [tangentZ, Function.comp_def] using
    (hasFDerivAt_hybridToCartVec hp).comp_hasDerivAt z (hasDerivAt_mkVec_z r φ z)

private theorem partialRR_eq {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    partialRR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ (fderiv ℝ f) (hybridToCart r φ z) (tangentR r φ z) (tangentR r φ z) +
        fderiv ℝ f (hybridToCart r φ z)
          ((-z ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
            (-z ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) := by
  have hf_nhds : ∀ᶠ y in nhds (hybridToCart r φ z), DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hγ := hasDerivAt_hybridToCart_r (φ := φ) (z := z) hr hz
  have hr_nhds : ∀ᶠ r' in nhds r, 0 < r' ∧ |z| < r' :=
    ((isOpen_lt continuous_zero continuous_id).inter
      (isOpen_lt continuous_const continuous_id)).mem_nhds ⟨hr, hz⟩
  have hev : (fun r' ↦ partialR (fun s φ' z' ↦ f (hybridToCart s φ' z')) r' φ z) =ᶠ[nhds r]
      (fun r' ↦ fderiv ℝ f (hybridToCart r' φ z) (tangentR r' φ z)) := by
    filter_upwards [hr_nhds, hγ.continuousAt.eventually hf_nhds] with r' hr' hfr'
    exact partialR_eq_fderiv hr'.1 hr'.2 hfr'
  have hder := hasDerivAt_fderiv_comp_tangent (γ := fun r' ↦ hybridToCart r' φ z)
    (V := fun r' ↦ tangentR r' φ z) hf hγ (hasDerivAt_tangentR_r hz)
  rw [partialRR_def, partialR_def, hev.deriv_eq, hder.deriv]

private theorem partialRZ_eq {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    partialRZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ (fderiv ℝ f) (hybridToCart r φ z) (tangentR r φ z) (tangentZ r φ z) +
        fderiv ℝ f (hybridToCart r φ z)
          ((r * z / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
            (r * z / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) := by
  have hf_nhds : ∀ᶠ y in nhds (hybridToCart r φ z), DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hγ := hasDerivAt_hybridToCart_r (φ := φ) (z := z) hr hz
  have hr_nhds : ∀ᶠ r' in nhds r, 0 < r' ∧ |z| < r' :=
    ((isOpen_lt continuous_zero continuous_id).inter
      (isOpen_lt continuous_const continuous_id)).mem_nhds ⟨hr, hz⟩
  have hev : (fun r' ↦ partialZ (fun s φ' z' ↦ f (hybridToCart s φ' z')) r' φ z) =ᶠ[nhds r]
      (fun r' ↦ fderiv ℝ f (hybridToCart r' φ z) (tangentZ r' φ z)) := by
    filter_upwards [hr_nhds, hγ.continuousAt.eventually hf_nhds] with r' hr' hfr'
    exact partialZ_eq_fderiv hr'.1 hr'.2 hfr'
  have hder := hasDerivAt_fderiv_comp_tangent (γ := fun r' ↦ hybridToCart r' φ z)
    (V := fun r' ↦ tangentZ r' φ z) hf hγ (hasDerivAt_tangentZ_r hz)
  rw [partialRZ_def, partialR_def, hev.deriv_eq, hder.deriv]

private theorem partialZZ_eq {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    partialZZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ (fderiv ℝ f) (hybridToCart r φ z) (tangentZ r φ z) (tangentZ r φ z) +
        fderiv ℝ f (hybridToCart r φ z)
          ((-r ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.cos φ) • stdBasis 0 +
            (-r ^ 2 / Real.sqrt (r ^ 2 - z ^ 2) ^ 3 * Real.sin φ) • stdBasis 1) := by
  have hf_nhds : ∀ᶠ y in nhds (hybridToCart r φ z), DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hγ := hasDerivAt_hybridToCart_z (r := r) (φ := φ) hr hz
  have hz_nhds : ∀ᶠ z' in nhds z, |z'| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hz
  have hev : (fun z' ↦ partialZ (fun r' φ' s ↦ f (hybridToCart r' φ' s)) r φ z') =ᶠ[nhds z]
      (fun z' ↦ fderiv ℝ f (hybridToCart r φ z') (tangentZ r φ z')) := by
    filter_upwards [hz_nhds, hγ.continuousAt.eventually hf_nhds] with z' hz' hfz'
    exact partialZ_eq_fderiv hr hz' hfz'
  have hder := hasDerivAt_fderiv_comp_tangent (γ := fun z' ↦ hybridToCart r φ z')
    (V := fun z' ↦ tangentZ r φ z') hf hγ (hasDerivAt_tangentZ_z (φ := φ) hz)
  rw [partialZZ_def, partialZ_def, hev.deriv_eq, hder.deriv]

private theorem partialPhiPhi_eq {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    partialPhiPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      fderiv ℝ (fderiv ℝ f) (hybridToCart r φ z) (tangentPhi r φ z) (tangentPhi r φ z) +
        fderiv ℝ f (hybridToCart r φ z)
          ((-Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) • stdBasis 0 +
            (-Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) • stdBasis 1) := by
  have hf_nhds : ∀ᶠ y in nhds (hybridToCart r φ z), DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hγ := hasDerivAt_hybridToCart_phi (r := r) (φ := φ) (z := z) hr hz
  have hev : (fun φ' ↦ partialPhi (fun r' s z' ↦ f (hybridToCart r' s z')) r φ' z) =ᶠ[nhds φ]
      (fun φ' ↦ fderiv ℝ f (hybridToCart r φ' z) (tangentPhi r φ' z)) := by
    filter_upwards [hγ.continuousAt.eventually hf_nhds] with φ' hfφ'
    exact partialPhi_eq_fderiv hr hz hfφ'
  have hder := hasDerivAt_fderiv_comp_tangent (γ := fun φ' ↦ hybridToCart r φ' z)
    (V := fun φ' ↦ tangentPhi r φ' z) hf hγ (hasDerivAt_tangentPhi_phi r φ z)
  rw [partialPhiPhi_def, partialPhi_def, hev.deriv_eq, hder.deriv]

/-- Laplacian `Δf` expressed in hybrid coordinates `(r, φ, z)`. -/
theorem laplacian_hybrid {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r)
    (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    laplacian f (hybridToCart r φ z) =
      partialRR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        (2 / r : ℂ) * partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        (2 * z / r : ℂ) * partialRZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        partialZZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        ((r ^ 2 - z ^ 2 : ℝ)⁻¹ : ℂ) *
          partialPhiPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  let x := hybridToCart r φ z
  have hpos : 0 < r ^ 2 - z ^ 2 := sq_sub_sq_pos_of_abs_lt hz
  have hρ_ne : Real.sqrt (r ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hρ_sq : Real.sqrt (r ^ 2 - z ^ 2) ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
  have hrz_ne : (r : ℂ) ^ 2 - (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hlap : laplacian f x =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (stdBasis i) (stdBasis i) := by
    rw [laplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : partialDir i f = fun y ↦ fderiv ℝ f y (stdBasis i) := by
      funext y
      exact partialDir_def i f y
    rw [partialDir_def, hfun, fderiv_clm_apply hfd (differentiableAt_const (stdBasis i))]
    simp
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  let H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    fderiv ℝ (fderiv ℝ f) x
  have hH_symm : ∀ u v, H u v = H v u := fun u v ↦ hsymm.eq u v
  have hH_tR : H (tangentR r φ z) (tangentR r φ z) =
      ((r / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) ^ 2 : ℝ) • H (stdBasis 0) (stdBasis 0) +
        (2 * (r / Real.sqrt (r ^ 2 - z ^ 2)) ^ 2 * Real.cos φ * Real.sin φ : ℝ) •
          H (stdBasis 0) (stdBasis 1) +
        ((r / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) ^ 2 : ℝ) • H (stdBasis 1) (stdBasis 1) := by
    simp only [tangentR, hybridJacobianCLM_apply_stdBasis_zero, map_add, map_smul, add_apply,
      smul_apply, hH_symm (stdBasis 1) (stdBasis 0), Complex.real_smul]
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  have hH_tP : H (tangentPhi r φ z) (tangentPhi r φ z) =
      ((Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) ^ 2 : ℝ) • H (stdBasis 0) (stdBasis 0) +
        (-2 * Real.sqrt (r ^ 2 - z ^ 2) ^ 2 * Real.cos φ * Real.sin φ : ℝ) •
          H (stdBasis 0) (stdBasis 1) +
        ((Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) ^ 2 : ℝ) • H (stdBasis 1) (stdBasis 1) := by
    simp only [tangentPhi, hybridJacobianCLM_apply_stdBasis_one, map_add, map_smul, add_apply,
      smul_apply, hH_symm (stdBasis 1) (stdBasis 0), Complex.real_smul]
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  have hH_tRZ : H (tangentR r φ z) (tangentZ r φ z) =
      (-r * z / (r ^ 2 - z ^ 2) * Real.cos φ ^ 2 : ℝ) • H (stdBasis 0) (stdBasis 0) +
        (-2 * r * z / (r ^ 2 - z ^ 2) * Real.cos φ * Real.sin φ : ℝ) •
          H (stdBasis 0) (stdBasis 1) +
        (-r * z / (r ^ 2 - z ^ 2) * Real.sin φ ^ 2 : ℝ) • H (stdBasis 1) (stdBasis 1) +
        ((r / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ : ℝ) • H (stdBasis 0) (stdBasis 2) +
          (r / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ : ℝ) • H (stdBasis 1) (stdBasis 2)) := by
    simp only [tangentR, tangentZ, hybridJacobianCLM_apply_stdBasis_zero,
      hybridJacobianCLM_apply_stdBasis_two, map_add, map_smul, add_apply, smul_apply,
      hH_symm (stdBasis 1) (stdBasis 0), Complex.real_smul]
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [show (r : ℂ) ^ 2 - (z : ℂ) ^ 2 = (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2 by
      exact_mod_cast hρ_sq.symm]
    field_simp [hρ_ne]
    ring
  have hH_tZ : H (tangentZ r φ z) (tangentZ r φ z) =
      ((z / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ) ^ 2 : ℝ) • H (stdBasis 0) (stdBasis 0) +
        (2 * (z / Real.sqrt (r ^ 2 - z ^ 2)) ^ 2 * Real.cos φ * Real.sin φ : ℝ) •
          H (stdBasis 0) (stdBasis 1) +
        ((z / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ) ^ 2 : ℝ) • H (stdBasis 1) (stdBasis 1) +
        ((-2 * z / Real.sqrt (r ^ 2 - z ^ 2) * Real.cos φ : ℝ) • H (stdBasis 0) (stdBasis 2) +
          (-2 * z / Real.sqrt (r ^ 2 - z ^ 2) * Real.sin φ : ℝ) • H (stdBasis 1) (stdBasis 2)) +
        H (stdBasis 2) (stdBasis 2) := by
    simp only [tangentZ, hybridJacobianCLM_apply_stdBasis_two, map_add, map_smul, add_apply,
      smul_apply, hH_symm (stdBasis 1) (stdBasis 0), hH_symm (stdBasis 2) (stdBasis 0),
      hH_symm (stdBasis 2) (stdBasis 1), Complex.real_smul]
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  rw [hlap, Fin.sum_univ_three, partialRR_eq hr hz hf,
    partialR_eq_fderiv hr hz (hf.differentiableAt (by decide)),
    partialRZ_eq hr hz hf, partialZZ_eq hr hz hf, partialPhiPhi_eq hr hz hf]
  change H (stdBasis 0) (stdBasis 0) + H (stdBasis 1) (stdBasis 1) +
      H (stdBasis 2) (stdBasis 2) = _
  rw [hH_tR, hH_tP, hH_tRZ, hH_tZ]
  simp only [hybridJacobianCLM_apply_stdBasis_zero, fderiv_smul_add_smul, Complex.real_smul]
  have hcs : ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq φ
  have hsin_sq : (Real.sin φ : ℂ) ^ 2 = 1 - (Real.cos φ : ℂ) ^ 2 := by
    linear_combination hcs
  have hρ_sq_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2) = (r : ℂ) ^ 2 - (z : ℂ) ^ 2 := by
    norm_cast
  have hρ_cube_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 3) =
      ((r : ℂ) ^ 2 - (z : ℂ) ^ 2) * (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) := by
    calc
      ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 3) =
          ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2) * (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) := by ring
      _ = ((r : ℂ) ^ 2 - (z : ℂ) ^ 2) * (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) := by rw [hρ_sq_c]
  have hρ4_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 4) = ((r : ℂ) ^ 2 - (z : ℂ) ^ 2) ^ 2 := by
    rw [show (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 4 =
        ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 2) ^ 2 by ring, hρ_sq_c]
  have hρ5_c : ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 5) =
      ((r : ℂ) ^ 2 - (z : ℂ) ^ 2) ^ 2 * (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) := by
    rw [show (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 5 =
        ((Real.sqrt (r ^ 2 - z ^ 2) : ℂ) ^ 4) * (Real.sqrt (r ^ 2 - z ^ 2) : ℂ) by ring, hρ4_c]
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
  field_simp [hr.ne', hρ_ne, hrz_ne]
  ring_nf
  simp only [hρ5_c, hρ4_c, hρ_cube_c, hρ_sq_c, hsin_sq]
  ring

/-- Axisymmetric (`φ`-independent) Laplacian in hybrid coordinates `(r, z)`. -/
theorem laplacian_hybrid_axisymmetric {f : EuclideanSpace ℝ (Fin 3) → ℂ} {U : ℝ → ℝ → ℂ}
    {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z))
    (hU : ∀ r' φ' z', 0 < r' → |z'| < r' → f (hybridToCart r' φ' z') = U r' z') :
    laplacian f (hybridToCart r φ z) =
      deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r +
        (2 / r : ℂ) * deriv (fun r' ↦ U r' z) r +
        (2 * z / r : ℂ) * deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r +
        deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z := by
  rw [laplacian_hybrid hr hz hf]
  have h1 : partialRR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r :=
    partialRR_congr_smoothDomain hr hz hU
  have h2 : partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun r' ↦ U r' z) r :=
    partialR_congr_smoothDomain hr hz hU
  have h3 : partialRZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r :=
    partialRZ_congr_smoothDomain hr hz hU
  have h4 : partialZZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z =
      deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z :=
    partialZZ_congr_smoothDomain hr hz hU
  have h5 : partialPhiPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z = 0 := by
    have hev1 : (fun φ' ↦ partialPhi (fun r' s z' ↦ f (hybridToCart r' s z')) r φ' z) =
        fun _ ↦ 0 := by
      funext φ'
      rw [partialPhi_def]
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const φ' (U r z))
      filter_upwards [Filter.Eventually.of_forall fun s : ℝ ↦ hU r s z hr hz] with s hs
      exact hs
    rw [partialPhiPhi_def, partialPhi_def, hev1]
    simp
  rw [h1, h2, h3, h4, h5]
  simp

end GradDotAndLaplacian

end Papers.arxiv_2604_14812
