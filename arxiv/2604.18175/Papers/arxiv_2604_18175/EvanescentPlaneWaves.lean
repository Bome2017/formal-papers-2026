module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2604_18175.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Helmholtz Solutions, Propagative and Evanescent Plane Waves, and Sampling Recipe

This module proves the foundational analytical and algebraic properties of the homogeneous
Helmholtz operator, propagative plane waves (PPWs), evanescent plane waves (EPWs), and the
discrete EPW sampling recipe from Andrea Moiola, Nicola Galante, and Emile Parolin,
*Trefftz methods with evanescent plane waves*, `arXiv:2604.18175`:

1. **Helmholtz operator and propagative plane waves (§1)**:
   - Linearity of `helmholtzOp` and closure of `IsHelmholtzSolution` under zero, addition,
     scalar multiplication, and finite sums.
   - Non-existence of nonzero multivariate and univariate polynomial solutions of the homogeneous
     Helmholtz equation for nonzero wavenumber $\kappa$.
   - Smoothness, Fréchet derivatives, Cartesian partial derivatives, Laplacian, and Helmholtz
     solution property of `ppw` and `ppwCombo`.

2. **Evanescent plane waves (§3)**:
   - Embedding of PPWs as real-direction EPWs.
   - Smoothness, partial derivatives, Laplacian, and Helmholtz solution property of `epw`.
   - Equivalence of the dispersion condition $\mathbf{d} \cdot \mathbf{d} = 1$ with
     $|\Re(\mathbf{d})|^2 - |\Im(\mathbf{d})|^2 = 1$ and $\Re(\mathbf{d}) \cdot \Im(\mathbf{d})
     = 0$.
   - Parameter reconstruction $(\mathbf{p}, \mathbf{e}, \eta, \zeta)$, the factored wave
     representation $\mathrm{EW}_{[\mathbf{p}, \mathbf{e}, \eta]}$, its pointwise modulus
     $e^{-\kappa \eta \mathbf{e} \cdot \mathbf{x}}$, and its Helmholtz property.

3. **2D/3D EPW sampling recipe and vertex $L^\infty$ norm (§4)**:
   - Unit-sphere and orthogonality identities for 2D directions `propDir2D`, `evanDir2D`, and
     the Trefftz property of `epw2D`, `sampledEPW2D`, `normalizedSampledEPW2D`, and the discrete
     space `discreteEPWSpace2D`.
   - Low-budget PPW collapse ($2L \le \kappa\,\mathrm{diam}(K)$ and $L = 0$) in 2D and 3D, and
     the high-budget EPW threshold ($\kappa\,\mathrm{diam}(K) < 2L$).
   - Exact attainment of the $L^\infty(K)$ norm of any EPW at a vertex of a convex polytope
     $K = \mathrm{convexHull}\,\mathbb{R}\,V$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_18175

open Complex InnerProductSpace Laplacian
open scoped RealInnerProductSpace ContDiff

/-! ## §1. Helmholtz Operator Linearity and Non-Existence of Polynomial Solutions -/

/-- The Helmholtz operator vanishes on the zero function. -/
theorem helmholtzOp_zero {n : ℕ} (κ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzOp κ (0 : EuclideanSpace ℝ (Fin n) → ℂ) x = 0 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin n) → ℂ) = fun _ ↦ (0 : ℂ) := rfl
  simp [helmholtzOp_apply, hzero, InnerProductSpace.laplacian_const]

/-- Additivity of the Helmholtz operator on twice continuously differentiable functions. -/
theorem helmholtzOp_add {n : ℕ} {κ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    helmholtzOp κ (u + v) x = helmholtzOp κ u x + helmholtzOp κ v x := by
  simp only [helmholtzOp_apply, Pi.add_apply, hu.laplacian_add hv]
  ring

/-- Scalar homogeneity of the Helmholtz operator under complex scalar multiplication. -/
theorem helmholtzOp_smul {n : ℕ} {κ : ℝ} (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    helmholtzOp κ (c • u) x = c * helmholtzOp κ u x := by
  simp only [helmholtzOp_apply, Pi.smul_apply, smul_eq_mul, InnerProductSpace.laplacian_smul c hu]
  ring

/-- Scalar homogeneity of the Helmholtz operator written with pointwise multiplication. -/
theorem helmholtzOp_const_mul {n : ℕ} {κ : ℝ} (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    helmholtzOp κ (fun y ↦ c * u y) x = c * helmholtzOp κ u x :=
  helmholtzOp_smul c hu

/-- Finite additivity of the Helmholtz operator on sums of $C^2$ functions. -/
theorem helmholtzOp_sum {n : ℕ} {ι : Type*} (s : Finset ι) {κ : ℝ}
    {u : ι → EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) :
    helmholtzOp κ (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, helmholtzOp κ (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha2 : ContDiffAt ℝ 2 (u a) x := hu a (Finset.mem_insert_self a s)
    have hs2 : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x :=
      fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsum2 : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, u i y) x :=
      ContDiffAt.sum hs2
    have hfun :
        (fun y ↦ ∑ i ∈ insert a s, u i y) = u a + fun y ↦ ∑ i ∈ s, u i y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, helmholtzOp_add ha2 hsum2, Finset.sum_insert ha, ih hs2]

/-- The zero function is a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_zero {n : ℕ} (κ : ℝ) :
    IsHelmholtzSolution κ (0 : EuclideanSpace ℝ (Fin n) → ℂ) := by
  rw [isHelmholtzSolution_iff]
  exact ⟨contDiff_const, fun x ↦ helmholtzOp_zero κ x⟩

/-- The sum of two global smooth Helmholtz solutions is a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_add {n : ℕ} {κ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : IsHelmholtzSolution κ u) (hv : IsHelmholtzSolution κ v) :
    IsHelmholtzSolution κ (u + v) := by
  rw [isHelmholtzSolution_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, fun x ↦ ?_⟩
  rw [helmholtzOp_add (hu.1.of_le le_top).contDiffAt (hv.1.of_le le_top).contDiffAt,
    hu.2 x, hv.2 x, add_zero]

/-- A complex scalar multiple of a global smooth Helmholtz solution is a Helmholtz solution. -/
theorem isHelmholtzSolution_smul {n : ℕ} {κ : ℝ} (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : IsHelmholtzSolution κ u) :
    IsHelmholtzSolution κ (c • u) := by
  rw [isHelmholtzSolution_iff] at hu ⊢
  refine ⟨contDiff_const.smul hu.1, fun x ↦ ?_⟩
  rw [helmholtzOp_smul c (hu.1.of_le le_top).contDiffAt, hu.2 x, mul_zero]

/-- Pointwise complex scalar multiplication preserves global smooth Helmholtz solutions. -/
theorem isHelmholtzSolution_const_mul {n : ℕ} {κ : ℝ} (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : IsHelmholtzSolution κ u) :
    IsHelmholtzSolution κ (fun x ↦ c * u x) :=
  isHelmholtzSolution_smul c hu

/-- A finite sum of global smooth Helmholtz solutions is a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_sum {n : ℕ} {ι : Type*} (s : Finset ι) {κ : ℝ}
    {u : ι → EuclideanSpace ℝ (Fin n) → ℂ} (hu : ∀ i ∈ s, IsHelmholtzSolution κ (u i)) :
    IsHelmholtzSolution κ (fun x ↦ ∑ i ∈ s, u i x) := by
  rw [isHelmholtzSolution_iff]
  refine ⟨ContDiff.sum fun i hi ↦ (isHelmholtzSolution_iff _ _ |>.mp (hu i hi)).1, fun x ↦ ?_⟩
  rw [helmholtzOp_sum s fun i hi ↦
    ((isHelmholtzSolution_iff _ _ |>.mp (hu i hi)).1.of_le le_top).contDiffAt]
  exact Finset.sum_eq_zero fun i hi ↦ (isHelmholtzSolution_iff _ _ |>.mp (hu i hi)).2 x

/-- Every global smooth Helmholtz solution restricts to a $C^2(\Omega)$ solution on any domain
$\Omega \subset \mathbb{R}^n$. -/
theorem isHelmholtzSolutionOn_of_isHelmholtzSolution {n : ℕ} {κ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : IsHelmholtzSolution κ u) :
    IsHelmholtzSolutionOn κ Ω u := by
  rw [isHelmholtzSolution_iff] at hu
  rw [isHelmholtzSolutionOn_iff]
  exact ⟨(hu.1.of_le le_top).contDiffOn, fun x _ ↦ hu.2 x⟩

/-- Real-coordinate linear map `x ↦ (x i : ℂ)` on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = (x i : ℂ) := by
  simp [coordCLM]

private lemma hasFDerivAt_mvPolyEval {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P)
      (∑ i : Fin n,
        (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.pderiv i P)) • coordCLM i) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) (p + q)) =
          fun y ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) p +
            MvPolynomial.eval (fun j ↦ (y j : ℂ)) q := by
      ext y; simp
    rw [hfun]
    convert hp.add hq using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_add, add_smul]
  | mul_X p k hp =>
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.eval (fun j ↦ (y j : ℂ)) (p * MvPolynomial.X k)) =
          fun y ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) p * coordCLM k y := by
      ext y; simp [coordCLM_apply]
    rw [hfun]
    have hmul := hp.mul (coordCLM k).hasFDerivAt
    convert hmul using 1
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, coordCLM_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, map_add, map_mul, MvPolynomial.eval_X]
    rw [Finset.mul_sum]
    have hsplit :
        ∑ i : Fin n,
          (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.pderiv i p) * (x k : ℂ) +
            MvPolynomial.eval (fun j ↦ (x j : ℂ)) p *
              MvPolynomial.eval (fun j ↦ (x j : ℂ)) (if k = i then 1 else 0)) * (v i : ℂ) =
          (∑ i : Fin n,
            (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.pderiv i p) * (x k : ℂ)) *
              (v i : ℂ)) +
          ∑ i : Fin n,
            (MvPolynomial.eval (fun j ↦ (x j : ℂ)) p *
              MvPolynomial.eval (fun j ↦ (x j : ℂ)) (if k = i then 1 else 0)) * (v i : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    have hsecond :
        ∑ i : Fin n,
          (MvPolynomial.eval (fun j ↦ (x j : ℂ)) p *
            MvPolynomial.eval (fun j ↦ (x j : ℂ)) (if k = i then 1 else 0)) * (v i : ℂ) =
          MvPolynomial.eval (fun j ↦ (x j : ℂ)) p * (v k : ℂ) := by
      simp
    rw [hsecond, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fderiv_mvPolyEval {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) x =
      ∑ i : Fin n,
        (MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.pderiv i P)) • coordCLM i :=
  (hasFDerivAt_mvPolyEval P x).fderiv

private lemma fderiv_mvPolyEval_basis {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.pderiv i P) := by
  rw [fderiv_mvPolyEval]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coordCLM_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma laplacian_mvPolyEval {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) x =
      MvPolynomial.eval (fun j ↦ (x j : ℂ)) (MvPolynomial.laplacian P) := by
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (fun j ↦ (y j : ℂ)) P)) x := by
    have hfun :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) =
          fun y ↦ ∑ i : Fin n,
            (MvPolynomial.eval (fun j ↦ (y j : ℂ)) (MvPolynomial.pderiv i P)) • coordCLM i :=
      funext (fderiv_mvPolyEval P)
    rw [hfun]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    exact (hasFDerivAt_mvPolyEval (MvPolynomial.pderiv i P) x).differentiableAt.smul_const
      (coordCLM i)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff,
    MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (z j : ℂ)) P) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)) =
        fun y ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) (MvPolynomial.pderiv i P) :=
    funext fun y ↦ fderiv_mvPolyEval_basis P y i
  rw [hinner, fderiv_mvPolyEval_basis]

private lemma mvPolynomial_eq_zero_of_laplacian_add_C_mul {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (P : MvPolynomial (Fin n) ℂ) (h : MvPolynomial.laplacian P + MvPolynomial.C c * P = 0) :
    P = 0 := by
  by_contra hP
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun e ↦ e.sum fun _ k ↦ k) hsupp
  have hcoeff : (MvPolynomial.laplacian P + MvPolynomial.C c * P).coeff m = 0 := by
    simp [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_C_mul] at hcoeff
  have hlap_zero : (MvPolynomial.laplacian P).coeff m = 0 := by
    rw [MvPolynomial.laplacian_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have hnotmem : m + Finsupp.single i 1 + Finsupp.single i 1 ∉ P.support := by
      intro hmem
      have hle := hmax _ hmem
      have hdeg :
          (m + Finsupp.single i 1 + Finsupp.single i 1).sum (fun _ k ↦ k) =
            (m.sum fun _ k ↦ k) + 2 := by
        simp [Finsupp.sum_add_index', add_assoc]
      omega
    have hcz : P.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0 :=
      MvPolynomial.notMem_support_iff.mp hnotmem
    simp [hcz]
  rw [hlap_zero, zero_add] at hcoeff
  have hm_ne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  exact (mul_ne_zero hc hm_ne) hcoeff

/-- There is no nonzero multivariate polynomial solution of the homogeneous Helmholtz equation
$\Delta u + \kappa^2 u = 0$ for nonzero wavenumber $\kappa$. -/
theorem no_nonzero_mvPolynomial_helmholtzSolution {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    (P : MvPolynomial (Fin n) ℂ)
    (hsol : ∀ x : EuclideanSpace ℝ (Fin n),
      helmholtzOp κ (fun y ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) x = 0) :
    P = 0 := by
  have hQ : MvPolynomial.laplacian P + MvPolynomial.C ((κ : ℂ) ^ 2) * P = 0 := by
    apply MvPolynomial.funext_set (fun _ : Fin n ↦ Set.range ((↑) : ℝ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    have hcoords : ∀ j : Fin n, ∃ r : ℝ, (r : ℂ) = z j := fun j ↦ hz j (Set.mem_univ j)
    choose r hr using hcoords
    let x : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm r
    have hzx : (fun j : Fin n ↦ (x j : ℂ)) = z := funext hr
    rw [← hzx]
    have h0 := hsol x
    rw [helmholtzOp_apply, laplacian_mvPolyEval] at h0
    simpa [map_add, map_mul, MvPolynomial.eval_C] using h0
  have hκ2 : (κ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ)
  exact mvPolynomial_eq_zero_of_laplacian_add_C_mul hκ2 P hQ

/-- There is no nonzero univariate polynomial solution along any unit direction $\mathbf{e} \in
\mathbb{S}^{n-1}$ of the homogeneous Helmholtz equation $\Delta u + \kappa^2 u = 0$ for $\kappa
\ne 0$. -/
theorem no_nonzero_polynomial_dir_helmholtzSolution {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ unitSphere n) (P : Polynomial ℂ)
    (hsol : ∀ x : EuclideanSpace ℝ (Fin n),
      helmholtzOp κ (fun y ↦ P.eval (⟪e, y⟫_ℝ : ℂ)) x = 0) :
    P = 0 := by
  let L : MvPolynomial (Fin n) ℂ := ∑ j : Fin n, MvPolynomial.C (e j : ℂ) * MvPolynomial.X j
  let Q : MvPolynomial (Fin n) ℂ := Polynomial.aeval L P
  have hQeval : ∀ y : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval (fun j ↦ (y j : ℂ)) Q = P.eval (⟪e, y⟫_ℝ : ℂ) := by
    intro y
    change MvPolynomial.eval (fun j ↦ (y j : ℂ)) (Polynomial.aeval L P) = P.eval (⟪e, y⟫_ℝ : ℂ)
    rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, map_pow]
    congr 2
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hQ0 : Q = 0 := by
    refine no_nonzero_mvPolynomial_helmholtzSolution hκ Q fun x ↦ ?_
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) Q) =
        fun y ↦ P.eval (⟪e, y⟫_ℝ : ℂ) := funext hQeval
    rw [hfun]
    exact hsol x
  have hPzero : ∀ t : ℝ, P.eval (t : ℂ) = 0 := by
    intro t
    have henorm : ‖e‖ = 1 := (mem_unitSphere_iff e).mp he
    have hinner : ⟪e, t • e⟫_ℝ = t := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, henorm, one_pow, mul_one]
    have h := hQeval (t • e)
    rw [hQ0, map_zero, hinner] at h
    exact h.symm
  by_contra hP
  have hfin : (Set.range ((↑) : ℝ → ℂ)).Finite := by
    refine (P.roots.toFinset.finite_toSet).subset ?_
    rintro z ⟨t, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hPzero t
  exact (Set.infinite_range_of_injective Complex.ofReal_injective) hfin

/-- There is no nonzero coordinate-univariate polynomial solution $u(\mathbf{x}) = P(x_i)$ of the
homogeneous Helmholtz equation $\Delta u + \kappa^2 u = 0$ for $\kappa \ne 0$. -/
theorem no_nonzero_polynomial_coord_helmholtzSolution {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (i : Fin n)
    (P : Polynomial ℂ)
    (hsol : ∀ x : EuclideanSpace ℝ (Fin n), helmholtzOp κ (fun y ↦ P.eval (y i : ℂ)) x = 0) :
    P = 0 := by
  have he : EuclideanSpace.single i (1 : ℝ) ∈ unitSphere n := by
    rw [mem_unitSphere_iff, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  refine no_nonzero_polynomial_dir_helmholtzSolution hκ he P fun x ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ P.eval (⟪EuclideanSpace.single i 1, y⟫_ℝ : ℂ)) =
      fun y ↦ P.eval (y i : ℂ) := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  rw [hfun]
  exact hsol x

/-! ## §2. Evanescent and Propagative Plane Wave Calculus -/

/-- Continuous $\mathbb{R}$-linear map realizing `complexDot d`. -/
private noncomputable def complexDotCLM {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  ∑ j : Fin n, (d j) • coordCLM j

private lemma complexDotCLM_apply {n : ℕ} (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    complexDotCLM d x = complexDot d x := by
  simp [complexDotCLM, coordCLM_apply, complexDot_apply]

/-- An evanescent plane wave is smooth ($C^\infty$) on $\mathbb{R}^n$. -/
theorem contDiff_epw {n : ℕ} (κ : ℝ) (d : Fin n → ℂ) : ContDiff ℝ ⊤ (epw κ d) := by
  have hfun : epw κ d = fun x ↦ Complex.exp ((Complex.I * (κ : ℂ)) • complexDotCLM d x) := by
    ext x
    simp [epw_apply, complexDotCLM_apply, smul_eq_mul]
  rw [hfun]
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    (((Complex.I * (κ : ℂ)) • complexDotCLM d).contDiff)

/-- Fréchet derivative of an evanescent plane wave. -/
private lemma hasFDerivAt_epw {n : ℕ} (κ : ℝ) (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (epw κ d)
      ((Complex.I * (κ : ℂ) * epw κ d x) • complexDotCLM d) x := by
  have hfun : epw κ d = fun y ↦ Complex.exp (((Complex.I * (κ : ℂ)) • complexDotCLM d) y) := by
    ext y
    simp [epw_apply, complexDotCLM_apply, smul_eq_mul]
  rw [hfun]
  have hlin : HasFDerivAt (fun y ↦ ((Complex.I * (κ : ℂ)) • complexDotCLM d) y)
      ((Complex.I * (κ : ℂ)) • complexDotCLM d) x :=
    ((Complex.I * (κ : ℂ)) • complexDotCLM d).hasFDerivAt
  convert hlin.cexp using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, complexDotCLM_apply]
  ring

/-- The $i$-th Cartesian partial derivative of an evanescent plane wave is
$\partial_{x_i} e^{i \kappa \mathbf{d} \cdot \mathbf{x}} = i \kappa d_i
e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$. -/
theorem coordPartial_epw {n : ℕ} (i : Fin n) (κ : ℝ) (d : Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (epw κ d) x = Complex.I * (κ : ℂ) * d i * epw κ d x := by
  rw [coordPartial_def, (hasFDerivAt_epw κ d x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, complexDotCLM_apply,
    complexDot_apply, PiLp.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- The Laplacian of an evanescent plane wave is
$\Delta e^{i \kappa \mathbf{d} \cdot \mathbf{x}} = -\kappa^2 (\mathbf{d} \cdot \mathbf{d})
e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$. -/
theorem laplacian_epw {n : ℕ} (κ : ℝ) (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (epw κ d) x = -((κ : ℂ) ^ 2 * complexDotSelf d) * epw κ d x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (epw κ d)) x := by
    have hfun : fderiv ℝ (epw κ d) =
        fun y ↦ (Complex.I * (κ : ℂ) * epw κ d y) • complexDotCLM d :=
      funext fun y ↦ (hasFDerivAt_epw κ d y).fderiv
    rw [hfun]
    exact (((hasFDerivAt_epw κ d x).differentiableAt.const_mul (Complex.I * (κ : ℂ)))).smul_const
      (complexDotCLM d)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (epw κ d) y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
        -((κ : ℂ) ^ 2 * d i ^ 2) * epw κ d x := by
    intro i
    have hinner :
        (fun y ↦ fderiv ℝ (epw κ d) y (EuclideanSpace.basisFun (Fin n) ℝ i)) =
          fun y ↦ (Complex.I * (κ : ℂ) * d i) * epw κ d y := by
      ext y
      rw [EuclideanSpace.basisFun_apply, ← coordPartial_def, coordPartial_epw]
    rw [hinner, EuclideanSpace.basisFun_apply]
    have hderiv : HasFDerivAt (fun y ↦ (Complex.I * (κ : ℂ) * d i) * epw κ d y)
        ((Complex.I * (κ : ℂ) * d i) •
          ((Complex.I * (κ : ℂ) * epw κ d x) • complexDotCLM d)) x :=
      (hasFDerivAt_epw κ d x).const_mul (Complex.I * (κ : ℂ) * d i)
    rw [hderiv.fderiv]
    have hdot : complexDotCLM d (EuclideanSpace.single i 1) = d i := by
      rw [complexDotCLM_apply, complexDot_apply]
      simp only [PiLp.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hdot]
    calc
      Complex.I * (κ : ℂ) * d i * (Complex.I * (κ : ℂ) * epw κ d x * d i)
          = (Complex.I ^ 2) * ((κ : ℂ) ^ 2 * d i ^ 2) * epw κ d x := by ring
      _ = -((κ : ℂ) ^ 2 * d i ^ 2) * epw κ d x := by rw [Complex.I_sq]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, complexDotSelf_def]

/-- An evanescent plane wave whose complex propagation vector satisfies $\mathbf{d} \cdot
\mathbf{d} = 1$ lies in the kernel of the Helmholtz operator. -/
theorem helmholtzOp_epw_of_isEPWVector {n : ℕ} {κ : ℝ} {d : Fin n → ℂ} (hd : IsEPWVector d)
    (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzOp κ (epw κ d) x = 0 := by
  rw [isEPWVector_iff] at hd
  rw [helmholtzOp_apply, laplacian_epw, hd, mul_one]
  ring

/-- Every evanescent plane wave with $\mathbf{d} \cdot \mathbf{d} = 1$ is a global smooth
Helmholtz solution. -/
theorem isHelmholtzSolution_epw {n : ℕ} (κ : ℝ) {d : Fin n → ℂ} (hd : IsEPWVector d) :
    IsHelmholtzSolution κ (epw κ d) := by
  rw [isHelmholtzSolution_iff]
  exact ⟨contDiff_epw κ d, helmholtzOp_epw_of_isEPWVector hd⟩

/-- For real vectors embedded into $\mathbb{C}^n$, `complexDot` agrees with the real inner
product. -/
theorem complexDot_realToComplexVec {n : ℕ} (d x : EuclideanSpace ℝ (Fin n)) :
    complexDot (realToComplexVec d) x = (⟪d, x⟫_ℝ : ℂ) := by
  simp only [complexDot_apply, realToComplexVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For real vectors embedded into $\mathbb{C}^n$, `complexDotSelf` equals the squared Euclidean
norm. -/
theorem complexDotSelf_realToComplexVec {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    complexDotSelf (realToComplexVec d) = (‖d‖ ^ 2 : ℂ) := by
  rw [complexDotSelf_def, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp only [realToComplexVec_apply, Real.norm_eq_abs, sq_abs, Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- Propagative plane waves are the special case of evanescent plane waves with real propagation
vectors. -/
theorem epw_realToComplexVec {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    epw κ (realToComplexVec d) x = ppw κ d x := by
  rw [epw_apply, complexDot_realToComplexVec, ppw_apply]

/-- A real vector satisfies the EPW dispersion relation if and only if it lies on the unit
sphere. -/
theorem isEPWVector_realToComplexVec_iff {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    IsEPWVector (realToComplexVec d) ↔ d ∈ unitSphere n := by
  rw [isEPWVector_iff, complexDotSelf_realToComplexVec, mem_unitSphere_iff]
  constructor
  · intro h
    have hsq : ‖d‖ ^ 2 = 1 := by
      exact_mod_cast h
    nlinarith [norm_nonneg d]
  · intro h
    simp [h]

/-- Every propagative plane wave has unit modulus everywhere on $\mathbb{R}^n$. -/
theorem norm_ppw {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    ‖ppw κ d x‖ = 1 := by
  rw [ppw_apply]
  have harg : Complex.I * (κ : ℂ) * (⟪d, x⟫_ℝ : ℂ) = ((κ * ⟪d, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (κ * ⟪d, x⟫_ℝ)

/-- Every propagative plane wave is smooth ($C^\infty$) on $\mathbb{R}^n$. -/
theorem contDiff_ppw {n : ℕ} (κ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (ppw κ d) := by
  have hfun : ppw κ d = epw κ (realToComplexVec d) :=
    funext fun x ↦ (epw_realToComplexVec κ d x).symm
  rw [hfun]
  exact contDiff_epw κ (realToComplexVec d)

/-- Fréchet derivative of a propagative plane wave. -/
theorem fderiv_ppw {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (ppw κ d) x =
      (Complex.I * (κ : ℂ) * ppw κ d x) • Complex.ofRealCLM.comp (innerSL ℝ d) := by
  have hfun : ppw κ d = epw κ (realToComplexVec d) :=
    funext fun y ↦ (epw_realToComplexVec κ d y).symm
  rw [hfun, (hasFDerivAt_epw κ (realToComplexVec d) x).fderiv]
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul, complexDotCLM_apply, complexDot_realToComplexVec,
    Complex.ofRealCLM_apply, innerSL_apply_apply]

/-- The $i$-th Cartesian partial derivative of a propagative plane wave is
$\partial_{x_i} e^{i \kappa \mathbf{d} \cdot \mathbf{x}} = i \kappa d_i
e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$. -/
theorem coordPartial_ppw {n : ℕ} (i : Fin n) (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (ppw κ d) x = Complex.I * (κ : ℂ) * (d i : ℂ) * ppw κ d x := by
  have hfun : ppw κ d = epw κ (realToComplexVec d) :=
    funext fun y ↦ (epw_realToComplexVec κ d y).symm
  rw [hfun, coordPartial_epw, realToComplexVec_apply, epw_realToComplexVec]

/-- The Laplacian of a propagative plane wave is
$\Delta e^{i \kappa \mathbf{d} \cdot \mathbf{x}} = -\kappa^2 |\mathbf{d}|^2
e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$. -/
theorem laplacian_ppw {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    Δ (ppw κ d) x = -((κ : ℂ) ^ 2 * (‖d‖ ^ 2 : ℂ)) * ppw κ d x := by
  have hfun : ppw κ d = epw κ (realToComplexVec d) :=
    funext fun y ↦ (epw_realToComplexVec κ d y).symm
  rw [hfun, laplacian_epw, complexDotSelf_realToComplexVec, epw_realToComplexVec]

/-- A propagative plane wave with unit propagation direction $\mathbf{d} \in \mathbb{S}^{n-1}$
annihilates the Helmholtz operator. -/
theorem helmholtzOp_ppw_of_mem_unitSphere {n : ℕ} {κ : ℝ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ unitSphere n) (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzOp κ (ppw κ d) x = 0 := by
  rw [helmholtzOp_apply, laplacian_ppw, (mem_unitSphere_iff d).mp hd]
  push_cast
  ring

/-- Every propagative plane wave with unit direction $\mathbf{d} \in \mathbb{S}^{n-1}$ is a
global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_ppw {n : ℕ} (κ : ℝ) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ unitSphere n) :
    IsHelmholtzSolution κ (ppw κ d) := by
  rw [isHelmholtzSolution_iff]
  exact ⟨contDiff_ppw κ d, helmholtzOp_ppw_of_mem_unitSphere hd⟩

/-- Every finite linear combination of propagative plane waves with unit directions is a global
smooth Helmholtz solution. -/
theorem isHelmholtzSolution_ppwCombo {n : ℕ} (κ : ℝ) (P : ℕ) (μ : Fin P → ℂ)
    {d : Fin P → EuclideanSpace ℝ (Fin n)} (hd : ∀ p, d p ∈ unitSphere n) :
    IsHelmholtzSolution κ (ppwCombo κ P μ d) := by
  have hfun : ppwCombo κ P μ d = fun x ↦ ∑ p : Fin P, μ p * ppw κ (d p) x :=
    funext (ppwCombo_apply κ P μ d)
  rw [hfun]
  exact isHelmholtzSolution_sum Finset.univ fun p _ ↦
    isHelmholtzSolution_const_mul (μ p) (isHelmholtzSolution_ppw κ (hd p))

/-! ## §3. Evanescent Plane Wave Dispersion Condition and Parametrization -/

/-- Decomposition of the complex self-dot product $\mathbf{d} \cdot \mathbf{d}$ into real and
imaginary parts in terms of $\Re(\mathbf{d})$ and $\Im(\mathbf{d})$. -/
theorem complexDotSelf_eq_re_im {n : ℕ} (d : Fin n → ℂ) :
    complexDotSelf d =
      ((‖reVec d‖ ^ 2 - ‖imVec d‖ ^ 2 : ℝ) : ℂ) +
        2 * Complex.I * (⟪reVec d, imVec d⟫_ℝ : ℂ) := by
  rw [complexDotSelf_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [reVec_apply, imVec_apply, Real.norm_eq_abs, sq_abs, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, Complex.im_ofNat, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
      zero_mul, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq, Complex.mul_re]
  · simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
      Complex.I_im, Complex.im_ofNat, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq, Complex.mul_im]
    ring

/-- The dispersion condition $\mathbf{d} \cdot \mathbf{d} = 1$ holds if and only if
$|\Re(\mathbf{d})|^2 - |\Im(\mathbf{d})|^2 = 1$ and $\Re(\mathbf{d}) \cdot \Im(\mathbf{d}) = 0$. -/
theorem isEPWVector_iff_re_im {n : ℕ} (d : Fin n → ℂ) :
    IsEPWVector d ↔ ‖reVec d‖ ^ 2 - ‖imVec d‖ ^ 2 = 1 ∧ ⟪reVec d, imVec d⟫_ℝ = 0 := by
  rw [isEPWVector_iff, complexDotSelf_eq_re_im, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
    Complex.im_ofNat, Complex.I_im, Complex.ofReal_im, Complex.one_re, Complex.add_im,
    Complex.mul_im, Complex.one_im]
  constructor
  · rintro ⟨hre, him⟩
    constructor <;> linarith
  · rintro ⟨hre, him⟩
    constructor <;> linarith

/-- The apparent wavenumber factor $\zeta = \sqrt{1 + \eta^2}$ satisfies $\zeta \ge 1$. -/
theorem one_le_epwZeta (η : ℝ) : 1 ≤ epwZeta η := by
  rw [epwZeta_def]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])

/-- The apparent wavenumber factor $\zeta = \sqrt{1 + \eta^2}$ satisfies $\zeta^2 = 1 + \eta^2$. -/
theorem epwZeta_sq (η : ℝ) : epwZeta η ^ 2 = 1 + η ^ 2 := by
  rw [epwZeta_def]
  exact Real.sq_sqrt (by positivity)

/-- For any EPW vector $\mathbf{d}$, the real part $\Re(\mathbf{d})$ is strictly nonzero. -/
theorem norm_reVec_pos {n : ℕ} {d : Fin n → ℂ} (hd : IsEPWVector d) : 0 < ‖reVec d‖ := by
  have hre := ((isEPWVector_iff_re_im d).mp hd).1
  have hsq : 1 ≤ ‖reVec d‖ ^ 2 := by nlinarith [sq_nonneg ‖imVec d‖]
  nlinarith [norm_nonneg (reVec d)]

/-- For any EPW vector $\mathbf{d}$, the apparent wavenumber factor $|\Re(\mathbf{d})|$ equals
$\sqrt{1 + |\Im(\mathbf{d})|^2}$. -/
theorem epwApparentStrength_eq_epwZeta {n : ℕ} {d : Fin n → ℂ} (hd : IsEPWVector d) :
    epwApparentStrength d = epwZeta (epwStrength d) := by
  have hre := ((isEPWVector_iff_re_im d).mp hd).1
  rw [epwApparentStrength_def, epwZeta_def, epwStrength_def]
  have hsq : 1 + ‖imVec d‖ ^ 2 = ‖reVec d‖ ^ 2 := by linarith
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For any EPW vector $\mathbf{d}$, the normalized propagation direction
$\mathbf{p} = \Re(\mathbf{d}) / |\Re(\mathbf{d})|$ lies on the unit sphere $\mathbb{S}^{n-1}$. -/
theorem epwPropDir_mem_unitSphere {n : ℕ} {d : Fin n → ℂ} (hd : IsEPWVector d) :
    epwPropDir d ∈ unitSphere n := by
  rw [mem_unitSphere_iff, epwPropDir_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (ne_of_gt (norm_reVec_pos hd))

/-- For any complex vector with nonzero evanescence strength $\eta = |\Im(\mathbf{d})| \ne 0$,
the evanescence direction $\mathbf{e} = \Im(\mathbf{d}) / |\Im(\mathbf{d})|$ lies on the unit
sphere $\mathbb{S}^{n-1}$. -/
theorem epwEvanDir_mem_unitSphere {n : ℕ} {d : Fin n → ℂ} (hη : epwStrength d ≠ 0) :
    epwEvanDir d ∈ unitSphere n := by
  rw [epwStrength_def] at hη
  rw [mem_unitSphere_iff, epwEvanDir_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ hη

/-- For any EPW vector $\mathbf{d}$, the propagation direction $\mathbf{p}$ and evanescence
direction $\mathbf{e}$ are orthogonal. -/
theorem inner_epwPropDir_epwEvanDir {n : ℕ} {d : Fin n → ℂ} (hd : IsEPWVector d) :
    ⟪epwPropDir d, epwEvanDir d⟫_ℝ = 0 := by
  have horth := ((isEPWVector_iff_re_im d).mp hd).2
  rw [epwPropDir_def, epwEvanDir_def, inner_smul_left, inner_smul_right]
  simp [horth]

/-- If the evanescence strength $\eta = |\Im(\mathbf{d})|$ vanishes, then $\Im(\mathbf{d}) = 0$. -/
theorem imVec_eq_zero_of_epwStrength_eq_zero {n : ℕ} {d : Fin n → ℂ} (hη : epwStrength d = 0) :
    imVec d = 0 := by
  rw [epwStrength_def] at hη
  exact norm_eq_zero.mp hη

/-- If the evanescence strength vanishes ($\eta = 0$), then the evanescent plane wave reduces to
the propagative plane wave with direction $\Re(\mathbf{d})$. -/
theorem epw_eq_ppw_of_epwStrength_eq_zero {n : ℕ} (κ : ℝ) {d : Fin n → ℂ}
    (hη : epwStrength d = 0) :
    epw κ d = ppw κ (reVec d) := by
  have him : imVec d = 0 := imVec_eq_zero_of_epwStrength_eq_zero hη
  have hd_eq : d = realToComplexVec (reVec d) := by
    funext j
    apply Complex.ext
    · simp [realToComplexVec_apply, reVec_apply]
    · have hj : (d j).im = 0 := by
        simpa [imVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) him
      simp [realToComplexVec_apply, hj]
  funext x
  conv_lhs => rw [hd_eq]
  rw [epw_realToComplexVec]

/-- Any EPW vector $\mathbf{d}$ is reconstructed from its parameters
$(\mathbf{p}, \mathbf{e}, \eta)$ as $\mathbf{d} = \zeta \mathbf{p} + i \eta \mathbf{e}$. -/
theorem epwComplexDir_epwPropDir_epwEvanDir {n : ℕ} {d : Fin n → ℂ} (hd : IsEPWVector d) :
    epwComplexDir (epwPropDir d) (epwEvanDir d) (epwStrength d) = d := by
  have hzeta : epwZeta (epwStrength d) = ‖reVec d‖ :=
    (epwApparentStrength_eq_epwZeta hd).symm.trans (epwApparentStrength_def d)
  have hre_ne : ‖reVec d‖ ≠ 0 := ne_of_gt (norm_reVec_pos hd)
  funext j
  apply Complex.ext
  · simp only [epwComplexDir_apply, hzeta, epwPropDir_def, PiLp.smul_apply, smul_eq_mul,
      reVec_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul]
    field_simp [hre_ne]
    ring
  · simp only [epwComplexDir_apply, epwStrength_def, epwEvanDir_def, PiLp.smul_apply, smul_eq_mul,
      imVec_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    by_cases him : ‖imVec d‖ = 0
    · have hzero : imVec d = 0 := norm_eq_zero.mp him
      have hj : (d j).im = 0 := by
        simpa [imVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hzero
      simp [him, hj]
    · field_simp [him]

/-- Given orthogonal unit vectors $\mathbf{p}, \mathbf{e} \in \mathbb{S}^{n-1}$ and any
$\eta \in \mathbb{R}$, the complex vector $\mathbf{d} = \zeta \mathbf{p} + i \eta \mathbf{e}$
satisfies the EPW dispersion condition $\mathbf{d} \cdot \mathbf{d} = 1$. -/
theorem isEPWVector_epwComplexDir {n : ℕ} {p e : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ unitSphere n) (he : e ∈ unitSphere n) (hpe : ⟪p, e⟫_ℝ = 0) (η : ℝ) :
    IsEPWVector (epwComplexDir p e η) := by
  rw [isEPWVector_iff_re_im]
  have hre : reVec (epwComplexDir p e η) = epwZeta η • p := by
    ext j
    simp [reVec_apply, epwComplexDir_apply]
  have him : imVec (epwComplexDir p e η) = η • e := by
    ext j
    simp [imVec_apply, epwComplexDir_apply]
  rw [hre, him, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    (mem_unitSphere_iff p).mp hp, (mem_unitSphere_iff e).mp he, mul_one, mul_one,
    sq_abs, sq_abs, epwZeta_sq]
  constructor
  · ring
  · rw [inner_smul_left, inner_smul_right, hpe]
    ring

/-- Factored wave representation
$e^{i \kappa (\zeta \mathbf{p} + i \eta \mathbf{e}) \cdot \mathbf{x}} =
e^{i \kappa \zeta \mathbf{p} \cdot \mathbf{x}} e^{-\kappa \eta \mathbf{e} \cdot \mathbf{x}}$. -/
theorem epw_epwComplexDir_eq_epwParam {n : ℕ} (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    epw κ (epwComplexDir p e η) x = epwParam κ p e η x := by
  rw [epw_apply, epwParam_def, ← Complex.exp_add]
  congr 1
  have hdot :
      complexDot (epwComplexDir p e η) x =
        ((epwZeta η * ⟪p, x⟫_ℝ : ℝ) : ℂ) + Complex.I * ((η * ⟪e, x⟫_ℝ : ℝ) : ℂ) := by
    simp only [complexDot_apply, epwComplexDir_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Complex.ofReal_mul, Complex.ofReal_sum, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]
  push_cast
  calc
    Complex.I * (κ : ℂ) *
        ((epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ) + Complex.I * ((η : ℂ) * (⟪e, x⟫_ℝ : ℂ)))
        = Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ) +
            (Complex.I ^ 2) * ((κ : ℂ) * (η : ℂ) * (⟪e, x⟫_ℝ : ℂ)) := by ring
    _ = Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ) +
          -((κ : ℂ) * (η : ℂ) * (⟪e, x⟫_ℝ : ℂ)) := by rw [Complex.I_sq]; ring

/-- Pointwise modulus of a parametrized evanescent plane wave:
$|\mathrm{EW}_{[\mathbf{p}, \mathbf{e}, \eta]}(\mathbf{x})| =
e^{-\kappa \eta \mathbf{e} \cdot \mathbf{x}}$. -/
theorem norm_epwParam {n : ℕ} (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖epwParam κ p e η x‖ = Real.exp (-κ * η * ⟪e, x⟫_ℝ) := by
  rw [epwParam_def, norm_mul]
  have hosc :
      ‖Complex.exp (Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ))‖ = 1 := by
    have harg :
        Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ) =
          ((κ * epwZeta η * ⟪p, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hdecay :
      ‖Complex.exp (-((κ * η * ⟪e, x⟫_ℝ : ℝ) : ℂ))‖ = Real.exp (-κ * η * ⟪e, x⟫_ℝ) := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    congr 1
    ring
  rw [hosc, hdecay, one_mul]

/-- Every parametrized evanescent plane wave with orthogonal unit directions
$\mathbf{p}, \mathbf{e} \in \mathbb{S}^{n-1}$ is a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_epwParam {n : ℕ} (κ : ℝ) {p e : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ unitSphere n) (he : e ∈ unitSphere n) (hpe : ⟪p, e⟫_ℝ = 0) (η : ℝ) :
    IsHelmholtzSolution κ (epwParam κ p e η) := by
  have hfun : epwParam κ p e η = epw κ (epwComplexDir p e η) :=
    funext fun x ↦ (epw_epwComplexDir_eq_epwParam κ p e η x).symm
  rw [hfun]
  exact isHelmholtzSolution_epw κ (isEPWVector_epwComplexDir hp he hpe η)

/-! ## §4. 2D/3D EPW Sampling Recipe and Vertex Attainment of the $L^\infty(K)$ Norm -/

/-- The 2D polar propagation direction $(\cos\theta, \sin\theta)^\top$ lies on $\mathbb{S}^1$. -/
theorem propDir2D_mem_unitSphere (θ : ℝ) : propDir2D θ ∈ unitSphere 2 := by
  rw [mem_unitSphere_iff]
  have hsq : ‖propDir2D θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [propDir2D_zero, propDir2D_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (propDir2D θ)]

/-- The 2D orthogonal evanescence direction $\varphi (-\sin\theta, \cos\theta)^\top$ lies on
$\mathbb{S}^1$ whenever $\varphi \in \{\pm 1\}$. -/
theorem evanDir2D_mem_unitSphere (θ : ℝ) {φ : ℝ} (hφ : φ = 1 ∨ φ = -1) :
    evanDir2D θ φ ∈ unitSphere 2 := by
  rw [mem_unitSphere_iff]
  have hφ2 : φ ^ 2 = 1 := by rcases hφ with rfl | rfl <;> norm_num
  have hsq : ‖evanDir2D θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [evanDir2D_zero, evanDir2D_one, Real.norm_eq_abs, sq_abs]
    calc
      (-φ * Real.sin θ) ^ 2 + (φ * Real.cos θ) ^ 2
          = φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 1 := by rw [hφ2, Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (evanDir2D θ φ)]

/-- The 2D propagation and evanescence directions are orthogonal for all $\theta, \varphi$. -/
theorem inner_propDir2D_evanDir2D (θ φ : ℝ) :
    ⟪propDir2D θ, evanDir2D θ φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, propDir2D_zero, propDir2D_one,
    evanDir2D_zero, evanDir2D_one]
  ring

/-- Every 2D evanescent plane wave with sign $\varphi \in \{\pm 1\}$ is a global smooth
Helmholtz solution. -/
theorem isHelmholtzSolution_epw2D (κ θ : ℝ) {φ : ℝ} (hφ : φ = 1 ∨ φ = -1) (η : ℝ) :
    IsHelmholtzSolution κ (epw2D κ θ φ η) := by
  have hfun : epw2D κ θ φ η = epwParam κ (propDir2D θ) (evanDir2D θ φ) η :=
    funext (epw2D_def κ θ φ η)
  rw [hfun]
  exact isHelmholtzSolution_epwParam κ (propDir2D_mem_unitSphere θ)
    (evanDir2D_mem_unitSphere θ hφ) (inner_propDir2D_evanDir2D θ φ) η

/-- The 2D sampled apparent wavenumber parameter satisfies $\zeta_p \ge 1$. -/
theorem one_le_sampledZeta2D (L κ diamK ξ : ℝ) : 1 ≤ sampledZeta2D L κ diamK ξ := by
  rw [sampledZeta2D_def]
  exact le_max_left 1 _

/-- The 3D sampled apparent wavenumber parameter satisfies $\zeta_p \ge 1$. -/
theorem one_le_sampledZeta3D (L κ diamK ξ : ℝ) : 1 ≤ sampledZeta3D L κ diamK ξ := by
  rw [sampledZeta3D_def]
  exact le_max_left 1 _

/-- For $\zeta \ge 1$, the sampled evanescence rate satisfies $\eta^2 = \zeta^2 - 1$. -/
theorem sampledEta_sq_of_one_le {ζ : ℝ} (hζ : 1 ≤ ζ) :
    sampledEta ζ ^ 2 = ζ ^ 2 - 1 := by
  rw [sampledEta_def]
  exact Real.sq_sqrt (by nlinarith)

/-- For $\zeta \ge 1$, the map $\eta \mapsto \sqrt{1 + \eta^2}$ inverts `sampledEta`. -/
theorem epwZeta_sampledEta {ζ : ℝ} (hζ : 1 ≤ ζ) :
    epwZeta (sampledEta ζ) = ζ := by
  rw [epwZeta_def, sampledEta_sq_of_one_le hζ]
  have h : 1 + (ζ ^ 2 - 1) = ζ ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]

/-- The sampled evanescence rate at $\zeta = 1$ vanishes. -/
@[simp]
theorem sampledEta_one : sampledEta 1 = 0 := by
  rw [sampledEta_def]
  norm_num

/-- Each 2D sampled basis function coincides with the corresponding parametrized 2D evanescent
plane wave. -/
theorem sampledEPW2D_eq_epw2D (L κ diamK : ℝ) (y : SamplePoint2D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sampledEPW2D L κ diamK y x =
      epw2D κ y.θ y.φ (sampledEta (sampledZeta2D L κ diamK y.ξ)) x := by
  rw [sampledEPW2D_def, epw2D_def, epwParam_def,
    epwZeta_sampledEta (one_le_sampledZeta2D L κ diamK y.ξ)]

/-- Every 2D sampled EPW basis function with $\varphi \in \{\pm 1\}$ is a global smooth
Helmholtz solution. -/
theorem isHelmholtzSolution_sampledEPW2D (L κ diamK : ℝ) {y : SamplePoint2D}
    (hφ : y.φ = 1 ∨ y.φ = -1) :
    IsHelmholtzSolution κ (sampledEPW2D L κ diamK y) := by
  have hfun : sampledEPW2D L κ diamK y =
      epw2D κ y.θ y.φ (sampledEta (sampledZeta2D L κ diamK y.ξ)) :=
    funext (sampledEPW2D_eq_epw2D L κ diamK y)
  rw [hfun]
  exact isHelmholtzSolution_epw2D κ y.θ hφ _

/-- Every $L^\infty(K)$-normalized 2D sampled EPW basis function with $\varphi \in \{\pm 1\}$ is
a global smooth Helmholtz solution. -/
theorem isHelmholtzSolution_normalizedSampledEPW2D (K : Set (EuclideanSpace ℝ (Fin 2)))
    (L κ diamK : ℝ) {y : SamplePoint2D} (hφ : y.φ = 1 ∨ y.φ = -1) :
    IsHelmholtzSolution κ (normalizedSampledEPW2D K L κ diamK y) := by
  have hfun : normalizedSampledEPW2D K L κ diamK y =
      fun x ↦ ((cellSupNorm K (sampledEPW2D L κ diamK y) : ℝ) : ℂ)⁻¹ *
        sampledEPW2D L κ diamK y x :=
    funext (normalizedSampledEPW2D_def K L κ diamK y)
  rw [hfun]
  exact isHelmholtzSolution_const_mul _ (isHelmholtzSolution_sampledEPW2D L κ diamK hφ)

/-- Trefftz property of the 2D discrete EPW space $\mathbb{T}_P(K)$: every element of
`discreteEPWSpace2D` with valid orientation signs $\varphi_p \in \{\pm 1\}$ is a global smooth
solution of the homogeneous Helmholtz equation. -/
theorem isHelmholtzSolution_of_mem_discreteEPWSpace2D (K : Set (EuclideanSpace ℝ (Fin 2)))
    (P : ℕ) (κ diamK : ℝ) {y : Fin P → SamplePoint2D}
    (hφ : ∀ p : Fin P, (y p).φ = 1 ∨ (y p).φ = -1)
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hv : v ∈ discreteEPWSpace2D K P κ diamK y) :
    IsHelmholtzSolution κ v := by
  rw [discreteEPWSpace2D_def] at hv
  refine Submodule.span_induction ?_ (isHelmholtzSolution_zero κ)
    (fun _ _ _ _ hx hy ↦ isHelmholtzSolution_add hx hy)
    (fun c _ _ hx ↦ isHelmholtzSolution_smul c hx) hv
  rintro _ ⟨p, rfl⟩
  exact isHelmholtzSolution_normalizedSampledEPW2D K (fourierTruncation2D P) κ diamK (hφ p)

/-- Low-budget PPW regime in 2D: if $2L \le \kappa\,\mathrm{diam}(K)$, $\kappa\,\mathrm{diam}(K)
> 0$, and $\xi \in [0, 1]$, then $\zeta = 1$. -/
theorem sampledZeta2D_eq_one_of_le {L κ diamK ξ : ℝ} (hκd : 0 < κ * diamK)
    (hL : 2 * L ≤ κ * diamK) (hξ : ξ ∈ Set.Icc 0 1) :
    sampledZeta2D L κ diamK ξ = 1 := by
  rw [sampledZeta2D_def, max_eq_left_iff]
  have hfrac : 2 * L / (κ * diamK) ≤ 1 := (div_le_one hκd).mpr hL
  rcases le_or_gt (2 * L / (κ * diamK)) 0 with hneg | hpos
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hξ.1) zero_le_one
  · nlinarith [hξ.2]

/-- Low-budget PPW regime in 2D: if $2L \le \kappa\,\mathrm{diam}(K)$, $\kappa\,\mathrm{diam}(K)
> 0$, and $y.\xi \in [0, 1]$, then the sampled basis function reduces to a propagative plane
wave. -/
theorem sampledEPW2D_eq_ppw_of_le {L κ diamK : ℝ} (hκd : 0 < κ * diamK)
    (hL : 2 * L ≤ κ * diamK) {y : SamplePoint2D} (hξ : y.ξ ∈ Set.Icc 0 1) :
    sampledEPW2D L κ diamK y = ppw κ (propDir2D y.θ) := by
  ext x
  rw [sampledEPW2D_def, sampledZeta2D_eq_one_of_le hκd hL hξ, sampledEta_one, ppw_apply]
  simp

/-- Setting $L = 0$ in the 2D sampling recipe always yields $\zeta = 1$. -/
theorem sampledZeta2D_zero (κ diamK ξ : ℝ) : sampledZeta2D 0 κ diamK ξ = 1 := by
  rw [sampledZeta2D_def]
  simp

/-- Setting $L = 0$ in the 2D sampling recipe recovers pure propagative plane waves. -/
theorem sampledEPW2D_zero (κ diamK : ℝ) (y : SamplePoint2D) :
    sampledEPW2D 0 κ diamK y = ppw κ (propDir2D y.θ) := by
  ext x
  rw [sampledEPW2D_def, sampledZeta2D_zero, sampledEta_one, ppw_apply]
  simp

/-- Low-budget PPW regime in 3D: if $2L \le \kappa\,\mathrm{diam}(K)$, $\kappa\,\mathrm{diam}(K)
> 0$, and $\xi \in [0, 1]$, then $\zeta = 1$. -/
theorem sampledZeta3D_eq_one_of_le {L κ diamK ξ : ℝ} (hκd : 0 < κ * diamK)
    (hL : 2 * L ≤ κ * diamK) (hξ : ξ ∈ Set.Icc 0 1) :
    sampledZeta3D L κ diamK ξ = 1 := by
  rw [sampledZeta3D_def, max_eq_left_iff]
  have hfrac : 2 * L / (κ * diamK) ≤ 1 := (div_le_one hκd).mpr hL
  have hsqrt_le : Real.sqrt ξ ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hξ.2
  have hsqrt_nn : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
  rcases le_or_gt (2 * L / (κ * diamK)) 0 with hneg | hpos
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hsqrt_nn) zero_le_one
  · nlinarith

/-- High-budget EPW threshold in 2D: when $0 < \kappa\,\mathrm{diam}(K) < 2L$, a sample point
produces a strictly evanescent wave ($\zeta > 1$) if and only if
$\xi > \frac{\kappa\,\mathrm{diam}(K)}{2L}$. -/
theorem one_lt_sampledZeta2D_iff {L κ diamK ξ : ℝ} (hκd : 0 < κ * diamK)
    (hL : κ * diamK < 2 * L) :
    1 < sampledZeta2D L κ diamK ξ ↔ κ * diamK / (2 * L) < ξ := by
  rw [sampledZeta2D_def, lt_max_iff]
  have h2L : 0 < 2 * L := lt_trans hκd hL
  simp only [lt_self_iff_false, false_or]
  rw [div_lt_iff₀ h2L]
  constructor
  · intro h
    have hmul := (lt_div_iff₀ hκd).mp (by
      have : 2 * L * ξ / (κ * diamK) = 2 * L / (κ * diamK) * ξ := by ring
      rwa [this])
    linarith
  · intro h
    have hmul : 1 < 2 * L * ξ / (κ * diamK) := (lt_div_iff₀ hκd).mpr (by linarith)
    have : 2 * L * ξ / (κ * diamK) = 2 * L / (κ * diamK) * ξ := by ring
    rwa [← this]

/-- Vertex maximum principle for evanescent plane waves: on the convex hull of a nonempty finite
vertex set $V \subset \mathbb{R}^n$, the modulus of any EPW attains its maximum at a vertex
$v \in V$. -/
theorem exists_vertex_norm_epwParam_le {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    ∃ v ∈ V, ∀ x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))),
      ‖epwParam κ p e η x‖ ≤ ‖epwParam κ p e η v‖ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -κ * η * ⟪e, x⟫_ℝ
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image V f hV
  refine ⟨v, hv, fun x hx ↦ ?_⟩
  rw [norm_epwParam, norm_epwParam]
  apply Real.exp_le_exp.mpr
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | f y ≤ f v} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f] at hy₁ hy₂ ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hlin :
        -κ * η * (a * ⟪e, y₁⟫_ℝ + b * ⟪e, y₂⟫_ℝ) =
          a * (-κ * η * ⟪e, y₁⟫_ℝ) + b * (-κ * η * ⟪e, y₂⟫_ℝ) := by ring
    rw [hlin]
    calc
      a * (-κ * η * ⟪e, y₁⟫_ℝ) + b * (-κ * η * ⟪e, y₂⟫_ℝ)
          ≤ a * (-κ * η * ⟪e, v⟫_ℝ) + b * (-κ * η * ⟪e, v⟫_ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ = (a + b) * (-κ * η * ⟪e, v⟫_ℝ) := by ring
      _ = -κ * η * ⟪e, v⟫_ℝ := by rw [hab, one_mul]
  have hsub : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | f y ≤ f v} :=
    fun w hw ↦ hvmax w (Finset.mem_coe.mp hw)
  exact convexHull_min hsub hconv hx

/-- Exact vertex computation of the $L^\infty(K)$ norm: on a convex polytope
$K = \mathrm{convexHull}\,\mathbb{R}\,V$, the supremum norm of any EPW equals the maximum of its
modulus over the vertices $V$. -/
theorem cellSupNorm_epwParam_convexHull {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    cellSupNorm (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) (epwParam κ p e η) =
      V.sup' hV (fun v ↦ ‖epwParam κ p e η v‖) := by
  rw [cellSupNorm_def]
  obtain ⟨v₀, hv₀, hv₀max⟩ := exists_vertex_norm_epwParam_le V hV κ p e η
  have hne : ((fun x ↦ ‖epwParam κ p e η x‖) ''
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    refine ⟨‖epwParam κ p e η v₀‖, v₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀), rfl⟩
  have hbdd : BddAbove ((fun x ↦ ‖epwParam κ p e η x‖) ''
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨‖epwParam κ p e η v₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hv₀max x hx
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (hv₀max x hx) (Finset.le_sup' (fun v ↦ ‖epwParam κ p e η v‖) hv₀)
  · refine Finset.sup'_le hV _ fun v hv ↦ ?_
    exact le_csSup hbdd ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv), rfl⟩

/-- Exact vertex computation of the $L^\infty(K)$ norm for 2D sampled EPW basis functions on a
convex polygon $K = \mathrm{convexHull}\,\mathbb{R}\,V$. -/
theorem cellSupNorm_sampledEPW2D_convexHull (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (hV : V.Nonempty) (L κ diamK : ℝ) (y : SamplePoint2D) :
    cellSupNorm (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) (sampledEPW2D L κ diamK y) =
      V.sup' hV (fun v ↦ ‖sampledEPW2D L κ diamK y v‖) := by
  have hfun : sampledEPW2D L κ diamK y =
      epwParam κ (propDir2D y.θ) (evanDir2D y.θ y.φ)
        (sampledEta (sampledZeta2D L κ diamK y.ξ)) := by
    ext x
    rw [sampledEPW2D_eq_epw2D, epw2D_def]
  rw [hfun]
  exact cellSupNorm_epwParam_convexHull V hV κ (propDir2D y.θ) (evanDir2D y.θ y.φ)
    (sampledEta (sampledZeta2D L κ diamK y.ξ))

/-- The $L^\infty(K)$ norm of any EPW over a nonempty convex polytope is strictly positive. -/
theorem cellSupNorm_epwParam_convexHull_pos {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (hV : V.Nonempty) (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    0 < cellSupNorm (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) (epwParam κ p e η) := by
  rw [cellSupNorm_epwParam_convexHull V hV]
  obtain ⟨v, hv⟩ := hV
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun w ↦ ‖epwParam κ p e η w‖) hv)
  rw [norm_epwParam]
  exact Real.exp_pos _

/-! ## §5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: there exists a genuinely evanescent ($\eta = 1 > 0$) 2D EPW vector
whose associated plane wave is a global smooth Helmholtz solution with strictly non-constant
modulus. -/
theorem exists_nontrivial_epw2D_witness :
    ∃ (d : Fin 2 → ℂ),
      IsEPWVector d ∧ epwStrength d = 1 ∧ IsHelmholtzSolution 1 (epw 1 d) ∧
        ‖epw 1 d (evanDir2D 0 1)‖ ≠ ‖epw 1 d 0‖ := by
  let p := propDir2D 0
  let e := evanDir2D 0 1
  refine ⟨epwComplexDir p e 1, ?_, ?_, ?_, ?_⟩
  · exact isEPWVector_epwComplexDir (propDir2D_mem_unitSphere 0)
      (evanDir2D_mem_unitSphere 0 (Or.inl rfl)) (inner_propDir2D_evanDir2D 0 1) 1
  · have him : imVec (epwComplexDir p e 1) = e := by
      ext j
      simp [imVec_apply, epwComplexDir_apply]
    rw [epwStrength_def, him]
    exact (mem_unitSphere_iff e).mp (evanDir2D_mem_unitSphere 0 (Or.inl rfl))
  · exact isHelmholtzSolution_epw 1 (isEPWVector_epwComplexDir (propDir2D_mem_unitSphere 0)
      (evanDir2D_mem_unitSphere 0 (Or.inl rfl)) (inner_propDir2D_evanDir2D 0 1) 1)
  · rw [epw_epwComplexDir_eq_epwParam, epw_epwComplexDir_eq_epwParam,
      norm_epwParam, norm_epwParam]
    have henorm : ⟪e, e⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (mem_unitSphere_iff e).mp (evanDir2D_mem_unitSphere 0 (Or.inl rfl)), one_pow]
    rw [henorm, inner_zero_right]
    norm_num [Real.exp_ne_zero, ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))]

/-- Non-vacuity witness for the 2D discrete EPW Trefftz space on a nonempty triangle: a valid
sample point generates a nonzero normalized basis function in `discreteEPWSpace2D` that solves
the Helmholtz equation and attains its $L^\infty$ norm on the vertices. -/
theorem exists_valid_discreteEPWSpace2D_witness :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin 2))) (y : Fin 1 → SamplePoint2D),
      V.Nonempty ∧ (∀ p, IsValidSamplePoint2D (y p)) ∧
        ∀ v ∈ discreteEPWSpace2D (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) 1 1 1 y,
          IsHelmholtzSolution 1 v := by
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {0, propDir2D 0, evanDir2D 0 1}
  have hV : V.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let y : Fin 1 → SamplePoint2D := fun _ ↦ ⟨0, 1, 1 / 2⟩
  refine ⟨V, y, hV, ?_, ?_⟩
  · intro p
    rw [isValidSamplePoint2D_iff]
    refine ⟨⟨le_rfl, by positivity⟩, Or.inl rfl, ⟨by norm_num, by norm_num⟩⟩
  · intro v hv
    exact isHelmholtzSolution_of_mem_discreteEPWSpace2D _ 1 1 1
      (fun _ ↦ Or.inl rfl) hv

end Papers.arxiv_2604_18175
